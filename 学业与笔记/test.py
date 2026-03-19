import re
from collections import defaultdict, deque
from pathlib import Path
from typing import Dict, List, Set, Tuple, Optional


class NoteGraph:
    """笔记引用图，用于检测循环引用"""
    
    def __init__(self):
        self.graph: Dict[str, List[str]] = defaultdict(list)
        self.nodes: Set[str] = set()
        self.edges: List[Tuple[str, str]] = []
    
    def add_edge(self, from_note: str, to_note: str):
        self.graph[from_note].append(to_note)
        self.nodes.add(from_note)
        self.nodes.add(to_note)
        self.edges.append((from_note, to_note))
    
    def detect_cycle_dfs(self, min_length: int = 3) -> Optional[List[str]]:
        """快速检测是否存在环（用于示例）"""
        WHITE, GRAY, BLACK = 0, 1, 2
        color = {node: WHITE for node in self.nodes}
        
        def dfs(node: str, path: List[str]) -> Optional[List[str]]:
            color[node] = GRAY
            for neighbor in self.graph.get(node, []):
                if color.get(neighbor, WHITE) == GRAY:
                    cycle_start = path.index(neighbor)
                    cycle = path[cycle_start:] + [neighbor]
                    if len(cycle[:-1]) >= min_length:
                        return cycle
                if color.get(neighbor, WHITE) == WHITE:
                    result = dfs(neighbor, path + [neighbor])
                    if result:
                        return result
            color[node] = BLACK
            return None
        
        for node in self.nodes:
            if color.get(node, WHITE) == WHITE:
                result = dfs(node, [node])
                if result:
                    return result
        return None
    
    # ========== 新增：寻找每个起始节点的最长环 ==========
    def find_longest_cycles_in_scc(self, scc_nodes: List[str], min_length: int = 3) -> Dict[str, Optional[List[str]]]:
        """
        在指定的强连通分量内找出每个起始节点的最长环
        返回字典：起始节点 -> 最长环（若存在且长度≥min_length）
        """
        scc_set = set(scc_nodes)
        # 构建子图（只包含 SCC 内的边）
        subgraph = {node: [n for n in self.graph.get(node, []) if n in scc_set]
                    for node in scc_nodes}
        total_nodes = len(scc_nodes)

        # 存储最终结果
        longest_cycle_by_start = {}

        # Johnson 算法核心（修改版，只记录最长环）
        def unblock(node, blocked, blocked_map):
            stack = [node]
            while stack:
                n = stack.pop()
                if n in blocked:
                    blocked.remove(n)
                    stack.extend(blocked_map[n])
                    blocked_map[n].clear()

        def circuit(start, node, blocked, blocked_map, path, best_len, best_cycle):
            """
            path: 当前路径（不含 start）
            best_len: 列表，用于在递归中传递当前最佳长度
            best_cycle: 列表，存储当前最佳环（完整形式）
            """
            path.append(node)
            blocked.add(node)
            found = False

            # 按出度降序排序邻居，以优先探索可能产生长环的分支
            neighbors = sorted(subgraph.get(node, []),
                               key=lambda x: len(subgraph.get(x, [])),
                               reverse=True)
            for neighbor in neighbors:
                if neighbor == start:
                    # 正确计算环的总节点数（包括重复的起点）
                    cycle_len = len(path) + 2
                    if cycle_len > best_len[0]:
                        best_len[0] = cycle_len
                        best_cycle.clear()
                        # 正确的环表示：[start] + path + [start]
                        best_cycle.extend(path + [start])
                        found = True
                    # 继续探索，因为可能存在更长的环
                elif neighbor not in blocked:
                    # 剪枝：剩余可能最大路径长度 ≤ 当前最佳长度，则跳过
                    # 剩余可能最大路径长度 = total_nodes - len(path)   （剩余未访问节点数）
                    if len(path) + (total_nodes - len(path)) <= best_len[0]:
                        continue
                    if circuit(start, neighbor, blocked, blocked_map, path,
                               best_len, best_cycle):
                        found = True

            if found:
                unblock(node, blocked, blocked_map)
            else:
                for neighbor in subgraph.get(node, []):
                    if node not in blocked_map[neighbor]:
                        blocked_map[neighbor].append(node)

            path.pop()
            return found

        # 对每个可能的起始节点运行算法
        for start in sorted(scc_nodes):
            blocked = set()
            blocked_map = defaultdict(list)
            best_len = [0]          # 使用列表以便在嵌套函数中修改
            best_cycle = []
            circuit(start, start, blocked, blocked_map, [], best_len, best_cycle)

            if best_len[0] >= min_length:
                longest_cycle_by_start[start] = best_cycle
            else:
                longest_cycle_by_start[start] = None

        return longest_cycle_by_start

    def get_strongly_connected_components(self) -> List[List[str]]:
        """Tarjan 算法求强连通分量"""
        index_counter = [0]
        stack = []
        lowlinks = {}
        index = {}
        on_stack = set()
        sccs = []
        
        def strongconnect(node):
            index[node] = index_counter[0]
            lowlinks[node] = index_counter[0]
            index_counter[0] += 1
            stack.append(node)
            on_stack.add(node)
            
            for neighbor in self.graph.get(node, []):
                if neighbor not in index:
                    strongconnect(neighbor)
                    lowlinks[node] = min(lowlinks[node], lowlinks[neighbor])
                elif neighbor in on_stack:
                    lowlinks[node] = min(lowlinks[node], index[neighbor])
            
            if lowlinks[node] == index[node]:
                scc = []
                while True:
                    w = stack.pop()
                    on_stack.remove(w)
                    scc.append(w)
                    if w == node:
                        break
                sccs.append(scc)
        
        for node in list(self.nodes):
            if node not in index:
                strongconnect(node)
        
        return sccs


class MarkdownWikiLinkAnalyzer:
    """Markdown Wiki 链接分析器 - 修复版（支持脚注 ^[[]]）"""
    
    # 页面名验证：汉字、字母、数字、空格、横线、下划线
    PAGE_NAME_VALID = re.compile(r'^[\w\s\-_\u4e00-\u9fff]+$')
    
    def __init__(self, notes_dir: str):
        self.notes_dir = Path(notes_dir).resolve()
        self.graph = NoteGraph()
        self.note_files: Dict[str, Path] = {}
        
        if not self.notes_dir.exists():
            raise FileNotFoundError(f"目录不存在: {self.notes_dir}")
        if not self.notes_dir.is_dir():
            raise NotADirectoryError(f"路径不是目录: {self.notes_dir}")
    
    def _extract_wiki_links(self, content: str) -> List[str]:
        """
        提取 wiki 链接目标（仅页面名）
        支持：[[page]]、[[page#anchor]]、[[page|alias]]、[[page#anchor|alias]]
        支持脚注包裹：^[[]]
        """
        targets = []
        i = 0
        length = len(content)
        
        while i < length - 1:
            # 寻找 [[ 起始
            if content[i:i+2] != '[[':
                i += 1
                continue
            
            # 检测是否是脚注 ^[[]] 结构（前面是 ^[）
            is_footnote = (i >= 2 and content[i-2:i] == '^[')
            
            if is_footnote:
                # 脚注格式：^[[...]]]
                inner_start = i + 2
                inner_end = content.find(']]', inner_start)
                
                if inner_end == -1:
                    break  # 未闭合，终止
                
                # 验证外层闭合（后面还有一个 ]）
                if inner_end + 2 >= length or content[inner_end+2] != ']':
                    # 结构不完整，降级为普通 [[ 处理
                    is_footnote = False
                else:
                    # 提取内部内容
                    inner = content[inner_start:inner_end]
                    # 移动指针到脚注结束（]]] 之后）
                    i = inner_end + 3
            else:
                # 普通 [[...]] 格式
                inner_start = i + 2
                inner_end = content.find(']]', inner_start)
                
                if inner_end == -1:
                    break  # 未闭合，终止
                
                inner = content[inner_start:inner_end]
                i = inner_end + 2
            
            # 解析内部：提取页面名（# 或 | 之前的部分）
            hash_pos = inner.find('#')
            pipe_pos = inner.find('|')
            
            stop_positions = [p for p in [hash_pos, pipe_pos] if p != -1]
            if stop_positions:
                stop = min(stop_positions)
            else:
                stop = len(inner)
            
            page = inner[:stop].strip()
            
            if page and self.PAGE_NAME_VALID.match(page):
                targets.append(page)
        
        return targets
    
    def scan_notes(self):
        """扫描目录中的所有 Markdown 文件"""
        md_files = list(self.notes_dir.rglob("*.md"))
        
        if not md_files:
            print(f"⚠️ 警告: 在 {self.notes_dir} 中未找到任何 .md 文件")
            return
        
        for md_file in md_files:
            note_name = md_file.stem
            self.note_files[note_name] = md_file
            
            try:
                content = md_file.read_text(encoding='utf-8')
            except Exception as e:
                print(f"❌ 读取失败 {md_file}: {e}")
                continue
            
            targets = self._extract_wiki_links(content)
            
            for target in targets:
                if target and target != note_name:
                    self.graph.add_edge(note_name, target)
        
        print(f"✅ 扫描完成：{len(self.note_files)} 个笔记，{len(self.graph.edges)} 条引用")
    
    def check_cycles(self) -> dict:
        """检查循环引用，只保留每个起始节点的最长环（节点数≥3）"""
        cycle_example = self.graph.detect_cycle_dfs(min_length=3)
        sccs = self.graph.get_strongly_connected_components()
        
        scc_analysis = []
        for scc in sccs:
            if len(scc) == 1:
                node = scc[0]
                if node in self.graph.graph.get(node, []):
                    scc_analysis.append({
                        'nodes': scc,
                        'type': 'self_loop',
                        'cycles': [[node, node]]
                    })
                continue
            
            if len(scc) == 2:
                a, b = scc
                a_to_b = b in self.graph.graph.get(a, [])
                b_to_a = a in self.graph.graph.get(b, [])
                
                if a_to_b and b_to_a:
                    # 纯粹的两节点互引，不视为环
                    scc_analysis.append({
                        'nodes': scc,
                        'type': 'mutual',
                        'cycles': []
                    })
                else:
                    # 不是纯粹互引，可能包含其他边，交给新方法处理
                    longest_dict = self.graph.find_longest_cycles_in_scc(scc, min_length=3)
                    cycles = [c for c in longest_dict.values() if c is not None]
                    scc_analysis.append({
                        'nodes': scc,
                        'type': 'complex' if cycles else 'chain',
                        'cycles': cycles
                    })
            else:
                # 长度 ≥3 的 SCC，使用新方法找最长环
                longest_dict = self.graph.find_longest_cycles_in_scc(scc, min_length=3)
                cycles = [c for c in longest_dict.values() if c is not None]
                scc_analysis.append({
                    'nodes': scc,
                    'type': 'complex',
                    'cycles': cycles
                })
        
        cyclic_sccs = [s for s in scc_analysis 
                      if s['type'] in ['self_loop', 'complex'] and s['cycles']]
        
        all_cycles = []
        for s in scc_analysis:
            all_cycles.extend(s['cycles'])
        
        broken_links = []
        for from_note, to_note in self.graph.edges:
            if to_note not in self.note_files:
                broken_links.append((from_note, to_note))
        
        return {
            'has_cycle': len(all_cycles) > 0,
            'cycle_example': cycle_example,
            'all_cycles': all_cycles,
            'scc_analysis': scc_analysis,
            'cyclic_sccs': cyclic_sccs,
            'mutual_refs': [s for s in scc_analysis if s['type'] == 'mutual'],
            'broken_links': broken_links,
            'total_notes': len(self.note_files),
            'total_links': len(self.graph.edges)
        }
    
    def print_report(self, report: dict):
        """打印检测报告，直接输出每个起始节点的最长环"""
        print("\n" + "="*60)
        print("📊 笔记引用分析报告")
        print("="*60)
        print(f"扫描目录: {self.notes_dir}")
        print(f"总笔记数: {report['total_notes']}")
        print(f"总引用数: {report['total_links']}")

        if report['has_cycle']:
            all_cycles = report['all_cycles']
            # 过滤掉不同节点数小于3的环
            filtered_cycles = [c for c in all_cycles if len(set(c[:-1])) >= 3]
            print(f"\n⚠️  发现 {len(filtered_cycles)} 个最长循环引用（节点数≥3）:")
            for cycle in filtered_cycles:
                path = cycle#[:-1]  # 去掉结尾重复的起点
                print(f"   起始节点「{cycle[0]}」: {' → '.join(path)}")
        else:
            print("\n✅ 未发现节点数≥3的循环引用")

        if report['broken_links']:
            print(f"\n❌ 无效链接 ({len(report['broken_links'])} 个):")
            for from_note, to_note in report['broken_links'][:5]:
                print(f"   [[{to_note}]] ← {from_note}.md")
            if len(report['broken_links']) > 5:
                print(f"   ... 还有 {len(report['broken_links']) - 5} 个")

        print("="*60)


# ============ 使用示例 ============

def main():
    import sys
    
    if len(sys.argv) > 1:
        notes_path = sys.argv[1]
    else:
        notes_path = input("请输入笔记目录路径: ").strip()
    
    if not notes_path:
        print("❌ 错误：必须提供目录路径")
        return
    
    try:
        analyzer = MarkdownWikiLinkAnalyzer(notes_path)
        analyzer.scan_notes()
        
        if analyzer.note_files:
            report = analyzer.check_cycles()
            analyzer.print_report(report)
        
    except FileNotFoundError as e:
        print(f"❌ {e}")
    except NotADirectoryError as e:
        print(f"❌ {e}")
    except Exception as e:
        print(f"❌ 发生错误: {e}")


if __name__ == "__main__":
    main()

import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.WithTopBot
import Mathlib.Data.Sum.Order
import Mathlib.Data.Tree.Basic
import Mathlib.Tactic.Tauto

namespace BinaryTree

/-- The *edges* of a binary tree, as an occurrence type: the tree `(−)` has one edge (itself), and
the edges of `u ⊡ v` are the edges of `u`, the edges of `v`, and the root edge `u ⊡ v`. In both
cases the root edge is `⊤ : WithTop _` over the edges of the children.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Definition 2.16.
Catalogue: qt-def-edges-of-a-binary-tree. -/
def Edge : BinaryTree Unit → Type
  | .nil => WithTop Empty
  | .node _ u v => WithTop (Edge u ⊕ Edge v)

namespace Edge

/-- Edges of a binary tree have decidable equality.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Definition 2.16.
Catalogue: qt-def-edges-of-a-binary-tree. -/
instance instDecidableEq : (t : BinaryTree Unit) → DecidableEq (Edge t)
  | .nil => show DecidableEq (WithTop _) from inferInstance
  | .node _ u v =>
    letI := instDecidableEq u
    letI := instDecidableEq v
    show DecidableEq (WithTop (_ ⊕ _)) from inferInstance

/-- A binary tree has finitely many edges.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Definition 2.16.
Catalogue: qt-def-edges-of-a-binary-tree. -/
instance instFintype : (t : BinaryTree Unit) → Fintype (Edge t)
  | .nil => show Fintype (WithTop _) from inferInstance
  | .node _ u v =>
    letI := instFintype u
    letI := instFintype v
    show Fintype (WithTop (_ ⊕ _)) from inferInstance

/-- The *root edge* of a binary tree `t`: the edge `t` itself, the topmost edge.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Definition 2.16.
Catalogue: qt-def-edges-of-a-binary-tree. -/
def root : (t : BinaryTree Unit) → Edge t
  | .nil => show WithTop _ from ⊤
  | .node _ _ _ => show WithTop _ from ⊤

/-- The *maximal subtree* of an edge `e` of `t`, the subtree of `t` having `e` as its root: `t`
itself for the root edge, and the maximal subtree in `u` or `v` for an edge of `u` or of `v`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Definition 2.16.
Catalogue: qt-def-edges-of-a-binary-tree. -/
def subtree : {t : BinaryTree Unit} → Edge t → BinaryTree Unit
  | .nil, _ => .nil
  | .node a u v, e => Option.elim (α := Edge u ⊕ Edge v) e (.node a u v) (Sum.elim subtree subtree)

/-- The *height partial order* on the edges of a binary tree: `e ≤ e'` when the maximal subtree of
`e` is contained in the maximal subtree of `e'`. Recursively, the root edge is the greatest edge,
edges of `u` (of `v`) in `u ⊡ v` compare as in `u` (in `v`), and an edge of `u` and an edge of `v`
are incomparable.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, p. 104, prose
(unnumbered, after Definition 2.16 and Figure 2.26).
Catalogue: qt-def-height-partial-order-on-the-edges-of-a-binary-tree. -/
instance instPartialOrder : (t : BinaryTree Unit) → PartialOrder (Edge t)
  | .nil => show PartialOrder (WithTop _) from inferInstance
  | .node _ u v =>
    letI := instPartialOrder u
    letI := instPartialOrder v
    show PartialOrder (WithTop (_ ⊕ _)) from inferInstance

end Edge

/-- A *marked binary tree* `(t, S)`: a binary tree `t` together with a subset `S` of its edges.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Definition 2.16.
Catalogue: qt-def-marked-binary-tree. -/
structure Marked where
  /-- The underlying binary tree `t`. -/
  tree : BinaryTree Unit
  /-- The set `S` of marked edges. -/
  marking : Set (Edge tree)

namespace Marked

variable {t : BinaryTree Unit}

/-- A *path* from the marked binary tree `(t, S)` to `(t, S')`, for markings with `S = S' ⊔ S''`:
a word with no repeated letters whose letters are exactly the edges marked in `S` but not in
`S'`. When `S' ⊄ S` there is no path.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Definition 2.17.
Catalogue: qt-def-path-between-marked-binary-trees. -/
structure Path (S S' : Set (Edge t)) where
  /-- The target marking is contained in the source marking. -/
  subset : S' ⊆ S
  /-- The word of the path. -/
  word : List (Edge t)
  /-- No letter is repeated. -/
  nodup : word.Nodup
  /-- The letters are exactly the edges marked in `S` but not in `S'`. -/
  mem_word : ∀ e, e ∈ word ↔ e ∈ S \ S'

namespace Path

/-- The *trivial path* from `(t, S)` to itself: the empty word.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, p. 104, prose
(unnumbered, after Definition 2.17).
Catalogue: qt-con-composition-of-paths-between-marked-binary-trees. -/
def refl (S : Set (Edge t)) : Path S S where
  subset := subset_rfl
  word := []
  nodup := List.nodup_nil
  mem_word e := by
    simp only [List.not_mem_nil, sdiff_self, Set.bot_eq_empty, Set.mem_empty_iff_false]

/-- The *composite* of a path `p` from `(t, S)` to `(t, S')` and a path `q` from `(t, S')` to
`(t, S'')`: the concatenated word, first the letters of `p`, then those of `q`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, p. 104, prose
(unnumbered, after Definition 2.17).
Catalogue: qt-con-composition-of-paths-between-marked-binary-trees. -/
def comp {S S' S'' : Set (Edge t)} (p : Path S S') (q : Path S' S'') : Path S S'' where
  subset := q.subset.trans p.subset
  word := p.word ++ q.word
  nodup := by
    have hp := p.mem_word
    have hq := q.mem_word
    simp only [List.nodup_append, p.nodup, q.nodup, true_and]
    intro a ha b hb hab
    have := hp a
    have := hq b
    simp only [Set.mem_sdiff] at *
    subst hab
    tauto
  mem_word e := by
    have := p.mem_word e
    have := q.mem_word e
    have := @p.subset e
    have := @q.subset e
    simp only [List.mem_append, Set.mem_sdiff] at *
    tauto

end Path

end Marked

end BinaryTree

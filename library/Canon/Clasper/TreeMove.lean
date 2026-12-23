/-
The `C_k`-moves and the simple `C_k`-moves of links as one relation, after Habiro, Claspers and
finite type invariants of links, §3.2.
-/
import Canon.Clasper.CMove

/-!
# Moves of links by surgery on a strict tree clasper

A `C_k`-move changes a link in an oriented 3-manifold by surgery on a strict tree clasper of
degree `k` for it; the move is simple when the tree clasper can be taken simple, with each
disk-leaf crossing the link once.  Here both kinds of move are one relation with a flag; without
the flag it is the relation `Clasper.Link.IsCMove`, with it `Clasper.Link.IsSimpleCMove`.

## Main definitions

* `Clasper.Link.IsTreeClasperMove o k simple γ γ'`: the link `γ'` is obtained from the link `γ`
  by a `C_k`-move, and by a simple `C_k`-move when `simple` is `true`.
-/

open scoped Manifold

namespace Clasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {a c : ℕ} {P : Fin a × Bool → M}

namespace Link

/-- The link `γ'` is obtained from the link `γ` of the same pattern, in the oriented manifold
`(M, o)`, by a `C_k`-move, written `γ →[C_k] γ'`, or, when the flag `simple` is `true`, by a
simple `C_k`-move, written `γ →[sC_k] γ'`.

A `C_k`-move is surgery on a strict tree clasper of degree `k`: the relation holds when `γ` has
a strict tree clasper `T` of degree `k`, that is with `k - 1` nodes, such that a link `γ₁` that
results from `γ` by surgery on `T` is equivalent to `γ'`.  The move is simple when such a `T`
can be found that is moreover simple, each of its disk-leaves meeting `γ` in exactly one point:
with the flag, `T` is required to be simple.

See more: habiro-claspers p.20
Convention: `simple = false` is the C_k-move, `simple = true` the simple C_k-move; M is oriented, as 3-manifolds are throughout the source; a tree clasper with n nodes has degree n + 1, so for k = 0 there is no move, and outside dimension 3 there are no tree claspers and no moves. -/
def IsTreeClasperMove (o : Manifold.Orientation I M) (k : ℕ) (simple : Bool)
    (γ γ' : Link I M P c) : Prop :=
  ∃ (T : GraphClasper o γ.carrier) (γ₁ : Link I M P c),
    T.IsTree ∧ T.IsStrict ∧ (simple = true → T.IsSimple) ∧ T.degree = k ∧
      γ.IsSurgery T γ₁ ∧ γ₁.Equivalent γ'

end Link

end Clasper

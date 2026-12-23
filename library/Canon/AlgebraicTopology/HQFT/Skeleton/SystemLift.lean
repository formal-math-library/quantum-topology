import Canon.AlgebraicTopology.HQFT.Skeleton

open Set Topology Topology.CWComplex

universe u

namespace HQFT.Cobordism.Skeleton

/-- The lift `g ↦ g'` of a basic move `Γ ↦ Γ'` on skeletons to π-systems: `g'` is a π-system on
`Γ'`, so its labels around every interior vertex multiply to `1`, and it coincides with `g` on the
common part of `Γ` and `Γ'`. An arc belongs to the common part if it is an arc of an edge of `Γ`
that `f : W → W` carries onto an arc of an edge of `Γ'`; the two oriented edges that traverse it in
the same direction then carry the same label. For a biangular move and its inverse `f` is the
identity; for a contraction `f` is the collapse, and for an inverse contraction the relation is
read backwards, along the collapse `Γ' → Γ`. The relation itself does not ask that `f` belongs to a
basic move.
See more: Turaev, HQFTs in dimension 2 and group algebras, §8.3, unnumbered.
Catalogue: qt-con-lift-of-a-basic-move-on-skeletons-to-systems. -/
def IsSystemLift {π : Type*} [Group π] {W : Cobordism.{u} 1} {Γ Γ' : W.Skeleton}
    (f : C(W.W, W.W)) (g : Γ.PiSystem π) (g' : Γ'.PiSystem π) : Prop :=
  ∀ (ε : OrientedEdge Γ.carrier) (ε' : OrientedEdge Γ'.carrier),
    (∃ σ σ' : C(unitInterval, unitInterval), Monotone σ ∧ Monotone σ' ∧ σ 0 < σ 1 ∧ σ' 0 < σ' 1 ∧
      ∀ t, f (ε.path (σ t)) = ε'.path (σ' t)) → g.toFun ε = g'.toFun ε'

end HQFT.Cobordism.Skeleton

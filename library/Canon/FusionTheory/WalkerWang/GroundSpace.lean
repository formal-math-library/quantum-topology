/-
The ground space of the Walker–Wang model.
-/
import Canon.FusionTheory.WalkerWang

/-!
# The ground space of the Walker–Wang model

## Main definitions

* `FusionTheory.walkerWangGroundSpace`: the states fixed by all vertex and plaquette operators.
-/

namespace FusionTheory

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {P : Type*}

/-- The ground space of the Walker–Wang model: the vectors `w` with `A_v w = w` for every vertex
`v` and `B_p w = w` for every plaquette `p`.

See more: kbs-three-dimensional-topological p.30
Convention: the common fixed space of the projectors; for commuting projectors with a common fixed vector it is the eigenspace of the lowest energy. -/
noncomputable def walkerWangGroundSpace (T : FusionTheory M) (B : T.Braiding)
    (Γ : CombinatorialMapB D V E F) (b : {dir : E → D // Γ.IsBranching dir})
    (L : Γ.PlaquetteSystem P) :
    Submodule ℂ (EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)) :=
  (⨅ v, LinearMap.ker ((T.vertexProj Γ b v).toLinearMap - 1)) ⊓
    ⨅ p, LinearMap.ker ((T.walkerWangPlaquette B Γ b L p).toLinearMap - 1)

end FusionTheory

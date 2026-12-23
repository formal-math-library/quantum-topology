/-
Local operators are scalars on the ground space of a pointed Levin–Wen model.
-/
import Canon.LatticeConjectures.LevinWen.Proofs.PointedCode
import Canon.LatticeConjectures.LevinWen.Proofs.PointedGroundSpace

/-!
# Local operators on the ground space of a pointed Levin–Wen model

The operators `B_p^s` of a pointed theory are gauge transformations by one face, with their phases,
so the ground states are the gauge-invariant states on the flat labellings. An operator supported
in a set of sites that has a gauge region is therefore a scalar on the ground space.

## Main results

* `LatticeConjectures.Pointed.exists_starProjection_groundSpace_comp_eq`: `P O P = z P`.
-/

namespace LatticeConjectures.Pointed

open FusionTheory

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] [Group M] {V E F : Type*} [Fintype D]
  [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype F]
  [DecidableEq F] {T : FusionTheory M}
  (hV : ∀ a b c : M, Fintype.card (T.V a b c) = if a * b = c then 1 else 0)

include hV

/-- An operator supported in a set of sites with a gauge region is a scalar on the ground space of
the pointed Levin–Wen Hamiltonian. -/
theorem exists_starProjection_groundSpace_comp_eq (Γ : CombinatorialMapB D V E F)
    (hΓ : Γ.IsTrivalent) (b : {dir : E → D // Γ.IsBranching dir}) {A : Set (E ⊕ V)} {Fc : Set F}
    {W : Set E} (hR : IsGaugeRegion Γ M {e | Sum.inl e ∈ A} Fc W)
    (O : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) →L[ℂ]
      EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x))
    (hO : Quantum.support O ⊆ A) :
    ∃ z : ℂ, (Quantum.groundSpace (T.levinWenHamiltonian Γ b)).starProjection ∘L O ∘L
        (Quantum.groundSpace (T.levinWenHamiltonian Γ b)).starProjection =
      z • (Quantum.groundSpace (T.levinWenHamiltonian Γ b)).starProjection := by
  have hmem := mem_groundSpace_levinWenHamiltonian_iff Γ b hΓ hV
  exact exists_starProjection_comp_eq_of_isGaugeRegion Γ hV hΓ b.2 hR _
    (fun ψ hψ => ((hmem ψ).1 hψ).1) (fun ψ hψ => ((hmem ψ).1 hψ).2) O hO

end LatticeConjectures.Pointed

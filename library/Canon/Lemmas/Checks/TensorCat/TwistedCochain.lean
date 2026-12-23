/-
The equation for a 2-cochain on a subgroup and the associativity of the product that it gives.
-/
import Canon.TensorCat.VecG.TwistedGroupAlgebra

/-!
# Cochains that give an associative product

Let `ω` be a 3-cocycle on a group `G`, `L` a finite subgroup and `ψ` a 2-cochain on `L` with
values in the units of the field. The pairs `(L, ψ)` of the book of Etingof, Gelaki, Nikshych and
Ostrik serve to turn the object `⊕_{a ∈ L} δ_a` of `Vec_G^ω` into an algebra by the product
`δ_a ⊗ δ_b ⟶ δ_{ab}`, `ψ a b` times the identity.

* `Checks.isTwistedCochain_iff_associative`: this product is associative exactly when `ψ` is a
  twisted cochain, `TensorCat.VecG.IsTwistedCochain`.
* `Checks.isTwistedCochain_inv_iff_coboundary`: with the coboundary `dψ` of the bar complex, in
  which the face that leaves out the first argument has the positive sign, the equation `dψ = ω`
  on `L` says that the inverse of `ψ` is a twisted cochain.
-/

open CategoryTheory MonoidalCategory TensorCat TensorCat.VecG

namespace Checks

variable {k : Type*} [Field k] {G : Type} [Group G] (ω : groupCohomology.mulCocycles₃ G kˣ)
  (L : Subgroup G) (ψ : L → L → kˣ)

/-- The product `δ_a ⊗ δ_b ⟶ δ_{ab}` by `ψ a b` on the sum of the lines `δ_a`, `a ∈ L`, is
associative in `Vec_G^ω` exactly when `ψ` is a twisted cochain. -/
theorem isTwistedCochain_iff_associative [Finite L] :
    IsTwistedCochain ω L ψ ↔
      twistedMul ω L ψ ▷ subgroupObj ω L ≫ twistedMul ω L ψ =
        (α_ _ _ _).hom ≫ subgroupObj ω L ◁ twistedMul ω L ψ ≫ twistedMul ω L ψ := by
  refine ⟨twistedMul_assoc, fun h a b c => Units.ext ?_⟩
  have h' := congrArg (fun f => mat f ((a, b), c) (a * b * c)) h
  beta_reduce at h'
  erw [mat_whiskerRight_twistedMul, mat_associator_hom_comp, mat_whiskerLeft_twistedMul] at h'
  simpa [mat_twistedMul, mul_assoc] using h'

/-- The coboundary `(dψ) a b c = ψ b c (ψ (a b) c)⁻¹ ψ a (b c) (ψ a b)⁻¹` of the cochain `ψ` is
`ω` on `L` exactly when the inverse of `ψ` is a twisted cochain. -/
theorem isTwistedCochain_inv_iff_coboundary :
    IsTwistedCochain ω L ψ⁻¹ ↔ ∀ a b c : L,
      ψ b c * (ψ (a * b) c)⁻¹ * ψ a (b * c) * (ψ a b)⁻¹ = ω.1 a b c := by
  refine forall₃_congr fun a b c => ?_
  simp only [Pi.inv_apply]
  rw [← mul_inv_eq_iff_eq_mul, mul_inv, inv_inv, inv_inv]
  refine Eq.congr_left ?_
  ac_rfl

end Checks

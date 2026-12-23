import Canon.Lemmas.Checks.FunctorSpace.InnerAnodyne

/-!
# Restriction along monomorphisms of simplicial sets

A simplicial space that restricts to subshapes of simplices by fibrations restricts by fibrations
along every monomorphism of simplicial sets.
-/

open CategoryTheory Simplicial Opposite HomotopicalAlgebra
open SSet.modelCategoryQuillen
open HigherCat HigherFusion

universe u

namespace Checks.FunctorSpace

variable {Y : SimplexCategoryᵒᵖ ⥤ SSet.{u}}

/-- Restriction along a subcomplex of a simplex is a fibration. -/
theorem fibration_res_subcomplex (hY : HasFibrantRestrictions Y) {n : ℕ}
    (A : (Δ[n] : SSet.{u}).Subcomplex) : Fibration (shapeSpace.res A.ι Y) := by
  let e (d : SimplexCategoryᵒᵖ) : (Δ[n] : SSet.{u}).obj d ≃ (corepresented.{u} (op ⦋n⦌)).obj d :=
    SSet.stdSimplex.objEquiv.trans (Quiver.Hom.opEquiv.trans Equiv.ulift.symm)
  let i : (Δ[n] : SSet.{u}) ≅ corepresented.{u} (op ⦋n⦌) :=
    NatIso.ofComponents fun d => Equiv.toIso (e d)
  let U : Subfunctor (corepresented.{u} (op ⦋n⦌)) := Subfunctor.preimage A i.inv
  let j : (A : SSet.{u}) ≅ U.toFunctor :=
    NatIso.ofComponents fun d => Equiv.toIso ((e d).subtypeEquiv fun x => by
      change x ∈ A.obj d ↔ (e d).symm (e d x) ∈ A.obj d
      rw [Equiv.symm_apply_apply])
  have h : A.ι = j.hom ≫ U.ι ≫ i.inv := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    rfl
  have := hY _ U
  rw [h, shapeSpace.res_comp, shapeSpace.res_comp]
  infer_instance

/-- Restriction along a monomorphism of simplicial sets is a fibration. -/
theorem fibration_res (hY : HasFibrantRestrictions Y) {S T : SSet.{u}} (α : S ⟶ T) [Mono α] :
    Fibration (shapeSpace.res α Y) := by
  rw [fibration_iff]
  intro K L j hj
  rw [hasLiftingProperty_res_iff]
  have h : (MorphismProperty.monomorphisms SSet.{u}).rlp
      (Functor.whiskerLeft Y (coyoneda.map j.op)) := by
    rw [SSet.rlp_monomorphisms]
    rintro _ _ _ ⟨n⟩
    have := (fibration_iff _).1 (fibration_res_subcomplex hY (∂Δ[n]))
    exact (hasLiftingProperty_res_iff _ j).1 (this j hj)
  exact h α (MorphismProperty.monomorphisms.infer_property α)

end Checks.FunctorSpace

/-
Left translations of a subvariety `G × S` of `T*G` have a faithful infinitesimal action.
-/
import Canon.AlgebraicGeometry.Hamiltonian.Cotangent
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.CotangentCoaction
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.Evaluation
import Canon.Lemmas.InvariantTheory.Comodule.Points

/-!
# Left translations on a quotient of the cotangent bundle

A Hamiltonian algebra of `G` receiving the functions on `T*G` surjectively and equivariantly for
left translations, through a map whose kernel vanishes at a point over the unit, has an injective
comoment map: a tangent vector killed by it differentiates every function on `G` to zero.

## Main results

* `HamiltonianAlgebra.eq_zero_of_comoment_eq_zero`: the comoment map is injective.
* `HamiltonianAlgebra.map_formAction_of_act`: equivariance of the infinitesimal actions.
-/

noncomputable section

open TensorProduct HopfAlgebra ComplexAlgebraicGroup

namespace HamiltonianAlgebra

variable {G : ComplexAlgebraicGroup} [Algebra.Smooth ℂ G.functions]
  {T : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) (fun _ : Unit ↦ G))}
  {e : G.CotangentFunctions ≃ₐ[ℂ] T.carrier} {Z : HamiltonianAlgebra fun _ : Unit ↦ G}
  {π : T.carrier →ₐ[ℂ] Z.carrier} {ν : Module.Dual ℂ G.LieAlg} {ξ : G.LieAlg}

/-- A tangent vector with zero infinitesimal action on a left-equivariant quotient of `T*G` that
keeps a point over the unit is zero. -/
theorem eq_zero_of_formAction_eq_zero (hT : T.IsCotangentTrivialization e)
    (hπ : Function.Surjective π)
    (hker : ∀ x, π (e x) = 0 → (SymmetricAlgebra.lift ν).comp (restrictFibre unitPoint) x = 0)
    (hact : ∀ g a, π ((T.action (.inl ())).act g a) = (Z.action ()).act g (π a))
    (hξ : ∀ z, (Z.action ()).coaction.formAction (PointDerivation.toForm ℂ G.functions ξ) z = 0) :
    ξ = 0 := by
  let E : G.CotangentFunctions →ₗ[ℂ] ℂ :=
    ((SymmetricAlgebra.lift ν).comp (restrictFibre unitPoint)).toLinearMap
  have hle : LinearMap.ker (π.toLinearMap ∘ₗ e.toLinearMap) ≤ LinearMap.ker E :=
    fun x hx ↦ hker x hx
  have hsurj : Function.Surjective (π.toLinearMap ∘ₗ e.toLinearMap) := hπ.comp e.surjective
  let ε : Z.carrier →ₗ[ℂ] ℂ := (Submodule.liftQ _ E hle) ∘ₗ
    (LinearMap.quotKerEquivOfSurjective _ hsurj).symm.toLinearMap
  have hε : ∀ x, ε (π (e x)) = (SymmetricAlgebra.lift ν).comp (restrictFibre unitPoint) x :=
    fun x ↦ by
    have : (LinearMap.quotKerEquivOfSurjective _ hsurj).symm (π (e x)) =
        Submodule.Quotient.mk x := (LinearEquiv.symm_apply_eq _).2 rfl
    simp [ε, E, this]
  refine PointDerivation.ext fun f ↦ ?_
  let z := π (e (baseFunction f))
  have hS : TensorProduct.lid ℂ G.functions
      (ε.rTensor G.functions ((Z.action ()).coaction.coact z)) = HopfAlgebra.antipode ℂ f := by
    refine eq_of_forall_point fun g ↦ ?_
    have h1 : ε ((Z.action ()).act g z) = pointInv g f := by
      rw [show (Z.action ()).act g z = _ from (hact g _).symm, hT.act_left_base, hε]
      simp [restrictFibre, baseFunction]
      change unitPoint (leftShift (pointInv g) f) = _
      rw [apply_leftShift_pointInv, toConv_unitPoint, mul_one, ← toConv_pointInv,
        WithConv.ofConv_toConv]
    refine Eq.trans ?_ (h1.trans (show pointInv g f = g (HopfAlgebra.antipode ℂ f) from rfl))
    rw [HamiltonianAction.act_apply, RightComodule.formAction_apply]
    generalize (Z.action ()).coaction.coact z = w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul u v => simp [mul_comm]
  have h2 : ε ((Z.action ()).coaction.formAction (PointDerivation.toForm ℂ G.functions ξ) z) =
      PointDerivation.toForm ℂ G.functions ξ (HopfAlgebra.antipode ℂ f) := by
    rw [← hS, RightComodule.formAction_apply]
    generalize (Z.action ()).coaction.coact z = w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul u v => simp [mul_comm]
  rw [hξ, map_zero, PointDerivation.toForm_antipode] at h2
  rw [map_zero, LinearMap.zero_apply]
  exact neg_eq_zero.1 h2.symm

/-- A tangent vector killed by the comoment map of a left-equivariant quotient of `T*G` that
keeps a point over the unit is zero. -/
theorem eq_zero_of_comoment_eq_zero (hT : T.IsCotangentTrivialization e)
    (hπ : Function.Surjective π)
    (hker : ∀ x, π (e x) = 0 → (SymmetricAlgebra.lift ν).comp (restrictFibre unitPoint) x = 0)
    (hact : ∀ g a, π ((T.action (.inl ())).act g a) = (Z.action ()).act g (π a))
    (hμ0 : (Z.action ()).comoment ξ = 0) : ξ = 0 :=
  eq_zero_of_formAction_eq_zero hT hπ hker hact fun z ↦ by
    rw [← (Z.action ()).bracket_comoment, hμ0, map_zero, LinearMap.zero_apply]

/-- An equivariant map of left translations intertwines the infinitesimal actions. -/
theorem map_formAction_of_act
    (hact : ∀ g a, π ((T.action (.inl ())).act g a) = (Z.action ()).act g (π a))
    (φ : G.functions →ₗ[ℂ] ℂ) (a : T.carrier) :
    π ((T.action (.inl ())).coaction.formAction φ a) =
      (Z.action ()).coaction.formAction φ (π a) :=
  let d : HamiltonianAction T.poisson G := T.action (.inl ())
  (RightComodule.isEquivariant_of_forall_point (P := d.coaction) (Q := (Z.action ()).coaction)
    (f := π.toLinearMap) fun g m ↦ by
      rw [← (Z.action ()).act_eq_reynolds, ← d.act_eq_reynolds]
      exact hact g m).reynolds_apply φ a

end HamiltonianAlgebra

end

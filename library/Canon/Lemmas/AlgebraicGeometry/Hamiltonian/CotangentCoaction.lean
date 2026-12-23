/-
Coactions and left-invariant derivations on the cotangent bundle of a group.
-/
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.CotangentBracket
import Canon.Lemmas.Hopf.PointTranslation
import Canon.Lemmas.InvariantTheory.Comodule.Points
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The coactions on a trivialised cotangent bundle

Over a smooth group an algebra map is a coaction when its points compose as the points of the
group.  This gives the translation coaction on functions and the adjoint coaction on `Sym 𝔤`;
translations move left-invariant derivations as expected.

## Main results

* `ComplexAlgebraicGroup.exists_leftTranslation`: the coaction of the left translations.
* `ComplexAlgebraicGroup.exists_fibreCoaction`: the adjoint coaction on `Sym 𝔤`.
-/

noncomputable section

open Coalgebra TensorProduct WithConv HopfAlgebra RightComodule

namespace RightComodule

variable {k H A : Type*} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.Smooth k H] [CommRing A] [Algebra k A]

/-- An algebra map whose points compose as the points of the group is coassociative. -/
theorem coassoc_of_forall_point {ρ : A →ₐ[k] A ⊗[k] H}
    (h : ∀ (g g' : H →ₐ[k] k) a, TensorProduct.rid k A (g.toLinearMap.lTensor A
        (ρ (TensorProduct.rid k A (g'.toLinearMap.lTensor A (ρ a))))) =
      TensorProduct.rid k A
        ((toConv g * toConv g').ofConv.toLinearMap.lTensor A (ρ a))) :
    TensorProduct.assoc k A H H ∘ₗ ρ.toLinearMap.rTensor H ∘ₗ ρ.toLinearMap =
      (comul (R := k) (A := H)).lTensor A ∘ₗ ρ.toLinearMap := by
  refine LinearMap.ext fun a ↦ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, AlgHom.toLinearMap_apply]
  rw [← LinearEquiv.eq_symm_apply]
  refine tensor_ext_of_forall_point fun g' ↦ tensor_ext_of_forall_point fun g ↦ ?_
  rw [rid_lTensor_rTensor, rid_lTensor_tensor, LinearEquiv.apply_symm_apply,
    ← LinearMap.lTensor_comp_apply, AlgHom.toLinearMap_apply, h, ← LinearMap.lTensor_comp_apply]
  congr 3
  refine LinearMap.ext fun b ↦ ?_
  rw [AlgHom.toLinearMap_apply, ← apply_rightShift]
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearEquiv.coe_coe, rightShift,
    AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Bialgebra.comulAlgHom_apply]
  rfl

end RightComodule

namespace HopfAlgebra

variable {H : Type*} [CommRing H] [HopfAlgebra ℂ H]

variable (H) in
/-- The algebra map whose contraction with a point is the left translation by its inverse. -/
def leftTranslationCoaction : H →ₐ[ℂ] H ⊗[ℂ] H :=
  (toConv ((Algebra.TensorProduct.includeRight (R := ℂ) (A := H) (B := H)).comp
      (antipodeAlgHom ℂ H)) *
    toConv (Algebra.TensorProduct.includeLeft (R := ℂ) (S := ℂ) (A := H) (B := H))).ofConv

/-- The contraction of the left translation coaction with a point. -/
theorem rid_lTensor_leftTranslationCoaction (g : H →ₐ[ℂ] ℂ) (f : H) :
    TensorProduct.rid ℂ H (g.toLinearMap.lTensor H (leftTranslationCoaction H f)) =
      leftShift (pointInv g) f := by
  let E : H ⊗[ℂ] H →ₐ[ℂ] H :=
    (Algebra.TensorProduct.rid ℂ ℂ H).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id ℂ H) g)
  have hE : ∀ t, E t = TensorProduct.rid ℂ H (g.toLinearMap.lTensor H t) := fun t ↦ by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b => simp [E]
  have hL : E.comp Algebra.TensorProduct.includeLeft = AlgHom.id ℂ H :=
    AlgHom.ext fun a ↦ by simp [E]
  have hR : E.comp Algebra.TensorProduct.includeRight = constPoint g :=
    AlgHom.ext fun a ↦ by simp [E, constPoint, Algebra.algebraMap_eq_smul_one]
  have key : E.comp (leftTranslationCoaction H) = leftShift (pointInv g) := by
    rw [leftTranslationCoaction, AlgHom.comp_convMul_distrib, hL, ← AlgHom.comp_assoc, hR,
      show (constPoint g).comp (antipodeAlgHom ℂ H) = constPoint (pointInv g) from rfl,
      leftShift_eq]
  rw [← hE, ← key]
  rfl

/-- The value at a point of the contraction of the left translation coaction with a linear
form. -/
theorem lid_rTensor_leftTranslationCoaction (g : H →ₐ[ℂ] ℂ) (f : H) :
    TensorProduct.lid ℂ H (g.toLinearMap.rTensor H (leftTranslationCoaction H f)) =
      antipode ℂ (rightShift g f) := by
  let E : H ⊗[ℂ] H →ₐ[ℂ] H :=
    (Algebra.TensorProduct.lid ℂ H).toAlgHom.comp
      (Algebra.TensorProduct.map g (AlgHom.id ℂ H))
  have hE : ∀ t, E t = TensorProduct.lid ℂ H (g.toLinearMap.rTensor H t) := fun t ↦ by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b => simp [E]
  have hR : E.comp Algebra.TensorProduct.includeRight = AlgHom.id ℂ H :=
    AlgHom.ext fun a ↦ by simp [E]
  have hL : E.comp Algebra.TensorProduct.includeLeft = constPoint g :=
    AlgHom.ext fun a ↦ by simp [E, constPoint, Algebra.algebraMap_eq_smul_one]
  have key : E.comp (leftTranslationCoaction H) = (antipodeAlgHom ℂ H).comp (rightShift g) := by
    rw [leftTranslationCoaction, AlgHom.comp_convMul_distrib, hL, ← AlgHom.comp_assoc, hR,
      AlgHom.id_comp, rightShift_eq, AlgHom.comp_convMul_distrib, AlgHom.comp_id,
      comp_constPoint]
  rw [← hE, ← AlgHom.comp_apply, key]
  rfl

/-- The value at a point of a left-invariant derivative. -/
theorem apply_leftInvariant (h : H →ₐ[ℂ] ℂ) (ξ : PointDerivation ℂ H) (f : H) :
    h (PointDerivation.leftInvariant ξ f) = PointDerivation.toForm ℂ H ξ (leftShift h f) := by
  simp only [PointDerivation.leftInvariant_apply, leftShift, AlgHom.comp_apply,
    AlgEquiv.coe_toAlgHom, Bialgebra.comulAlgHom_apply]
  induction comul (R := ℂ) f using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b => simp [mul_comm]

variable [Algebra.Smooth ℂ H]

/-- The points separate the functions. -/
theorem eq_of_forall_point {a b : H} (h : ∀ g : H →ₐ[ℂ] ℂ, g a = g b) : a = b :=
  sub_eq_zero.mp (HopfPoint.eq_zero_of_forall_algHom_eq_zero_of_smooth (K := ℂ) fun g ↦ by
    rw [map_sub, h, sub_self])

/-- Left translations commute with left-invariant derivations. -/
theorem leftShift_leftInvariant (g : H →ₐ[ℂ] ℂ) (ξ : PointDerivation ℂ H) (f : H) :
    leftShift g (PointDerivation.leftInvariant ξ f) =
      PointDerivation.leftInvariant ξ (leftShift g f) :=
  eq_of_forall_point fun h ↦ by
    rw [apply_leftShift, apply_leftInvariant, apply_leftInvariant, ← AlgHom.comp_apply,
      leftShift_comp_leftShift]

/-- Right translations move left-invariant derivations by the adjoint action. -/
theorem rightShift_leftInvariant (g : H →ₐ[ℂ] ℂ) (ξ : PointDerivation ℂ H) (f : H) :
    rightShift g (PointDerivation.leftInvariant ξ f) =
      PointDerivation.leftInvariant (PointDerivation.adjoint g ξ) (rightShift g f) :=
  eq_of_forall_point fun h ↦ by
    have hc : (pointConjugation g).comp (rightShift g) = leftShift g := by
      rw [pointConjugation, AlgHom.comp_assoc, rightShift_comp_rightShift, toConv_pointInv,
        inv_mul_cancel, rightShift_one, AlgHom.comp_id]
    rw [apply_rightShift, apply_leftInvariant, apply_leftInvariant,
      PointDerivation.adjoint_apply, ← AlgHom.comp_apply (leftShift h), ← rightShift_comp_leftShift,
      AlgHom.comp_apply, ← AlgHom.comp_apply (pointConjugation g), hc, ← AlgHom.comp_apply,
      leftShift_comp_leftShift]

/-- The adjoint action is by automorphisms of the Lie algebra. -/
theorem adjoint_lie (g : H →ₐ[ℂ] ℂ) (ξ η : PointDerivation ℂ H) :
    PointDerivation.adjoint g ⁅ξ, η⁆ =
      ⁅PointDerivation.adjoint g ξ, PointDerivation.adjoint g η⁆ := by
  refine PointDerivation.ext fun a ↦ ?_
  let a' := rightShift (pointInv g) a
  have ha : rightShift g a' = a := by
    rw [← AlgHom.comp_apply, rightShift_comp_rightShift, toConv_pointInv, mul_inv_cancel,
      rightShift_one, AlgHom.id_apply]
  have h := rightShift_leftInvariant g ⁅ξ, η⁆ a'
  rw [PointDerivation.leftInvariant_lie, map_sub, rightShift_leftInvariant,
    rightShift_leftInvariant, rightShift_leftInvariant, rightShift_leftInvariant,
    ← PointDerivation.leftInvariant_lie, ha] at h
  have hε := congrArg (1 : WithConv (H →ₐ[ℂ] ℂ)).ofConv h
  rw [apply_leftInvariant, apply_leftInvariant, leftShift_one, AlgHom.id_apply] at hε
  exact hε.symm

end HopfAlgebra

namespace ComplexAlgebraicGroup

variable (G : ComplexAlgebraicGroup) [Algebra.Smooth ℂ G.functions]

/-- The coaction of the left translations, with its infinitesimal action. -/
theorem exists_leftTranslation :
    ∃ Q : RightComodule ℂ G.functions G.functions, Q.IsAlgebraCoaction ∧
      (∀ (g : G.Point) f, Q.reynolds g.toLinearMap f = leftShift (pointInv g) f) ∧
      ∀ (ξ : G.LieAlg) (h : G.Point) f,
        h (Q.infinitesimal (PointDerivation.toForm ℂ G.functions ξ) f) =
          -PointDerivation.toForm ℂ G.functions ξ (rightShift h f) := by
  have hlam := fun g f ↦ rid_lTensor_leftTranslationCoaction (H := G.functions) g f
  refine ⟨ofAlgHom (leftTranslationCoaction G.functions)
    (coassoc_of_forall_point fun g g' f ↦ by
      rw [hlam, hlam, hlam, ← AlgHom.comp_apply, leftShift_comp_leftShift, pointInv_mul])
    (LinearMap.ext fun f ↦ ((hlam (1 : WithConv G.Point).ofConv f).trans
      (by rw [pointInv_one, leftShift_one]; rfl))),
    isAlgebraCoaction_ofAlgHom _ _, hlam, fun ξ h f ↦ ?_⟩
  rw [← PointDerivation.toForm_antipode, ← lid_rTensor_leftTranslationCoaction,
    infinitesimal_apply]
  change h (TensorProduct.rid ℂ _
    (LinearMap.lTensor _ _ (leftTranslationCoaction G.functions f))) = _
  induction leftTranslationCoaction G.functions f using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul u v => simp [mul_comm]

/-- The adjoint coaction on `Sym 𝔤`, with its infinitesimal action. -/
theorem exists_fibreCoaction :
    ∃ Q : RightComodule ℂ G.functions (SymmetricAlgebra ℂ G.LieAlg), Q.IsAlgebraCoaction ∧
      (∀ (g : G.Point) η, Q.reynolds g.toLinearMap (SymmetricAlgebra.ι ℂ G.LieAlg η) =
        SymmetricAlgebra.ι ℂ G.LieAlg (PointDerivation.adjoint g η)) ∧
      ∀ ξ η : G.LieAlg, Q.infinitesimal (PointDerivation.toForm ℂ G.functions ξ)
        (SymmetricAlgebra.ι ℂ G.LieAlg η) = SymmetricAlgebra.ι ℂ G.LieAlg ⁅ξ, η⁆ := by
  obtain ⟨Φ, hΦ, hΦ'⟩ := PointDerivation.exists_adjointCoaction (k := ℂ) (H := G.functions)
  let σ : SymmetricAlgebra ℂ G.LieAlg →ₐ[ℂ] SymmetricAlgebra ℂ G.LieAlg ⊗[ℂ] G.functions :=
    SymmetricAlgebra.lift ((SymmetricAlgebra.ι ℂ G.LieAlg).rTensor G.functions ∘ₗ Φ)
  let σg : G.Point → SymmetricAlgebra ℂ G.LieAlg →ₐ[ℂ] SymmetricAlgebra ℂ G.LieAlg := fun g ↦
    SymmetricAlgebra.lift (SymmetricAlgebra.ι ℂ G.LieAlg ∘ₗ PointDerivation.adjoint g)
  have hσ : ∀ (g : G.Point) s,
      TensorProduct.rid ℂ _ (g.toLinearMap.lTensor _ (σ s)) = σg g s := by
    intro g s
    have e : (Algebra.TensorProduct.rid ℂ ℂ _).toAlgHom.comp
        ((Algebra.TensorProduct.map (AlgHom.id ℂ _) g).comp σ) = σg g :=
      SymmetricAlgebra.algHom_ext (LinearMap.ext fun η ↦ by
        change Algebra.TensorProduct.rid ℂ ℂ _
          (Algebra.TensorProduct.map (AlgHom.id ℂ _) g (σ (SymmetricAlgebra.ι ℂ _ η))) =
            σg g (SymmetricAlgebra.ι ℂ _ η)
        simp only [σ, σg, LinearMap.comp_apply, SymmetricAlgebra.lift_ι_apply]
        rw [← hΦ g η]
        induction Φ η using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => simp only [map_add, hx, hy]
        | tmul z c => simp)
    rw [← e, AlgHom.comp_apply, AlgHom.comp_apply]
    induction σ s using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul z c => simp
  have hσι : ∀ (g : G.Point) η, σg g (SymmetricAlgebra.ι ℂ _ η) =
      SymmetricAlgebra.ι ℂ _ (PointDerivation.adjoint g η) :=
    fun g η ↦ SymmetricAlgebra.lift_ι_apply _ η
  have hσmul : ∀ (g g' : G.Point) s,
      σg g (σg g' s) = σg (toConv g * toConv g').ofConv s := by
    intro g g' s
    rw [← AlgHom.comp_apply]
    congr 1
    exact SymmetricAlgebra.algHom_ext (LinearMap.ext fun η ↦ by
      simp [hσι, PointDerivation.adjoint_adjoint])
  have hσone : σg (1 : WithConv G.Point).ofConv = AlgHom.id ℂ _ :=
    SymmetricAlgebra.algHom_ext (LinearMap.ext fun η ↦ by
      simp [hσι, PointDerivation.adjoint_one])
  refine ⟨ofAlgHom σ
    (coassoc_of_forall_point fun g g' s ↦ by rw [hσ, hσ, hσ, hσmul])
    (LinearMap.ext fun s ↦ ((hσ (1 : WithConv G.Point).ofConv s).trans (by rw [hσone]; rfl))),
    isAlgebraCoaction_ofAlgHom _ _, fun g η ↦ (hσ g _).trans (hσι g η), fun ξ η ↦ ?_⟩
  rw [infinitesimal_apply]
  change TensorProduct.rid ℂ _ (LinearMap.lTensor _ _ (σ (SymmetricAlgebra.ι ℂ _ η))) = _
  simp only [σ, SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply]
  rw [rid_lTensor_rTensor, hΦ']

end ComplexAlgebraicGroup

/-
A strand encircled by a loop.
-/
import Canon.Lemmas.TensorCat.TwistScalar

/-!
# A strand encircled by a loop

A simple strand encircled by a simple loop is multiplied by an entry of the S-matrix over a
dimension.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open TensorCat

universe w v u

namespace BordismPresentation

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- The strand `V` encircled by a loop coloured `X`, the duality being twisted by `θ`. -/
abbrev loopAround (θ : 𝟭 C ≅ 𝟭 C) (X V : C) : V ⟶ V :=
  @Pivotal.encircle C _ _ _ X Xᘁ _ (twistedPairing θ X) V

/-- Loops are natural in the encircled strand. -/
theorem loopAround_naturality (θ : 𝟭 C ≅ 𝟭 C) (X : C) {V W : C} (g : V ⟶ W) :
    g ≫ loopAround θ X W = loopAround θ X V ≫ g :=
  letI := twistedPairing θ X
  Pivotal.encircle_naturality X Xᘁ g

section Linear

variable {k : Type w} [Field k] [IsAlgClosed k] [Preadditive C] [Linear k C] [IsFusion k C]
  {θ : 𝟭 C ≅ 𝟭 C}

variable (k) in
/-- The loop coloured by a simple object `a` around a simple object `w` is multiplication by
`s_{w,a} / d(w)`. -/
theorem loopAround_out_eq_smul (hθ : IsTwist θ) (a w : SimpleClass C) :
    loopAround θ a.out w.out = (sMatrix k θ w a / ribbonScalarDim k θ w.out) • 𝟙 w.out := by
  have hend : Function.Bijective (algebraMap k (End w.out)) :=
    IsLocallyFinite.bijective_algebraMap_end k w.out
  have hunit : Function.Bijective (algebraMap k (End (𝟙_ C))) := IsFusion.unit_end
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  obtain ⟨c, hc⟩ := exists_smul_id_eq hend (loopAround θ a.out w.out)
  have h1 : sPairing θ w.out a.out = ribbonTrace θ (loopAround θ a.out w.out) :=
    ribbonTrace_eq_ribbonTrace_rightPartialTrace hθ _
  rw [← hc, ribbonTrace_smul] at h1
  have h2 : sMatrix k θ w a = c * ribbonScalarDim k θ w.out := by
    rw [sMatrix, h1, endScalar_smul hunit]
    rfl
  rw [← hc, h2, mul_div_cancel_right₀ _ (ribbonScalarDim_ne_zero k θ w.out)]

variable [Fintype (SimpleClass C)]

omit [BraidedCategory C] [RightRigidCategory C] [Fintype (SimpleClass C)] in
/-- The inverse twist of a chosen simple object is the inverse scalar. -/
theorem inv_app_out (θ : 𝟭 C ≅ 𝟭 C) (a : SimpleClass C) :
    θ.inv.app a.out = (twistScalar k θ a.out)⁻¹ • 𝟙 a.out := by
  have h : θ.hom.app a.out = twistScalar k θ a.out • 𝟙 a.out :=
    (twistScalar_smul_id k θ (IsLocallyFinite.bijective_algebraMap_end k a.out)).symm
  have h0 : twistScalar k θ a.out ≠ 0 := twistScalar_out_ne_zero k θ a
  rw [← cancel_epi (θ.hom.app a.out), θ.hom_inv_id_app, h]
  simp only [Functor.id_obj, Linear.comp_smul, Category.comp_id, smul_smul,
    inv_mul_cancel₀ h0, one_smul]

end Linear

end BordismPresentation

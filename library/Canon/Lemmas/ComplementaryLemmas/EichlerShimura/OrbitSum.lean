import Canon.Lemmas.ComplementaryLemmas.EichlerShimura.Gradient
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.NumberTheory.ModularForms.ProperlyDiscontinuous
import Mathlib.NumberTheory.ModularForms.SlashActions

/-!
# Real functions on the upper half plane with constant periods

Let `Γ` be a subgroup of `SL(2, ℤ)`. We consider smooth real functions `w` on the upper half plane
with `w (γ z) = w z + u γ` for `γ ∈ Γ`. Their gradients are invariant in the hyperbolic metric. The
sum of the translates of a function with compact support is such a function, with `u = 0`.

## Main definitions

* `ComplementaryLemmas.EichlerShimura.HasPeriods`: functions with constant periods.
* `ComplementaryLemmas.EichlerShimura.orbitSum`: the sum of the translates.

## Main results

* `ComplementaryLemmas.EichlerShimura.hasPeriods_orbitSum`
* `ComplementaryLemmas.EichlerShimura.tsum_hgrad_mul_conj`
-/

open UpperHalfPlane hiding I
open Complex Matrix.SpecialLinearGroup MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate MatrixGroups

noncomputable section

namespace ComplementaryLemmas.EichlerShimura

/-- The group `SL(2, ℤ)` is countable. -/
theorem countable_SL : Countable SL(2, ℤ) :=
  have : Countable (Matrix (Fin 2) (Fin 2) ℤ) := inferInstanceAs (Countable (Fin 2 → Fin 2 → ℤ))
  inferInstanceAs (Countable {A : Matrix (Fin 2) (Fin 2) ℤ // A.det = 1})

/-- The elements of `SL(2, ℤ)` act by measurable maps. -/
theorem measurableConstSMul_SL : MeasurableConstSMul SL(2, ℤ) ℍ :=
  ⟨fun γ ↦ measurable_const_smul (mapGL ℝ γ)⟩

/-- The group `SL(2, ℤ)` preserves the hyperbolic measure. -/
theorem smulInvariantMeasure_SL : SMulInvariantMeasure SL(2, ℤ) ℍ volume :=
  ⟨fun γ _ hs ↦ SMulInvariantMeasure.measure_preimage_smul (mapGL ℝ γ) hs⟩

/-- The group `SL(2, ℤ)` acts properly discontinuously. -/
theorem properlyDiscontinuousSMul_SL : ProperlyDiscontinuousSMul SL(2, ℤ) ℍ where
  finite_disjoint_inter_image {K L} hK hL := by
    have h := ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := 𝒮ℒ) hK hL
    refine (h.preimage (f := (mapGL ℝ : SL(2, ℤ) →* _).rangeRestrict) ?_).subset fun γ hγ ↦ hγ
    exact (MonoidHom.rangeRestrict_injective_iff.2 mapGL_injective).injOn

attribute [local instance] countable_SL measurableConstSMul_SL smulInvariantMeasure_SL
  properlyDiscontinuousSMul_SL

/-- The derivative of the action of `SL(2, ℤ)`. -/
theorem hasDerivAt_smul (γ : SL(2, ℤ)) (z : ℍ) :
    HasDerivAt (fun v : ℂ ↦ ((γ • ofComplex v : ℍ) : ℂ)) ((denom γ z ^ 2)⁻¹) z := by
  have h : (mapGL ℝ γ).val.det = 1 := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply]
    simp
  refine (hasStrictDerivAt_smul (h ▸ one_pos) z).hasDerivAt.congr_deriv ?_
  rw [h, ofReal_one, one_div]
  rfl

/-- The translate `z ↦ w (γ z)` of a function on the upper half plane. -/
def translate (γ : SL(2, ℤ)) (w : ℂ → ℝ) (z : ℂ) : ℝ := w (γ • ofComplex z : ℍ)

/-- The gradient of a real function in the hyperbolic metric. -/
def hgrad (w : ℂ → ℝ) (z : ℍ) : ℂ := z.im * grad w z

variable {w φ : ℂ → ℝ} {γ : SL(2, ℤ)} {z : ℍ}

/-- The gradient of a translate. -/
theorem grad_translate (hw : DifferentiableAt ℝ w (γ • z : ℍ)) :
    grad (translate γ w) z = grad w (γ • z : ℍ) * (denom γ z ^ 2)⁻¹ := by
  have h := grad_comp (w := w) (m := fun v : ℂ ↦ ((γ • ofComplex v : ℍ) : ℂ))
    (by simpa using hw) (hasDerivAt_smul γ z)
  rwa [ofComplex_apply] at h

/-- The hyperbolic gradient at `γ z` is that of the translate at `z`, up to a rotation. -/
theorem hgrad_smul (hw : DifferentiableAt ℝ w (γ • z : ℍ)) :
    hgrad w (γ • z) = hgrad (translate γ w) z * (denom γ z / conj (denom γ z)) := by
  have h0 : denom γ z ≠ 0 := denom_ne_zero _ z
  have h1 : conj (denom γ z) ≠ 0 := (map_ne_zero _).2 h0
  rw [hgrad, hgrad, grad_translate hw, ModularGroup.im_smul_eq_div_normSq, ofReal_div,
    normSq_eq_conj_mul_self]
  field_simp

/-- The product of two hyperbolic gradients at `γ z`. -/
theorem hgrad_mul_conj_smul (hw : DifferentiableAt ℝ w (γ • z : ℍ))
    (hφ : DifferentiableAt ℝ φ (γ • z : ℍ)) : hgrad w (γ • z) * conj (hgrad φ (γ • z)) =
      hgrad (translate γ w) z * conj (hgrad (translate γ φ) z) := by
  have h0 : denom γ z ≠ 0 := denom_ne_zero _ z
  have h1 : conj (denom γ z) ≠ 0 := (map_ne_zero _).2 h0
  rw [hgrad_smul hw, hgrad_smul hφ, map_mul, map_div₀, conj_conj]
  field_simp

variable (Γ : Subgroup SL(2, ℤ))

/-- A smooth real function on the upper half plane with the constant period `u γ` for each `γ` in
the group. -/
structure HasPeriods (u : SL(2, ℤ) → ℝ) (w : ℂ → ℝ) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ w upperHalfPlaneSet
  smul : ∀ γ ∈ Γ, ∀ z : ℍ, w (γ • z : ℍ) = w z + u γ

variable {Γ} {u : SL(2, ℤ) → ℝ}

/-- A function with constant periods is differentiable. -/
theorem HasPeriods.differentiableAt (hw : HasPeriods Γ u w) (z : ℍ) : DifferentiableAt ℝ w z :=
  (hw.contDiffOn.differentiableOn (by norm_num)).differentiableAt
    (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)

/-- The hyperbolic gradient of a function with constant periods is invariant. -/
theorem HasPeriods.hgrad_translate (hw : HasPeriods Γ u w) (hγ : γ ∈ Γ) (z : ℍ) :
    hgrad (translate γ w) z = hgrad w z := by
  have h : translate γ w =ᶠ[𝓝 (z : ℂ)] fun v ↦ w v + u γ := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with v hv
    rw [translate, hw.smul γ hγ, ofComplex_apply_of_im_pos hv]
  rw [hgrad, hgrad, grad, grad, h.fderiv_eq, fderiv_add_const]

/-- Near each point only finitely many translates of a function with compact support are not
zero. -/
theorem exists_finset_translate_eq_zero (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ upperHalfPlaneSet) (z : ℍ) :
    ∃ F : Finset Γ, ∀ᶠ v in 𝓝 (z : ℂ), ∀ γ ∉ F, translate γ φ v = 0 := by
  obtain ⟨K, hK, hKz⟩ := exists_compact_mem_nhds z
  have hL : IsCompact (UpperHalfPlane.coe ⁻¹' tsupport φ) := by
    refine isOpenEmbedding_coe.isInducing.isCompact_preimage_iff ?_ |>.2 hc
    intro v hv
    exact ⟨⟨v, hs hv⟩, rfl⟩
  have hF := ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := Γ) hK hL
  refine ⟨hF.toFinset, ?_⟩
  filter_upwards [isOpenEmbedding_coe.isOpenMap.image_mem_nhds hKz]
  rintro _ ⟨v, hv, rfl⟩ γ hγ
  by_contra h0
  refine hγ (hF.mem_toFinset.2 ⟨_, ⟨v, hv, rfl⟩, ?_⟩)
  rw [translate, ofComplex_apply] at h0
  exact subset_tsupport φ h0

variable (Γ) in
/-- The sum of the translates of a function. -/
def orbitSum (φ : ℂ → ℝ) (z : ℂ) : ℝ := ∑' γ : Γ, translate γ φ z

/-- Translates of smooth functions are smooth. -/
theorem contDiffAt_translate (γ : SL(2, ℤ)) (hφ : ContDiff ℝ ∞ φ) (z : ℍ) :
    ContDiffAt ℝ ∞ (translate γ φ) z := by
  have h : (mapGL ℝ γ).val.det = 1 := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply]
    simp
  have h1 : ContDiffAt ℂ ∞ (fun v : ℂ ↦ ((γ • ofComplex v : ℍ) : ℂ)) z :=
    (analyticAt_smul (g := mapGL ℝ γ) (h ▸ one_pos) z).contDiffAt
  exact hφ.contDiffAt.comp _ (h1.restrict_scalars ℝ)

/-- Near each point the sum of the translates is a finite sum. -/
theorem exists_orbitSum_eventuallyEq (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ upperHalfPlaneSet) (z : ℍ) :
    ∃ F : Finset Γ, (∀ γ ∉ F, translate γ φ =ᶠ[𝓝 (z : ℂ)] 0) ∧
      orbitSum Γ φ =ᶠ[𝓝 (z : ℂ)] fun v ↦ ∑ γ ∈ F, translate γ φ v := by
  obtain ⟨F, hF⟩ := exists_finset_translate_eq_zero (Γ := Γ) hc hs z
  refine ⟨F, fun γ hγ ↦ hF.mono fun v hv ↦ hv γ hγ, hF.mono fun v hv ↦ ?_⟩
  exact tsum_eq_sum fun γ hγ ↦ hv γ hγ

/-- The sum of the translates of a smooth function with compact support is smooth and invariant. -/
theorem hasPeriods_orbitSum (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ upperHalfPlaneSet) : HasPeriods Γ 0 (orbitSum Γ φ) where
  contDiffOn z hz := by
    obtain ⟨F, -, h⟩ := exists_orbitSum_eventuallyEq (Γ := Γ) hc hs ⟨z, hz⟩
    refine ContDiffAt.contDiffWithinAt (ContDiffAt.congr_of_eventuallyEq ?_ h)
    exact ContDiffAt.sum fun γ _ ↦ contDiffAt_translate γ hφ ⟨z, hz⟩
  smul γ hγ z := by
    rw [Pi.zero_apply, add_zero, orbitSum, orbitSum]
    refine Eq.trans (tsum_congr fun δ ↦ ?_)
      ((Equiv.mulRight (⟨γ, hγ⟩ : Γ)).tsum_eq fun δ : Γ ↦ translate δ φ z)
    simp only [translate, ofComplex_apply, Equiv.coe_mulRight, Subgroup.coe_mul, mul_smul]

/-- The gradient of a finite sum. -/
theorem grad_sum {ι : Type*} {F : Finset ι} {f : ι → ℂ → ℝ} {z : ℂ}
    (hf : ∀ i ∈ F, DifferentiableAt ℝ (f i) z) :
    grad (fun v ↦ ∑ i ∈ F, f i v) z = ∑ i ∈ F, grad (f i) z := by
  refine grad_eq_of_forall fun v ↦ ?_
  rw [fderiv_fun_sum hf, sum_apply, Finset.sum_mul, re_sum]
  exact Finset.sum_congr rfl fun i _ ↦ fderiv_apply_eq_re _ _ _

/-- Against a function with constant periods, the gradient of the sum of the translates of `φ` is
the sum over an orbit of the products with the gradient of `φ`. -/
theorem tsum_hgrad_mul_conj (hw : HasPeriods Γ u w) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ upperHalfPlaneSet) (z : ℍ) :
    ∑' γ : Γ, hgrad w (γ • z) * conj (hgrad φ (γ • z)) =
      hgrad w z * conj (hgrad (orbitSum Γ φ) z) := by
  obtain ⟨F, h0, h⟩ := exists_orbitSum_eventuallyEq (Γ := Γ) hc hs z
  have h1 (γ : Γ) : hgrad w (γ • z) * conj (hgrad φ (γ • z)) =
      hgrad w z * conj (hgrad (translate γ φ) z) := by
    rw [← hw.hgrad_translate γ.2 z]
    exact hgrad_mul_conj_smul (hw.differentiableAt _) (hφ.differentiable (by norm_num) _)
  have h2 : hgrad (orbitSum Γ φ) z = ∑ γ ∈ F, hgrad (translate γ φ) z := by
    have h3 : grad (orbitSum Γ φ) z = grad (fun v ↦ ∑ γ ∈ F, translate γ φ v) z := by
      rw [grad, grad, h.fderiv_eq]
    simp only [hgrad, h3, ← Finset.mul_sum]
    rw [grad_sum (f := fun γ : Γ ↦ translate γ φ) fun γ _ ↦
      (contDiffAt_translate γ hφ z).differentiableAt (by norm_num)]
  rw [h2, map_sum, Finset.mul_sum, tsum_eq_sum (s := F)]
  · exact Finset.sum_congr rfl fun γ _ ↦ h1 γ
  · intro γ hγ
    have h4 : grad (translate γ φ) z = 0 := by
      rw [grad, (h0 γ hγ).fderiv_eq]
      apply Complex.ext <;> simp
    rw [h1, hgrad, hgrad, h4, mul_zero, map_zero, mul_zero]

end ComplementaryLemmas.EichlerShimura

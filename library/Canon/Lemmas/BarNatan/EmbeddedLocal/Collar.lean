/-
Cobordisms with a given collar, up to smooth isotopy.
-/
import Canon.BarNatan.EmbeddedCob3
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.CollarShearModel
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Cobordisms with a given collar, up to smooth isotopy

Every embedded cobordism between two curves is isotopic to one that agrees with a given one near the
boundary of the solid cylinder.  The isotopy rotates the circles about the axis of the cylinder.

## Main results

* `RefinedNotions.EmbeddedLocal.boundaryIsotopic_rotate`: a rotation by slowly changing angles carries
  every set to one that is isotopic to it.
* `RefinedNotions.EmbeddedLocal.exists_boundaryIsotopic_eq_off`: the collar.
-/

open Set Metric Filter Topology BarNatan.CylinderCobordism BarNatan.EmbeddedCob3
  ComparisonTheorems.WehrliEmbedded
open scoped ContDiff

namespace RefinedNotions.EmbeddedLocal

/-- **The inverse of a smooth map with bijective differentials** is smooth, on a set that has all its
preimages in the set from which the inverse is taken. -/
theorem contDiffOn_invFunOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [Nonempty E] {f : E → E} {S T : Set E} (hf : ContDiff ℝ ∞ f) (hb : BijOn f S T)
    (hT : f ⁻¹' T ⊆ S) (hd : ∀ q ∈ S, Function.Bijective (fderiv ℝ f q)) :
    ContDiffOn ℝ ∞ (Function.invFunOn f S) T := by
  rintro _ hp
  obtain ⟨q, hq, rfl⟩ := hb.surjOn hp
  let e : E ≃L[ℝ] E := ContinuousLinearEquiv.ofBijective (fderiv ℝ f q)
    (LinearMap.ker_eq_bot.2 (hd q hq).1) (LinearMap.range_eq_top.2 (hd q hq).2)
  have he : HasFDerivAt f (e : E →L[ℝ] E) q := by
    rw [ContinuousLinearEquiv.coe_ofBijective]
    exact (hf.differentiable (by simp) q).hasFDerivAt
  have hinv : ∀ {x}, x ∈ T → f (Function.invFunOn f S x) = x := fun hx =>
    hb.invOn_invFunOn.2 hx
  refine ((hf.contDiffAt.to_localInverse he (by simp)).contDiffWithinAt
    (s := T)).congr_of_eventuallyEq ?_ ?_
  · filter_upwards [nhdsWithin_le_nhds (hf.contDiffAt.hasStrictFDerivAt' he
      (by simp)).eventually_right_inverse, self_mem_nhdsWithin] with x hx hxT
    exact hb.injOn (hb.surjOn.mapsTo_invFunOn hxT) (hT (hx.symm.subst (motive := (· ∈ T)) hxT))
      ((hinv hxT).trans hx.symm)
  · rw [hb.invOn_invFunOn.1 hq]
    exact (hf.contDiffAt.localInverse_apply_image he (by simp)).symm

/-- **Rotations by slowly changing angles** that vanish on the side wall and near the two discs carry
every set to one that is isotopic to it. -/
theorem boundaryIsotopic_rotate {a : ℂ × ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hslow : IsSlow a) {η : ℝ}
    (hη : 0 < η)
    (hfix : ∀ q ∈ solidCylinder, ‖q.1‖ = 1 ∨ q.2 < η ∨ 1 - η < q.2 → a q = 0)
    (C : Set (ℂ × ℝ)) : BoundaryIsotopic C (rotate a '' C) := by
  have hmem : ∀ (b : ℂ × ℝ → ℝ) (q : ℂ × ℝ), rotate b q ∈ solidCylinder ↔ q ∈ solidCylinder :=
    fun b q => by rw [mem_solidCylinder', mem_solidCylinder', norm_rotate]; rfl
  refine ⟨fun s => rotate fun q => s * a q, η, hη, ?_, fun s hs => ?_, fun q _ =>
    rotate_eq_self (zero_mul _), by simp only [one_mul]⟩
  · refine ContDiff.contDiffOn ?_
    exact ((contDiff_fst.comp contDiff_snd).mul ((Complex.ofRealCLM.contDiff.comp
      (contDiff_fst.mul (ha.comp contDiff_snd))).mul contDiff_const).cexp).prodMk
        (contDiff_snd.comp contDiff_snd)
  · have hsa : ContDiff ℝ ∞ fun q => s * a q := contDiff_const.mul ha
    have hss : IsSlow fun q => s * a q := fun r hr t ht z hz w hw => by
      refine le_trans ?_ (hslow r hr t ht z hz w hw)
      rw [← mul_sub, abs_mul, abs_of_nonneg hs.1]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) hs.2) hr.1
    have hb := bijOn_rotate hss
    have hfix' : ∀ q ∈ solidCylinder, ‖q.1‖ = 1 ∨ q.2 < η ∨ 1 - η < q.2 →
        rotate (fun q => s * a q) q = q := fun q hq h =>
      rotate_eq_self (by rw [hfix q hq h, mul_zero])
    refine ⟨Function.invFunOn (rotate fun q => s * a q) solidCylinder, contDiffOn_invFunOn
      (contDiff_rotate hsa) hb (fun q => (hmem _ q).1) fun q => bijective_fderiv_rotate hsa hss,
      hb.mapsTo, hb.surjOn.mapsTo_invFunOn, fun q hq => ⟨hb.invOn_invFunOn.1 hq,
      hb.invOn_invFunOn.2 hq, fun h => ?_, fun h => hfix' q hq (Or.inr h)⟩⟩
    have h1 := hfix' q hq (Or.inl h)
    refine ⟨congrArg Prod.fst h1, ?_⟩
    have h2 := hb.invOn_invFunOn.1 hq
    rw [h1] at h2
    exact congrArg Prod.fst h2

/-- **Cobordisms with a given collar.**  Every embedded cobordism is isotopic to one that agrees with
the cobordism `C₀` outside a compact subset of the open cylinder. -/
theorem exists_boundaryIsotopic_eq_off {B T₀ T₁ : Set ℂ} {C C₀ : Set (ℂ × ℝ)}
    (hC : IsCobordism B T₀ T₁ C) (hv : IsVertical C) (hC₀ : IsCobordism B T₀ T₁ C₀)
    (hv₀ : IsVertical C₀) :
    ∃ C' K : Set (ℂ × ℝ), BoundaryIsotopic C C' ∧ IsCobordism B T₀ T₁ C' ∧ IsVertical C' ∧
      IsCompact K ∧ K ⊆ interior solidCylinder ∧ ∀ q ∉ K, (q ∈ C' ↔ q ∈ C₀) := by
  obtain ⟨a, ha, hslow, ⟨η, hη, hfix⟩, -, hcob, hvert, K, hK⟩ :=
    exists_rotate_collar hC hv hC₀ hv₀ finite_empty fun q hq => absurd hq (notMem_empty q)
  exact ⟨_, K, boundaryIsotopic_rotate ha hslow hη hfix C, hcob, hvert, hK⟩

end RefinedNotions.EmbeddedLocal

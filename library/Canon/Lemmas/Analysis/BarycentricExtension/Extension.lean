/-
The barycentric extension of an increasing bijection of the line to the upper half-plane.
-/
import Canon.Lemmas.Analysis.BarycentricExtension.Harmonic
import Mathlib.Order.Monotone.Odd
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Analysis.Normed.Field.Lemmas

/-!
# The barycentric extension

An increasing bijection `φ` of the real line extends to the upper half-plane: the image of `z` is
the conformal barycentre of the values of `φ` distributed by the harmonic measure of `z`.  The
extension is natural under real Möbius maps and the reflection on both sides, it is continuous,
and it tends to `φ` on the line and to infinity at infinity.

## Main definitions

* `BarycentricExtension.extension`: the extension.

## Main results

* `BarycentricExtension.extension_eq_iff`: the equation it satisfies.
* `BarycentricExtension.extension_moebius`, `BarycentricExtension.extension_reflect`: naturality.
* `BarycentricExtension.continuousOn_extension`, `BarycentricExtension.tendsto_extension_ofReal`,
  `BarycentricExtension.tendsto_extension_cocompact`: continuity up to the boundary.
-/

open Complex Filter MeasureTheory Set Topology
open Port (discShift)
open Kleinian.Uniformisation (cayleyCoord cayleyPoint)
open scoped ComplexConjugate Real

noncomputable section

namespace BarycentricExtension

variable {z w : ℂ} {a b c d a' b' c' d' : ℝ}

/-- The upper half-plane as a set of complex numbers. -/
def upper : Set ℂ := {z | 0 < z.im}

/-- The upper half-plane is open. -/
theorem isOpen_upper : IsOpen upper := isOpen_lt continuous_const continuous_im

/-- The barycentric extension of a map of the line. -/
def extension (φ : ℝ → ℝ) (z : ℂ) : ℂ :=
  cayleyPoint (barycentre (harmonic z) fun x => centredCoord I (φ x))

variable (φ ψ : ℝ ≃o ℝ)

/-- The values of an increasing bijection are spread for every harmonic measure. -/
theorem isSpread_centredCoord (hw : w.im ≠ 0) (z : ℂ) :
    IsSpread (harmonic z) fun x => centredCoord w (φ x) where
  measurable := ((continuous_centredCoord hw).comp φ.continuous).measurable
  norm_eq x := norm_centredCoord hw (φ x)
  atomless _ := harmonic_countable (Set.Subsingleton.countable fun _ hx _ hy =>
    φ.injective (injective_centredCoord hw (hx.trans hy.symm)))

/-- The extension is above the line. -/
theorem im_extension_pos (hz : 0 < z.im) : 0 < (extension φ z).im :=
  have := isProbabilityMeasure_harmonic hz
  Kleinian.Uniformisation.im_cayleyPoint_pos
    (isSpread_centredCoord φ (w := I) (by simp) z).isBarycentre_barycentre.1

/-- The coordinate of a point is the barycentre exactly when the centred mean vanishes. -/
theorem isBarycentre_cayleyCoord_iff (hw : 0 < w.im) :
    IsBarycentre (harmonic z) (fun x => centredCoord I (φ x)) (cayleyCoord w) ↔
      ∫ x, centredCoord w (φ x) ∂harmonic z = 0 := by
  have h := Kleinian.Uniformisation.norm_cayleyCoord_lt_one hw
  have h1 := Kleinian.Uniformisation.one_sub_ne_zero_of_norm_lt_one h
  have h2 : 1 - conj (cayleyCoord w) ≠ 0 :=
    Kleinian.Uniformisation.one_sub_ne_zero_of_norm_lt_one (by rwa [norm_conj])
  simp only [IsBarycentre, centredCoord_eq_discShift hw, integral_const_mul, mul_eq_zero,
    div_eq_zero_iff, h1, h2, false_or, h, true_and]

/-- The defining equation of the extension. -/
theorem integral_extension (hz : 0 < z.im) :
    ∫ x, centredCoord (extension φ z) (φ x) ∂harmonic z = 0 := by
  have := isProbabilityMeasure_harmonic hz
  have h := (isSpread_centredCoord φ (w := I) (by simp) z).isBarycentre_barycentre
  rw [← isBarycentre_cayleyCoord_iff φ (im_extension_pos φ hz), extension,
    Kleinian.Uniformisation.cayleyCoord_cayleyPoint h.1]
  exact h

/-- **The equation determines the extension.** -/
theorem extension_eq_iff (hz : 0 < z.im) (hw : 0 < w.im) :
    extension φ z = w ↔ ∫ x, centredCoord w (φ x) ∂harmonic z = 0 := by
  have := isProbabilityMeasure_harmonic hz
  refine ⟨fun h => h ▸ integral_extension φ hz, fun h => ?_⟩
  rw [extension, (isSpread_centredCoord φ (w := I) (by simp) z).barycentre_eq
    ((isBarycentre_cayleyCoord_iff φ hw).2 h),
    Kleinian.Uniformisation.cayleyPoint_cayleyCoord hw]

/-- **Naturality under real Möbius maps on both sides.** -/
theorem extension_moebius (hdet : 0 < a * d - b * c) (hdet' : 0 < a' * d' - b' * c')
    (h : ∀ᵐ x, ψ ((a * x + b) / (c * x + d)) = (a' * φ x + b') / (c' * φ x + d'))
    (hz : 0 < z.im) :
    extension ψ (realMoebius a b c d z) = realMoebius a' b' c' d' (extension φ z) := by
  have hw := im_extension_pos φ hz
  have hw' := im_realMoebius_pos hdet' hw
  have hmap : Measurable fun x : ℝ => (a * x + b) / (c * x + d) :=
    ((measurable_const.mul measurable_id).add_const b).div
      ((measurable_const.mul measurable_id).add_const d)
  rw [extension_eq_iff ψ (im_realMoebius_pos hdet hz) hw', ← map_moebius_harmonic hdet hz,
    integral_map hmap.aemeasurable
      (f := fun x => centredCoord (realMoebius a' b' c' d' (extension φ z)) (ψ x))
      ((continuous_centredCoord hw'.ne').comp ψ.continuous).aestronglyMeasurable]
  have hpole : ∀ᵐ x ∂harmonic z, c' * φ x + d' ≠ 0 := by
    rw [ae_iff]
    refine harmonic_countable (Set.Subsingleton.countable fun x hx y hy => φ.injective ?_)
    simp only [mem_ofPred_eq, not_not] at hx hy
    by_cases hc : c' = 0
    · have hd : d' = 0 := by simpa [hc] using hx
      simp [hc, hd] at hdet'
    · exact mul_left_cancel₀ hc (by linarith)
  calc ∫ x, centredCoord _ (ψ ((a * x + b) / (c * x + d))) ∂harmonic z
      = ∫ x, ((c' : ℂ) * conj (extension φ z) + d') / ((c' : ℂ) * extension φ z + d') *
          centredCoord (extension φ z) (φ x) ∂harmonic z := by
        refine integral_congr_ae ?_
        filter_upwards [(harmonic_absolutelyContinuous z).ae_le h, hpole] with x hx hp
        rw [hx, centredCoord_moebius hdet' hw hp]
    _ = 0 := by rw [integral_const_mul, integral_extension φ hz, mul_zero]

/-- **Naturality under the reflection.** -/
theorem extension_reflect (h : ∀ᵐ x, ψ (-x) = -φ x) (hz : 0 < z.im) :
    extension ψ (-conj z) = -conj (extension φ z) := by
  have hw := im_extension_pos φ hz
  have hw' : 0 < (-conj (extension φ z)).im := by simpa using hw
  rw [extension_eq_iff ψ (by simpa using hz) hw', ← map_neg_harmonic z,
    integral_map measurable_neg.aemeasurable
      (f := fun x => centredCoord (-conj (extension φ z)) (ψ x))
      ((continuous_centredCoord hw'.ne').comp ψ.continuous).aestronglyMeasurable]
  calc ∫ x, centredCoord _ (ψ (-x)) ∂harmonic z
      = ∫ x, conj (centredCoord (extension φ z) (φ x)) ∂harmonic z := by
        refine integral_congr_ae ?_
        filter_upwards [(harmonic_absolutelyContinuous z).ae_le h] with x hx
        rw [hx]
        simp only [centredCoord, map_div₀, map_sub, conj_ofReal, map_neg, conj_conj, ofReal_neg]
        rw [show -((φ x : ℝ) : ℂ) - -conj (extension φ z) =
            -((φ x : ℂ) - conj (extension φ z)) by ring,
          show -((φ x : ℝ) : ℂ) - -extension φ z = -((φ x : ℂ) - extension φ z) by ring,
          neg_div_neg_eq]
    _ = 0 := by rw [integral_conj, integral_extension φ hz, map_zero]

/-- The extension translated in the values. -/
theorem extension_addRight (t : ℝ) (hz : 0 < z.im) :
    extension (φ.trans (OrderIso.addRight t)) z = extension φ z + t := by
  simpa [realMoebius] using extension_moebius φ (φ.trans (OrderIso.addRight t))
    (a := 1) (b := 0) (c := 0) (d := 1) (a' := 1) (b' := t) (c' := 0) (d' := 1)
    (by norm_num) (by norm_num) (ae_of_all _ fun x => by simp) hz

/-! ### Continuity up to the boundary -/

/-- The coordinate of the extension as a barycentre for the harmonic measure of `i`. -/
theorem isBarycentre_affine (hz : 0 < z.im) :
    IsBarycentre (harmonic I) (fun s => centredCoord I (φ (z.re + z.im * s)))
      (cayleyCoord (extension φ z)) := by
  have hw := im_extension_pos φ hz
  have h := (isBarycentre_cayleyCoord_iff φ hw).2 (integral_extension φ hz)
  refine ⟨h.1, ?_⟩
  have h2 := h.2
  have hmap : Measurable fun s : ℝ => z.re + z.im * s :=
    (measurable_const.mul measurable_id).const_add z.re
  rw [← map_affine_harmonic hz, integral_map hmap.aemeasurable
    (f := fun x => discShift (cayleyCoord (extension φ z)) (centredCoord I (φ x)))
    ((measurable_discShift _).comp (((continuous_centredCoord (w := I) (by simp)).comp
      φ.continuous).measurable)).aestronglyMeasurable] at h2
  exact h2

/-- Along a filter, the coordinates of the extension follow the rescaled values. -/
theorem tendsto_cayleyCoord_extension {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {zi : ι → ℂ} (hzi : ∀ i, 0 < (zi i).im) {u v : ℝ}
    (hre : Tendsto (fun i => (zi i).re) l (𝓝 u)) (him : Tendsto (fun i => (zi i).im) l (𝓝 v)) :
    (v = 0 → Tendsto (fun i => cayleyCoord (extension φ (zi i))) l (𝓝 (centredCoord I (φ u)))) ∧
      (0 < v → Tendsto (fun i => cayleyCoord (extension φ (zi i))) l
        (𝓝 (barycentre (harmonic I) fun s => centredCoord I (φ (u + v * s))))) := by
  have hc : Continuous fun x => centredCoord I (φ x) :=
    (continuous_centredCoord (w := I) (by simp)).comp φ.continuous
  have hlim : ∀ s : ℝ, Tendsto (fun i => centredCoord I (φ ((zi i).re + (zi i).im * s))) l
      (𝓝 (centredCoord I (φ (u + v * s)))) := fun s =>
    (hc.tendsto _).comp (hre.add (him.mul_const s))
  refine ⟨fun hv => ?_, fun hv => ?_⟩
  · subst hv
    exact tendsto_of_ae_eq_const (norm_centredCoord (by simp) _)
      (fun i => (hc.comp (by fun_prop)).measurable) (fun i _ => norm_centredCoord (by simp) _)
      (fun i => isBarycentre_affine φ (hzi i)) (ae_of_all _ fun s => by simpa using hlim s)
  · refine IsSpread.tendsto_barycentre ⟨(hc.comp (by fun_prop)).measurable,
      fun _ => norm_centredCoord (by simp) _, fun p => ?_⟩
      (fun i => (hc.comp (by fun_prop)).measurable) (fun i _ => norm_centredCoord (by simp) _)
      (fun i => isBarycentre_affine φ (hzi i)) (ae_of_all _ hlim)
    refine harmonic_countable (Set.Subsingleton.countable fun x hx y hy => ?_)
    have := φ.injective (injective_centredCoord (w := I) (by simp) (hx.trans hy.symm))
    exact mul_left_cancel₀ hv.ne' (add_left_cancel this)

/-- The inverse Cayley coordinate is continuous off `1`. -/
theorem continuousAt_cayleyPoint {u : ℂ} (hu : u ≠ 1) : ContinuousAt cayleyPoint u :=
  (continuousAt_const.mul (continuousAt_const.add continuousAt_id)).div
    (continuousAt_const.sub continuousAt_id) (sub_ne_zero.2 hu.symm)

/-- The Cayley coordinate of a real number, undone. -/
theorem cayleyPoint_centredCoord (x : ℝ) :
    centredCoord I x ≠ 1 ∧ cayleyPoint (centredCoord I x) = x := by
  have h0 : (x : ℂ) + I ≠ 0 := fun h => by simpa using congrArg Complex.im h
  have h1 : (1 : ℂ) - centredCoord I x = 2 * I / (x + I) := by
    rw [centredCoord_I, cayleyCoord, one_sub_div h0]; ring
  have h2 : (1 : ℂ) + centredCoord I x = 2 * x / (x + I) := by
    rw [centredCoord_I, cayleyCoord, one_add_div h0]; ring
  refine ⟨fun h => ?_, ?_⟩
  · rw [h, sub_self, eq_comm, div_eq_zero_iff] at h1
    simp [h0] at h1
  · rw [cayleyPoint, h1, h2]
    field_simp

/-- **The extension is continuous.** -/
theorem continuousOn_extension : ContinuousOn (extension φ) upper := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
  rintro ⟨z, hz⟩
  have hzi : ∀ i : upper, 0 < (i : ℂ).im := fun i => i.2
  have h := (tendsto_cayleyCoord_extension φ (l := 𝓝 (⟨z, hz⟩ : upper)) (zi := (↑)) hzi
    (continuous_re.tendsto _ |>.comp continuous_subtype_val.continuousAt)
    (continuous_im.tendsto _ |>.comp continuous_subtype_val.continuousAt)).2 hz
  have hsp : IsBarycentre (harmonic I) (fun s => centredCoord I (φ (z.re + z.im * s)))
      (cayleyCoord (extension φ z)) := isBarycentre_affine φ hz
  have hspread : IsSpread (harmonic I) fun s => centredCoord I (φ (z.re + z.im * s)) :=
    ⟨(((continuous_centredCoord (w := I) (by simp)).comp φ.continuous).comp
      (by fun_prop)).measurable, fun _ => norm_centredCoord (by simp) _, fun p =>
      harmonic_countable (Set.Subsingleton.countable fun x hx y hy => mul_left_cancel₀
        (ne_of_gt hz) (add_left_cancel (φ.injective
          (injective_centredCoord (w := I) (by simp) (hx.trans hy.symm)))))⟩
  rw [hspread.barycentre_eq hsp] at h
  have h1 : cayleyCoord (extension φ z) ≠ 1 := fun h1 => by
    have := Kleinian.Uniformisation.norm_cayleyCoord_lt_one (im_extension_pos φ hz)
    rw [h1, norm_one] at this
    exact lt_irrefl _ this
  have h2 := (continuousAt_cayleyPoint h1).tendsto.comp h
  rw [Kleinian.Uniformisation.cayleyPoint_cayleyCoord (im_extension_pos φ hz)] at h2
  exact h2.congr fun i => Kleinian.Uniformisation.cayleyPoint_cayleyCoord (im_extension_pos φ i.2)

/-- **The extension tends to the map on the line.** -/
theorem tendsto_extension_ofReal (p : ℝ) :
    Tendsto (extension φ) (𝓝[upper] (p : ℂ)) (𝓝 (φ p : ℂ)) := by
  rw [nhdsWithin, ← Subtype.range_coe (s := upper), ← map_comap, tendsto_map'_iff]
  have hzi : ∀ i : upper, 0 < (i : ℂ).im := fun i => i.2
  set l := comap ((↑) : upper → ℂ) (𝓝 (p : ℂ))
  have h := (tendsto_cayleyCoord_extension φ (l := l) (zi := (↑)) hzi
    (by simpa [Function.comp_def] using (continuous_re.tendsto (p : ℂ)).comp tendsto_comap)
    (by simpa [Function.comp_def] using (continuous_im.tendsto (p : ℂ)).comp tendsto_comap)).1 rfl
  obtain ⟨h1, h2⟩ := cayleyPoint_centredCoord (φ p)
  have h3 := (continuousAt_cayleyPoint h1).tendsto.comp h
  rw [h2] at h3
  refine h3.congr fun i => ?_
  exact Kleinian.Uniformisation.cayleyPoint_cayleyCoord (im_extension_pos φ (hzi i))

/-- The map `x ↦ -1 / φ (-1 / x)` of a bijection fixing `0`. -/
def invertConj (h0 : φ 0 = 0) : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfRightInverse (fun x => -(φ (-x⁻¹))⁻¹)
    (by
      refine fun x y hxy => ?_
      have hs : φ.symm 0 = 0 := φ.injective (by simp [h0])
      have pos : ∀ t, 0 < t → 0 < φ t := fun t ht => h0 ▸ φ.strictMono ht
      have neg : ∀ t, t < 0 → φ t < 0 := fun t ht => h0 ▸ φ.strictMono ht
      simp only [neg_lt_neg_iff]
      rcases lt_trichotomy x 0 with hx | rfl | hx <;> rcases lt_trichotomy y 0 with hy | rfl | hy
      all_goals try linarith
      · exact inv_strictAnti₀ (pos _ (by simpa using inv_lt_zero.2 hx))
          (φ.strictMono (neg_lt_neg ((inv_lt_inv_of_neg hy hx).2 hxy)))
      · simpa [h0] using pos _ (by simpa using inv_lt_zero.2 hx)
      · exact (inv_lt_zero.2 (neg _ (by simpa using inv_pos.2 hy))).trans
          (inv_pos.2 (pos _ (by simpa using inv_lt_zero.2 hx)))
      · simpa [h0] using neg _ (by simpa using inv_pos.2 hy)
      · exact (inv_lt_inv_of_neg (neg _ (by simpa using inv_pos.2 hy))
          (neg _ (by simpa using inv_pos.2 hx))).2
          (φ.strictMono (neg_lt_neg (inv_strictAnti₀ hx hxy))))
    (fun x => -(φ.symm (-x⁻¹))⁻¹) (fun x => by simp)

/-- The values of the inverted map. -/
theorem invertConj_apply (h0 : φ 0 = 0) (x : ℝ) : invertConj φ h0 x = -(φ (-x⁻¹))⁻¹ := rfl

/-- **The extension tends to infinity at infinity.** -/
theorem tendsto_extension_cocompact :
    Tendsto (extension φ) (cocompact ℂ ⊓ 𝓟 upper) (cocompact ℂ) := by
  set φ₀ := φ.trans (OrderIso.addRight (-φ 0)) with hφ₀
  have h0 : φ₀ 0 = 0 := by simp [hφ₀]
  set χ := invertConj φ₀ h0
  have hχ0 : χ 0 = 0 := by simp [χ, invertConj_apply, h0]
  have hrel : ∀ z ∈ upper, extension φ z = -(extension χ (-z⁻¹))⁻¹ + φ 0 := by
    intro z hz
    have hz0 : z ≠ 0 := fun h => by simp [h, upper] at hz
    have h1 := extension_moebius φ₀ χ (a := 0) (b := -1) (c := 1) (d := 0) (a' := 0) (b' := -1)
      (c' := 1) (d' := 0) (by norm_num) (by norm_num)
      (ae_of_all _ fun x => by simp [χ, invertConj_apply, div_eq_mul_inv]) (z := z) hz
    simp only [realMoebius, ofReal_zero, zero_mul, zero_add, ofReal_neg, ofReal_one, one_mul,
      add_zero, neg_div, one_div] at h1
    have h2 : extension φ₀ z = extension φ z - φ 0 := by
      rw [hφ₀, extension_addRight φ _ hz]; push_cast; ring
    rw [h1, inv_neg, inv_inv, neg_neg, h2, sub_add_cancel]
  have hin : Tendsto (fun z : ℂ => -z⁻¹) (cocompact ℂ ⊓ 𝓟 upper) (𝓝[upper] ((0 : ℝ) : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_inf_principal.2 (Eventually.of_forall
      fun z hz => ?_)⟩
    · rw [← Metric.cobounded_eq_cocompact, ofReal_zero, ← neg_zero (G := ℂ)]
      exact ((tendsto_inv₀_cobounded (α := ℂ)).mono_left inf_le_left).neg
    · have h : 0 < z.im / normSq z :=
        div_pos hz (normSq_pos.2 fun h => by simp [h, upper] at hz)
      simpa [upper, inv_im, neg_div] using h
  have hne : ∀ᶠ z in cocompact ℂ ⊓ 𝓟 upper, extension χ (-z⁻¹) ∈ ({0}ᶜ : Set ℂ) := by
    refine eventually_inf_principal.2 (Eventually.of_forall fun z hz => fun h => ?_)
    have h' : 0 < (-z⁻¹).im := by
      have : 0 < z.im / normSq z :=
        div_pos hz (normSq_pos.2 fun h => by simp [h, upper] at hz)
      simpa [inv_im, neg_div] using this
    have := im_extension_pos χ h'
    rw [mem_singleton_iff.1 h] at this
    simp at this
  have hχt : Tendsto (fun z : ℂ => extension χ (-z⁻¹)) (cocompact ℂ ⊓ 𝓟 upper) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hne⟩
    simpa [hχ0, Function.comp_def] using (tendsto_extension_ofReal χ 0).comp hin
  have key : Tendsto (fun z => -(extension χ (-z⁻¹))⁻¹ + φ 0) (cocompact ℂ ⊓ 𝓟 upper)
      (cocompact ℂ) := by
    rw [← Metric.cobounded_eq_cocompact] at hχt ⊢
    have h := (tendsto_inv₀_nhdsNE_zero (α := ℂ)).comp hχt
    rw [← tendsto_norm_atTop_iff_cobounded] at h ⊢
    simp only [Function.comp_def] at h
    refine tendsto_atTop_mono (fun z => ?_)
      (tendsto_atTop_add_const_right _ (-‖(φ 0 : ℂ)‖) h)
    have := norm_sub_le (-(extension χ (-z⁻¹))⁻¹ + φ 0) (φ 0 : ℂ)
    simp only [add_sub_cancel_right, norm_neg] at this ⊢
    linarith
  refine key.congr' ?_
  exact eventually_inf_principal.2 (Eventually.of_forall fun z hz => (hrel z hz).symm)

end BarycentricExtension

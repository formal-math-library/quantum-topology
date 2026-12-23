/-
The dilatation of the barycentric extension high up in a cusp.
-/
import Canon.Lemmas.Analysis.BarycentricExtension.Derivative

/-!
# The dilatation tends to zero in a cusp

If `φ (x + 1) = φ x + c`, then seen from a point of height `y` the map is, rescaled, within
`O (1 / y)` of the identity, so the rescaled centre tends to `i`, the moments to those of the
identity and the dilatation to `0`.

## Main results

* `BarycentricExtension.abs_sub_affine_le`: distance to an affine map.
* `BarycentricExtension.tendsto_dilatationOf`: the limit.
-/

open Complex Filter MeasureTheory Set Topology
open Port (discShift)
open Kleinian.Uniformisation (cayleyCoord cayleyPoint)
open scoped ComplexConjugate

noncomputable section

namespace BarycentricExtension

variable (φ : ℝ ≃o ℝ) {c : ℝ}

/-- A map commuting with the unit translation is near an affine map. -/
theorem abs_sub_affine_le (h : ∀ x, φ (x + 1) = φ x + c) (u t : ℝ) :
    |φ (u + t) - φ u - c * t| ≤ 2 * c := by
  have hint : ∀ n : ℤ, φ n = φ 0 + c * n := fun n => by
    induction n using Int.induction_on with
    | zero => simp
    | succ i ih => push_cast at ih ⊢; rw [h, ih]; ring
    | pred i ih =>
      have := h (-(i : ℝ) - 1)
      push_cast at ih ⊢
      rw [sub_add_cancel, ih] at this
      linarith
  have hc : 0 ≤ c := by
    have h0 := h 0
    have := φ.monotone (show (0 : ℝ) ≤ 0 + 1 by norm_num)
    linarith
  have hb : ∀ x, |φ x - φ 0 - c * x| ≤ c := fun x => by
    have h1 := φ.monotone (Int.floor_le x)
    have h2 := φ.monotone (Int.lt_floor_add_one x).le
    rw [hint] at h1
    rw [h, hint] at h2
    have h3 := mul_le_mul_of_nonneg_left (Int.floor_le x) hc
    have h4 := mul_le_mul_of_nonneg_left (Int.lt_floor_add_one x).le hc
    rw [abs_le]
    constructor <;> linarith
  have h1 := abs_le.1 (hb (u + t))
  have h2 := abs_le.1 (hb u)
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- **The dilatation tends to zero up the cusp.** -/
theorem tendsto_dilatationOf (h : ∀ x, φ (x + 1) = φ x + c) :
    Tendsto (dilatationOf φ) (comap im atTop) (𝓝 0) := by
  have hc : 0 < c := by
    have h0 := h 0
    have := φ.strictMono (show (0 : ℝ) < 0 + 1 by norm_num)
    linarith
  set l := comap im atTop
  have hpos : ∀ᶠ z in l, 0 < z.im := tendsto_comap.eventually (eventually_gt_atTop 0)
  set ψ : ℂ → ℝ → ℝ := fun z s => (φ (z.re + z.im * s) - φ z.re) / (c * z.im) with hψ
  set w : ℂ → ℂ := fun z => (extension φ z - φ z.re) / ((c * z.im : ℝ) : ℂ) with hw
  have hψc : ∀ z, Continuous (ψ z) := fun z =>
    ((φ.continuous.comp (continuous_const.add (continuous_const.mul continuous_id))).sub
      continuous_const).div_const _
  have hwim : ∀ z : ℂ, 0 < z.im → 0 < (w z).im := fun z hz => by
    rw [hw]
    simp only [div_ofReal_im, sub_im, ofReal_im, sub_zero]
    exact div_pos (im_extension_pos φ hz) (mul_pos hc hz)
  have hscale : ∀ z : ℂ, 0 < z.im → ∀ s, centredCoord (extension φ z) (φ (z.re + z.im * s)) =
      centredCoord (w z) (ψ z s) ∧ centredCoord z (z.re + z.im * s) = centredCoord I s := by
    intro z hz s
    have hk : c * z.im ≠ 0 := (mul_pos hc hz).ne'
    refine ⟨?_, ?_⟩
    · have h1 := centredCoord_affine hk (φ z.re) (w z) (ψ z s)
      rw [hw, hψ] at h1
      dsimp only at h1
      rw [mul_div_cancel₀ _ hk, sub_add_cancel, mul_div_cancel₀ _ (ofReal_ne_zero.2 hk),
        sub_add_cancel] at h1
      exact h1
    · have h1 := centredCoord_affine hz.ne' z.re I s
      rw [show (z.im : ℂ) * I + z.re = z by rw [add_comm]; exact re_add_im z] at h1
      rwa [add_comm] at h1
  have hbal : ∀ z : ℂ, 0 < z.im → ∀ f : ℝ → ℂ, Measurable f →
      ∫ x, f x ∂harmonic z = ∫ s, f (z.re + z.im * s) ∂harmonic I := fun z hz f hf => by
    have hmap : Measurable fun s : ℝ => z.re + z.im * s :=
      (measurable_const.mul measurable_id).const_add z.re
    rw [← map_affine_harmonic hz, integral_map hmap.aemeasurable hf.aestronglyMeasurable]
  have hψlim : ∀ s, Tendsto (fun z => ψ z s) l (𝓝 s) := fun s => by
    have hsmall : Tendsto (fun z : ℂ => 2 / z.im) l (𝓝 0) :=
      (tendsto_const_nhds.div_atTop tendsto_id).comp tendsto_comap
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ =>
      norm_nonneg _) ?_ hsmall)
    filter_upwards [hpos] with z hz
    have hk : 0 < c * z.im := mul_pos hc hz
    have hb := abs_sub_affine_le φ h z.re (z.im * s)
    rw [Real.norm_eq_abs, hψ]
    dsimp only
    rw [div_sub' hk.ne', abs_div, abs_of_pos hk, div_le_div_iff₀ hk hz,
      show φ (z.re + z.im * s) - φ z.re - c * z.im * s =
        φ (z.re + z.im * s) - φ z.re - c * (z.im * s) by ring]
    nlinarith
  have hI : IsBarycentre (harmonic I) (fun s => centredCoord I s) 0 := by
    refine ⟨by simp, ?_⟩
    simpa [discShift] using integral_centredCoord_self.1
  have hspread : IsSpread (harmonic I) fun s => centredCoord I s :=
    isSpread_centredCoord (OrderIso.refl ℝ) (w := I) (by simp) I
  have hb : ∀ z : {z : ℂ // 0 < z.im}, IsBarycentre (harmonic I)
      (fun s => centredCoord I (ψ z s)) (cayleyCoord (w z)) := by
    rintro ⟨z, hz⟩
    have hu := Kleinian.Uniformisation.norm_cayleyCoord_lt_one (hwim z hz)
    refine ⟨hu, ?_⟩
    have h1 := integral_extension φ hz
    rw [hbal z hz (fun x => centredCoord (extension φ z) (φ x))
      ((continuous_centredCoord (im_extension_pos φ hz).ne').comp φ.continuous).measurable] at h1
    simp only [fun s => (hscale z hz s).1, centredCoord_eq_discShift (hwim z hz),
      integral_const_mul, mul_eq_zero, div_eq_zero_iff,
      Kleinian.Uniformisation.one_sub_ne_zero_of_norm_lt_one hu, false_or,
      Kleinian.Uniformisation.one_sub_ne_zero_of_norm_lt_one
        (show ‖conj (cayleyCoord (w z))‖ < 1 by rwa [norm_conj])] at h1
    exact h1
  set l' := comap ((↑) : {z : ℂ // 0 < z.im} → ℂ) l
  have hu0 : Tendsto (fun z : {z : ℂ // 0 < z.im} => cayleyCoord (w z)) l' (𝓝 0) := by
    have h1 := hspread.tendsto_barycentre (l := l')
      (ξi := fun (z : {z : ℂ // 0 < z.im}) s => centredCoord I (ψ z s))
      (fun z => ((continuous_centredCoord (w := I) (by simp)).comp (hψc z)).measurable)
      (fun z s => norm_centredCoord (by simp) _) hb
      (ae_of_all _ fun s => ((continuous_centredCoord (w := I) (by simp)).tendsto s).comp
        ((hψlim s).comp tendsto_comap))
    rwa [hspread.barycentre_eq hI] at h1
  have hwI : Tendsto (fun z : {z : ℂ // 0 < z.im} => w z) l' (𝓝 I) := by
    have h1 := (continuousAt_cayleyPoint (u := 0) zero_ne_one).tendsto.comp hu0
    rw [show cayleyPoint 0 = I by simp [cayleyPoint]] at h1
    exact h1.congr fun z => Kleinian.Uniformisation.cayleyPoint_cayleyCoord (hwim z z.2)
  have hval : ∀ s, Tendsto (fun z : {z : ℂ // 0 < z.im} => centredCoord (w z) (ψ z s)) l'
      (𝓝 (centredCoord I s)) := fun s =>
    ((continuous_ofReal.tendsto s |>.comp ((hψlim s).comp tendsto_comap)).sub hwI).div
      ((continuous_ofReal.tendsto s |>.comp ((hψlim s).comp tendsto_comap)).sub
        ((continuous_conj.tendsto I).comp hwI))
      (ofReal_sub_conj_ne_zero (z := I) (by simp) s)
  have hone : ∀ s, ‖centredCoord I s‖ = 1 := norm_centredCoord (by simp)
  have hlim : ∀ g : ℂ → ℝ → ℂ, (∀ ξ s, ‖ξ‖ = 1 → ‖g ξ s‖ ≤ 1) → Continuous (fun p : ℂ × ℝ =>
      g p.1 p.2) → Tendsto (fun z : {z : ℂ // 0 < z.im} =>
        ∫ s, g (centredCoord (w z) (ψ z s)) s ∂harmonic I) l'
      (𝓝 (∫ s, g (centredCoord I s) s ∂harmonic I)) := fun g hg hgc => by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
      (Eventually.of_forall fun z => (hgc.comp (((continuous_centredCoord
        (hwim z z.2).ne').comp (hψc z)).prodMk continuous_id)).aestronglyMeasurable)
      (Eventually.of_forall fun z => ae_of_all _ fun s =>
        hg _ _ (norm_centredCoord (hwim z z.2).ne' _)) (integrable_const _)
      (ae_of_all _ fun s => (hgc.tendsto (centredCoord I s, s)).comp
        ((hval s).prodMk_nhds tendsto_const_nhds))
  have hcc : Continuous fun p : ℂ × ℝ => centredCoord I p.2 :=
    (continuous_centredCoord (w := I) (by simp)).comp continuous_snd
  have hA := hlim (fun ξ s => ξ * conj (centredCoord I s))
    (fun ξ s hξ => by simp [hξ, hone s]) (continuous_fst.mul (continuous_conj.comp hcc))
  have hB := hlim (fun ξ s => ξ * centredCoord I s)
    (fun ξ s hξ => by simp [hξ, hone s]) (continuous_fst.mul hcc)
  have ha := hlim (fun ξ _ => ξ ^ 2) (fun ξ s hξ => by simp [hξ]) (continuous_fst.pow 2)
  have e1 : ∫ s, centredCoord I s * conj (centredCoord I s) ∂harmonic I = 1 := by
    simp [mul_conj, normSq_eq_norm_sq, hone]
  have e2 : ∫ s, centredCoord I s * centredCoord I s ∂harmonic I = 0 := by
    simpa [sq] using integral_centredCoord_self.2
  rw [e1] at hA
  rw [e2] at hB
  rw [integral_centredCoord_self.2] at ha
  have hlimit : Tendsto (fun z : {z : ℂ // 0 < z.im} => dilatationOf φ z) l' (𝓝 0) := by
    have h1 := ((hB.add (ha.mul ((continuous_conj.tendsto _).comp hA))).div
      (hA.add (ha.mul ((continuous_conj.tendsto _).comp hB))) (by simp)).neg
    simp only [zero_mul, add_zero, zero_div, neg_zero] at h1
    refine h1.congr fun z => ?_
    have hz := z.2
    have hz' : (extension φ (z : ℂ)).im ≠ 0 := (im_extension_pos φ hz).ne'
    have hc1 := ((continuous_centredCoord hz').comp φ.continuous).measurable
    have hc2 := (continuous_centredCoord (w := (z : ℂ)) hz.ne').measurable
    rw [dilatationOf, firstMoment, mixedMoment, secondMoment,
      hbal z hz (fun x => centredCoord (extension φ (z : ℂ)) (φ x) * conj (centredCoord z x))
        (hc1.mul (continuous_conj.measurable.comp hc2)),
      hbal z hz (fun x => centredCoord (extension φ (z : ℂ)) (φ x) * centredCoord z x)
        (hc1.mul hc2),
      hbal z hz (fun x => centredCoord (extension φ (z : ℂ)) (φ x) ^ 2) (hc1.pow_const 2)]
    simp only [fun s => (hscale z hz s).1, fun s => (hscale z hz s).2, Function.comp_apply,
      Pi.div_apply]
  refine fun S hS => ?_
  obtain ⟨T, hT, hTS⟩ := mem_comap.1 (mem_map.1 (hlimit hS))
  refine mem_map.2 (mem_of_superset (inter_mem hT hpos) ?_)
  rintro z ⟨hzT, hz⟩
  exact @hTS ⟨z, hz⟩ hzT

end BarycentricExtension

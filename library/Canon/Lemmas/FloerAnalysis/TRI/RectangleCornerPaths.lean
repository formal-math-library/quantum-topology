/-
Families over rectangles near the vertices, read on the strip with two punctures of one height.
-/
import Canon.Lemmas.FloerAnalysis.TRI.FamilyCoefficients
import Canon.Lemmas.FloerAnalysis.TRI.RectangleChart
import Canon.Lemmas.FloerAnalysis.TRI.RectangleReading
import Canon.Lemmas.FloerAnalysis.TRI.RectangleSetting
import Canon.Lemmas.FloerAnalysis.TRI.RectangleStrip
import Canon.Lemmas.FloerAnalysis.TRI.RectangleTurnedFamily
import Canon.Lemmas.FloerAnalysis.TRI.TriangleChartFamily
import Canon.Lemmas.FloerAnalysis.TRI.TriangleCoefficients

/-!
# Families over rectangles near the vertices

The translation in the band carries the strip without the punctures `0`, `h` into that without
`0`, `h + δ`, so it gives points of the rectangle of height `h + δ`.  Deep in the four ends these
are near the vertices.  At each vertex, in the coordinate `(s, t)` going down its end and with a
number `τ` made from the translation there, the moved coordinate is `deepAbscissa τ s e^{πt}`,
which is smooth in `τ`, `s` and `e^{πt}` up to `e^{πt} = 0`.  A smooth family of families is near
each vertex one smooth family of fields over this abscissa, whatever the parameter and the
height.

## Main results

* `FloerAnalysis.bandPoint_mem_rectangleStrip`, `FloerAnalysis.rectanglePoint_mem`,
  `FloerAnalysis.exists_rectanglePoint_near_corners`: the points.
* `FloerAnalysis.deepAbscissa`, `FloerAnalysis.vertexCoordinate_trianglePoint`,
  `FloerAnalysis.movedCoordinate_trianglePoint_ends`: the abscissa deep in an end.
* `FloerAnalysis.IsSmoothRectangleFamilies.exists_vertexPaths`: the fields at the vertices.
* `FloerAnalysis.IsSmoothRectangleFamilies.exists_endPaths`: the family deep in the four ends.
-/

open scoped Manifold ContDiff Topology Real
open Complex Set Metric Filter HeegaardFloer HeegaardFloer.PathCoefficients

noncomputable section

namespace FloerAnalysis

/-! ### The translation -/

variable {h δ : ℝ}

/-- Off the band and in its middle the weight is locally constant. -/
theorem deriv_bandWeight_eq_zero (hh : 0 < h) {t : ℝ}
    (ht : t < h / 4 ∨ 3 * h < t ∨ t ∈ Ioo (h / 2) (2 * h)) : deriv (rectangleBandWeight h) t = 0 := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, rectangleBandWeight h =ᶠ[𝓝 t] fun _ => c := by
    rcases ht with ht | ht | ht
    · exact ⟨0, eventually_of_mem (Iio_mem_nhds ht) fun u hu =>
        bandWeight_eq_zero hh (Or.inl hu.le)⟩
    · exact ⟨0, eventually_of_mem (Ioi_mem_nhds ht) fun u hu =>
        bandWeight_eq_zero hh (Or.inr hu.le)⟩
    · exact ⟨1, eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun u hu =>
        bandWeight_eq_one hh ⟨hu.1.le, hu.2.le⟩⟩
  rw [hc.deriv_eq, deriv_const]

/-- Off the band nothing moves. -/
theorem bandPoint_eq_self (hh : 0 < h) {x : ℝ × ℝ} (hx : x.2 ≤ h / 4 ∨ 3 * h ≤ x.2) :
    bandPoint h δ x = x := by
  simp [bandPoint, bandWeight_eq_zero hh hx]

/-- In the middle of the band the translation is by `δ`. -/
theorem bandPoint_eq_add (hh : 0 < h) {x : ℝ × ℝ} (hx : x.2 ∈ Icc (h / 2) (2 * h)) :
    bandPoint h δ x = x + (0, δ) := by
  simp [bandPoint, bandWeight_eq_one hh hx, Prod.ext_iff]

/-- The translation increases along the strip. -/
theorem strictMono_bandPoint_snd (hh : 0 < h) (hδ : |δ| < bandRadius h) :
    StrictMono fun t => t + δ * rectangleBandWeight h t := by
  refine strictMono_of_deriv_pos fun t => ?_
  have hd : HasDerivAt (fun t => t + δ * rectangleBandWeight h t) (bandSpeed h δ t) t :=
    (hasDerivAt_id t).add (((contDiff_bandWeight (h := h)).differentiable (by simp)
      t).hasDerivAt.const_mul δ)
  rw [hd.deriv]
  linarith [half_le_bandSpeed hh hδ t]

/-- The translation carries the strip without the punctures of heights `0`, `h` into that without
those of heights `0`, `h + δ`. -/
theorem bandPoint_mem_rectangleStrip (hh : 0 < h) (hδ : |δ| < bandRadius h) {x : ℝ × ℝ}
    (hx : x ∈ rectangleStrip h) : bandPoint h δ x ∈ rectangleStrip (h + δ) := by
  obtain ⟨s, t⟩ := x
  rw [mem_rectangleStrip] at hx
  refine mem_rectangleStrip.2 ⟨hx.1, fun hs => ?_⟩
  obtain ⟨h₀, h₁⟩ := hx.2 hs
  have hm := (strictMono_bandPoint_snd hh hδ).injective
  refine ⟨fun e => h₀ (hm ?_), fun e => h₁ (hm ?_)⟩
  · simpa [bandWeight_eq_zero hh (t := 0) (Or.inl (div_nonneg hh.le (by norm_num)))] using e
  · simpa [bandWeight_eq_one hh (t := h)
      ⟨half_le_self hh.le, le_mul_of_one_le_left hh.le one_le_two⟩]
      using e

/-- The nearby heights lie in an interval of positive numbers. -/
theorem add_mem_Icc_of_abs_lt_bandRadius (hδ : |δ| < bandRadius h) :
    h + δ ∈ Icc (3 * h / 4) (5 * h / 4) := by
  obtain ⟨h₁, h₂⟩ := abs_lt.1 hδ
  have := bandRadius_le h
  constructor <;> linarith

/-- Read through the translation, the strip without the punctures gives points of the rectangle
of the nearby height. -/
theorem rectanglePoint_mem (hh : 0 < h) (hδ : |δ| < bandRadius h) {x : ℝ × ℝ}
    (hx : x ∈ rectangleStrip h) : rectanglePoint h δ x ∈ rectangleDomain :=
  ⟨by
    show 0 < h + δ
    linarith [(add_mem_Icc_of_abs_lt_bandRadius hδ).1],
    stripMap_mem_of_mem_rectangleStrip (bandPoint_mem_rectangleStrip hh hδ hx)⟩

/-! ### Points near the vertices -/

/-- The strip coordinate of a point of the strip is its abscissa. -/
theorem stripCoordinate_trianglePoint {p : ℝ × ℝ} (hp : p.1 ∈ Icc (0 : ℝ) 1) :
    stripCoordinate (trianglePoint p) = p.1 := by
  simpa [discChart, trianglePoint] using
    stripCoordinate_inv_mul_discChart (r := 1) (w := (p.1 : ℂ) + p.2 * I) norm_one
      (by simpa using hp)

/-- Far along the strip the points of the disc are near `∓i`, uniformly. -/
theorem exists_trianglePoint_near_ends {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, ∀ p : ℝ × ℝ, p.1 ∈ Icc (0 : ℝ) 1 →
      (p.2 < -M → ‖trianglePoint p + I‖ < ε) ∧ (M < p.2 → ‖trianglePoint p - I‖ < ε) := by
  set M := Real.log (1 + 2 / ε) / π
  have hbig : ∀ z : ℂ, Real.exp (π * M) * ‖1 - I * z‖ < ‖1 + I * z‖ → ‖z + I‖ < ε := by
    intro z hz
    have e1 : (1 : ℂ) - I * z = -I * (z + I) := by linear_combination I_mul_I
    have e2 : ‖(1 : ℂ) + I * z‖ ≤ 2 + ‖z + I‖ := by
      rw [show (1 : ℂ) + I * z = 2 + I * (z + I) by linear_combination -I_mul_I]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_I, one_mul, Complex.norm_ofNat]
    rw [e1, norm_mul, norm_neg, norm_I, one_mul, mul_div_cancel₀ _ Real.pi_ne_zero,
      Real.exp_log (by positivity)] at hz
    have h2 : 2 / ε * ‖z + I‖ < 2 := by linarith
    rw [div_mul_eq_mul_div, div_lt_iff₀ hε] at h2
    linarith
  refine ⟨M, fun p hp => ⟨fun ht => hbig _ ?_, fun ht => ?_⟩⟩
  · exact stripMap_mem_incomingEnd (w := (p.1 : ℂ) + p.2 * I) (by simpa using hp) (by simpa)
  · have := hbig (-trianglePoint p) (by
      simpa [outgoingEnd, sub_eq_add_neg, trianglePoint] using
        stripMap_mem_outgoingEnd (T := M) (w := (p.1 : ℂ) + p.2 * I) (by simpa using hp) (by simpa))
    rwa [← norm_neg, show -(trianglePoint p - I) = -trianglePoint p + I by ring]

/-- Deep in each of the four ends the translation in the band gives points near the vertex. -/
theorem exists_rectanglePoint_near_corners (hh : 0 < h) {ε : ℝ} (hε : 0 < ε) :
    ∃ R₀, ∀ δ, |δ| < bandRadius h → ∀ x ∈ rectangleStrip h,
      (x.2 < -R₀ → ‖(rectanglePoint h δ x).2 - rectangleCorner (h + δ) 0‖ < ε) ∧
      (R₀ < x.2 → ‖(rectanglePoint h δ x).2 - rectangleCorner (h + δ) 3‖ < ε) ∧
      ((cornerCoord x).2 < -R₀ →
        ‖(rectanglePoint h δ x).2 - rectangleCorner (h + δ) 1‖ < ε ∧ |x.2| < h / 4) ∧
      ((cornerCoordAt h x).2 < -R₀ →
        ‖(rectanglePoint h δ x).2 - rectangleCorner (h + δ) 2‖ < ε ∧ |x.2 - h| < h / 4) := by
  obtain ⟨M₁, hM₁⟩ := exists_trianglePoint_near_ends hε
  set K : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (-(3 * h)) (3 * h)
  obtain ⟨η, hη, huc⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
      ((contDiffOn_trianglePoint.continuousOn).mono
        (prod_mono subset_rfl (subset_univ _) : K ⊆ strip))) ε hε
  obtain ⟨R₁, -, hsep⟩ := exists_end_separation hh (lt_min hη hh)
  refine ⟨|M₁| + |R₁| + 3 * h, fun δ hδ x hx => ?_⟩
  obtain ⟨hI₁, hI₂⟩ := add_mem_Icc_of_abs_lt_bandRadius hδ
  have hM₁' := le_abs_self M₁
  have hM₁'' := abs_nonneg M₁
  have hR₁' := le_abs_self R₁
  have hR₁'' := abs_nonneg R₁
  have hs : x.1 ∈ Icc (0 : ℝ) 1 := hx.1.1
  have hdist : ∀ u w : ℝ × ℝ, u ∈ K → w ∈ K → ‖u - w‖ < η →
      ‖trianglePoint u - trianglePoint w‖ < ε := fun u w hu hw hd => by
    simpa [dist_eq_norm] using huc u hu w hw (by rwa [dist_eq_norm])
  refine ⟨fun ht => ?_, fun ht => ?_, fun ht => ?_, fun ht => ?_⟩
  · have hb := bandPoint_eq_self (δ := δ) hh (x := x) (Or.inl (by linarith))
    simpa [rectanglePoint, rectangleCorner, hb] using (hM₁ x hs).1 (by linarith)
  · have hb := bandPoint_eq_self (δ := δ) hh (x := x) (Or.inr (by linarith))
    simpa [rectanglePoint, rectangleCorner, hb] using (hM₁ x hs).2 (by linarith)
  · obtain ⟨hn, hq, -, -⟩ := (hsep x hx).1 (by linarith)
    rw [lt_min_iff] at hn
    obtain ⟨hq₁, hq₂⟩ := abs_lt.1 hq
    refine ⟨?_, hq⟩
    have hb := bandPoint_eq_self (δ := δ) hh (x := x) (Or.inl hq₂.le)
    have := hdist x 0 ⟨hs, by constructor <;> linarith⟩
      ⟨by simp, by simp [hh.le]⟩ (by simpa using hn.1)
    simpa [rectanglePoint, rectangleCorner, hb, trianglePoint, stripMap_zero_eq] using this
  · obtain ⟨hn, hq, -, -⟩ := (hsep x hx).2 (by linarith)
    rw [lt_min_iff] at hn
    obtain ⟨hq₁, hq₂⟩ := abs_lt.1 hq
    refine ⟨?_, hq⟩
    have hb := bandPoint_eq_add (δ := δ) hh (x := x) ⟨by linarith, by linarith⟩
    have := hdist (x + (0, δ)) (0, h + δ) ⟨by simpa using hs, by
        constructor <;> simp only [Prod.snd_add] <;> linarith⟩
      ⟨by simp, by constructor <;> linarith⟩ (by
        rw [show x + (0, δ) - (0, h + δ) = x + (0, -h) by
          refine Prod.ext (by simp) ?_
          simp only [Prod.snd_add, Prod.snd_sub]
          ring]
        exact hn.1)
    simpa [rectanglePoint, rectangleCorner, hb, trianglePoint, heightPoint] using this

/-- The moved coordinate at a vertex of the point with coordinates `(s, t)` down its end, as a
function of a number `τ` made from the translation, of `s` and of `ε = e^{πt}`. -/
def deepAbscissa (τ s ε : ℝ) : ℝ :=
  s + arg (2 + ((τ - 1) * ε : ℝ) * cexp (-(π * I * s))) / π

/-- The added number stays in the unit disc. -/
theorem norm_deepAbscissa_arg_le {τ ε : ℝ} (hε : |τ - 1| * |ε| ≤ 1) (s : ℝ) :
    ‖((τ - 1) * ε : ℝ) * cexp (-(π * I * s))‖ ≤ 1 := by
  rw [norm_mul, norm_real, Real.norm_eq_abs, abs_mul, Complex.norm_exp]
  simpa using hε

/-- In the coordinate at the puncture it is the real part of the change of variable. -/
theorem deepAbscissa_eq (τ : ℝ) (w : ℂ) :
    deepAbscissa τ w.re (Real.exp (π * w.im)) = (cornerShift τ w).re := by
  have he : ((Real.exp (π * w.im) : ℝ) : ℂ) * cexp (-(π * I * w.re)) = cexp (-(π * I * w)) := by
    rw [ofReal_exp, ← Complex.exp_add]
    congr 1
    apply Complex.ext <;> simp
  rw [deepAbscissa, ofReal_mul, mul_assoc, he, cornerShift, add_re]
  congr 1
  rw [show (π : ℂ) * I = I * (π : ℂ) from mul_comm _ _, ← div_div, div_ofReal_re, div_I]
  simp [log_im]

/-- Deep at the puncture it lies in `[0, 1]`. -/
theorem deepAbscissa_mem {τ s ε : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (h0 : 0 ≤ ε)
    (hε : |τ - 1| * ε ≤ 1) : deepAbscissa τ s ε ∈ Icc (0 : ℝ) 1 := by
  rcases h0.eq_or_lt with rfl | h0
  · simpa [deepAbscissa, show (2 : ℂ) = ((2 : ℝ) : ℂ) by simp, arg_ofReal_of_nonneg zero_le_two,
      -ofReal_ofNat] using hs
  set w : ℂ := (s : ℂ) + (Real.log ε / π : ℝ) * I with hw
  have hre : w.re = s := by simp [hw]
  have him : Real.exp (π * w.im) = ε := by
    simp [hw, mul_div_cancel₀ _ Real.pi_ne_zero, Real.exp_log h0]
  rw [← hre, ← him, deepAbscissa_eq]
  exact (cornerShift_mem (hre ▸ hs) (by rw [him]; exact hε)).1

/-- It is smooth where the added number stays in the unit disc. -/
theorem contDiffAt_deepAbscissa {q : ℝ × ℝ × ℝ} (hq : |q.1 - 1| * |q.2.2| ≤ 1) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ => deepAbscissa q.1 q.2.1 q.2.2) q := by
  have hin : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ =>
      2 + (((q.1 - 1) * q.2.2 : ℝ) : ℂ) * cexp (-(π * I * q.2.1)) :=
    contDiff_const.add ((ofRealCLM.contDiff.comp ((contDiff_fst.sub contDiff_const).mul
      (contDiff_snd.comp contDiff_snd))).mul (contDiff_const.mul
        (ofRealCLM.contDiff.comp (contDiff_fst.comp contDiff_snd))).neg.cexp)
  have hs := (two_add_mem_slitPlane (norm_deepAbscissa_arg_le hq q.2.1)).1
  have hlog := ((contDiffAt_log (n := ∞) hs).restrict_scalars ℝ).comp q hin.contDiffAt
  simp only [deepAbscissa, ← log_im]
  exact ((contDiff_fst.comp contDiff_snd).contDiffAt).add
    ((imCLM.contDiff.contDiffAt.comp q hlog).div_const π)

/-- Deep at the puncture the moved coordinate of the turned point is `deepAbscissa`. -/
theorem vertexCoordinate_trianglePoint {τ : ℝ} {p : ℝ × ℝ} (hp : p ∈ triangleStrip)
    (hw : |τ - 1| * Real.exp (π * (cornerCoord p).2) ≤ 1) :
    vertexCoordinate τ (I * trianglePoint p) =
      deepAbscissa τ (cornerCoord p).1 (Real.exp (π * (cornerCoord p).2)) := by
  obtain ⟨hre, hsz⟩ := equivRealProd_symm_mem hp
  set z := equivRealProdCLM.symm p with hz
  have hne : cornerExp 0 z ≠ 1 := fun e => hsz (by simp [cornerSize, e])
  set w := cornerMap 0 z with hw'
  have hcre : (cornerCoord p).1 = w.re := by simp [cornerCoord, holoMap, ← hz, ← hw']
  have hcim : (cornerCoord p).2 = w.im := by simp [cornerCoord, holoMap, ← hz, ← hw']
  rw [hcim] at hw
  have hE : 1 - cornerExp 0 z = cexp (-(π * I * w)) := by
    rw [hw', cornerMap, show -((π : ℂ) * I * (1 + I / π * log (cornerExp 0 z - 1))) =
      -(π * I) + log (cornerExp 0 z - 1) by
        field_simp
        linear_combination (-log (cornerExp 0 z - 1)) * I_mul_I,
      Complex.exp_add, exp_log (sub_ne_zero.2 hne), exp_neg, exp_pi_mul_I]
    ring
  have hfrac : halfPlanePoint (I * trianglePoint p) + τ = cexp (π * I * cornerShift τ w) := by
    have hh := halfPlanePoint_cornerExp 0 hre hne
    rw [neg_zero, stripShift_zero] at hh
    rw [show trianglePoint p = stripMap z by
        simp [trianglePoint, hz, equivRealProdCLM_symm_apply], hh, cexp_cornerShift hw,
      show (1 + cornerExp 0 z) = 2 - (1 - cornerExp 0 z) by ring, hE]
    rw [sub_div, div_self (Complex.exp_ne_zero _), div_eq_mul_inv, ← Complex.exp_neg, neg_neg]
    push_cast
    ring
  rw [hcre, hcim, deepAbscissa_eq, vertexCoordinate, hfrac]
  have hm := (cornerShift_mem (w := w) (re_cornerMap_mem hre) hw).1
  rw [arg_exp_pi_I_mul (lt_of_lt_of_le (by norm_num) hm.1) hm.2, mul_div_cancel_left₀ _
      Real.pi_ne_zero]

/-- Deep in an outer end the coordinate moved by `τ` is `deepAbscissa`. -/
theorem arg_cexp_add_eq_deepAbscissa {τ : ℝ} {w : ℂ} (hre : w.re ∈ Icc (0 : ℝ) 1)
    (hw : |2 * τ| * Real.exp (π * w.im) ≤ 1) :
    arg (cexp (π * I * w) + τ) / π = deepAbscissa (2 * τ + 1) w.re (Real.exp (π * w.im)) := by
  have hw' : |2 * τ + 1 - 1| * Real.exp (π * w.im) ≤ 1 := by rwa [add_sub_cancel_right]
  have hm := (cornerShift_mem hre hw').1
  have he : cexp (π * I * cornerShift (2 * τ + 1) w) =
      ((2 : ℝ) : ℂ) * (cexp (π * I * w) + τ) := by
    rw [cexp_cornerShift hw']
    push_cast
    ring
  rw [deepAbscissa_eq, ← arg_real_mul _ two_pos, ← he,
    arg_exp_pi_I_mul (lt_of_lt_of_le (by norm_num) hm.1) hm.2, mul_div_cancel_left₀ _
        Real.pi_ne_zero]

/-- Read backwards the abscissa is that of the opposite number. -/
theorem one_sub_deepAbscissa {τ s ε : ℝ} (hε : |τ - 1| * |ε| ≤ 1) :
    1 - deepAbscissa τ (1 - s) ε = deepAbscissa (2 - τ) s ε := by
  have e : cexp (-(π * I * ((1 - s : ℝ) : ℂ))) = -cexp (π * I * s) := by
    rw [show -((π : ℂ) * I * ((1 - s : ℝ) : ℂ)) = π * I * s + -(π * I) by push_cast; ring,
      Complex.exp_add, Complex.exp_neg, exp_pi_mul_I]
    ring
  have hb : |2 - τ - 1| * |ε| ≤ 1 := by rwa [show 2 - τ - 1 = -(τ - 1) by ring, abs_neg]
  obtain ⟨hs, -⟩ := two_add_mem_slitPlane (norm_deepAbscissa_arg_le hb s)
  have hc : (2 : ℂ) + (((τ - 1) * ε : ℝ) : ℂ) * cexp (-(π * I * ((1 - s : ℝ) : ℂ))) =
      starRingEnd ℂ (2 + (((2 - τ - 1) * ε : ℝ) : ℂ) * cexp (-(π * I * s))) := by
    rw [e, map_add, map_mul, conj_ofReal, ← exp_conj, map_ofNat, map_neg, map_mul, map_mul,
      conj_ofReal, conj_ofReal, conj_I]
    push_cast
    ring_nf
  rw [deepAbscissa, deepAbscissa, hc, arg_conj, if_neg (slitPlane_arg_ne_pi hs)]
  ring

/-- Deep in the two outer ends the moved coordinates are `deepAbscissa`. -/
theorem movedCoordinate_trianglePoint_ends {τ : ℝ} {p : ℝ × ℝ} (hp : p.1 ∈ Icc (0 : ℝ) 1) :
    (|2 * τ| * Real.exp (π * p.2) ≤ 1 →
      vertexCoordinate τ (trianglePoint p) =
        deepAbscissa (2 * τ + 1) p.1 (Real.exp (π * p.2))) ∧
    (|2 * τ| * Real.exp (-(π * p.2)) ≤ 1 →
      1 - vertexCoordinate τ (-trianglePoint p) =
        deepAbscissa (1 - 2 * τ) p.1 (Real.exp (-(π * p.2)))) := by
  obtain ⟨s, t⟩ := p
  set w : ℂ := (s : ℂ) + t * I with hw
  have hre : w.re = s := by simp [hw]
  have him : w.im = t := by simp [hw]
  have hE := exp_pi_I_mul_add_I_ne_zero (w := w) (by rw [hre]; exact hp.1) (by rw [hre]; exact hp.2)
  have hH : halfPlanePoint (trianglePoint (s, t)) = cexp (π * I * w) := halfPlanePoint_stripMap hE
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [vertexCoordinate, hH, arg_cexp_add_eq_deepAbscissa (hre.symm ▸ hp) (by rwa [him]), hre, him]
  · have h1 : trianglePoint (s, t) ≠ -I := stripMap_ne_neg_I hE
    have h2 : trianglePoint (s, t) ≠ I := fun e => by
      have := congrArg halfPlanePoint e
      rw [hH, halfPlanePoint, I_mul_I, add_neg_cancel, mul_zero, zero_div] at this
      exact Complex.exp_ne_zero _ this
    have hn : halfPlanePoint (-trianglePoint (s, t)) = cexp (π * I * (1 - w)) := by
      rw [halfPlanePoint_neg h1 h2, hH, mul_sub, mul_one, Complex.exp_sub, exp_pi_mul_I]
    rw [vertexCoordinate, hn, arg_cexp_add_eq_deepAbscissa (by
        simp only [sub_re, one_re, hre]
        exact ⟨sub_nonneg.2 hp.2, sub_le_self _ hp.1⟩)
        (by simpa [him] using h)]
    simp only [sub_re, one_re, hre, sub_im, one_im, him, zero_sub, mul_neg]
    rw [one_sub_deepAbscissa (by rwa [add_sub_cancel_right, abs_of_pos (Real.exp_pos _)])]
    congr 1
    ring

/-! ### The fields at the vertices -/

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {P : Fin 4 → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
  {σ : Fin 4 → ℝ → ℝ} {m : ℕ} {U : Set (EuclideanSpace ℝ (Fin m))}
  {J : EuclideanSpace ℝ (Fin m) → RectangleFields S d}

/-- Near each vertex of the rectangle of height `h` there are points of every abscissa in
`[0, 1]`, smooth in it. -/
theorem exists_vertexRepresentatives (hh : 0 < h) (σ : Fin 4 → ℝ → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ rep : Fin 4 → ℝ → ℂ, (∀ k, ContDiffOn ℝ ∞ (rep k) (Icc (0 : ℝ) 1)) ∧
      ∀ k, ∀ α ∈ Icc (0 : ℝ) 1, (h, rep k α) ∈ rectangleDomain ∧
        ‖rep k α - rectangleCorner h k‖ < ε ∧ movedAbscissa σ h k (rep k α) = α := by
  set C := max h (max (max |σ 0 h| |σ 1 h|) (max |σ 2 h| |σ 3 h|)) with hC
  have hσC : ∀ k, |σ k h| ≤ C := fun k => by fin_cases k <;> simp [hC]
  have hhC : |h| ≤ C := by rw [abs_of_pos hh]; exact le_max_left _ _
  have ht := tanh_pos_of_pos (mul_pos Real.pi_pos hh)
  have ht' := Real.tanh_lt_one (π * h)
  obtain ⟨T₁, hT₁⟩ := exists_dist_vertexChart_lt C
    (lt_min hε (lt_min (by norm_num : (0 : ℝ) < 1 / 4) (half_pos (sub_pos.2 ht'))))
  obtain ⟨T₂, -, hT₂⟩ := exists_vertexTime hh C
  set L := |T₁| + |T₂| + 1
  have hL : T₁ < L ∧ T₂ < L := by
    constructor <;>
      linarith [le_abs_self T₁, le_abs_self T₂, abs_nonneg T₁, abs_nonneg T₂]
  set pt : ℝ → ℝ → ℝ → ℂ := fun c τ α => vertexChart c τ (α + (-L : ℝ) * I) with hpt
  set rep : Fin 4 → ℝ → ℂ := ![fun α => I * pt 0 (σ 0 h) α, fun α => pt 0 (σ 1 h) α,
    fun α => pt h (σ 2 h) α, fun α => -(I * pt 0 (σ 3 h) (1 - α))] with hrep
  have hptd : ∀ c τ : ℝ, ContDiffOn ℝ ∞ (pt c τ) (Icc 0 1) := fun c τ =>
    contDiffOn_vertexChart.comp (f := fun α : ℝ => ((c, τ), α, -L))
      (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)).contDiffOn
      fun α hα => ⟨mem_univ _, hα, mem_univ _⟩
  have hrev : MapsTo (fun α : ℝ => 1 - α) (Icc 0 1) (Icc 0 1) :=
    fun α hα => ⟨by linarith [hα.2], sub_le_self _ hα.1⟩
  refine ⟨rep, fun k => ?_, fun k α hα => ?_⟩
  · fin_cases k
    exacts [contDiffOn_const.mul (hptd _ _), hptd _ _, hptd _ _, (contDiffOn_const.mul
      ((hptd _ _).comp (contDiff_const.sub contDiff_id).contDiffOn hrev)).neg]
  have hspec : ∀ c j, (c = 0 ∨ c = h) → ∀ β ∈ Icc (0 : ℝ) 1,
      ‖pt c (σ j h) β‖ ≤ 1 ∧ pt c (σ j h) β ∉ rectangleCorners h ∧
      ‖pt c (σ j h) β - (heightPoint c : ℂ)‖ <
        min ε (min (1 / 4) ((1 - Real.tanh (π * h)) / 2)) ∧
      vertexCoordinate (σ j h) (I * stripShift (-c) (pt c (σ j h) β)) = β := by
    intro c j hc β hβ
    have hre : ((β : ℂ) + (-L : ℝ) * I).re ∈ Icc (0 : ℝ) 1 := by simpa using hβ
    have hw : ((β : ℂ) + (-L : ℝ) * I).im = -L := by simp
    have hcC : |c| ≤ C := by rcases hc with rfl | rfl <;> [simpa using hσC 0 |>.trans' (abs_nonneg _); exact hhC]
    refine ⟨norm_vertexChart_le _ _ hre, vertexChart_notMem_rectangleCorners hh hc
      (hT₂ h le_rfl _ (hσC j)) hre (by rw [hw]; exact neg_lt_neg hL.2), ?_,
      (vertexCoordinate_vertexChart c (σ j h) hre).trans (by simp)⟩
    rw [← dist_eq_norm]
    exact hT₁ c _ hcC (hσC j) _ hre (by rw [hw]; exact neg_lt_neg hL.1)
  -- the points about the outer vertices, from the middle one
  have hout : ∀ (j : Fin 4) (u : ℂ), (u = I ∨ u = -I) → ∀ β ∈ Icc (0 : ℝ) 1,
      (h, u * pt 0 (σ j h) β) ∈ rectangleDomain ∧ ‖u * pt 0 (σ j h) β + u‖ < ε ∧
      vertexCoordinate (σ j h) (I * pt 0 (σ j h) β) = β := by
    intro j u hu β hβ
    obtain ⟨h1, h2, h3, h4⟩ := hspec 0 j (Or.inl rfl) β hβ
    rw [coe_heightPoint_zero, sub_neg_eq_add, lt_min_iff] at h3
    rw [neg_zero, stripShift_zero] at h4
    have hu1 : ‖u‖ = 1 := by rcases hu with rfl | rfl <;> simp
    have hne : pt 0 (σ j h) β + 1 ≠ 0 := fun e => h2 (by
      rw [eq_neg_of_add_eq_zero_left e, rectangleCorners, coe_heightPoint_zero]
      simp)
    have hd : ‖u * pt 0 (σ j h) β + u‖ = ‖pt 0 (σ j h) β + 1‖ := by
      rw [← mul_add_one, norm_mul, hu1, one_mul]
    refine ⟨⟨hh, mem_closedBall_zero_iff.2 (by rw [norm_mul, hu1, one_mul]; exact h1), ?_⟩,
      hd.trans_lt h3.1, h4⟩
    show u * pt 0 (σ j h) β ∉ rectangleCorners h
    rw [rectangleCorners_eq]
    rintro ⟨i, hi⟩
    have him := (abs_im_le_norm (u * pt 0 (σ j h) β + u)).trans (hd.trans_lt h3.2).le
    rw [← hi, add_im, le_min_iff] at him
    obtain ⟨hlo, hhi⟩ := abs_le.1 him.1
    obtain ⟨hlo', hhi'⟩ := abs_le.1 him.2
    have hu0 : u * pt 0 (σ j h) β ≠ -u := fun e => hne (by
      rw [← mul_neg_one] at e
      rw [mul_left_cancel₀ (norm_ne_zero_iff.1 (by rw [hu1]; norm_num)) e]
      ring)
    rw [← hi] at hu0
    rcases hu with rfl | rfl <;> fin_cases i <;>
      simp [rectangleCorner, heightPoint_eq_stripShift, stripShift_neg_one, -ofReal_tanh,
        -ofReal_cosh] at hlo hhi hlo' hhi' hu0 <;> linarith
  have hend0 := hout 0 I (Or.inl rfl) α hα
  have hend3 := hout 3 (-I) (Or.inr rfl) (1 - α) (hrev hα)
  fin_cases k
  · exact ⟨hend0.1, by simpa [hrep, rectangleCorner] using hend0.2.1,
      by simpa [hrep, movedAbscissa] using hend0.2.2⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hspec 0 1 (Or.inl rfl) α hα
    refine ⟨⟨hh, mem_closedBall_zero_iff.2 h1, h2⟩, ?_, ?_⟩
    · simpa [hrep, rectangleCorner, coe_heightPoint_zero] using h3.trans_le (min_le_left _ _)
    · rw [neg_zero, stripShift_zero] at h4
      simpa [hrep, movedAbscissa] using h4
  · obtain ⟨h1, h2, h3, h4⟩ := hspec h 2 (Or.inr rfl) α hα
    refine ⟨⟨hh, mem_closedBall_zero_iff.2 h1, h2⟩, ?_, ?_⟩
    · simpa [hrep, rectangleCorner] using h3.trans_le (min_le_left _ _)
    · simpa [hrep, movedAbscissa] using h4
  · refine ⟨by simpa [hrep, neg_mul] using hend3.1, ?_, ?_⟩
    · simpa [hrep, rectangleCorner, neg_mul, ← sub_eq_add_neg] using hend3.2.1
    · simp [hrep, movedAbscissa, hend3.2.2]

/-- In the closed disc the moved coordinates lie in `[0, 1]`. -/
theorem movedAbscissa_mem_Icc (σ : Fin 4 → ℝ → ℝ) (h : ℝ) (k : Fin 4) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    movedAbscissa σ h k z ∈ Icc (0 : ℝ) 1 := by
  have hv := fun (τ : ℝ) (w : ℂ) (hw : ‖w‖ ≤ 1) => vertexCoordinate_mem_Icc τ hw
  fin_cases k
  · exact hv _ _ hz
  · exact hv _ _ (by simpa using hz)
  · exact hv _ _ (by simpa using norm_stripShift_le (-h) hz)
  · obtain ⟨h0, h1⟩ := hv (σ 3 h) (-z) (by simpa using hz)
    exact ⟨sub_nonneg.2 h1, sub_le_self _ h0⟩

/-- **The fields at the vertices.**  Near each vertex, for heights near `h`, a smooth family of
families is one smooth family of fields over the abscissa in `[0, 1]`. -/
theorem IsSmoothRectangleFamilies.exists_vertexPaths (hJ : IsSmoothRectangleFamilies V g P σ U J)
    (hne : U.Nonempty) (hh : 0 < h) :
    ∃ ε > 0, ∃ G : Fin 4 → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d),
      (∀ k (x₀ : SymmetricProductSpace S d), ContDiffOn ℝ ∞
        (fun q : ℝ × (Fin d → ℂ) => coefficients (fun _ => G k q.1) x₀ (0, q.2))
        (Icc 0 1 ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target)) ∧
      ∀ c ∈ U, ∀ (p : ℝ × ℂ) (k : Fin 4), p ∈ rectangleDomain →
        p.1 ∈ Icc (3 * h / 4) (5 * h / 4) → ‖p.2 - rectangleCorner p.1 k‖ < ε →
        J c p = G k (movedAbscissa σ p.1 k p.2) := by
  obtain ⟨c₀, hc₀⟩ := hne
  have hfam := hJ.1 c₀ hc₀
  obtain ⟨εJ, hεJ, hnear⟩ := hJ.2.2 (3 * h / 4) (5 * h / 4)
      (div_pos (mul_pos zero_lt_three hh) zero_lt_four)
  have hhI : h ∈ Icc (3 * h / 4) (5 * h / 4) := ⟨by linarith, by linarith⟩
  obtain ⟨rep, hrepd, hspec⟩ := exists_vertexRepresentatives hh σ hεJ
  refine ⟨εJ, hεJ, fun k α => J c₀ (h, rep k α), fun k x₀ => ?_,
    fun c hc p k hp hI hd => ?_⟩
  · have hin : ContDiffOn ℝ ∞ (fun q : ℝ × (Fin d → ℂ) => ((h, rep k q.1), q.2))
        (Icc 0 1 ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target) :=
      (contDiffOn_const.prodMk (ContDiffOn.comp (g := rep k) (f := Prod.fst) (hrepd k)
        contDiff_fst.contDiffOn fun q hq => hq.1)).prodMk contDiff_snd.contDiffOn
    have hmaps : MapsTo (fun q : ℝ × (Fin d → ℂ) => ((h, rep k q.1), q.2))
        (Icc 0 1 ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target)
        (rectangleDomain ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target) :=
      fun q hq => ⟨(hspec k _ hq.1).1, hq.2⟩
    have hco := contDiffOn_coefficients_family (J := J c₀) hfam.smooth x₀
    have h2 := hco.comp hin hmaps
    simp only [Function.comp_def] at h2
    exact h2
  · obtain ⟨h1, h2, h3⟩ := hspec k _
      (movedAbscissa_mem_Icc σ p.1 k (mem_closedBall_zero_iff.1 hp.2.1))
    show J c p = J c₀ (h, rep k _)
    rw [hnear c hc p.1 hI k p.2 hp hd, hnear c₀ hc₀ h hhI k _ h1 h2, h3]

/-- The numbers made from the translations for heights near `h`, one for each end. -/
def endNumbers (σ : Fin 4 → ℝ → ℝ) (h δ : ℝ) : Fin 4 → ℝ :=
  ![2 * σ 0 (h + δ) + 1, σ 1 (h + δ), σ 2 (h + δ), 1 - 2 * σ 3 (h + δ)]

/-- They are smooth in the translation of the band. -/
theorem contDiffOn_endNumbers {σ : Fin 4 → ℝ → ℝ} (hσ : ∀ k, ContDiffOn ℝ ∞ (σ k) (Ioi 0))
    (hh : 0 < h) (k : Fin 4) :
    ContDiffOn ℝ ∞ (fun δ => endNumbers σ h δ k) (Ioo (-bandRadius h) (bandRadius h)) := by
  have hs : ∀ j, ContDiffOn ℝ ∞ (fun δ => σ j (h + δ)) (Ioo (-bandRadius h) (bandRadius h)) :=
    fun j => (hσ j).comp (contDiff_const.add contDiff_id).contDiffOn fun δ hδ =>
      lt_of_lt_of_le (div_pos (mul_pos zero_lt_three hh) zero_lt_four : 0 < 3 * h / 4)
        (add_mem_Icc_of_abs_lt_bandRadius (abs_lt.2 hδ)).1
  fin_cases k
  exacts [(contDiffOn_const.mul (hs 0)).add contDiffOn_const, hs 1, hs 2,
    contDiffOn_const.sub (contDiffOn_const.mul (hs 3))]

/-- **The family deep in the four ends.**  Beyond a threshold it is the field of the vertex over
`deepAbscissa` of the coordinate down the end. -/
theorem IsSmoothRectangleFamilies.exists_endPaths (hJ : IsSmoothRectangleFamilies V g P σ U J)
    (hne : U.Nonempty) (hh : 0 < h) (M₀ : ℝ) :
    ∃ M, M₀ ≤ M ∧ 1 ≤ M ∧ 3 * h < M ∧
      (∀ k δ, |δ| < bandRadius h → |endNumbers σ h δ k - 1| * Real.exp (-(π * M)) ≤ 1) ∧
      ∃ G : Fin 4 → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d),
      (∀ k (x₀ : SymmetricProductSpace S d), ContDiffOn ℝ ∞
        (fun q : ℝ × (Fin d → ℂ) => coefficients (fun _ => G k q.1) x₀ (0, q.2))
        (Icc 0 1 ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target)) ∧
      ∀ c ∈ U, ∀ δ, |δ| < bandRadius h → ∀ x ∈ rectangleStrip h,
        (x.2 < -M → J c (rectanglePoint h δ x) =
          G 0 (deepAbscissa (endNumbers σ h δ 0) x.1 (Real.exp (π * x.2)))) ∧
        (M < x.2 → J c (rectanglePoint h δ x) =
          G 3 (deepAbscissa (endNumbers σ h δ 3) x.1 (Real.exp (-(π * x.2))))) ∧
        ((cornerCoord x).2 < -M → J c (rectanglePoint h δ x) = G 1 (deepAbscissa (endNumbers σ h δ 1)
          (cornerCoord x).1 (Real.exp (π * (cornerCoord x).2)))) ∧
        ((cornerCoordAt h x).2 < -M → J c (rectanglePoint h δ x) =
          G 2 (deepAbscissa (endNumbers σ h δ 2) (cornerCoordAt h x).1
            (Real.exp (π * (cornerCoordAt h x).2)))) := by
  obtain ⟨c₀, hc₀⟩ := id hne
  have hsub : Icc (3 * h / 4) (5 * h / 4) ⊆ Ioi 0 := fun u hu =>
    lt_of_lt_of_le (by linarith : 0 < 3 * h / 4) hu.1
  choose B hB using fun k => isCompact_Icc.exists_bound_of_continuousOn
    (((hJ.1 c₀ hc₀).shift_smooth k).continuousOn.mono hsub)
  obtain ⟨ε, hε, G, hG, hval⟩ := hJ.exists_vertexPaths hne hh
  obtain ⟨R₀, hnear⟩ := exists_rectanglePoint_near_corners hh hε
  set b := ∑ j, |B j|
  set M := |M₀| + |R₀| + b + 3 * h + 1 with hM
  have hb0 : 0 ≤ b := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hM' : M₀ ≤ M ∧ 1 ≤ M ∧ 3 * h < M ∧ R₀ ≤ M ∧ b + 1 ≤ M := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      linarith [le_abs_self M₀, abs_nonneg M₀, le_abs_self R₀, abs_nonneg R₀]
  have hexp : ∀ k δ, |δ| < bandRadius h →
      |endNumbers σ h δ k - 1| * Real.exp (-(π * M)) ≤ 1 := fun k δ hδ => by
    have hσb : ∀ j, |σ j (h + δ)| ≤ b := fun j =>
      ((Real.norm_eq_abs _).symm.trans_le (hB j _ (add_mem_Icc_of_abs_lt_bandRadius hδ))).trans
        ((le_abs_self _).trans
          (Finset.single_le_sum (fun i _ => abs_nonneg (B i)) (Finset.mem_univ j)))
    have h1 : |endNumbers σ h δ k - 1| ≤ 2 * M := by
      have hlo := fun j => abs_le.1 (hσb j)
      rw [abs_le]
      fin_cases k <;> simp [endNumbers] <;>
        constructor <;> linarith [hlo 0, hlo 1, hlo 2, hlo 3, hM'.2.2.2.2]
    rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _), one_mul]
    nlinarith [Real.add_one_le_exp (π * M), Real.pi_gt_three]
  refine ⟨M, hM'.1, hM'.2.1, hM'.2.2.1, hexp, G, hG, fun c hc δ hδ x hx => ?_⟩
  have hp := rectanglePoint_mem hh hδ hx
  have hI := add_mem_Icc_of_abs_lt_bandRadius hδ
  have hs : x.1 ∈ Icc (0 : ℝ) 1 := hx.1.1
  obtain ⟨hx0, hxh⟩ := mem_triangleStrip_of_rectangleStrip hx
  have hexp' : ∀ k t, t ≤ -M → |endNumbers σ h δ k - 1| * Real.exp (π * t) ≤ 1 := fun k t ht =>
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [Real.pi_pos]))
      (abs_nonneg _)).trans (hexp k δ hδ)
  obtain ⟨hn₀, hn₃, hn₁, hn₂⟩ := hnear δ hδ x hx
  refine ⟨fun ht => ?_, fun ht => ?_, fun ht => ?_, fun ht => ?_⟩
  · have hb := bandPoint_eq_self (δ := δ) hh (x := x) (Or.inl (by linarith [hM'.2.2.1]))
    rw [hval c hc _ 0 hp hI (hn₀ (ht.trans_le (neg_le_neg hM'.2.2.2.1)))]
    congr 1
    simp only [rectanglePoint, movedAbscissa, hb, Matrix.cons_val_zero, endNumbers]
    refine (movedCoordinate_trianglePoint_ends hs).1 ?_
    simpa [endNumbers] using hexp' 0 x.2 ht.le
  · have hb := bandPoint_eq_self (δ := δ) hh (x := x) (Or.inr (hM'.2.2.1.le.trans ht.le))
    rw [hval c hc _ 3 hp hI (hn₃ (hM'.2.2.2.1.trans_lt ht))]
    congr 1
    simp only [rectanglePoint, movedAbscissa, hb, Matrix.cons_val, endNumbers]
    refine (movedCoordinate_trianglePoint_ends hs).2 ?_
    simpa [endNumbers] using hexp' 3 (-x.2) (neg_le_neg ht.le)
  · obtain ⟨hn, hq⟩ := hn₁ (ht.trans_le (neg_le_neg hM'.2.2.2.1))
    have hb := bandPoint_eq_self (δ := δ) hh (x := x) (Or.inl (abs_lt.1 hq).2.le)
    rw [hval c hc _ 1 hp hI hn, ← vertexCoordinate_trianglePoint hx0 (hexp' 1 _ ht.le)]
    simp [rectanglePoint, movedAbscissa, endNumbers, hb]
  · obtain ⟨hn, hq⟩ := hn₂ (ht.trans_le (neg_le_neg hM'.2.2.2.1))
    obtain ⟨hq₁, hq₂⟩ := abs_lt.1 hq
    have hb := bandPoint_eq_add (δ := δ) hh (x := x) ⟨by linarith, by linarith⟩
    rw [hval c hc _ 2 hp hI hn, show cornerCoordAt h x = cornerCoord (x + (0, -h)) from rfl]
    rw [show cornerCoordAt h x = cornerCoord (x + (0, -h)) from rfl] at ht
    rw [← vertexCoordinate_trianglePoint hxh (hexp' 2 _ ht.le)]
    show G 2 (vertexCoordinate (σ 2 (h + δ))
      (I * stripShift (-(h + δ)) (trianglePoint (bandPoint h δ x)))) = _
    rw [hb, stripShift_trianglePoint _ ⟨by simpa using hs, trivial⟩]
    congr 4
    ext <;> simp

end FloerAnalysis

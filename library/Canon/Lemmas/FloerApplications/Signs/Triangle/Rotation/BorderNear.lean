/-
A border at the middle corner after two turns is close to a border at the first corner.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.SpliceTarget
import Canon.Lemmas.FloerApplications.Signs.Triangle.Rotation.CornerNear
import Canon.Lemmas.FloerApplications.Signs.Triangle.Rotation.Nearby

/-!
# Borders at the middle corner turned twice, for long necks

The vectors of a border of the strip read at the middle corner are good right-hand sides of the
triangle.  After two turns they are in `L^p` close to the vectors moved to the first end for the
time `firstTime T`, and the equations are close in norm to those moved there: the points at which
they evaluate tend to each other, and sections are Hölder continuous there.

## Main results

* `FarFloer.Signs.cornerModelBorder_ψ_mem`: the vectors are good.
* `FarFloer.Signs.exists_norm_rotate_twice_cornerModelBorder_sub_le`: their closeness.
* `FarFloer.Signs.exists_abs_rotate_twice_cornerModelBorder_sub_le`: the closeness of the
  equations.
-/

open MeasureTheory Set Filter Topology Complex
open HeegaardFloer hiding halfPlanePoint
open FloerAnalysis hiding triangleStrip
open FloerAnalysis.Punctured FloerAnalysis.Orientation
open FarFloer.ContactIndependence (triangleStrip triangleWeight triangleTargets triangleForms
  halfPlanePoint cornerPoint cornerCoordinate cornerDerivative scaleBy cornerCoordinate_cornerPoint
  exists_forall_norm_cornerPoint_lt)
open FarFloer.ContactIndependence.TriangleOrientation (stripPointAtCorner)
open scoped ENNReal ContDiff Real ComplexConjugate

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ}

/-- The points of the middle corner of times at most minus one are at bounded times. -/
theorem exists_abs_snd_cornerPoint_le :
    ∃ B : ℝ, ∀ q ∈ strip, q.2 ≤ -1 → |(cornerPoint q).2| ≤ B := by
  obtain ⟨R, hR⟩ := exists_forall_norm_cornerPoint_lt one_pos
  obtain ⟨D, hD⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := -|R|) (b := -1)) |>.exists_bound_of_continuousOn
      (f := fun q => (cornerPoint q).2) (continuous_snd.comp_continuousOn
        (contDiffOn_cornerPoint.continuousOn.mono fun q hq =>
          show q.2 < 0 by linarith [(mem_prod.1 hq).2.2]))
  refine ⟨max D 1, fun q hq h1 => ?_⟩
  rcases le_or_gt (-|R|) q.2 with h | h
  · exact (hD q ⟨hq.1, h, h1⟩).trans (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    rw [← Real.norm_eq_abs]
    exact ((norm_snd_le _).trans_lt (hR q (by linarith [le_abs_self R]))).le

/-- A point with a time below minus one at the middle corner comes from such a time. -/
theorem cornerPoint_of_lt_neg_one {p : ℝ × ℝ} (hp : p ∈ triangleStrip)
    (h : (cornerCoordinate p).2 < -1) :
    cornerPoint (cornerCoordinate p) = p ∧ cornerCoordinate p ∈ strip :=
  have hs := fst_lt_half_of_snd_cornerCoordinate_neg hp (by linarith)
  ⟨cornerPoint_cornerCoordinate hp hs, (cornerCoordinate_mem hp hs).1⟩

/-- Right of the middle line the times at the middle corner stay above minus one nearby. -/
theorem eventually_neg_one_le_of_half_le {p : ℝ × ℝ} (hp : p ∈ triangleStrip)
    (hs : 1 / 2 ≤ p.1) : ∀ᶠ x in 𝓝[triangleStrip] p, -1 ≤ (cornerCoordinate x).2 := by
  have hre : (halfPlanePoint p).re ≤ 0 := by
    rw [ContactIndependence.halfPlanePoint_re_im p, re_ofReal_mul, exp_ofReal_mul_I_re]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (Real.cos_nonpos_of_pi_div_two_le_of_le (by nlinarith [Real.pi_pos])
        (by nlinarith [Real.pi_pos, hp.1.1.2]))
  have h1 : 1 - halfPlanePoint p ≠ 0 := sub_ne_zero.2 (halfPlanePoint_ne_one hp).symm
  have hle : ‖(1 + halfPlanePoint p) / (1 - halfPlanePoint p)‖ ≤ 1 := by
    rw [norm_div, div_le_one (norm_pos_iff.2 h1)]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
    simp only [sub_re, add_re, one_re, sub_im, add_im, one_im]
    nlinarith
  have hc : ContinuousAt (fun x => ‖(1 + halfPlanePoint x) / (1 - halfPlanePoint x)‖) p :=
    ((continuousAt_const.add contDiff_halfPlanePoint.continuous.continuousAt).div
      (continuousAt_const.sub contDiff_halfPlanePoint.continuous.continuousAt) h1).norm
  filter_upwards [nhdsWithin_le_nhds (hc.eventually_lt_const
    (hle.trans_lt (Real.one_lt_exp_iff.2 Real.pi_pos)))] with x hx
  rw [cornerCoordinate, snd_equivRealProd_log, neg_le_neg_iff, div_le_one Real.pi_pos]
  set r := ‖(1 + halfPlanePoint x) / (1 - halfPlanePoint x)‖
  rcases (show 0 ≤ r from norm_nonneg _).eq_or_lt with h0 | h0
  · rw [← h0, Real.log_zero]
    exact Real.pi_pos.le
  · exact ((Real.log_le_log h0 hx.le).trans_eq (Real.log_exp π))

/-- **The vectors read at the middle corner are good right-hand sides.** -/
theorem cornerModelBorder_ψ_mem {f : StripBorder d} (hf : ∀ j, f.ψ j ∈ stripTargets d) (T : ℝ)
    (j : Fin f.m) : (cornerModelBorder f T).ψ j ∈ triangleTargets d := by
  set v := f.ψ j
  obtain ⟨hv0, hvs, -⟩ := hf j
  set g : ℝ × ℝ → Fin d → ℂ := fun p =>
    (Real.smoothTransition (-1 - (cornerCoordinate p).2) * triangleWeight p) •
      scaleBy (conj (cornerDerivative (cornerCoordinate p)))⁻¹ (FloerAnalysis.Gauge.mulI d)
        (v (stripPointAtCorner T p)) with hgdef
  show triangleStrip.indicator g ∈ triangleTargets d
  have hzero : ∀ p, -1 ≤ (cornerCoordinate p).2 → g p = 0 := fun p h => by
    simp [hgdef, Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 h)]
  obtain ⟨B, hB⟩ := exists_abs_snd_cornerPoint_le
  refine mem_triangleTargets_iff.2 ⟨fun p hp => indicator_of_notMem hp _, ?_, fun σ => ?_, ?_⟩
  · intro p hp
    refine ContDiffWithinAt.congr (f := g) ?_ (fun x hx => indicator_of_mem hx _)
      (indicator_of_mem hp _)
    rcases lt_or_ge p.1 (1 / 2) with hs | hs
    · set A := triangleStrip ∩ {x : ℝ × ℝ | x.1 < 1 / 2}
      have hA : A ∈ 𝓝[triangleStrip] p := inter_mem_nhdsWithin _
        ((isOpen_Iio.preimage continuous_fst).mem_nhds hs)
      have hq : ∀ x ∈ A, (cornerCoordinate x).2 < 0 :=
        fun x hx => (cornerCoordinate_mem hx.1 hx.2).2
      have hk : ContDiffOn ℝ ∞ (fun x => (conj (cornerDerivative (cornerCoordinate x)))⁻¹) A :=
        (conjCLE.contDiff.comp_contDiffOn
          (contDiffOn_cornerDerivative.comp contDiffOn_cornerCoordinate hq)).inv
            fun x hx => by simpa using cornerDerivative_ne_zero (hq x hx)
      have hw : ContDiffOn ℝ ∞ (fun x => v (stripPointAtCorner T x)) A :=
        hvs.comp ((contDiff_fst.comp_contDiffOn contDiffOn_cornerCoordinate).prodMk
          ((contDiff_snd.comp_contDiffOn contDiffOn_cornerCoordinate).add contDiffOn_const))
          fun x hx => ⟨(cornerCoordinate_mem hx.1 hx.2).1.1, mem_univ _⟩
      have hρ : ContDiffOn ℝ ∞ triangleWeight A := fun x hx =>
        (contDiffAt_triangleWeight hx.1.2).contDiffWithinAt
      have hg : ContDiffOn ℝ ∞ g A := by
        refine (((Real.smoothTransition.contDiff.comp_contDiffOn
          ((contDiffOn_const (c := (-1 : ℝ))).sub
          (contDiff_snd.comp_contDiffOn contDiffOn_cornerCoordinate))).mul hρ).smul
            (hk.smul hw)).congr fun x _ => ?_
        simp only [hgdef, scaleBy_mulI_apply, Function.comp_apply]
        rfl
      exact (hg p (mem_of_mem_nhdsWithin hp hA)).mono_of_mem_nhdsWithin hA
    · refine (contDiffWithinAt_const (c := (0 : Fin d → ℂ))).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [eventually_neg_one_le_of_half_le hp hs] with x hx
        exact hzero x hx
      · exact hzero p ((eventually_neg_one_le_of_half_le hp hs).self_of_nhdsWithin hp)
  · refine (EndLimit.const 0 σ).congr (T₀ := |B| + 1) fun p hp ht => ?_
    have hp2 : |B| + 1 ≤ |p.2| := ht.trans (by
      rw [← abs_of_nonneg ((abs_nonneg B).trans (by linarith) : (0 : ℝ) ≤ ((σ : ℤ) : ℝ) * p.2),
        abs_mul, abs_coe_units, one_mul])
    by_cases hpt : p ∈ triangleStrip
    swap
    · rw [indicator_of_notMem hpt]
    rw [indicator_of_mem hpt, hzero]
    by_contra h
    obtain ⟨e, hq⟩ := cornerPoint_of_lt_neg_one hpt (not_le.1 h)
    have := hB _ hq (not_le.1 h).le
    rw [e] at this
    linarith [le_abs_self B]
  · obtain ⟨l, -, hm, -⟩ := exists_endLimit_cornerFactor
    have hmc := hm.comp_contDiff (Φ := fun z : ℂ => conj z) conjCLE.contDiff
    have hv : EndLimit (fun q => v (q.1, q.2 + 2 * T)) (fun _ => 0) (-1) := by
      have hg := stripShift_mem_stripTargets (-(2 * T)) (hf j)
      have hc : ConvergesAtEnd (stripShift (-(2 * T)) v) (fun _ => 0) (-1) := fun n => by
        obtain ⟨k, hk, C, hC⟩ := hg.2.2 n
        exact ⟨k, hk, C, 0, fun q hq _ => by simpa using hC q hq⟩
      refine (endLimit_of_convergesAtEnd (R := 0) (hg.2.1.mono fun q hq => hq.1) contDiffOn_const
        hc).congr (T₀ := 0) fun q _ _ => ?_
      simp [stripShift, v]
    refine (endLimit_csmul hmc hv).congr (T₀ := 3) fun q hq ht => ?_
    have hq3 : q.2 ≤ -3 := by simp at ht; linarith
    have hq0 : q.2 < 0 := by linarith
    rw [Function.comp_apply, indicator_of_mem (cornerPoint_mem hq hq0).1]
    simp only [hgdef, stripPointAtCorner, cornerCoordinate_cornerPoint hq0 hq.1,
      Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ -1 - q.2 by linarith), one_mul,
      scaleBy_mulI_apply]
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, Complex.real_smul, map_div₀, conj_ofReal]
    ring

/-- The value at a point moved by at most one of a decaying function moves little. -/
theorem norm_sub_le_of_decay {v : ℝ × ℝ → Fin d → ℂ} (hv : ContDiffOn ℝ ∞ v strip) {k K : ℝ}
    (hk : 0 < k) (hK : ∀ x ∈ strip, ‖fderivWithin ℝ v strip x‖ ≤ K * Real.exp (-k * |x.2|))
    {y y' : ℝ × ℝ} (hy : y ∈ strip) (hy' : y' ∈ strip) (h1 : ‖y - y'‖ ≤ 1) :
    ‖v y - v y'‖ ≤ |K| * Real.exp k * Real.exp (-k * |y'.2|) * ‖y - y'‖ := by
  set s := Icc (0 : ℝ) 1 ×ˢ Icc (y'.2 - 1) (y'.2 + 1)
  have hs : s ⊆ strip := fun x hx => ⟨hx.1, mem_univ _⟩
  have h2 := abs_le.1 ((norm_snd_le (y - y')).trans h1)
  rw [Prod.snd_sub] at h2
  refine ((convex_Icc _ _).prod (convex_Icc _ _)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f' := fderivWithin ℝ v strip) (fun x hx =>
      ((hv.differentiableOn (by simp) x (hs hx)).hasFDerivWithinAt).mono hs) (fun x hx => ?_)
    (show y' ∈ s from ⟨hy'.1, by linarith, by linarith⟩)
    (show y ∈ s from ⟨hy.1, by linarith [h2.1], by linarith [h2.2]⟩)
  refine (hK x (hs hx)).trans ((mul_le_mul_of_nonneg_right (le_abs_self K)
    (Real.exp_pos _).le).trans ?_)
  rw [mul_assoc |K|, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (abs_nonneg K)
  have : |y'.2| - 1 ≤ |x.2| := by
    have := abs_sub_abs_le_abs_sub y'.2 x.2
    have hd : |y'.2 - x.2| ≤ 1 := abs_le.2 ⟨by linarith [hx.2.2], by linarith [hx.2.1]⟩
    linarith
  nlinarith

/-- Deep in the first end the two vectors differ by little times the decay of the vector. -/
theorem exists_norm_rotate_twice_vector_sub_le_deep {v : ℝ × ℝ → Fin d → ℂ}
    (hv : v ∈ stripTargets d) {k K : ℝ} (hk : 0 < k)
    (hK : ∀ x ∈ strip, ‖v x‖ ≤ K * Real.exp (-k * |x.2|) ∧
      ‖fderivWithin ℝ v strip x‖ ≤ K * Real.exp (-k * |x.2|)) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℝ, 7 ≤ L ∧ ∀ T : ℝ, ∀ p ∈ triangleStrip, p.2 ≤ -L →
      ‖(Real.smoothTransition (-1 - (cornerCoordinate (cornerCoord (cornerCoord p))).2) *
          triangleWeight p) •
          conj (1 + (halfPlanePoint (cornerCoordinate (cornerCoord (cornerCoord p))))⁻¹) •
            v (stripPointAtCorner T (cornerCoord (cornerCoord p))) -
        Real.smoothTransition (-p.2) • v (p.1, p.2 + 2 * firstTime T)‖ ≤
        ε * Real.exp (-k * |p.2 + 2 * firstTime T|) := by
  set A := |K| * Real.exp k
  set η := min 1 (ε / (4 * (A + 1))) with hη
  have hA : 0 ≤ A := by positivity
  have hη1 : η ≤ 1 := min_le_left _ _
  have hη0 : 0 < η := lt_min one_pos (by positivity)
  have hηA : η * A ≤ ε / 4 := by
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hA).trans ?_
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨L₁, hL₁, hleft⟩ := exists_cornerCoordinate_twice_left hη0
  obtain ⟨L₂, hL₂⟩ := eventually_atTop.1 (((Real.tendsto_exp_neg_atTop_nhds_zero).const_mul
    2).eventually_le_const (show (2 : ℝ) * 0 < η by simpa using hη0))
  refine ⟨max (max L₁ L₂) 7, le_max_right _ _, fun T p hp ht => ?_⟩
  rw [le_neg] at ht
  simp only [max_le_iff] at ht
  obtain ⟨⟨t₁, t₂⟩, t₇⟩ := ht
  obtain ⟨-, -, hqs, hd, hu⟩ := hleft p hp.1 (by linarith)
  set x := cornerCoord (cornerCoord p)
  set q := cornerCoordinate x
  set y' : ℝ × ℝ := (p.1, p.2 + 2 * firstTime T) with hy'
  set y := stripPointAtCorner T x with hy
  have hys : y ∈ strip := ⟨hqs.1, mem_univ _⟩
  have hys' : y' ∈ strip := ⟨hp.1.1, mem_univ _⟩
  have e : y - y' = q - (p - (0, Real.log 2 / π)) := by
    ext
    · simp [hy, hy', stripPointAtCorner, q]
    · simp [hy, hy', stripPointAtCorner, q, firstTime]
      field_simp
      ring
  have hyy : ‖y - y'‖ ≤ η := e ▸ hd
  have hq2 := abs_le.1 ((norm_snd_le _).trans (hd.trans hη1))
  simp at hq2
  have hlam : 0 < Real.log 2 / π := by positivity
  rw [Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ -1 - q.2 by linarith [hq2.2]), one_mul,
    Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ -p.2 by linarith), one_smul]
  -- the factor is nearly one
  set u := (halfPlanePoint q)⁻¹
  set ρ := triangleWeight p
  have hρ : |ρ - 1| ≤ η := by
    obtain ⟨-, hi⟩ := inv_triangleWeight_sub_one_le (x := p)
      (show 1 ≤ |p.2| by linarith [neg_le_abs p.2])
    have h0 : 0 < ρ := triangleWeight_pos hp.2
    have h1 : ρ ≤ 1 := (triangleWeight_le p).2.1
    have e' : ρ - 1 = -(ρ * (ρ⁻¹ - 1)) := by field_simp; ring
    rw [e', abs_neg, abs_mul, abs_of_pos h0]
    refine ((mul_le_of_le_one_left (abs_nonneg _) h1).trans hi).trans ?_
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [neg_le_abs p.2]))
      zero_le_two).trans (hL₂ L₂ le_rfl)
  have hfac : ‖(ρ : ℂ) * conj (1 + u) - 1‖ ≤ 2 * η := by
    have e' : (ρ : ℂ) * conj (1 + u) - 1 = ((ρ - 1 : ℝ) : ℂ) + (ρ : ℂ) * conj u := by
      push_cast [map_add, map_one]
      ring
    rw [e']
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real, RCLike.norm_conj,
      Real.norm_of_nonneg (triangleWeight_le p).2.2]
    linarith [mul_le_of_le_one_left (norm_nonneg u) (triangleWeight_le p).2.1 (a := ρ)]
  set X := Real.exp (-k * |p.2 + 2 * firstTime T|)
  have hvy : ‖v y‖ ≤ A * X := by
    refine (hK y hys).1.trans ?_
    refine (mul_le_mul_of_nonneg_right (le_abs_self K) (Real.exp_pos _).le).trans ?_
    rw [mul_assoc |K|, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (abs_nonneg K)
    have h' := abs_le.1 ((norm_snd_le (y - y')).trans (hyy.trans hη1))
    rw [Prod.snd_sub] at h'
    have := abs_sub_abs_le_abs_sub y'.2 y.2
    have : |y'.2 - y.2| ≤ 1 := abs_le.2 ⟨by linarith [h'.2], by linarith [h'.1]⟩
    show -k * |y.2| ≤ k + -k * |y'.2|
    nlinarith
  have hsplit : ρ • conj (1 + u) • v y - v y' =
      ((ρ : ℂ) * conj (1 + u) - 1) • v y + (v y - v y') := by
    rw [sub_smul, one_smul, ← smul_smul]
    funext i
    simp [Complex.real_smul]
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul]
  have hsub := norm_sub_le_of_decay hv.2.1 hk (fun x hx => (hK x hx).2) hys hys' (hyy.trans hη1)
  have hX : 0 ≤ X := (Real.exp_pos _).le
  calc ‖(ρ : ℂ) * conj (1 + u) - 1‖ * ‖v y‖ + ‖v y - v y'‖
      ≤ 2 * η * (A * X) + A * X * η :=
        add_le_add (mul_le_mul hfac hvy (norm_nonneg _) (by positivity))
          (hsub.trans (mul_le_mul_of_nonneg_left hyy (by positivity)))
    _ ≤ ε * X := by nlinarith [mul_le_mul_of_nonneg_right hηA hX]

/-- Off the deep first end both vectors are small with the neck, and integrably so. -/
theorem exists_norm_rotate_twice_vector_le_shallow {v : ℝ × ℝ → Fin d → ℂ} {k K : ℝ} (hk : 0 < k)
    (hK : ∀ x ∈ strip, ‖v x‖ ≤ K * Real.exp (-k * |x.2|)) (L : ℝ) :
    ∃ k' > 0, ∃ K' M : ℝ, ∀ T ≥ M, ∀ p ∈ triangleStrip, -L < p.2 →
      ‖(Real.smoothTransition (-1 - (cornerCoordinate (cornerCoord (cornerCoord p))).2) *
          triangleWeight p) •
          conj (1 + (halfPlanePoint (cornerCoordinate (cornerCoord (cornerCoord p))))⁻¹) •
            v (stripPointAtCorner T (cornerCoord (cornerCoord p)))‖ +
        ‖Real.smoothTransition (-p.2) • v (p.1, p.2 + 2 * firstTime T)‖ ≤
        Real.exp (-k * T) * (K' * Real.exp (-k' * endWeight p)) := by
  obtain ⟨kσ, hkσ, Kσ, hσ⟩ := exists_smoothTransition_le_endWeight
  obtain ⟨L', -, hnear⟩ := exists_le_of_cornerCoordinate_twice
  set lam := Real.log 2 / π with hlam
  set N := max L' (L + lam + 1) with hN
  -- the points with middle coordinates of times in a window form a compact piece of the triangle
  have hmaps : MapsTo (fun q => cornerCoord (cornerPoint q))
      (Icc (0 : ℝ) 1 ×ˢ Icc (-N) (-1)) triangleStrip := fun q hq =>
    mapsTo_cornerCoord (cornerPoint_mem ⟨hq.1, mem_univ _⟩ (by linarith [hq.2.2])).1
  have hcont : ContinuousOn (fun q => cornerCoord (cornerPoint q))
      (Icc (0 : ℝ) 1 ×ˢ Icc (-N) (-1)) :=
    FloerAnalysis.contDiffOn_cornerCoord.continuousOn.comp
      (contDiffOn_cornerPoint.continuousOn.mono fun q hq =>
        show q.2 < 0 by linarith [(mem_prod.1 hq).2.2])
      fun q hq => (cornerPoint_mem ⟨hq.1, mem_univ _⟩ (by linarith [hq.2.2])).1
  obtain ⟨D, hD⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (f := fun q => Real.exp (kσ * endWeight (cornerCoord (cornerPoint q))))
    (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul
      ((continuousOn_of_forall_continuousAt fun x hx =>
        (contDiffAt_endWeight hx).continuousAt).comp hcont hmaps)))
  set E := max |D| (Real.exp (kσ * (2 * |L| + 15)))
  refine ⟨kσ, hkσ, |K| * (2 * E + (|Kσ| + E)), max (max N (2 * |L| + lam)) 1,
    fun T hT p hp hpL => ?_⟩
  rw [ge_iff_le, max_le_iff, max_le_iff] at hT
  obtain ⟨⟨hTN, hTL⟩, hT1⟩ := hT
  set x := cornerCoord (cornerCoord p)
  set q := cornerCoordinate x
  have hEp : 0 ≤ E := (abs_nonneg D).trans (le_max_left _ _)
  have hout : ∀ {c : ℝ}, 0 ≤ c → c * Real.exp (kσ * endWeight p) ≤ E →
      c ≤ E * Real.exp (-kσ * endWeight p) := fun {c} _ h => by
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
    exact h
  have hdecay : ∀ {y : ℝ × ℝ}, y.1 ∈ Icc (0 : ℝ) 1 → T ≤ y.2 →
      ‖v y‖ ≤ |K| * Real.exp (-k * T) := fun {y} hy h =>
    (hK y ⟨hy, mem_univ _⟩).trans (mul_le_mul (le_abs_self K) (Real.exp_le_exp.2 (by
      nlinarith [le_abs_self y.2])) (Real.exp_pos _).le (abs_nonneg K))
  have h1 : ‖(Real.smoothTransition (-1 - q.2) * triangleWeight p) •
      conj (1 + (halfPlanePoint q)⁻¹) • v (stripPointAtCorner T x)‖ ≤
        Real.exp (-k * T) * (|K| * (2 * E) * Real.exp (-kσ * endWeight p)) := by
    rcases le_or_gt (-1) q.2 with h | h
    · rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 h), zero_mul, zero_smul, norm_zero]
      positivity
    have hxt : x ∈ triangleStrip := mapsTo_cornerCoord (mapsTo_cornerCoord hp)
    obtain ⟨ex, hqs⟩ := cornerPoint_of_lt_neg_one hxt h
    have hqN : -N ≤ q.2 := by
      by_contra hc
      rw [not_le] at hc
      have := hnear p hp (by linarith [le_max_left L' (L + lam + 1)])
      linarith [le_max_right L' (L + lam + 1)]
    have hp' : cornerCoord (cornerPoint q) = p := by
      rw [ex]
      exact cornerCoord_iterate_three hp
    have hE1 : 1 ≤ E * Real.exp (-kσ * endWeight p) := hout zero_le_one (by
      rw [one_mul, ← hp']
      exact ((le_abs_self _).trans (hD q ⟨hqs.1, hqN, h.le⟩)).trans
        ((le_abs_self D).trans (le_max_left _ _)))
    have hu : ‖(1 : ℂ) + (halfPlanePoint q)⁻¹‖ ≤ 2 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_one, norm_inv, ContactIndependence.norm_halfPlanePoint]
      linarith [inv_le_one_of_one_le₀ (Real.one_le_exp
        (show 0 ≤ -(π * q.2) by nlinarith [Real.pi_pos]))]
    have hv' := hdecay (y := stripPointAtCorner T x) hqs.1 (by
      show T ≤ q.2 + 2 * T
      linarith)
    rw [norm_smul, norm_smul, RCLike.norm_conj, Real.norm_of_nonneg (mul_nonneg
      (Real.smoothTransition.nonneg _) (triangleWeight_le p).2.2)]
    calc Real.smoothTransition (-1 - q.2) * triangleWeight p *
          (‖1 + (halfPlanePoint q)⁻¹‖ * ‖v (stripPointAtCorner T x)‖)
        ≤ 1 * (2 * (|K| * Real.exp (-k * T))) := by
          refine mul_le_mul (mul_le_one₀ (Real.smoothTransition.le_one _)
            (triangleWeight_le p).2.2 (triangleWeight_le p).2.1)
            (mul_le_mul hu hv' (norm_nonneg _) zero_le_two) (by positivity) zero_le_one
      _ ≤ (E * Real.exp (-kσ * endWeight p)) * (2 * (|K| * Real.exp (-k * T))) :=
          mul_le_mul_of_nonneg_right hE1 (by positivity)
      _ = _ := by ring
  have h2 : ‖Real.smoothTransition (-p.2) • v (p.1, p.2 + 2 * firstTime T)‖ ≤
      Real.exp (-k * T) * (|K| * (|Kσ| + E) * Real.exp (-kσ * endWeight p)) := by
    rw [norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    rcases le_or_gt 0 p.2 with h | h
    · rw [Real.smoothTransition.zero_of_nonpos (neg_nonpos.2 h), zero_mul]
      positivity
    have hv' := hdecay (y := (p.1, p.2 + 2 * firstTime T)) hp.1.1 (by
      show T ≤ p.2 + 2 * firstTime T
      have : 2 * firstTime T = 2 * T - lam := by rw [firstTime, hlam]; field_simp
      linarith [le_abs_self L])
    have hb : Real.smoothTransition (-p.2) ≤ (|Kσ| + E) * Real.exp (-kσ * endWeight p) := by
      rw [add_mul]
      rcases le_or_gt (-p.2) 6 with h6 | h6
      · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
        have := hσ p hp (-1) (by simpa using h6)
        simp at this
        refine this.trans ?_
        rw [neg_mul]
        exact mul_le_mul_of_nonneg_right (le_abs_self Kσ) (Real.exp_pos _).le
      · refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
        refine (Real.smoothTransition.le_one _).trans (hout zero_le_one ?_)
        rw [one_mul]
        refine (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hkσ.le)).trans (le_max_right _ _)
        have he := endWeight_le_of_time (x := p) (show 1 ≤ |p.2| by linarith [neg_le_abs p.2])
        rw [abs_of_neg h] at he
        linarith [le_abs_self L]
    exact (mul_le_mul hb hv' (norm_nonneg _) (by positivity)).trans_eq (by ring)
  exact (add_le_add h1 h2).trans_eq (by ring)

/-- Two right-hand sides that differ by little times a decaying function deep in the first end,
and by little times a fixed function elsewhere, have close classes. -/
theorem norm_scaled_sub_le {U V : Lp (Fin d → ℂ) 4 (puncturedMeasure ({0} : Finset ℝ))}
    {u u' : ℝ × ℝ → Fin d → ℂ}
    (hU : U =ᵐ[puncturedMeasure ({0} : Finset ℝ)] fun x => scaleRatio x • u x)
    (hV : V =ᵐ[puncturedMeasure ({0} : Finset ℝ)] fun x => scaleRatio x • u' x) {k ε c L τ : ℝ}
    {e : Lp ℝ 4 (puncturedMeasure (∅ : Finset ℝ))}
    (he : e =ᵐ[puncturedMeasure (∅ : Finset ℝ)] fun y => Real.exp (-k * |y.2|))
    (G : Lp ℝ 4 (puncturedMeasure ({0} : Finset ℝ))) (hε : 0 ≤ ε) (hc : 0 ≤ c) (hL : 7 ≤ L)
    (hdeep : ∀ p ∈ triangleStrip, p.2 ≤ -L →
      ‖u p - u' p‖ ≤ ε * Real.exp (-k * |p.2 - τ|))
    (hshallow : ∀ᵐ p ∂puncturedMeasure ({0} : Finset ℝ), -L < p.2 →
      scaleRatio p * ‖u p - u' p‖ ≤ c * ‖G p‖) :
    ‖U - V‖ ≤ 2 * ε * (10 * ‖e‖) + c * ‖G‖ := by
  have h₀ : IsShiftCut (∅ : Finset ℝ) {0} (sideCut (-1) 4 4 true) τ :=
    isShiftCut_empty (isCutoff_side (isCutoff_insCut 4 true) (-1) _) _ fun _ ht =>
      (side_eq_near le_rfl le_rfl ht).2.1
  refine (norm_le_of_ae_le_three (g₁ := shiftValue h₀ e) (g₂ := shiftValue h₀ e) (g₃ := G)
    (a := 2 * ε) (b := 0) (c := c) (by positivity) le_rfl hc ?_).trans ?_
  swap
  · rw [zero_mul, add_zero]
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) le_rfl
    refine (ContinuousLinearMap.le_of_opNorm_le _ (norm_shiftValue_le h₀) e).trans_eq ?_
    norm_num
  filter_upwards [Lp.coeFn_sub U V, hU, hV, coeFn_shiftValue_smul h₀ e, hshallow, ae_mem_openStrip,
    ae_moveTime he {0} τ] with x e₁ e₂ e₃ e₄ e₅ hx e₆
  have hx' := openStrip_subset_triangleStrip hx
  rw [zero_mul, add_zero, e₁, Pi.sub_apply, e₂, e₃, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (scaleRatio_pos hx').le]
  rcases le_or_gt x.2 (-L) with h | h
  · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    have hcut : sideCut (-1) 4 4 true x.2 = 1 := (side_of_gt le_rfl (by simp; linarith)).2.1
    have hun : Punctured.scaleRatio (∅ : Finset ℝ) {0} τ x = scale ({0} : Finset ℝ) x := by
      simp [Punctured.scaleRatio, unscale, puncturedDensity]
    rw [e₄, hun, hcut, one_smul, e₆, norm_smul, Real.norm_of_nonneg (scale_spec _ x).1.le,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    have hi := (inv_triangleWeight_sub_one_le (x := x)
      (show 1 ≤ |x.2| by linarith [neg_le_abs x.2])).1
    show _ ≤ 2 * ε * (scale ({0} : Finset ℝ) x * Real.exp (-k * |x.2 - τ|))
    calc scaleRatio x * _ ≤ (scale ({0} : Finset ℝ) x * 2) * (ε * Real.exp (-k * |x.2 - τ|)) := by
          refine mul_le_mul ?_ (hdeep x hx' h) (norm_nonneg _)
            (mul_nonneg (scale_spec _ x).1.le zero_le_two)
          rw [scaleRatio, div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left hi (scale_spec _ x).1.le
      _ = _ := by ring
  · exact (e₅ h).trans (le_add_of_nonneg_left (by positivity))

/-- **The vectors.**  For long necks the vectors of a border read at the middle corner are after
two turns close to the vectors moved to the first end. -/
theorem exists_norm_rotate_twice_cornerModelBorder_sub_le {f : StripBorder d}
    (hf : ∀ j, f.ψ j ∈ stripTargets d) {δ : ℝ} (hδ : 0 < δ) :
    ∃ L : ℝ, ∀ T ≥ L, ∀ j : Fin f.m,
      ‖(triangleSpaces d).tgt ⟨rotateTarget d (rotateTarget d ((cornerModelBorder f T).ψ j)),
          rotateTarget_mem (rotateTarget_mem (cornerModelBorder_ψ_mem hf T j))⟩ -
        (triangleSpaces d).tgt ⟨movedTarget (-1) (firstTime T) (f.ψ j),
          movedTarget_mem (hf j) (-1) (firstTime T)⟩‖ ≤ δ := by
  choose k hk K hK using fun j => exists_decay_one (hf j)
  refine eventually_atTop.1 (eventually_all.2 fun j => ?_)
  have he : MemLp (fun y : ℝ × ℝ => 1 * Real.exp (-k j * |y.2|)) 4
      (puncturedMeasure (∅ : Finset ℝ)) := by
    rw [puncturedMeasure_empty]
    exact TR.memLp_exp_decay (by norm_num) four_ne_top 1 (hk j)
  set e : Lp ℝ 4 (puncturedMeasure (∅ : Finset ℝ)) := he.toLp _
  set ε := δ / (4 * (10 * ‖e‖ + 1)) with hεdef
  have hε : 2 * ε * (10 * ‖e‖) ≤ δ / 2 := by
    rw [hεdef, show 2 * (δ / (4 * (10 * ‖e‖ + 1))) * (10 * ‖e‖) =
      δ / 2 * (10 * ‖e‖ / (10 * ‖e‖ + 1)) by field_simp; ring]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
  obtain ⟨L, hL7, hdeep⟩ := exists_norm_rotate_twice_vector_sub_le_deep (hf j) (hk j) (hK j)
    (show 0 < ε by positivity)
  obtain ⟨k', hk', K', M, hshal⟩ := exists_norm_rotate_twice_vector_le_shallow (hk j)
    (fun x hx => (hK j x hx).1) L
  obtain ⟨Ms, hMs⟩ := exists_scaleRatio_le
  have hG := memLp_exp_endWeight (p := 4) (by norm_num) four_ne_top hk' K'
  set G : Lp ℝ 4 (puncturedMeasure ({0} : Finset ℝ)) := hG.toLp _
  have hlim : Tendsto (fun T : ℝ => |Ms| * Real.exp (-k j * T) * ‖G‖) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
      (neg_neg_iff_pos.2 (hk j)))).const_mul |Ms|).mul_const ‖G‖
  filter_upwards [hlim.eventually_le_const (half_pos hδ), eventually_ge_atTop M] with T hT hTM
  have hae : ∀ g : triangleTargetSubmodule d,
      ((triangleSpaces d).tgt g : TriangleE d) =ᵐ[puncturedMeasure ({0} : Finset ℝ)]
        fun x => scaleRatio x • (g : ℝ × ℝ → Fin d → ℂ) x :=
    triangleTargetEmb_ae_eq four_ne_top
  refine (norm_scaled_sub_le (τ := -(2 * firstTime T)) (hae _) (hae _) (k := k j) (e := e)
    (he.coeFn_toLp.trans (Eventually.of_forall fun y => one_mul _)) G (ε := ε)
    (c := |Ms| * Real.exp (-k j * T)) (by positivity) (by positivity) hL7 (fun p hp h => ?_)
    ?_).trans (by linarith)
  · show ‖rotateTarget d (rotateTarget d ((cornerModelBorder f T).ψ j)) p -
      movedTarget (-1) (firstTime T) (f.ψ j) p‖ ≤ _
    rw [show rotateTarget d (rotateTarget d ((cornerModelBorder f T).ψ j)) p = _ from
      rotateTarget_twice_cornerModelBorder (f.ψ j) T hp]
    simpa [movedTarget, stripShift, sideShift, sub_neg_eq_add] using hdeep T p hp h
  · filter_upwards [hG.coeFn_toLp, ae_mem_openStrip] with p hGp hp h
    have hp' := openStrip_subset_triangleStrip hp
    have hb := hshal T hTM p hp' h
    show scaleRatio p * ‖rotateTarget d (rotateTarget d ((cornerModelBorder f T).ψ j)) p -
      movedTarget (-1) (firstTime T) (f.ψ j) p‖ ≤ _
    rw [hGp, show rotateTarget d (rotateTarget d ((cornerModelBorder f T).ψ j)) p = _ from
      rotateTarget_twice_cornerModelBorder (f.ψ j) T hp', mul_assoc]
    refine mul_le_mul ((hMs p hp').trans (le_abs_self Ms)) ((norm_sub_le _ _).trans ?_)
      (norm_nonneg _) (abs_nonneg _)
    refine le_trans ?_ (hb.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (Real.exp_pos _).le))
    simp [movedTarget, stripShift, sideShift]

/-- The equations of a border read at the middle corner after two turns evaluate at the images of
the points at the middle corner. -/
theorem rotate_twice_cornerModelBorder_apply (f : StripBorder d) (T : ℝ) (i : Fin f.n)
    {y : ℝ × ℝ} {ℓ : (Fin d → ℂ) →L[ℝ] ℝ} (hy : y ∈ strip)
    (h : (fun u => f.Q u i) = fun u => ℓ (u y)) (hT : y.2 < 2 * T) (ξ : ℝ × ℝ → Fin d → ℂ) :
    cornerCoord (cornerPoint (y.1, y.2 - 2 * T)) ∈ triangleStrip ∧
      (cornerModelBorder f T).Q ((rotateChange d).back ((rotateChange d).back ξ)) i =
        ℓ (ξ (cornerCoord (cornerPoint (y.1, y.2 - 2 * T)))) := by
  have hx := (cornerPoint_mem (q := (y.1, y.2 - 2 * T)) ⟨hy.1, mem_univ _⟩
    (show y.2 - 2 * T < 0 by linarith)).1
  refine ⟨mapsTo_cornerCoord hx, ?_⟩
  have hQ : ∀ η : ℝ × ℝ → Fin d → ℂ,
      (cornerModelBorder f T).Q η = f.Q fun q => η (cornerPoint (q.1, q.2 - 2 * T)) := fun _ => rfl
  have hback : ∀ η : ℝ × ℝ → Fin d → ℂ,
      (rotateChange d).back η = rotateSection d (rotateSection d η) := fun _ => rfl
  rw [hQ, hback, hback]
  rw [congrFun h _, rotateSection_apply _ hx, rotateSection_apply _ (mapsTo_cornerCoord hx),
    rotateSection_apply _ (mapsTo_cornerCoord (mapsTo_cornerCoord hx)),
    rotateSection_apply _ (mapsTo_cornerCoord (mapsTo_cornerCoord (mapsTo_cornerCoord hx))),
    cornerCoord_iterate_three hx]

/-- The equations of a border moved to a side evaluate at moved sections. -/
theorem sideBorder_Q (σ : ℤˣ) (f : StripBorder d) (T : ℝ) (u : ℝ × ℝ → Fin d → ℂ) (i : Fin f.n) :
    (sideBorder σ f T).Q u i = f.Q (stripShift (-sideShift σ T) u) i := by
  cases f
  rfl

/-- **The equations.**  For long necks the equations of a border read at the middle corner are
admitted after two turns and close to those moved to the first end. -/
theorem exists_abs_rotate_twice_cornerModelBorder_sub_le {f : StripBorder d}
    (hf : ∀ i, (fun u => f.Q u i) ∈ stripForms d) {δ : ℝ} (hδ : 0 < δ) :
    ∃ L : ℝ, ∀ T ≥ L, ∀ i : Fin f.n,
      (fun ξ => (cornerModelBorder f T).Q ((rotateChange d).back ((rotateChange d).back ξ)) i) ∈
          triangleForms d ∧
        ∀ w : TriangleW d,
          |(cornerModelBorder f T).Q ((rotateChange d).back ((rotateChange d).back
              (Punctured.rep w))) i -
            (sideBorder (-1) f (firstTime T)).Q (Punctured.rep w) i| ≤ δ * ‖w‖ := by
  suffices h : ∀ i : Fin f.n, ∀ᶠ T in atTop,
      (fun ξ => (cornerModelBorder f T).Q ((rotateChange d).back ((rotateChange d).back ξ)) i) ∈
          triangleForms d ∧
        ∀ w : TriangleW d,
          |(cornerModelBorder f T).Q ((rotateChange d).back ((rotateChange d).back
              (Punctured.rep w))) i -
            (sideBorder (-1) f (firstTime T)).Q (Punctured.rep w) i| ≤ δ * ‖w‖ from
    eventually_atTop.1 (eventually_all.2 h)
  intro i
  obtain ⟨y, ℓ, hy, hl⟩ := hf i
  obtain ⟨e, L₁, he, hΦ⟩ := exists_cornerCoord_corner
  obtain ⟨Kh, hKh0, hKh⟩ := exists_norm_triangleEval_sub_le (d := d) two_lt_four four_ne_top
  obtain ⟨η, hη, hsmall⟩ : ∃ η > 0, ∀ z : ℝ, 0 ≤ z → z ≤ η →
      ‖ℓ‖ * (Kh * z ^ (1 - 2 / (4 : ℝ≥0∞).toReal)) ≤ δ := by
    have hc : ContinuousAt (fun z : ℝ => ‖ℓ‖ * (Kh * z ^ (1 - 2 / (4 : ℝ≥0∞).toReal))) 0 :=
      continuousAt_const.mul (continuousAt_const.mul
        (Real.continuousAt_rpow_const _ _ (Or.inr (by norm_num))))
    obtain ⟨η, hη, hη'⟩ := Metric.continuousAt_iff.1 hc δ hδ
    refine ⟨η / 2, half_pos hη, fun z hz0 hz => ?_⟩
    have := hη' (x := z) (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hz0]; linarith)
    rw [Real.zero_rpow (by norm_num : (1 : ℝ) - 2 / (4 : ℝ≥0∞).toReal ≠ 0), mul_zero, mul_zero,
      Real.dist_eq, sub_zero] at this
    exact (le_abs_self _).trans this.le
  obtain ⟨L₂, hL₂⟩ := exists_forall_norm_le_of_endLimit he (lt_min hη one_pos)
  filter_upwards [eventually_ge_atTop (|y.2| + |L₁| + |L₂| + 3)] with T hT
  have hT' : y.2 < 2 * T := by
    linarith [le_abs_self y.2, abs_nonneg y.2, abs_nonneg L₁, abs_nonneg L₂]
  refine ⟨⟨_, ℓ, (rotate_twice_cornerModelBorder_apply f T i hy hl hT' 0).1, funext fun ξ =>
    (rotate_twice_cornerModelBorder_apply f T i hy hl hT' ξ).2⟩, fun w => ?_⟩
  set q : ℝ × ℝ := (y.1, y.2 - 2 * T) with hq
  have hqs : q ∈ strip := ⟨hy.1, mem_univ _⟩
  obtain ⟨hx, hR⟩ := hΦ q hqs (show L₁ ≤ -(y.2 - 2 * T) by
    linarith [le_abs_self y.2, abs_nonneg y.2, le_abs_self L₁, abs_nonneg L₂])
  have hn := hL₂ q hqs (by
    simp [hq]; linarith [le_abs_self y.2, abs_nonneg y.2, abs_nonneg L₁, le_abs_self L₂])
  set z₀ : ℝ × ℝ := q + (0, Real.log 2 / π) with hz₀
  have hside : (sideBorder (-1) f (firstTime T)).Q (Punctured.rep w) i =
      ℓ (Punctured.rep w z₀) := by
    rw [sideBorder_Q, congrFun hl _]
    simp only [stripShift, sideShift, firstTime, hz₀, hq]
    congr 1
    refine congrArg (Punctured.rep w) (Prod.ext (by simp) ?_)
    simp
    field_simp
    ring
  rw [(rotate_twice_cornerModelBorder_apply f T i hy hl hT' _).2, hside, ← map_sub,
    ← Real.norm_eq_abs]
  have hlam : Real.log 2 / π ≤ 1 := by
    rw [div_le_one Real.pi_pos]
    linarith [Real.log_le_sub_one_of_pos two_pos, Real.pi_gt_three]
  have hlam0 : 0 < Real.log 2 / π := by positivity
  have hz2 : z₀.2 ≤ -3 := by
    simp [hz₀, hq]
    linarith [le_abs_self y.2, neg_le_abs y.2, abs_nonneg L₁, abs_nonneg L₂]
  have hz1 : cornerCoord (cornerPoint q) = z₀ + e q := hR
  have he2 := abs_le.1 ((norm_snd_le _).trans (hn.trans (min_le_right _ _)))
  have h := hKh z₀ ⟨by simpa [hz₀, hq] using hy.1, mem_univ _⟩ (cornerCoord (cornerPoint q))
    (mapsTo_cornerCoord hx).1 (by linarith [neg_le_abs z₀.2]) (by
      rw [hz1, Prod.snd_add]
      linarith [neg_le_abs (z₀.2 + (e q).2), he2.2])
  rw [hz1, add_sub_cancel_left, ← hz1] at h
  refine (ℓ.le_opNorm _).trans ?_
  have h' := ContinuousLinearMap.le_of_opNorm_le _ h w
  rw [sub_apply, triangleEval_apply, triangleEval_apply] at h'
  refine (mul_le_mul_of_nonneg_left h' (norm_nonneg _)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hsmall _ (norm_nonneg _) (hn.trans (min_le_left _ _)))
    (norm_nonneg _)

end FarFloer.Signs

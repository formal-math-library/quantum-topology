/-
Maps spliced at the middle vertex, read in the coordinates of the corner.
-/
import Canon.FloerApplications.ContactIndependence.TriangleOperator
import Canon.Lemmas.FloerApplications.ContactIndependence.CornerPoint
import Canon.Lemmas.FloerApplications.Signs.Triangle.Coordinates.TriangleCoordinate
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gauge.Corner
import Canon.Lemmas.FloerAnalysis.TRI.TriangleSingleBreak
import Canon.Lemmas.FloerAnalysis.TRI.VertexCoordinates
import Canon.Lemmas.FloerAnalysis.TRI.VertexParity

/-!
# Maps spliced at the middle vertex

Deep in the third end of the triangle the coordinate of the corner is the coordinate that puts
the middle vertex on top, turned by a half turn and moved by `log 2 / π`.  A map spliced there at
the length `L` with the half turn of a disc is therefore, read at the corner, that disc moved
`L + log 2 / π` back: as the neck grows a point of the corner sees the disc at later times.  So a
form that falls along the disc moved in time is lower at the far end of a short piece of the neck
than at the near one.

## Main results

* `FarFloer.Signs.exists_cornerReading`: the change of coordinates.
* `FarFloer.Signs.exists_dist_cornerPoint_le`: spliced maps read at the corner.
* `FarFloer.Signs.exists_triangleCoordinate_lt_of_falls`: the comparison of the two ends.
-/

open Complex Set Filter Topology Metric FloerAnalysis
open HeegaardFloer (stripMap)
open FarFloer.ContactIndependence (halfPlanePoint cornerPoint)
open scoped Real

noncomputable section

namespace FarFloer.Signs

/-- **The corner with the middle vertex on top.**  Deep in the third end a point of the corner has
as coordinates at the middle vertex its abscissa turned and its time reversed, moved by
`log 2 / π`, up to an error tending to zero. -/
theorem exists_cornerReading {ε : ℝ} (hε : 0 < ε) :
    ∃ T > (0 : ℝ), ∀ q ∈ HeegaardFloer.strip, q.2 ≤ -T →
      cornerPoint q ∈ ContactIndependence.triangleStrip ∧
        ∃ (s : Icc (0 : ℝ) 1) (t : ℝ), |(s : ℝ) - (1 - q.1)| ≤ ε ∧
          |t + q.2 + Real.log 2 / π| ≤ ε ∧
          (vertexReading 1 s t : ℂ) =
            stripMap ((cornerPoint q).1 + (cornerPoint q).2 * I) := by
  set δ : ℂ → ℂ := fun x => Complex.log (1 - x) / (π * I) with hδ
  have hδc : ContinuousAt δ 0 :=
    ContinuousAt.div_const (ContinuousAt.clog (by fun_prop) (by simp [slitPlane])) _
  obtain ⟨r, hr, hrε⟩ := Metric.continuousAt_iff.1 hδc (min ε (1 / 2))
    (lt_min hε (by norm_num))
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1
    ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop Real.pi_pos)).eventually
        (eventually_lt_nhds (lt_min hr one_pos)))
  refine ⟨max T₁ 1, zero_lt_one.trans_le (le_max_right _ _), fun q hq hqT => ?_⟩
  have hq0 : q.2 < 0 := by linarith [le_max_right T₁ 1]
  refine ⟨(cornerPoint_mem hq hq0).1, ?_⟩
  set w := halfPlanePoint q with hw
  have hwn : ‖w‖ = Real.exp (-(π * q.2)) := by
    rw [hw, halfPlanePoint, norm_exp]
    simp
  have hw0 : w ≠ 0 := Complex.exp_ne_zero _
  have hsmall : ‖w⁻¹‖ < min r 1 := by
    rw [norm_inv, hwn, ← Real.exp_neg]
    refine lt_of_eq_of_lt ?_ (hT₁ (-q.2) (by linarith [le_max_left T₁ 1]))
    simp [Function.comp]
  have hδw : ‖δ w⁻¹‖ ≤ min ε (1 / 2) := by
    have h := (hrε (by rw [dist_zero_right]; exact hsmall.trans_le (min_le_left _ _))).le
    rwa [show δ 0 = 0 by simp [hδ], dist_zero_right] at h
  have h1w : 1 - w⁻¹ ≠ 0 := fun h => by
    have := hsmall.trans_le (min_le_right r 1)
    rw [← sub_eq_zero.1 h, norm_one] at this
    exact lt_irrefl _ this
  have hw1 : 1 - w ≠ 0 := fun h => h1w (by rw [← sub_eq_zero.1 h]; simp)
  have hwp : w + 1 ≠ 0 := ContactIndependence.add_one_ne_zero hq0
  have hπI : (π : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero
  set z : ℂ := 1 - (q.1 + q.2 * I) - (Real.log 2 / π : ℝ) * I - δ w⁻¹ with hz
  have hE : cexp (π * I * z) = 2 / (1 - w) := by
    have hsplit : (π : ℂ) * I * z =
        π * I + -(I * π * (q.1 + I * q.2)) + ((Real.log 2 : ℝ) : ℂ) +
          -Complex.log (1 - w⁻¹) := by
      rw [hz]
      simp only [hδ]
      push_cast
      field_simp
      linear_combination (-(Real.log 2 : ℂ)) * I_mul_I
    rw [hsplit, Complex.exp_add, Complex.exp_add, Complex.exp_add, exp_pi_mul_I, Complex.exp_neg,
      Complex.exp_neg, exp_log h1w, ← ofReal_exp, Real.exp_log two_pos]
    change -1 * w⁻¹ * ((2 : ℝ) : ℂ) * (1 - w⁻¹)⁻¹ = _
    have hw1' : w - 1 ≠ 0 := fun h => hw1 (by linear_combination -h)
    rw [show (1 : ℂ) - w⁻¹ = (w - 1) / w by field_simp, inv_div, ofReal_ofNat]
    field_simp
    ring
  have hzre : z.re = 1 - q.1 - (δ w⁻¹).re := by simp [hz, log_im]
  have hzim : z.im = -q.2 - Real.log 2 / π - (δ w⁻¹).im := by simp [hz, log_re]
  have hre := (abs_re_le_norm _).trans hδw
  have him := (abs_im_le_norm _).trans hδw
  have hmem : z.re ∈ Icc (0 : ℝ) 1 := by
    refine re_mem_of_im_exp_nonneg ?_ ?_ ?_
    · rw [hE, div_im, show (2 : ℂ).im = 0 from rfl, zero_mul, zero_div, zero_sub, sub_im, one_im,
        zero_sub, mul_neg, neg_div, neg_neg]
      exact div_nonneg (mul_nonneg (by norm_num) (halfPlanePoint_im_nonneg hq)) (normSq_nonneg _)
    all_goals
      have := (abs_le.1 (hre.trans (min_le_right _ _)))
      rw [hzre]
      linarith [this.1, this.2, hq.1.1, hq.1.2]
  refine ⟨⟨z.re, hmem⟩, z.im, ?_, ?_, ?_⟩
  · show |z.re - (1 - q.1)| ≤ ε
    rw [hzre, show 1 - q.1 - (δ w⁻¹).re - (1 - q.1) = -(δ w⁻¹).re by ring, abs_neg]
    exact hre.trans (min_le_left _ _)
  · rw [hzim, show -q.2 - Real.log 2 / π - (δ w⁻¹).im + q.2 + Real.log 2 / π = -(δ w⁻¹).im by
      ring, abs_neg]
    exact him.trans (min_le_left _ _)
  · change vertexShiftFun (stripMap ((z.re : ℝ) + z.im * I)) = _
    rw [re_add_im]
    have hEI : cexp (π * I * z) + I ≠ 0 := HeegaardFloer.exp_pi_I_mul_add_I_ne_zero hmem.1 hmem.2
    have hE1 : (1 : ℂ) - cexp (π * I * z) ≠ 0 := by
      rw [hE, sub_ne_zero, ne_eq, eq_div_iff hw1, one_mul]
      exact fun h => hwp (by linear_combination -h)
    have hn : ‖stripMap z‖ ≤ 1 := HeegaardFloer.norm_stripMap_le hmem.1 hmem.2
    rw [stripMap, vertexShiftFun_exp hEI hE1 hn, hE, stripMap]
    have hF : 1 / (1 - 2 / (1 - w)) = halfPlanePoint (cornerPoint q) := by
      rw [ContactIndependence.halfPlanePoint_cornerPoint hq0, ← hw]
      rw [show 1 - 2 / (1 - w) = (w + 1) / (w - 1) by
        rw [eq_div_iff fun h => hw1 (by linear_combination -h)]
        field_simp
        ring, one_div_div]
    have harg : (π : ℂ) * I * ((cornerPoint q).1 + (cornerPoint q).2 * I) =
        I * π * ((cornerPoint q).1 + I * (cornerPoint q).2) := by ring
    rw [hF, halfPlanePoint, harg]

variable {X : Type*} [MetricSpace X]

/-- A map of the disc is uniformly continuous in the coordinates of the strip. -/
theorem exists_forall_dist_stripPointIn_le (w : C(closedBall (0 : ℂ) 1, X)) {η : ℝ}
    (hη : 0 < η) : ∃ e > 0, ∀ (s s' : Icc (0 : ℝ) 1) (t t' : ℝ), |(s : ℝ) - s'| ≤ e →
      |t - t'| ≤ e → dist (w (GLUB.stripPointIn s t)) (w (GLUB.stripPointIn s' t')) ≤ η := by
  obtain ⟨R, hR⟩ := (hasLimits_stripPointIn w).atBot (η / 2) (half_pos hη)
  obtain ⟨R', hR'⟩ := (hasLimits_stripPointIn w).atTop (η / 2) (half_pos hη)
  have hK : IsCompact ((univ : Set (Icc (0 : ℝ) 1)) ×ˢ Icc (R - 2) (R' + 2)) :=
    isCompact_univ.prod isCompact_Icc
  obtain ⟨e, he, heq⟩ := Metric.uniformContinuousOn_iff_le.1
    (hK.uniformContinuousOn_of_continuous
      (w.continuous.comp GLUB.continuous_stripPointIn).continuousOn) η hη
  refine ⟨min e 1, lt_min he one_pos, fun s s' t t' hs ht => ?_⟩
  obtain ⟨hl, hu⟩ := abs_le.1 (ht.trans (min_le_right e 1))
  by_cases h : t ∈ Icc (R - 1) (R' + 1)
  · refine heq (s, t) ⟨mem_univ _, by linarith [h.1], by linarith [h.2]⟩ (s', t')
      ⟨mem_univ _, by linarith [h.1], by linarith [h.2]⟩ ?_
    rw [Prod.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_le (hs.trans (min_le_left _ _)) (ht.trans (min_le_left _ _))
  · obtain ⟨p, hp, hp'⟩ : ∃ p, dist (w (GLUB.stripPointIn s t)) p < η / 2 ∧
        dist (w (GLUB.stripPointIn s' t')) p < η / 2 := by
      rw [mem_Icc, not_and_or, not_le, not_le] at h
      rcases h with h | h
      · exact ⟨_, hR s t (by linarith), hR s' t' (by linarith)⟩
      · exact ⟨_, hR' s t (by linarith), hR' s' t' (by linarith)⟩
    linarith [dist_triangle_right (w (GLUB.stripPointIn s t)) (w (GLUB.stripPointIn s' t')) p]

variable {U w : C(closedBall (0 : ℂ) 1, X)}

variable (U w) in
/-- **Spliced maps at the corner.**  A map spliced at the middle vertex at the length `L` with the
half turn of `w` is, deep in the third end, near `w` moved `L + log 2 / π` back in time. -/
theorem exists_dist_cornerPoint_le {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∃ T₁ : ℝ, ∀ L > T₁, ∀ u : C(closedBall (0 : ℂ) 1, X),
      GLUB.IsSplicedAt (fun s t => U (vertexReading 1 s t))
        (fun s t => Duality.halfTurn w (GLUB.stripPointIn s t)) ε 0 L
        (fun s t => u (vertexReading 1 s t)) →
      ∀ q ∈ HeegaardFloer.strip, q.2 ≤ -(L / 2 + 2) →
        dist (stripForm u (cornerPoint q))
          (stripForm w (q.1, q.2 + (L + Real.log 2 / π))) ≤ η := by
  obtain ⟨e, he, hw⟩ := exists_forall_dist_stripPointIn_le w (half_pos hη)
  obtain ⟨T, hT, hread⟩ := exists_cornerReading (lt_min he one_pos)
  refine ⟨η / 2, half_pos hη, 2 * T, fun L hL u hu q hq hqL => ?_⟩
  obtain ⟨-, s, t, hs, ht, hst⟩ := hread q hq (by linarith)
  obtain ⟨ht₁, ht₂⟩ := abs_le.1 (ht.trans (min_le_right e 1))
  have hlog : Real.log 2 / π ≤ 1 / 2 := by
    rw [div_le_iff₀ Real.pi_pos]
    linarith [Real.log_two_lt_d9, Real.pi_gt_three]
  have hside : ¬ t ≤ (0 + L) / 2 := by linarith
  have hd := hu.2 s t
  simp only [GLUB.splice, if_neg hside, halfTurn_stripPointIn] at hd
  have hform : stripForm u (cornerPoint q) = u (vertexReading 1 s t) := by
    rw [stripForm, ← hst]
    exact StripDisc.diskExtension_apply (vertexReading 1 s t).2
  have hwq : stripForm w (q.1, q.2 + (L + Real.log 2 / π)) =
      w (GLUB.stripPointIn (⟨q.1, hq.1⟩ : Icc (0 : ℝ) 1) (q.2 + (L + Real.log 2 / π))) :=
    (GLUB.apply_stripPointIn w (⟨q.1, hq.1⟩ : Icc (0 : ℝ) 1) _).symm
  rw [hform, hwq]
  refine (dist_triangle _ _ _).trans ((add_le_add hd (hw _ _ _ _ ?_ ?_)).trans (by linarith))
  · rw [unitInterval.coe_symm_eq, show 1 - (s : ℝ) - q.1 = -((s : ℝ) - (1 - q.1)) by ring,
      abs_neg]
    exact hs.trans (min_le_left _ _)
  · rw [show -(t - L) - (q.2 + (L + Real.log 2 / π)) = -(t + q.2 + Real.log 2 / π) by ring,
      abs_neg]
    exact ht.trans (min_le_left _ _)

variable {d : ℕ} [ChartedSpace (Fin d → ℂ) X] {Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ}
  {W₂ : Set ((ℝ × ℝ) × X)} {p : ℝ × ℝ} {ℓ : (Fin d → ℂ) →L[ℝ] ℝ} {c : ℝ}

omit [ChartedSpace (Fin d → ℂ) X] in
variable (U) in
/-- **The two ends of a short piece of the neck.**  Where a form falls along the disc moved in
time, read in its chart family at a point, its value at that point moved to the corner is lower at
a map spliced at the far end of a short piece of the neck than at one spliced at the near end. -/
theorem exists_triangleCoordinate_lt_of_falls (hW : IsOpen W₂) (hΨ : ContinuousOn Ψ₂ W₂)
    (hp : p ∈ HeegaardFloer.strip) (hpW : (p, stripForm w p) ∈ W₂)
    (hder : HasDerivAt (fun h => ℓ (Ψ₂ (p, stripForm w (p.1, p.2 + h)))) c 0) (hc : c < 0) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioc 0 δ₀, ∃ ε > 0, ∃ T₁ : ℝ, ∀ L₀ > T₁,
      cornerPoint (p.1, p.2 - (L₀ + Real.log 2 / π)) ∈ ContactIndependence.triangleStrip ∧
      ∀ Ψ : (ℝ × ℝ) × X → Fin d → ℂ,
        (∀ x, (p, x) ∈ W₂ →
          Ψ (cornerPoint (p.1, p.2 - (L₀ + Real.log 2 / π)), x) = Ψ₂ (p, x)) →
        ∀ a b : C(closedBall (0 : ℂ) 1, X),
          GLUB.IsSplicedAt (fun s t => U (vertexReading 1 s t))
            (fun s t => Duality.halfTurn w (GLUB.stripPointIn s t)) ε 0 L₀
            (fun s t => a (vertexReading 1 s t)) →
          GLUB.IsSplicedAt (fun s t => U (vertexReading 1 s t))
            (fun s t => Duality.halfTurn w (GLUB.stripPointIn s t)) ε 0 (L₀ + δ)
            (fun s t => b (vertexReading 1 s t)) →
          triangleCoordinate Ψ (cornerPoint (p.1, p.2 - (L₀ + Real.log 2 / π))) ℓ b <
            triangleCoordinate Ψ (cornerPoint (p.1, p.2 - (L₀ + Real.log 2 / π))) ℓ a := by
  obtain ⟨g, hgdef⟩ : ∃ g : ℝ → X, ∀ h, g h = stripForm w (p.1, p.2 + h) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : Icc (0 : ℝ) 1, (s₀ : ℝ) = p.1 := ⟨⟨p.1, hp.1⟩, rfl⟩
  have hg : Continuous g := by
    have e : g = fun h => w (GLUB.stripPointIn s₀ (p.2 + h)) := funext fun h => by
      rw [hgdef, GLUB.apply_stripPointIn, hs₀]
    have hc₁ : Continuous fun h : ℝ => ((s₀, p.2 + h) : Icc (0 : ℝ) 1 × ℝ) :=
      continuous_const.prodMk (continuous_const.add continuous_id)
    have hc₂ := GLUB.continuous_stripPointIn.comp hc₁
    rw [e]
    exact w.continuous.comp hc₂
  have hg0 : g 0 = stripForm w p := by simp [hgdef]
  have hpre : IsOpen {x | (p, x) ∈ W₂} := hW.preimage (Continuous.prodMk_right p)
  have hin : ∀ᶠ h in 𝓝 (0 : ℝ), (p, g h) ∈ W₂ :=
    hg.continuousAt.preimage_mem_nhds (hpre.mem_nhds (by rw [hg0]; exact hpW))
  have hder' : HasDerivAt (fun h => ℓ (Ψ₂ (p, g h))) c 0 := by simpa only [hgdef] using hder
  have hslope : ∀ᶠ h in 𝓝[>] (0 : ℝ), slope (fun h => ℓ (Ψ₂ (p, g h))) 0 h < 0 :=
    ((hasDerivAt_iff_tendsto_slope.1 hder').mono_left
      (nhdsWithin_mono _ fun x (hx : (0 : ℝ) < x) => ne_of_gt hx)).eventually (Iio_mem_nhds hc)
  have hlow : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      ℓ (Ψ₂ (p, g h)) < ℓ (Ψ₂ (p, g 0)) ∧ (p, g h) ∈ W₂ := by
    filter_upwards [hslope, self_mem_nhdsWithin, hin.filter_mono nhdsWithin_le_nhds]
      with h hh hh0 hhW
    have hh0' : (0 : ℝ) < h := hh0
    rw [slope_def_field, sub_zero, div_lt_iff₀ hh0', zero_mul, sub_neg] at hh
    exact ⟨hh, hhW⟩
  obtain ⟨δ₀, hδ₀, hδs⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hlow
  refine ⟨δ₀, hδ₀, fun δ hδ => ?_⟩
  obtain ⟨hlt, hδW⟩ := hδs hδ
  set m := (ℓ (Ψ₂ (p, g 0)) - ℓ (Ψ₂ (p, g δ))) / 3 with hm
  have hm0 : 0 < m := by linarith
  have hcont : ∀ x, (p, x) ∈ W₂ → ∀ᶠ y in 𝓝 x, |ℓ (Ψ₂ (p, y)) - ℓ (Ψ₂ (p, x))| < m ∧
      (p, y) ∈ W₂ := fun x hx => by
    have h1 : ContinuousAt (fun y => ℓ (Ψ₂ (p, y))) x :=
      ℓ.continuous.continuousAt.comp ((hΨ.continuousAt (hW.mem_nhds hx)).comp
        (Continuous.prodMk_right p).continuousAt)
    exact (Metric.tendsto_nhds.1 h1 m hm0).and (hpre.mem_nhds hx)
  obtain ⟨η₀, hη₀, hball₀⟩ := Metric.eventually_nhds_iff.1
    (hcont (g 0) (by rw [hg0]; exact hpW))
  obtain ⟨η₁, hη₁, hball₁⟩ := Metric.eventually_nhds_iff.1 (hcont (g δ) hδW)
  obtain ⟨ε, hε, T, hT⟩ := exists_dist_cornerPoint_le U w
    (half_pos (lt_min hη₀ hη₁))
  obtain ⟨Tc, -, hTc⟩ := exists_cornerReading one_pos
  refine ⟨ε, hε, max T (2 * |p.2| + |Tc| + 2 * δ + 8), fun L₀ hL => ?_⟩
  obtain ⟨hLT, hLp⟩ := max_lt_iff.1 hL
  have hp0 := le_abs_self p.2
  have hp1 := neg_abs_le p.2
  have hTc0 := abs_nonneg Tc
  have hδ0 : 0 < δ := hδ.1
  have hlog : 0 ≤ Real.log 2 / π := div_nonneg (Real.log_nonneg one_le_two) Real.pi_pos.le
  have hq : ((p.1, p.2 - (L₀ + Real.log 2 / π)) : ℝ × ℝ) ∈ HeegaardFloer.strip :=
    ⟨hp.1, mem_univ _⟩
  refine ⟨(hTc _ hq (show p.2 - (L₀ + Real.log 2 / π) ≤ -Tc by
    linarith [le_abs_self Tc, abs_nonneg p.2])).1, fun Ψ hΨeq a b ha hb => ?_⟩
  have hda := hT L₀ hLT a ha _ hq (show p.2 - (L₀ + Real.log 2 / π) ≤ -(L₀ / 2 + 2) by
    linarith [abs_nonneg p.2])
  have hdb := hT (L₀ + δ) (by linarith) b hb _ hq
    (show p.2 - (L₀ + Real.log 2 / π) ≤ -((L₀ + δ) / 2 + 2) by
      linarith [abs_nonneg p.2])
  rw [show ((p.1, p.2 - (L₀ + Real.log 2 / π) + (L₀ + Real.log 2 / π)) : ℝ × ℝ) = p from
    Prod.ext rfl (by simp)] at hda
  rw [show p.2 - (L₀ + Real.log 2 / π) + (L₀ + δ + Real.log 2 / π) = p.2 + δ by ring] at hdb
  obtain ⟨ha', haW⟩ := hball₀ (y := stripForm a (cornerPoint (p.1, p.2 - (L₀ + Real.log 2 / π))))
    (by rw [hg0]; linarith [hda, min_le_left η₀ η₁])
  obtain ⟨hb', hbW⟩ := hball₁ (y := stripForm b (cornerPoint (p.1, p.2 - (L₀ + Real.log 2 / π))))
    (by rw [hgdef]; linarith [hdb, min_le_right η₀ η₁])
  simp only [triangleCoordinate, hΨeq _ haW, hΨeq _ hbW]
  linarith [(abs_lt.1 ha').1, (abs_lt.1 hb').2]

end FarFloer.Signs

end

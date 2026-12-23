/-
Curves for structures with a slope in the cotangent bundle of three-space.
-/
import Canon.Lemmas.BareCurves.NearbyTimes
import Canon.Lemmas.BareCurves.Path.PhaseBall
import Canon.Lemmas.BareCurves.Path.Slope

/-!
# Structures with a slope

Where an almost complex structure of the cotangent bundle of three-space is `∂_x ↦ -f ∂_y`, a curve
has a definite area in the part where `x` changes by `δ` and `y` changes by `δ f`.

## Main results

* `BareCurves.IsSlopeFamily.exists_forall_density_nonneg`: the density of the area.
* `BareCurves.exists_forall_mul_le_area`: the area near a point.
-/

open Filter KnotContact Manifold Metric Set SkeinCount
open FurtherProofs.OoguriVafa (partialDeriv)
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace BareCurves

section Slope

variable {f : ℝ}

/-- The scaled lengths, for a slope near `t²`. -/
theorem sq_norm_phaseScale_apply_le {t : ℝ} (hf : 0 < f) (ht : 0 < t) (h1 : t ^ 2 ≤ 2 * f)
    (h2 : f ≤ 2 * t ^ 2) (v : Phase) :
    ‖phaseScale t v‖ ^ 2 ≤ 2 * phaseForm ![v, slopeStructure f v] := by
  have h5 : (t ^ 2)⁻¹ ≤ 2 * f⁻¹ := by
    rw [← div_eq_mul_inv, inv_le_comm₀ (by positivity) (by positivity), inv_div]
    linarith
  have h6 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖v.1‖)
  have h7 := mul_le_mul_of_nonneg_right h5 (sq_nonneg ‖v.2‖)
  have h8 : 0 ≤ f * ‖v.1‖ ^ 2 := by positivity
  have h9 : 0 ≤ f⁻¹ * ‖v.2‖ ^ 2 := by positivity
  rw [phaseForm_apply_slopeStructure]
  rcases max_cases ‖t • v.1‖ ‖t⁻¹ • v.2‖ with h | h
  · refine (congrArg (· ^ 2) h.1).trans_le ?_
    show ‖t • v.1‖ ^ 2 ≤ _
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    linarith
  · refine (congrArg (· ^ 2) h.1).trans_le ?_
    show ‖t⁻¹ • v.2‖ ^ 2 ≤ _
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow]
    linarith

variable {L : Set Phase} {u : BareMap L} {J : EndoField Phase Phase}
  {J' : u.carrier → EndoField Phase Phase} {p : u.carrier} {t ε : ℝ}

/-- The density of the area of a curve in the cotangent bundle. -/
theorem areaDensity_phase (u : BareMap L) (p : u.carrier) : areaDensity phase u p =
    phaseForm ![partialDeriv u.toFun 1 p, partialDeriv u.toFun 0 p] :=
  congrArg phaseForm (funext fun i => by fin_cases i <;> rfl)

/-- The energy of a curve for a structure near one with a slope, at the scale of this slope. -/
theorem sq_norm_phaseScale_le (hf : 0 < f) (ht : 0 < t) (h1 : t ^ 2 ≤ 2 * f) (h2 : f ≤ 2 * t ^ 2)
    (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 2) (hJ : J (u.toFun p) = slopeStructure f)
    (hw : IsWithin phase J ε (u.toFun p) (J' p (u.toFun p)) (J (u.toFun p)))
    (hu : u.IsHolomorphic J') : 0 ≤ areaDensity phase u p ∧
      ‖phaseScale t (partialDeriv u.toFun 0 p)‖ ^ 2 +
        ‖phaseScale t (partialDeriv u.toFun 1 p)‖ ^ 2 ≤ 20 * areaDensity phase u p := by
  have h3 : partialDeriv u.toFun 0 p = J' p (u.toFun p) (partialDeriv (V := Phase) u.toFun 1 p) :=
    hu.2 p
  have h4 (v) : 0 ≤ phaseForm ![v, slopeStructure f v] := by
    rw [phaseForm_apply_slopeStructure]
    positivity
  rw [areaDensity_phase, h3]
  refine (sq_norm_add_sq_norm_le (A := slopeStructure f) (M := 1) (N := 2) (ε := ε)
    (slopeStructure_slopeStructure hf.ne') (fun v w => ?_)
    (sq_norm_phaseScale_apply_le hf ht h1 h2) two_pos.le zero_le_one hε
    (by linarith) (by linarith) h4 ?_).imp_right fun h => by
      rwa [show (10 : ℝ) * 2 = 20 by norm_num] at h
  · rw [one_mul]
    exact abs_apply_two_le_of_invariant (slopeStructure_slopeStructure hf.ne')
      (phaseForm_slopeStructure hf.ne') h4 v w
  · have h5 := hw (partialDeriv (V := Phase) u.toFun 1 p)
    rw [hJ] at h5
    exact h5

/-- **A definite area near a point** of the cotangent bundle, for structures near one with a slope:
the function `G` gives a primitive of the form that vanishes on `L`. -/
theorem exists_forall_mul_sq_le_slope {C : ℝ} (hC : 0 < C) : ∃ c > 0, ∀ (L : Set Phase)
    (u : BareMap L) (J : EndoField Phase Phase) (J' : u.carrier → EndoField Phase Phase)
    (f G : Phase → ℝ) (t r : ℝ) (p : u.carrier), 0 < t → 0 < r → u.IsHolomorphic J' →
    (∀ q, 0 ≤ areaDensity phase u q) →
    (∀ q, IsWithin phase J (1 / 2) (u.toFun q) (J' q (u.toFun q)) (J (u.toFun q))) →
    (∀ x, ‖phaseScale t (x - u.toFun p)‖ < 2 * r →
      J x = slopeStructure (f x) ∧ t ^ 2 ≤ 2 * f x ∧ f x ≤ 2 * t ^ 2) → ContDiff ℝ ∞ G →
    (∀ x, ‖phaseScale t (x - u.toFun p)‖ < 2 * r → ∀ v w,
      |fderiv ℝ (fderiv ℝ G) x v w| ≤ C * ‖phaseScale t v‖ * ‖phaseScale t w‖) →
    (∀ x ∈ L, ‖phaseScale t (x - u.toFun p)‖ < 2 * r → ∀ v, fderiv ℝ G x v = ⟪x.1, v.2⟫) →
      c * r ^ 2 ≤ area u phase := by
  obtain ⟨c, hc, h⟩ := exists_forall_mul_sq_le_phase Phase Phase (C := max C 20)
    (lt_max_of_lt_left hC)
  refine ⟨c, hc, fun L u J J' f G t r p ht hr hu hσ hJ hf hG hG2 hL => ?_⟩
  have hcont : Continuous fun x => ‖phaseScale t (x - u.toFun p)‖ := by fun_prop
  refine h phase L u {x | ‖phaseScale t (x - u.toFun p)‖ < 2 * r} id G t r p ht hr
    (isOpen_lt hcont continuous_const) (by simpa using hr) contMDiff_id.contMDiffOn
    (injOn_id _) (fun x hx => hx) ?_ hu.1 hσ (fun q hq v w hv hw => ?_) hG
    (fun x hx v w => (hG2 x hx v w).trans ?_) fun x hx hxL => hL x hxL hx
  · convert isClosed_le hcont (continuous_const (y := r)) using 1
    ext x
    exact ⟨fun hx => hx.2, fun hx => ⟨(show _ ≤ r from hx).trans_lt (by linarith), hx⟩⟩
  · obtain ⟨h1, h2, h3⟩ := hf _ hq
    have h4 : 0 < f (u.toFun q) := by linarith [pow_pos ht 2]
    obtain ⟨h5, h6⟩ := sq_norm_phaseScale_le h4 ht h2 h3 (by norm_num) le_rfl h1 (hJ q) hu
    rw [areaDensity_phase] at h5 h6
    rw [areaDensity_phase, hv, hw]
    refine ⟨h6.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) h5), ?_⟩
    exact le_mul_of_one_le_left h5 (le_max_of_le_right (by norm_num))
  · gcongr
    exact le_max_left _ _

end Slope

/-- A smooth family of structures on a vector space is continuous. -/
theorem IsSmoothFamily.continuousAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J : ℝ → EndoField E E} {t : ℝ} (hJ : IsSmoothFamily J t) (x : E) :
    ContinuousAt (fun q : ℝ × E => (show E →L[ℝ] E from J q.1 q.2)) (t, x) := by
  obtain ⟨O, hO, -, h⟩ := hJ
  have h1 := ((continuousAt_hom_bundle _ _).1
    ((h.contMDiffAt (prod_mem_nhds hO univ_mem)).continuousAt (x := (t, x)))).2
  have h2 := inTangentCoordinates_model_space (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) (Prod.snd : ℝ × E → E)
    Prod.snd (fun q => (show E →L[ℝ] E from J q.1 q.2)) (t, x)
  rw [← h2]
  exact h1

variable {J : ℝ → EndoField Phase Phase} {f : ℝ → Phase → ℝ} {r R m κ : ℝ}

/-- Curves for structures near those of a family with slopes have a density that is not negative. -/
theorem IsSlopeFamily.exists_forall_density_nonneg (hJ : IsSlopeFamily J f r R m κ) (hm : 0 < m) :
    ∃ ε > 0, ε ≤ 1 / 2 ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ (L : Set Phase) (u : BareMap L)
      (J' : u.carrier → EndoField Phase Phase),
      (∀ p, IsWithin phase (J t) ε (u.toFun p) (J' p (u.toFun p)) (J t (u.toFun p))) →
      u.IsHolomorphic J' → ∀ p, 0 ≤ areaDensity phase u p := by
  have h0 (t x v) : 0 ≤ phaseForm ![v, (J t x : Phase →L[ℝ] Phase) v] :=
    apply_nonneg_of_isTamed phase (hJ.isTamed t) x v
  have h1 (t x v) : (J t x : Phase →L[ℝ] Phase) (J t x v) = -v :=
    DFunLike.congr_fun ((hJ.isSmoothFamily t).isAlmostComplexStructure.comp_self x) v
  obtain ⟨M, hM, h2⟩ : ∃ M, 0 ≤ M ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ x v w, |phaseForm ![v, w]| ≤
      M * √(phaseForm ![v, (J t x : Phase →L[ℝ] Phase) v]) *
        √(phaseForm ![w, (J t x : Phase →L[ℝ] Phase) w]) := by
    obtain ⟨c, hc, hcK⟩ : ∃ c > 0, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ (closedBall (0 : Space) r ×ˢ
        closedBall (0 : Space) R), ∀ v, c * ‖v‖ ^ 2 ≤
          phaseForm ![v, (J q.1 q.2 : Phase →L[ℝ] Phase) v] := by
      refine (isCompact_Icc.prod ((isCompact_closedBall _ _).prod
        (isCompact_closedBall _ _))).induction_on (p := fun S => ∃ c > 0, ∀ q ∈ S, ∀ v,
          c * ‖v‖ ^ 2 ≤ phaseForm ![v, (J q.1 q.2 : Phase →L[ℝ] Phase) v]) ⟨1, one_pos, by simp⟩
            (fun S S' h ⟨c, hc, h'⟩ => ⟨c, hc, fun q hq => h' q (h hq)⟩) ?_ fun q _ => ?_
      · rintro S S' ⟨c, hc, h⟩ ⟨c', hc', h'⟩
        refine ⟨min c c', lt_min hc hc', fun q hq v => ?_⟩
        obtain hq | hq := hq
        · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans (h q hq v)
        · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans (h' q hq v)
      · obtain ⟨c, hc, _, -, h⟩ := exists_eventually_mul_sq_le (continuousAt_const (y := phaseForm))
          ((hJ.isSmoothFamily q.1).continuousAt q.2) fun v hv => hJ.isTamed q.1 q.2 v hv
        exact ⟨_, mem_nhdsWithin_of_mem_nhds h, c, hc, fun q hq v => (hq v).1⟩
    refine ⟨max 1 (‖phaseForm‖ / c), by positivity, fun t ht x v w => ?_⟩
    by_cases hx : r ≤ ‖x.1‖ ∨ R ≤ ‖x.2‖
    · have h2 := hJ.apply_eq t x hx
      have h3 : f t x ≠ 0 := (hm.trans_le (hJ.le_apply t x)).ne'
      refine (abs_apply_two_le_of_invariant (h1 t x) (fun v w => ?_) (h0 t x) v w).trans ?_
      · rw [h2]
        exact phaseForm_slopeStructure h3 v w
      · rw [mul_assoc]
        exact le_mul_of_one_le_left (by positivity) (le_max_left _ _)
    · push Not at hx
      have h2 (v : Phase) : ‖v‖ ≤ √(1 / c) * √(phaseForm ![v, (J t x : Phase →L[ℝ] Phase) v]) := by
        rw [← Real.sqrt_mul (by positivity)]
        refine Real.le_sqrt_of_sq_le ?_
        rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hc, mul_comm]
        exact hcK (t, x)
          ⟨ht, mem_closedBall_zero_iff.2 hx.1.le, mem_closedBall_zero_iff.2 hx.2.le⟩ v
      calc _ ≤ ‖phaseForm‖ * ‖v‖ * ‖w‖ := abs_apply_two_le _ _ _
        _ ≤ ‖phaseForm‖ * (√(1 / c) * √(phaseForm ![v, (J t x : Phase →L[ℝ] Phase) v])) *
            (√(1 / c) * √(phaseForm ![w, (J t x : Phase →L[ℝ] Phase) w])) := by
          gcongr
          exacts [h2 v, h2 w]
        _ = ‖phaseForm‖ * (√(1 / c) * √(1 / c)) * √(phaseForm ![v, (J t x : Phase →L[ℝ] Phase) v]) *
            √(phaseForm ![w, (J t x : Phase →L[ℝ] Phase) w]) := by ring
        _ ≤ _ := by
          rw [Real.mul_self_sqrt (by positivity), mul_one_div]
          gcongr
          exact le_max_right _ _
  refine ⟨1 / (2 * (M + 1)), by positivity, ?_, fun t ht L u J' hw hu p => ?_⟩
  · rw [div_le_div_iff₀ (by positivity) two_pos]
    linarith
  · have h3 : partialDeriv u.toFun 0 p =
        J' p (u.toFun p) (partialDeriv (V := Phase) u.toFun 1 p) := hu.2 p
    rw [areaDensity_phase, h3]
    refine (sq_norm_add_sq_norm_le (V := ℝ) (D := 0) (M := M) (N := 0) (h1 t (u.toFun p))
      (h2 t ht _) (fun v => by simp) le_rfl hM (by positivity) ?_ ?_ (h0 t _) (hw p _)).1
    · rw [div_le_one (by positivity)]
      linarith
    · rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) two_pos]
      linarith

/-- **A definite area near a point**, for a family of structures with slopes: in the part where `x`
changes by `δ` and `y` changes by `δ` times the slope. -/
theorem exists_forall_mul_le_area {C : ℝ} (hC : 0 < C) : ∃ c > 0, ∀ {J : ℝ → EndoField Phase Phase}
    {f : ℝ → Phase → ℝ} {r R m κ : ℝ}, IsSlopeFamily J f r R m κ → 0 < m → 0 < κ →
    ∀ (t : ℝ) (L : Set Phase) (u : BareMap L) (J' : u.carrier → EndoField Phase Phase)
      (G : Phase → ℝ) (δ : ℝ) (p : u.carrier), u.IsHolomorphic J' →
      (∀ q, 0 ≤ areaDensity phase u q) →
      (∀ q, IsWithin phase (J t) (1 / 2) (u.toFun q) (J' q (u.toFun q)) (J t (u.toFun q))) →
      0 < δ → κ * δ ≤ 1 / 4 → ContDiff ℝ ∞ G →
      (∀ x, ‖x.1 - (u.toFun p).1‖ < δ → ‖x.2 - (u.toFun p).2‖ < δ * f t (u.toFun p) →
        (r ≤ ‖x.1‖ ∨ R ≤ ‖x.2‖) ∧ (∀ v w, |fderiv ℝ (fderiv ℝ G) x v w| ≤
          C * (‖v.1‖ * ‖w.2‖ + ‖v.2‖ * ‖w.1‖ + f t (u.toFun p) * (‖v.1‖ * ‖w.1‖))) ∧
        (x ∈ L → ∀ v, fderiv ℝ G x v = ⟪x.1, v.2⟫)) →
      c * (δ ^ 2 * f t (u.toFun p)) ≤ area u phase := by
  obtain ⟨c, hc, h⟩ := exists_forall_mul_sq_le_slope (C := 3 * C) (by positivity)
  refine ⟨c / 4, by positivity,
    fun {J f r R m κ} hJ hm hκ t L u J' G δ p hu hσ hJ' hδ hκδ hG hx => ?_⟩
  have hf : 0 < f t (u.toFun p) := hm.trans_le (hJ.le_apply t _)
  obtain ⟨s, hs, hsf⟩ : ∃ s > 0, s ^ 2 = f t (u.toFun p) :=
    ⟨√(f t (u.toFun p)), Real.sqrt_pos.2 hf, Real.sq_sqrt hf.le⟩
  have hS1 (v : Phase) : s * ‖v.1‖ ≤ ‖phaseScale s v‖ :=
    (by rw [norm_smul, Real.norm_of_nonneg hs.le] : s * ‖v.1‖ = ‖s • v.1‖).trans_le
      (norm_fst_le (phaseScale s v))
  have hS2 (v : Phase) : ‖v.2‖ ≤ s * ‖phaseScale s v‖ := by
    rw [← inv_mul_le_iff₀ hs]
    exact (by rw [norm_smul, norm_inv, Real.norm_of_nonneg hs.le] :
      s⁻¹ * ‖v.2‖ = ‖s⁻¹ • v.2‖).trans_le (norm_snd_le (phaseScale s v))
  have hx' (x : Phase) (hxs : ‖phaseScale s (x - u.toFun p)‖ < 2 * (s * δ / 2)) :
      ‖x.1 - (u.toFun p).1‖ < δ ∧ ‖x.2 - (u.toFun p).2‖ < δ * f t (u.toFun p) := by
    rw [mul_div_cancel₀ _ two_ne_zero] at hxs
    refine ⟨lt_of_mul_lt_mul_left ((hS1 (x - u.toFun p)).trans_lt hxs) hs.le,
      (hS2 (x - u.toFun p)).trans_lt ((mul_lt_mul_of_pos_left hxs hs).trans_eq ?_)⟩
    rw [← hsf]
    ring
  have h1 := h L u (J t) J' (f t) G s (s * δ / 2) p hs (by positivity) hu hσ hJ' (fun x hxs => ?_)
    hG (fun x hxs v w => ?_) fun x hxL hxs => (hx x (hx' x hxs).1 (hx' x hxs).2).2.2 hxL
  · rw [← hsf]
    linarith
  · obtain ⟨h1, h2⟩ := hx' x hxs
    have h3 : |f t x - f t (u.toFun p)| ≤ 1 / 4 * f t (u.toFun p) := by
      refine (hJ.abs_sub_le t x (u.toFun p)).trans
        ((mul_le_mul_of_nonneg_left h2.le hκ.le).trans ?_)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hκδ hf.le
    rw [abs_le] at h3
    exact ⟨hJ.apply_eq t x (hx x h1 h2).1, by linarith [h3.1], by linarith [h3.2]⟩
  · obtain ⟨h1, h2⟩ := hx' x hxs
    refine ((hx x h1 h2).2.1 v w).trans ?_
    have h3 (v w : Phase) : ‖v.1‖ * ‖w.2‖ ≤ ‖phaseScale s v‖ * ‖phaseScale s w‖ :=
      (mul_le_mul_of_nonneg_left (hS2 w) (norm_nonneg _)).trans
        ((mul_le_mul_of_nonneg_right (hS1 v) (norm_nonneg (phaseScale s w))).trans' (by linarith))
    have h4 := mul_le_mul (hS1 v) (hS1 w) (by positivity) (norm_nonneg _)
    have h5 : ‖v.1‖ * ‖w.2‖ + ‖v.2‖ * ‖w.1‖ + f t (u.toFun p) * (‖v.1‖ * ‖w.1‖) ≤
        3 * (‖phaseScale s v‖ * ‖phaseScale s w‖) := by
      rw [← hsf]
      linarith [h3 v w, h3 w v]
    exact (mul_le_mul_of_nonneg_left h5 hC.le).trans_eq (by ring)

end BareCurves

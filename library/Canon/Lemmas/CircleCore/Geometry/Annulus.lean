/-
Annuli between ellipses of the plane.
-/
import Canon.Lemmas.HigherFusion.GappedBoundary.PlanarCuts

/-!
# Annuli between ellipses

If an ellipse `D` of the plane lies inside an ellipse `E`, there are planar surfaces without
critical points from the circle round `D` up to the circle round `E`, for all levels that are far
enough from each other. They rise along the rays from the centre of `D`.

## Main results

* `AdditionalLemmas.CircleCore.exists_annulus`
-/

open Real Set HigherFusion

open scoped ContDiff Topology

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {D E : (ℝ × ℝ) × ℝ × ℝ}

/-- The derivative of the height of a disc along a line. -/
theorem hasDerivAt_discHeight (D : (ℝ × ℝ) × ℝ × ℝ) (q v : ℝ × ℝ) :
    HasDerivAt (fun r : ℝ => discHeight D (q + r • v))
      (2 * (D.1.1 * (q.1 - D.2.1) * v.1 + D.1.2 * (q.2 - D.2.2) * v.2)) 0 := by
  have h₂ : HasDerivAt (fun r : ℝ => q.1 + r * v.1 - D.2.1) v.1 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add q.1).sub_const D.2.1
  have h₃ : HasDerivAt (fun r : ℝ => q.2 + r * v.2 - D.2.2) v.2 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const v.2).const_add q.2).sub_const D.2.2
  exact (((h₂.pow 2).const_mul D.1.1).add ((h₃.pow 2).const_mul D.1.2)).sub_const (1 / 2)
    |>.congr_deriv (by norm_num; ring)

/-- The discs of an ellipse are compact. -/
theorem isCompact_discHeight_le (h₁ : 0 < D.1.1) (h₂ : 0 < D.1.2) (c : ℝ) :
    IsCompact {q | discHeight D q ≤ c} := by
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_le (contDiff_discHeight D).continuous continuous_const) ?_
  refine (Metric.isBounded_closedBall (x := D.2)
    (r := √((c + 1 / 2) / D.1.1) + √((c + 1 / 2) / D.1.2))).subset fun q hq => ?_
  have hq' : D.1.1 * (q.1 - D.2.1) ^ 2 + D.1.2 * (q.2 - D.2.2) ^ 2 ≤ c + 1 / 2 := by
    have : discHeight D q ≤ c := hq
    unfold discHeight at this
    linarith
  have e₁ : |q.1 - D.2.1| ≤ √((c + 1 / 2) / D.1.1) := abs_le_sqrt (by
    rw [le_div_iff₀ h₁]
    nlinarith [mul_nonneg h₂.le (sq_nonneg (q.2 - D.2.2))])
  have e₂ : |q.2 - D.2.2| ≤ √((c + 1 / 2) / D.1.2) := abs_le_sqrt (by
    rw [le_div_iff₀ h₂]
    nlinarith [mul_nonneg h₁.le (sq_nonneg (q.1 - D.2.1))])
  rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq]
  exact ⟨e₁.trans (le_add_of_nonneg_right (sqrt_nonneg _)),
    e₂.trans (le_add_of_nonneg_left (sqrt_nonneg _))⟩

variable (D E) in
/-- The height of the annulus with the inner circle at the level `a` and the outer one at `0`: it is
that of `D` where the one of `E` is at most `s`. -/
def annulusHeight (s a : ℝ) (q : ℝ × ℝ) : ℝ :=
  discHeight E q + smoothTransition ((-1 / 8 - discHeight E q) / (-1 / 8 - s)) *
    (discHeight D q + a - discHeight E q)

theorem contDiff_annulusHeight (s a : ℝ) : ContDiff ℝ ∞ (annulusHeight D E s a) :=
  (contDiff_discHeight E).add ((smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_discHeight E)).div_const _)).mul
      (((contDiff_discHeight D).add contDiff_const).sub (contDiff_discHeight E)))

/-- Between the two circles the height lies between those of the discs. -/
theorem annulusHeight_mem {s a : ℝ} {q : ℝ × ℝ} {t : Set ℝ} (ht : Convex ℝ t)
    (h₁ : discHeight E q ∈ t) (h₂ : discHeight D q + a ∈ t) : annulusHeight D E s a q ∈ t :=
  ht.add_smul_sub_mem h₁ h₂ ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

section Height

variable {s a : ℝ} {q : ℝ × ℝ} (hs : s < -1 / 8)
include hs

theorem annulusHeight_of_le (h : discHeight E q ≤ s) :
    annulusHeight D E s a q = discHeight D q + a := by
  rw [annulusHeight, smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))]
  ring

theorem annulusHeight_of_ge (h : -1 / 8 ≤ discHeight E q) :
    annulusHeight D E s a q = discHeight E q := by
  rw [annulusHeight, smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), zero_mul, add_zero]

variable (hDE : ∀ q, discHeight D q ≤ 9 / 8 → discHeight E q < s)
  (hE : ∀ q, -1 / 2 ≤ discHeight E q)
  (ha : ∀ q, discHeight E q ≤ -1 / 8 → discHeight D q + a < -1 / 2)

include hDE hE in
theorem isCut_annulusHeight_inner (ha' : a ≤ -2) :
    IsCut (fun _ : Unit => discHeight D) a (annulusHeight D E s a) := by
  refine ⟨fun {_ q} _ h => annulusHeight_of_le hs (hDE q h.le).le, fun {_ q} h => ?_,
    fun {q} h => ?_⟩
  · rw [annulusHeight_of_le hs (hDE q (by linarith)).le]
    linarith
  · exact annulusHeight_mem (convex_Ioi _) (mem_Ioi.2 (by linarith [hE q]))
      (mem_Ioi.2 (by linarith [h ()]))

include ha in
theorem isCut_annulusHeight_outer :
    IsCut (fun _ : Unit => discHeight E) 0 (annulusHeight D E s a) := by
  refine ⟨fun {_ q} h _ => ?_, fun {_ q} h => ?_, fun {q} h => ?_⟩
  · rw [annulusHeight_of_ge hs h.le, add_zero]
  · exact annulusHeight_mem (convex_Iio _) (mem_Iio.2 (by linarith))
      (mem_Iio.2 (by linarith [ha q h]))
  · rw [annulusHeight_of_ge hs (by linarith [h ()])]
    linarith [h ()]

include hDE hE ha in
/-- The annulus has no critical points but the centre of the inner circle. -/
theorem exists_fderiv_annulusHeight_ne_zero (hE' : 0 ≤ E.1.1 ∧ 0 ≤ E.1.2)
    (hq : -1 / 2 < discHeight D q) : ∃ v, fderiv ℝ (annulusHeight D E s a) q v ≠ 0 := by
  have hc := (contDiff_discHeight E).continuous.continuousAt (x := q)
  by_cases h₁ : discHeight E q < s
  · obtain ⟨v, hv⟩ := exists_fderiv_discHeight_ne_zero hq
    have e : annulusHeight D E s a =ᶠ[𝓝 q] fun p => discHeight D p + a := by
      filter_upwards [hc.eventually (gt_mem_nhds h₁)] with p hp
      exact annulusHeight_of_le hs hp.le
    exact ⟨v, by rwa [e.fderiv_eq, fderiv_add_const]⟩
  by_cases h₂ : -1 / 8 < discHeight E q
  · obtain ⟨v, hv⟩ := exists_fderiv_discHeight_ne_zero (D := E) (q := q) (by linarith)
    have e : annulusHeight D E s a =ᶠ[𝓝 q] discHeight E := by
      filter_upwards [hc.eventually (lt_mem_nhds h₂)] with p hp
      exact annulusHeight_of_ge hs hp.le
    exact ⟨v, by rwa [e.fderiv_eq]⟩
  push Not at h₁ h₂
  let v := q - D.2
  let y := (-1 / 8 - discHeight E q) / (-1 / 8 - s)
  let L := 2 * (E.1.1 * (q.1 - E.2.1) * v.1 + E.1.2 * (q.2 - E.2.2) * v.2)
  let M := 2 * (D.1.1 * (q.1 - D.2.1) * v.1 + D.1.2 * (q.2 - D.2.2) * v.2)
  have hL : 0 < L := by
    have h := hDE D.2 (by simp [discHeight]; norm_num)
    have : L = discHeight E q - discHeight E D.2 + (E.1.1 * v.1 ^ 2 + E.1.2 * v.2 ^ 2) := by
      simp only [L, v, discHeight, Prod.fst_sub, Prod.snd_sub]
      ring
    have := mul_nonneg hE'.1 (sq_nonneg v.1)
    have := mul_nonneg hE'.2 (sq_nonneg v.2)
    linarith
  have hM : 0 < M := by
    have : M = 2 * (discHeight D q + 1 / 2) := by
      simp only [M, v, discHeight, Prod.fst_sub, Prod.snd_sub]
      ring
    linarith
  refine ⟨v, ?_⟩
  have h₃ : HasDerivAt (fun r : ℝ => annulusHeight D E s a (q + r • v))
      (L + (deriv smoothTransition y * (-L / (-1 / 8 - s)) * (discHeight D q + a - discHeight E q) +
        smoothTransition y * (M - L))) 0 := by
    have e₀ : q + (0 : ℝ) • v = q := by simp
    have hE₀ : HasDerivAt (fun r : ℝ => discHeight E (q + r • v)) L 0 := hasDerivAt_discHeight E q v
    have hD₀ : HasDerivAt (fun r : ℝ => discHeight D (q + r • v)) M 0 := hasDerivAt_discHeight D q v
    have hσ : HasDerivAt smoothTransition (deriv smoothTransition y)
        ((-1 / 8 - discHeight E (q + (0 : ℝ) • v)) / (-1 / 8 - s)) := by
      rw [e₀]
      exact ((smoothTransition.contDiff (n := 1)).differentiable (by simp) y).hasDerivAt
    have h := hE₀.add ((hσ.comp (0 : ℝ) ((hE₀.const_sub (-1 / 8)).div_const (-1 / 8 - s))).mul
      ((hD₀.add_const a).sub hE₀))
    simp only [Function.comp_apply, Pi.sub_apply, e₀] at h
    exact h
  have h₃' :=
    ((contDiff_annulusHeight (D := D) (E := E) s a).differentiable (by simp) q).hasFDerivAt
  rw [(h₃'.hasLineDerivAt v).unique h₃]
  have hσ : 0 ≤ deriv smoothTransition y := smoothTransition.monotone.deriv_nonneg
  have h₄ := smoothTransition.nonneg y
  have h₅ := smoothTransition.le_one y
  have h₆ : 0 ≤ deriv smoothTransition y * (L / (-1 / 8 - s)) *
      (discHeight E q - (discHeight D q + a)) :=
    mul_nonneg (mul_nonneg hσ (div_nonneg hL.le (by linarith)))
      (by linarith [ha q h₂, hE q])
  have h₇ : 0 < (1 - smoothTransition y) * L + smoothTransition y * M := by
    rcases h₄.eq_or_lt with h | h
    · rw [← h]
      linarith
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hL.le) (mul_pos h hM)
  refine ne_of_gt ?_
  calc 0 < (1 - smoothTransition y) * L + smoothTransition y * M + deriv smoothTransition y *
        (L / (-1 / 8 - s)) * (discHeight E q - (discHeight D q + a)) := by linarith
    _ = _ := by ring

end Height

/-- The height of a disc is at least that of its centre. -/
theorem neg_half_le_discHeight (h : 0 ≤ D.1.1 ∧ 0 ≤ D.1.2) (q : ℝ × ℝ) :
    -1 / 2 ≤ discHeight D q := by
  have := mul_nonneg h.1 (sq_nonneg (q.1 - D.2.1))
  have := mul_nonneg h.2 (sq_nonneg (q.2 - D.2.2))
  unfold discHeight
  linarith

/-- Lifting a surface lifts its cuts. -/
theorem isCut_add_const {ι : Type*} {g : ι → ℝ × ℝ → ℝ} {c : ℝ} {h : ℝ × ℝ → ℝ} (hc : IsCut g c h)
    (b : ℝ) : IsCut g (c + b) fun q => h q + b :=
  ⟨fun h₀ h₁ => by rw [hc.near h₀ h₁, add_assoc], fun h₀ => by linarith [hc.below h₀],
    fun h₁ => by linarith [hc.above h₁]⟩

/-- **Annuli**: if the ellipse `D` lies inside the ellipse `E`, there is a planar surface without
critical points from the circle round `D` at the level `a` up to the circle round `E` at the level
`b`, as soon as the levels are far enough from each other. -/
theorem exists_annulus (hD : 0 < D.1.1 ∧ 0 < D.1.2) (hE : 0 < E.1.1 ∧ 0 < E.1.2)
    (hDE : ∀ q, discHeight D q ≤ 9 / 8 → discHeight E q < -1 / 8) :
    ∃ A : ℝ, ∀ a b, a + A ≤ b → ∃ h : ℝ × ℝ → ℝ, ContDiff ℝ ∞ h ∧
      (∀ q, discHeight D q ≤ 9 / 8 → h q = discHeight D q + a) ∧
      IsCut (fun _ : Unit => discHeight D) a h ∧ IsCut (fun _ : Unit => discHeight E) b h ∧
        ∀ q, a ≤ h q → ∃ v, fderiv ℝ h q v ≠ 0 := by
  have hp : D.2 ∈ {q | discHeight D q ≤ 9 / 8} := by simp [discHeight]; norm_num
  obtain ⟨q₀, hq₀, hmax⟩ := (isCompact_discHeight_le hD.1 hD.2 (9 / 8)).exists_isMaxOn ⟨_, hp⟩
    (contDiff_discHeight E).continuous.continuousOn
  obtain ⟨s, hs₀, hs⟩ := exists_between (hDE q₀ hq₀)
  obtain ⟨M, hM⟩ := (isCompact_discHeight_le hE.1 hE.2 (-1 / 8)).exists_bound_of_continuousOn
    (contDiff_discHeight D).continuous.continuousOn
  refine ⟨max 2 (M + 1), fun a b hab => ?_⟩
  have h₂ := le_max_left 2 (M + 1)
  have h₃ := le_max_right 2 (M + 1)
  have hDs (q) (hq : discHeight D q ≤ 9 / 8) : discHeight E q < s := (hmax hq).trans_lt hs₀
  have hE' := neg_half_le_discHeight (D := E) ⟨hE.1.le, hE.2.le⟩
  have ha (q) (hq : discHeight E q ≤ -1 / 8) : discHeight D q + (a - b) < -1 / 2 := by
    linarith [(le_abs_self _).trans (hM q hq)]
  have hi := isCut_add_const (isCut_annulusHeight_inner (a := a - b) hs hDs hE' (by linarith)) b
  have ho := isCut_add_const (isCut_annulusHeight_outer (a := a - b) hs ha) b
  rw [sub_add_cancel] at hi
  rw [zero_add] at ho
  refine ⟨fun q => annulusHeight D E s (a - b) q + b,
    (contDiff_annulusHeight _ _).add contDiff_const, fun q hq => ?_, hi, ho, fun q hq => ?_⟩
  · linarith [annulusHeight_of_le (D := D) (a := a - b) hs (hDs q hq).le]
  rw [fderiv_add_const]
  refine exists_fderiv_annulusHeight_ne_zero hs hDs hE' ha ⟨hE.1.le, hE.2.le⟩ ?_
  by_contra! h
  exact absurd (hi.below (i := ()) (h.trans (by norm_num))) hq.not_gt

end AdditionalLemmas.CircleCore

end

/-
A column along a generic path.
-/
import Canon.DGGPR.Proofs.Local.CubeFamily
import Canon.Lemmas.Analysis.IncreasingExtend
import Canon.Lemmas.RibbonGraph.Det3
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A column along a generic path

The column of a chart can be carried along a path between two points of space. It is straight near
both ends of the path and avoids between them a closed set that leaves generic paths free.

## Main definitions

* `DGGPR.Spanning.lineScale`: space scaled about a vertical line.
* `DGGPR.Spanning.bend`: maps that move each level by a translation.

## Main results

* `DGGPR.Spanning.exists_bentColumn`.
-/

open scoped ContDiff
open RibbonGraphB Set Metric

noncomputable section

namespace DGGPR.Spanning

/-- Space scaled about a vertical line, which goes to the middle. -/
def lineScale (η μ y : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 + η * (p.1 - 1 / 2), 1 / 2 + μ * (p.2.1 - y), 1 / 2 + η * (p.2.2 - 1 / 2))

theorem hasFDerivAt_lineScale (η μ y : ℝ) (p : ℝ × ℝ × ℝ) :
    ∃ L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ, HasFDerivAt (lineScale η μ y) L p ∧
      ∀ v, L v = (η * v.1, μ * v.2.1, η * v.2.2) := by
  have h2 := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt (x := p)
  exact ⟨_, ((((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt (x := p)).sub_const
      _).const_mul η).const_add _ |>.prodMk
    (((((hasFDerivAt_fst (𝕜 := ℝ)).comp p h2).sub_const _).const_mul μ).const_add _ |>.prodMk
      ((((hasFDerivAt_snd (𝕜 := ℝ)).comp p h2).sub_const _).const_mul η |>.const_add _)),
    fun v => by simp⟩

theorem contDiff_lineScale (η μ y : ℝ) : ContDiff ℝ ∞ (lineScale η μ y) := by
  unfold lineScale
  fun_prop

/-- A map of space that scales two coordinates and moves each level of the third one by a
translation. -/
def bend (η : ℝ) (a σ b : ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 + η * (p.1 - 1 / 2) + a p.2.1, σ p.2.1, 1 / 2 + η * (p.2.2 - 1 / 2) + b p.2.1)

theorem contDiff_bend (η : ℝ) {a σ b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hσ : ContDiff ℝ ∞ σ)
    (hb : ContDiff ℝ ∞ b) : ContDiff ℝ ∞ (bend η a σ b) := by
  unfold bend
  fun_prop

theorem injective_bend {η : ℝ} (hη : η ≠ 0) (a b : ℝ → ℝ) {σ : ℝ → ℝ} (hσ : Function.Injective σ) :
    Function.Injective (bend η a σ b) := by
  rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ e
  simp only [bend, Prod.mk.injEq] at e
  obtain ⟨e1, e2, e3⟩ := e
  obtain rfl := hσ e2
  obtain rfl : x = x' := by linarith [mul_left_cancel₀ hη (add_left_cancel (add_right_cancel e1))]
  obtain rfl : z = z' := by linarith [mul_left_cancel₀ hη (add_left_cancel (add_right_cancel e3))]
  rfl

theorem det3_bend (η : ℝ) {a σ b : ℝ → ℝ} (ha : Differentiable ℝ a) (hσ : Differentiable ℝ σ)
    (hb : Differentiable ℝ b) (p : ℝ × ℝ × ℝ) :
    det3 (fderiv ℝ (bend η a σ b) p (1, 0, 0)) (fderiv ℝ (bend η a σ b) p (0, 1, 0))
      (fderiv ℝ (bend η a σ b) p (0, 0, 1)) = η * deriv σ p.2.1 * η := by
  have h2 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
    hasFDerivAt_fst.comp p hasFDerivAt_snd
  have h3 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
    hasFDerivAt_snd.comp p hasFDerivAt_snd
  have h : HasFDerivAt (bend η a σ b) _ p :=
    ((((hasFDerivAt_fst.sub_const _).const_mul η).const_add _).add
      ((ha p.2.1).hasDerivAt.comp_hasFDerivAt p h2)).prodMk
        (((hσ p.2.1).hasDerivAt.comp_hasFDerivAt p h2).prodMk
          ((((h3.sub_const _).const_mul η).const_add _).add
            ((hb p.2.1).hasDerivAt.comp_hasFDerivAt p h2)))
  rw [h.fderiv]
  simp [det3, mul_assoc]

/-- **A bent column.** A map of space carries the column along a path from one point to another one,
straight near both, which avoids a closed set that leaves generic paths free. -/
theorem exists_bentColumn {A U : Set (ℝ × ℝ × ℝ)} (hA : IsOpen (U \ A))
    (hU : closedBall (1 / 2, 1 / 2, 1 / 2) 2 ⊆ U) {ε : ℝ} (hε : 0 < ε)
    (hend : ∀ r : ℝ, r ≠ 0 → |r| < ε →
      ((1 / 2, -1 / 2 + r, 1 / 2) : ℝ × ℝ × ℝ) ∉ A ∧ ((1 / 2, 1 / 2 + r, 1 / 2) : ℝ × ℝ × ℝ) ∉ A)
    (hgen : ∀ β : ℝ → ℝ, ContDiff ℝ ∞ β → ∀ m > 0, ∃ u v : ℝ, |u| < m ∧ |v| < m ∧
      ∀ y, β y ≠ 0 → ((1 / 2 + β y * u, y, 1 / 2 + β y * v) : ℝ × ℝ × ℝ) ∉ A) :
    ∃ (Θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (η μ : ℝ), 0 < η ∧ η < ε ∧ 0 < μ ∧ μ < ε ∧
      ContDiff ℝ ∞ Θ ∧ Function.Injective Θ ∧
      (∀ p, 0 < det3 (fderiv ℝ Θ p (1, 0, 0)) (fderiv ℝ Θ p (0, 1, 0)) (fderiv ℝ Θ p (0, 0, 1))) ∧
      MapsTo Θ column (closedBall (1 / 2, 1 / 2, 1 / 2) 2) ∧
      (∀ p : ℝ × ℝ × ℝ, p.2.1 ∈ Ioo (-1 : ℝ) (3 / 8) →
        Θ p = (1 / 2, -1 / 2, 1 / 2) + (lineScale η μ (1 / 4) p - (1 / 2, 1 / 2, 1 / 2))) ∧
      (∀ p : ℝ × ℝ × ℝ, p.2.1 ∈ Ioo (5 / 8 : ℝ) 2 → Θ p = lineScale η μ (3 / 4) p) ∧
      ∀ p ∈ column, p.2.1 ∈ Icc (5 / 16 : ℝ) (11 / 16) → Θ p ∉ A := by
  obtain ⟨μ, hμ, hμε, hμ1⟩ : ∃ μ > (0 : ℝ), μ < ε ∧ μ < 1 :=
    ⟨min ε 1 / 2, by positivity, by linarith [min_le_left ε 1], by linarith [min_le_right ε 1]⟩
  have hd : ∀ a b t : ℝ, deriv (fun y => a + μ * (y - b)) t = μ := fun a b t => by simp
  obtain ⟨σ, hσ, hσ', hσl, hσr⟩ := Real.exists_increasing_join
    (f := fun y => -1 / 2 + μ * (y - 1 / 4)) (g := fun y => 1 / 2 + μ * (y - 3 / 4))
    (p := -2) (q := 1) (p' := 0) (q' := 3) (a₀ := -1) (a := 3 / 8) (b := 5 / 8) (b₀ := 2)
    (by fun_prop) (fun t _ => by rw [hd]; exact hμ) (by fun_prop)
    (fun t _ => by rw [hd]; exact hμ) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by linarith)
  have hmono : StrictMono σ := strictMono_of_deriv_pos hσ'
  set lo := -1 / 2 + μ / 8 with hlo
  set hi := 1 / 2 - μ / 8 with hhi
  have hσlo : σ (3 / 8) = lo := (hσl _ ⟨by norm_num, le_rfl⟩).trans (by rw [hlo]; ring)
  have hσhi : σ (5 / 8) = hi := (hσr _ ⟨le_rfl, by norm_num⟩).trans (by rw [hhi]; ring)
  obtain ⟨β, hβ, hβ0, hβb⟩ : ∃ β : ℝ → ℝ, ContDiff ℝ ∞ β ∧ (∀ y, β y = 0 ↔ y ≤ lo ∨ hi ≤ y) ∧
      ∀ y, 0 ≤ β y ∧ β y ≤ 1 := by
    refine ⟨fun y => expNegInvGlue (y - lo) * expNegInvGlue (hi - y),
      (expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)).mul
        (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)),
      fun y => by simp [expNegInvGlue.zero_iff_nonpos], fun y => ?_⟩
    have h1 : ∀ t, expNegInvGlue t ≤ 1 := fun t => by
      rcases le_or_gt t 0 with ht | ht
      · rw [expNegInvGlue.zero_of_nonpos ht]; exact zero_le_one
      · rw [expNegInvGlue, if_neg ht.not_ge, Real.exp_le_one_iff]
        exact neg_nonpos.2 (inv_nonneg.2 ht.le)
    exact ⟨mul_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _),
      mul_le_one₀ (h1 _) (expNegInvGlue.nonneg _) (h1 _)⟩
  obtain ⟨u, v, hu, hv, huv⟩ := hgen β hβ (1 / 8) (by norm_num)
  have hsmall : ∀ y w, |w| < 1 / 8 → |β y * w| < 1 / 8 := fun y w hw => by
    rw [abs_mul, abs_of_nonneg (hβb y).1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg w) (hβb y).2) hw
  -- the path in the middle
  have hqU : ∀ y ∈ Icc (5 / 16 : ℝ) (11 / 16),
      ((1 / 2 + β (σ y) * u, σ y, 1 / 2 + β (σ y) * v) : ℝ × ℝ × ℝ) ∈ U \ A := by
    intro y hy
    have h1 := hmono.monotone hy.1
    have h2 := hmono.monotone hy.2
    rw [hσl (5 / 16) ⟨by norm_num, by norm_num⟩] at h1
    rw [hσr (11 / 16) ⟨by norm_num, by norm_num⟩] at h2
    refine ⟨hU ?_, ?_⟩
    · have h3 := abs_lt.1 (hsmall (σ y) u hu)
      have h4 := abs_lt.1 (hsmall (σ y) v hv)
      rw [mem_closedBall, dist_eq_norm]
      simp only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, max_le_iff, abs_le]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    · by_cases hb : β (σ y) = 0
      · simp only [hb, zero_mul, add_zero]
        rcases (hβ0 _).1 hb with h | h
        · have hy' : y ≤ 3 / 8 := hmono.le_iff_le.1 (hσlo ▸ h)
          rw [hσl y ⟨by linarith [hy.1], hy'⟩]
          have hp := mul_pos hμ (show 0 < y - 1 / 4 by linarith [hy.1])
          exact (hend _ hp.ne' (by rw [abs_of_pos hp]; nlinarith)).1
        · have hy' : 5 / 8 ≤ y := hmono.le_iff_le.1 (hσhi ▸ h)
          rw [hσr y ⟨hy', by linarith [hy.2]⟩]
          have hp := mul_neg_of_pos_of_neg hμ (show y - 3 / 4 < 0 by linarith [hy.2])
          exact (hend _ hp.ne (by rw [abs_of_neg hp]; nlinarith)).2
      · exact huv _ hb
  obtain ⟨δ, hδ, hδA⟩ := (isCompact_Icc.image (f := fun y => ((1 / 2 + β (σ y) * u, σ y,
    1 / 2 + β (σ y) * v) : ℝ × ℝ × ℝ)) (by
      have := hβ.continuous
      have := hσ.continuous
      fun_prop)).exists_thickening_subset_open hA (image_subset_iff.2 hqU)
  obtain ⟨η, hη, hηε, hηδ, hη1⟩ : ∃ η > (0 : ℝ), η < ε ∧ 3 / 2 * η < δ ∧ η < 1 / 4 := by
    refine ⟨min (min ε δ) (1 / 4) / 2, by positivity, ?_, ?_, ?_⟩ <;>
      linarith [min_le_left (min ε δ) (1 / 4), min_le_right (min ε δ) (1 / 4), min_le_left ε δ,
        min_le_right ε δ]
  have hcol : ∀ p ∈ column, |η * (p.1 - 1 / 2)| ≤ η / 2 ∧ |η * (p.2.2 - 1 / 2)| ≤ 3 / 2 * η := by
    rintro p ⟨⟨⟨h1, h2⟩, -⟩, h5, h6⟩
    exact ⟨abs_le.2 ⟨by nlinarith, by nlinarith⟩, abs_le.2 ⟨by nlinarith, by nlinarith⟩⟩
  have hβσ : ∀ w : ℝ, ContDiff ℝ ∞ fun y => β (σ y) * w := fun w =>
    (hβ.comp hσ).mul contDiff_const
  refine ⟨bend η (fun y => β (σ y) * u) σ fun y => β (σ y) * v, η, μ, hη, hηε, hμ, hμε,
    contDiff_bend η (hβσ u) hσ (hβσ v), injective_bend hη.ne' _ _ hmono.injective, fun p => ?_,
    fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp hy => ?_⟩
  · rw [det3_bend η ((hβσ u).differentiable (by simp)) (hσ.differentiable (by simp))
      ((hβσ v).differentiable (by simp))]
    exact mul_pos (mul_pos hη (hσ' _)) hη
  · obtain ⟨h1, h2⟩ := hcol p hp
    have h3 := abs_lt.1 (hsmall (σ p.2.1) u hu)
    have h4 := abs_lt.1 (hsmall (σ p.2.1) v hv)
    have h5 := hmono.monotone hp.1.2.1
    have h6 := hmono.monotone hp.1.2.2
    rw [hσl 0 ⟨by norm_num, by norm_num⟩] at h5
    rw [hσr 1 ⟨by norm_num, by norm_num⟩] at h6
    obtain ⟨a1, a2⟩ := abs_le.1 h1
    obtain ⟨b1, b2⟩ := abs_le.1 h2
    rw [bend, mem_closedBall, dist_eq_norm]
    simp only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, max_le_iff, abs_le]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · have h1 := hσl p.2.1 ⟨hp.1.le, hp.2.le⟩
    have h2 : β (σ p.2.1) = 0 := (hβ0 _).2 (.inl (hσlo ▸ hmono.monotone hp.2.le))
    simp only [bend, h2]
    rw [h1]
    simp only [lineScale, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  · have h1 := hσr p.2.1 ⟨hp.1.le, hp.2.le⟩
    have h2 : β (σ p.2.1) = 0 := (hβ0 _).2 (.inr (hσhi ▸ hmono.monotone hp.1.le))
    simp only [bend, h2]
    rw [h1]
    simp [lineScale]
  · refine (hδA (mem_thickening_iff.2 ⟨_, ⟨p.2.1, hy, rfl⟩, ?_⟩)).2
    obtain ⟨h1, h2⟩ := hcol p hp
    rw [bend, dist_eq_norm]
    simp only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, sub_self, abs_zero,
      add_sub_add_right_eq_sub, add_sub_cancel_left]
    exact max_lt (by linarith) (max_lt hδ (by linarith))

end DGGPR.Spanning

end

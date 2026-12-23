/-
Row maps with given places and slopes at the ports.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.NormalForm.Upright

/-!
# Row maps with given places and slopes

On both bases two places in the right order are hit from the ports by row maps of any slopes
there: three smooth steps on each base are joined linearly, and small shears near the bases give
the slopes.

## Main results

* `FieldTheoryResults.Orbifold.Rigidity.exists_isRowMap`: such row maps exist and fix both sides.
-/

open Set Filter Function RibbonGraphB DefectTQFT DefectTQFT.DualModel
open scoped ContDiff Topology

noncomputable section

namespace FieldTheoryResults.Orbifold.Rigidity

/-- A row through the places `p` and `r` at a third and two thirds, with least slope `δ`. -/
def threeSteps (p r δ t : ℝ) : ℝ :=
  δ * t + (p - δ / 3) * Real.smoothTransition (3 * t) +
    (r - p - δ / 3) * Real.smoothTransition (3 * t - 1) +
    (1 - r - δ / 3) * Real.smoothTransition (3 * t - 2)

/-- A plateau at the middle that ends before `2`. -/
def plateau (u : ℝ) : ℝ :=
  1 - Real.smoothTransition (u ^ 2 - 1)

/-- Rows of three steps are smooth and rise with the least slope at least. -/
theorem threeSteps_spec {p r δ : ℝ} (hp : δ / 3 ≤ p) (hr : δ / 3 ≤ r - p) (h1 : δ / 3 ≤ 1 - r) :
    ContDiff ℝ ∞ (threeSteps p r δ) ∧ (∀ t, δ ≤ deriv (threeSteps p r δ) t) ∧
      threeSteps p r δ 0 = 0 ∧ threeSteps p r δ (1 / 3) = p ∧ threeSteps p r δ (2 / 3) = r ∧
      threeSteps p r δ 1 = 1 := by
  have hc : ∀ k : ℝ, ContDiff ℝ ∞ fun t : ℝ => Real.smoothTransition (3 * t - k) := fun k =>
    Real.smoothTransition.contDiff.comp (by fun_prop)
  have hd : ∀ k t : ℝ, HasDerivAt (fun t : ℝ => Real.smoothTransition (3 * t - k))
      (deriv Real.smoothTransition (3 * t - k) * 3) t := fun k t =>
    ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) _).hasDerivAt.comp t
      (((hasDerivAt_id t).const_mul (3 : ℝ)).sub_const k |>.congr_deriv (by simp))
  refine ⟨?_, fun t => ?_, ?_, ?_, ?_, ?_⟩
  · have h0 : ContDiff ℝ ∞ fun t : ℝ => Real.smoothTransition (3 * t) :=
      Real.smoothTransition.contDiff.comp (by fun_prop)
    exact (((contDiff_const.mul contDiff_id).add (contDiff_const.mul h0)).add
      (contDiff_const.mul (hc 1))).add (contDiff_const.mul (hc 2))
  · have h0 : HasDerivAt (fun t : ℝ => Real.smoothTransition (3 * t))
        (deriv Real.smoothTransition (3 * t) * 3) t := by simpa using hd 0 t
    have h : HasDerivAt (threeSteps p r δ) _ t :=
      ((((hasDerivAt_id t).const_mul δ).add (h0.const_mul (p - δ / 3))).add
        ((hd 1 t).const_mul (r - p - δ / 3))).add ((hd 2 t).const_mul (1 - r - δ / 3))
    rw [h.deriv]
    have a := fun x => deriv_smoothTransition_nonneg x
    nlinarith [mul_nonneg (sub_nonneg.2 hp) (a (3 * t)),
      mul_nonneg (sub_nonneg.2 hr) (a (3 * t - 1)), mul_nonneg (sub_nonneg.2 h1) (a (3 * t - 2))]
  all_goals
    norm_num [threeSteps, Real.smoothTransition.zero_of_nonpos, Real.smoothTransition.one_of_one_le]
  all_goals ring

/-- The plateau is between `0` and `1`, constant in the middle and zero outside. -/
theorem plateau_spec : ContDiff ℝ ∞ plateau ∧ (∀ u, plateau u ∈ Icc (0 : ℝ) 1) ∧
    (∀ u, |u| ≤ 1 → plateau u = 1) ∧ ∀ u, 2 ≤ |u| → plateau u = 0 := by
  refine ⟨contDiff_const.sub (Real.smoothTransition.contDiff.comp (by fun_prop)), fun u => ?_,
    fun u hu => ?_, fun u hu => ?_⟩
  · exact ⟨sub_nonneg.2 (Real.smoothTransition.le_one _),
      sub_le_self _ (Real.smoothTransition.nonneg _)⟩
  · rw [plateau, Real.smoothTransition.zero_of_nonpos (by nlinarith [sq_abs u, abs_nonneg u]),
      sub_zero]
  · rw [plateau, Real.smoothTransition.one_of_one_le (by nlinarith [sq_abs u]), sub_self]

/-- **Row maps have any places and slopes at the ports.** -/
theorem exists_isRowMap {x : Fin 4 → ℝ} (hx : ∀ j, x j ∈ Ioo (0 : ℝ) 1) (h02 : x 2 < x 0)
    (h13 : x 1 < x 3) (a : Fin 4 → ℝ) :
    ∃ h : ℝ × ℝ → ℝ, IsRowMap h ∧
      (∀ j, h (portPoint j) = x j ∧ fderiv ℝ h (portPoint j) (0, 1) = a j) ∧
      ∀ b, h (0, b) = 0 ∧ h (1, b) = 1 := by
  obtain ⟨hηc, hη01, hη1, hη0⟩ := plateau_spec
  set δ := min (min (min (x 2) (x 0 - x 2)) (1 - x 0)) (min (min (x 1) (x 3 - x 1)) (1 - x 3))
  have hδ : 0 < δ := by
    simp only [δ, lt_min_iff]
    exact ⟨⟨⟨(hx 2).1, sub_pos.2 h02⟩, sub_pos.2 (hx 0).2⟩,
      ⟨⟨(hx 1).1, sub_pos.2 h13⟩, sub_pos.2 (hx 3).2⟩⟩
  have hle : δ ≤ x 2 ∧ δ ≤ x 0 - x 2 ∧ δ ≤ 1 - x 0 ∧ δ ≤ x 1 ∧ δ ≤ x 3 - x 1 ∧ δ ≤ 1 - x 3 := by
    simp only [δ]
    exact ⟨min_le_of_left_le (min_le_of_left_le (min_le_left _ _)),
      min_le_of_left_le (min_le_of_left_le (min_le_right _ _)),
      min_le_of_left_le (min_le_right _ _),
      min_le_of_right_le (min_le_of_left_le (min_le_left _ _)),
      min_le_of_right_le (min_le_of_left_le (min_le_right _ _)),
      min_le_of_right_le (min_le_right _ _)⟩
  obtain ⟨l1, l2, l3, l4, l5, l6⟩ := hle
  obtain ⟨hc₀, hd₀, z₀, p₀, r₀, o₀⟩ :=
    threeSteps_spec (p := x 2) (r := x 0) (δ := δ) (by linarith) (by linarith) (by linarith)
  obtain ⟨hc₁, hd₁, z₁, p₁, r₁, o₁⟩ :=
    threeSteps_spec (p := x 1) (r := x 3) (δ := δ) (by linarith) (by linarith) (by linarith)
  set R₀ := threeSteps (x 2) (x 0) δ
  set R₁ := threeSteps (x 1) (x 3) δ
  -- the shears
  set c : Fin 4 → ℝ := fun j => a j - (R₁ (port j) - R₀ (port j))
  obtain ⟨M, hM⟩ := (isCompact_Icc : IsCompact (Icc (-7 : ℝ) 7)).exists_bound_of_continuousOn
    (hηc.continuous_deriv (by simp)).continuousOn
  set S := ∑ j, |c j|
  have hS : 0 ≤ S := Finset.sum_nonneg fun j _ => abs_nonneg (c j)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨by norm_num, by norm_num⟩)
  set ε := min (1 / 4) (δ / (12 * (M + 1) * (S + 1))) with hε
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε4 : ε ≤ 1 / 4 := min_le_left _ _
  set w : Fin 4 → ℝ → ℝ := fun j b =>
    (b - level (isUpper j)) * plateau ((b - level (isUpper j)) / ε)
  set ψ : Fin 4 → ℝ → ℝ := fun j t => plateau (6 * (t - port j))
  set h : ℝ × ℝ → ℝ := fun q => (1 - q.2) * R₀ q.1 + q.2 * R₁ q.1 + ∑ j, c j * w j q.2 * ψ j q.1
    with hh
  have hwc : ∀ j, ContDiff ℝ ∞ (w j) := fun j =>
    (by fun_prop : ContDiff ℝ ∞ fun b : ℝ => b - level (isUpper j)).mul
      (hηc.comp (by fun_prop))
  have hψc : ∀ j, ContDiff ℝ ∞ (ψ j) := fun j => hηc.comp (by fun_prop)
  have hhc : ContDiff ℝ ∞ h :=
    (((contDiff_const.sub contDiff_snd).mul (hc₀.comp contDiff_fst)).add
      (contDiff_snd.mul (hc₁.comp contDiff_fst))).add (ContDiff.sum fun j _ =>
        (contDiff_const.mul ((hwc j).comp contDiff_snd)).mul ((hψc j).comp contDiff_fst))
  have hw : ∀ j b, |w j b| ≤ 2 * ε := fun j b => by
    simp only [w]
    rcases le_or_gt 2 |(b - level (isUpper j)) / ε| with h2 | h2
    · rw [hη0 _ h2, mul_zero, abs_zero]
      positivity
    · rw [abs_div, abs_of_pos hε0, div_lt_iff₀ hε0] at h2
      rw [abs_mul, abs_of_nonneg (hη01 _).1]
      nlinarith [(hη01 ((b - level (isUpper j)) / ε)).2, abs_nonneg (b - level (isUpper j))]
  have hwψ : ∀ j t, (t = 0 ∨ t = 1) → ψ j t = 0 := fun j t ht => hη0 _ (by
    rcases ht with rfl | rfl <;> fin_cases j <;> norm_num [port, side, abs_mul])
  have hsides : ∀ b, h (0, b) = 0 ∧ h (1, b) = 1 := fun b => by
    constructor <;> simp [hh, z₀, z₁, o₀, o₁, hwψ]
  -- rows run forwards
  have hline : ∀ t b, fderiv ℝ h (t, b) (1, 0) = deriv (fun t => h (t, b)) t := fun t b =>
    ((hhc.differentiable (by simp) (t, b)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t b))).deriv.symm
  have hpos : ∀ q ∈ unitSquare, 0 < fderiv ℝ h q (1, 0) := by
    rintro ⟨t, b⟩ ⟨ht, hb⟩
    have e2 : HasDerivAt (fun t => h (t, b))
        ((1 - b) * deriv R₀ t + b * deriv R₁ t + ∑ j, c j * w j b * deriv (ψ j) t) t :=
      ((((hc₀.differentiable (by simp) t).hasDerivAt).const_mul (1 - b)).add
        (((hc₁.differentiable (by simp) t).hasDerivAt).const_mul b)).add
          (HasDerivAt.fun_sum fun j _ =>
            (((hψc j).differentiable (by simp) t).hasDerivAt).const_mul (c j * w j b))
    have e3 : ∀ j, |deriv (ψ j) t| ≤ 6 * M := fun j => by
      have hd : HasDerivAt (ψ j) (deriv plateau (6 * (t - port j)) * 6) t :=
        ((hηc.differentiable (by simp) _).hasDerivAt.comp t
          ((((hasDerivAt_id t).sub_const (port j)).const_mul (6 : ℝ)).congr_deriv (by simp)))
      rw [hd.deriv, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6), mul_comm]
      refine mul_le_mul_of_nonneg_left (hM _ ?_) (by norm_num)
      have hp : port j ∈ Icc (0 : ℝ) 1 := (portPoint_mem j).1
      constructor <;> linarith [ht.1, ht.2, hp.1, hp.2]
    have e4 : |∑ j, c j * w j b * deriv (ψ j) t| ≤ S * (2 * ε) * (6 * M) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hw j b) (abs_nonneg _)) (e3 j) (abs_nonneg _)
        (by positivity)
    have e5 : ε * (12 * (M + 1) * (S + 1)) ≤ δ :=
      (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    have e6 : δ ≤ (1 - b) * deriv R₀ t + b * deriv R₁ t :=
      convex_Ici δ (mem_Ici.2 (hd₀ t)) (mem_Ici.2 (hd₁ t)) (sub_nonneg.2 hb.2) hb.1 (by ring)
    rw [hline, e2.deriv]
    have := (abs_le.1 e4).1
    nlinarith [mul_nonneg hε0.le hS, mul_nonneg hε0.le hM0, mul_pos hε0 (zero_lt_one' ℝ)]
  have hrow : IsRowMap h := by
    refine ⟨hhc, fun q hq => ?_, hpos⟩
    have hm : StrictMonoOn (fun t => h (t, q.2)) (Icc 0 1) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
        (hhc.comp (contDiff_prodMk_left q.2)).continuous.continuousOn fun t ht => ?_
      rw [← hline t q.2]
      exact hpos _ ⟨interior_subset ht, hq.2⟩
    have a0 := hm.monotoneOn (left_mem_Icc.2 zero_le_one) hq.1 hq.1.1
    have a1 := hm.monotoneOn hq.1 (right_mem_Icc.2 zero_le_one) hq.1.2
    simp only [(hsides q.2).1, (hsides q.2).2] at a0 a1
    exact ⟨a0, a1⟩
  refine ⟨h, hrow, fun j => ⟨?_, ?_⟩, hsides⟩
  · have hz : ∀ i, w i (level (isUpper j)) = 0 := fun i => by
      simp only [w]
      by_cases hu : isUpper i = isUpper j
      · rw [hu, sub_self, zero_mul]
      · rw [hη0 _ ?_, mul_zero]
        have : |level (isUpper j) - level (isUpper i)| = 1 := by
          revert hu
          cases isUpper i <;> cases isUpper j <;> simp [level]
        rw [abs_div, abs_of_pos hε0, this, le_div_iff₀ hε0]
        linarith
    simp only [hh, portPoint, hz, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
    fin_cases j <;> simp [port, side, isUpper, level] <;> norm_num [p₀, r₀, p₁, r₁]
  · have e1 : fderiv ℝ h (portPoint j) (0, 1) =
        deriv (fun b => h (port j, b)) (level (isUpper j)) :=
      ((hhc.differentiable (by simp) (port j, level (isUpper j))).hasFDerivAt.comp_hasDerivAt _
        ((hasDerivAt_const _ (port j)).prodMk (hasDerivAt_id _))).deriv.symm
    have hwd : ∀ i, HasDerivAt (w i) (if isUpper i = isUpper j then 1 else 0)
        (level (isUpper j)) := fun i => by
      split_ifs with hu
      · refine ((hasDerivAt_id _).sub_const (level (isUpper i))).congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds (show level (isUpper j) - ε < level (isUpper j) by linarith)
          (show level (isUpper j) < level (isUpper j) + ε by linarith)] with b hb
        simp only [w, hu, id_eq]
        rw [hη1 _ ?_, mul_one]
        rw [abs_div, abs_of_pos hε0, div_le_one hε0, abs_le]
        exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
      · refine (hasDerivAt_const _ (0 : ℝ)).congr_of_eventuallyEq ?_
        have : |level (isUpper j) - level (isUpper i)| = 1 := by
          revert hu
          cases isUpper i <;> cases isUpper j <;> simp [level]
        filter_upwards [Ioo_mem_nhds
          (show level (isUpper j) - 1 / 4 < level (isUpper j) by linarith)
          (show level (isUpper j) < level (isUpper j) + 1 / 4 by linarith)] with b hb
        simp only [w]
        rw [hη0 _ ?_, mul_zero]
        rw [abs_div, abs_of_pos hε0, le_div_iff₀ hε0]
        have h3 := abs_sub_abs_le_abs_sub (level (isUpper j) - level (isUpper i))
          (level (isUpper j) - b)
        rw [sub_sub_sub_cancel_left, this] at h3
        have h4 : |level (isUpper j) - b| ≤ 1 / 4 :=
          abs_le.2 ⟨by linarith [hb.2], by linarith [hb.1]⟩
        linarith
    have e2 : HasDerivAt (fun b => h (port j, b))
        (R₁ (port j) - R₀ (port j) +
          ∑ i, c i * (if isUpper i = isUpper j then 1 else 0) * ψ i (port j))
        (level (isUpper j)) :=
      (((((hasDerivAt_id _).const_sub 1).mul_const (R₀ (port j))).add
        ((hasDerivAt_id _).mul_const (R₁ (port j)))).add (HasDerivAt.fun_sum fun i _ =>
          ((hwd i).const_mul (c i)).mul_const (ψ i (port j)))).congr_deriv (by ring)
    have hψ : ∀ i, c i * (if isUpper i = isUpper j then 1 else 0) * ψ i (port j) =
        if i = j then c i else 0 := fun i => by
      fin_cases i <;> fin_cases j <;> simp [isUpper, ψ, port, side] <;> norm_num <;>
        first
          | exact Or.inr (hη0 _ (by norm_num))
          | rw [hη1 _ (by norm_num), mul_one]
    rw [e1, e2.deriv, Finset.sum_congr rfl fun i _ => hψ i, Finset.sum_ite_eq' Finset.univ j c,
      if_pos (Finset.mem_univ j)]
    simp [c]

end FieldTheoryResults.Orbifold.Rigidity

end

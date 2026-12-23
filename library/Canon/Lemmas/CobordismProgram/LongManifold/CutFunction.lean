import Canon.Lemmas.Analysis.Staircase
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The function that flattens the line at given cuts

For cuts `a 0 ≤ ⋯ ≤ a k` in the line, `cutFun a` is the smooth monotone function that is `a j`
near each `a j`, is `a 0` before the first cut and `a k` after the last one, and has positive
derivative wherever its value is none of the cuts.  Pulling a manifold in `ℝ × ℝ^∞` back along
it makes the manifold cylindrical at the cuts (Galatius, Madsen, Tillmann and Weiss,
Proposition 4.7); `cutPath ρ a` interpolates from the identity (`ρ = 0`) to `cutFun a` (`ρ = 1`).
-/

open scoped ContDiff Topology

noncomputable section

namespace CobordismProgram.LongManifold

/-- The derivative of `exp (-1/x)` at a positive point. -/
theorem hasDerivAt_expNegInvGlue (x : ℝ) :
    HasDerivAt expNegInvGlue (x⁻¹ ^ 2 * expNegInvGlue x) x := by
  simpa [sq] using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 x

/-- The smooth step from `0` to `1` supported in the middle third. -/
def middleStep (x : ℝ) : ℝ := Real.smoothTransition (3 * x - 1)

/-- The middle step is `0` on the first third and below. -/
theorem middleStep_of_le {x : ℝ} (h : 3 * x ≤ 1) : middleStep x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The middle step is `1` on the last third and above. -/
theorem middleStep_of_ge {x : ℝ} (h : 2 ≤ 3 * x) : middleStep x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The middle step is smooth. -/
theorem contDiff_middleStep : ContDiff ℝ ∞ middleStep :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

/-- The middle step is monotone. -/
theorem monotone_middleStep : Monotone middleStep :=
  Real.smoothTransition.monotone.comp fun x y h => by simpa using h

/-- The derivative of the middle step is non-negative. -/
theorem deriv_middleStep_nonneg (x : ℝ) : 0 ≤ deriv middleStep x :=
  monotone_middleStep.deriv_nonneg

/-- The derivative of the middle step is positive inside the middle third. -/
theorem deriv_middleStep_pos {x : ℝ} (h0 : 1 < 3 * x) (h1 : 3 * x < 2) :
    0 < deriv middleStep x := by
  have hs : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (3 * x - 1))
      (3 * x - 1) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
  have h : HasDerivAt middleStep (deriv Real.smoothTransition (3 * x - 1) * (3 * 1)) x :=
    hs.comp x (((hasDerivAt_id x).const_mul 3).sub_const 1)
  rw [h.deriv]
  have := Real.deriv_smoothTransition_pos (t := 3 * x - 1) (by linarith) (by linarith)
  positivity

variable {k : ℕ}

/-- The summand of `cutFun` for the gap between two neighbouring cuts. -/
def gapTerm (a : Fin (k + 1) → ℝ) (i : Fin k) (u : ℝ) : ℝ :=
  (a i.succ - a i.castSucc) * middleStep ((u - a i.castSucc) / (a i.succ - a i.castSucc))

/-- The flattening function of the cuts `a`. -/
def cutFun (a : Fin (k + 1) → ℝ) (u : ℝ) : ℝ := a 0 + ∑ i, gapTerm a i u

/-- The derivative of `gapTerm` in `u`. -/
def gapSlope (a : Fin (k + 1) → ℝ) (i : Fin k) (u : ℝ) : ℝ :=
  if a i.succ = a i.castSucc then 0
  else deriv middleStep ((u - a i.castSucc) / (a i.succ - a i.castSucc))

/-- The derivative of `cutFun` in `u`. -/
def cutSlope (a : Fin (k + 1) → ℝ) (u : ℝ) : ℝ := ∑ i, gapSlope a i u

/-- The interpolation from the identity to the flattening function. -/
def cutPath (ρ : ℝ) (a : Fin (k + 1) → ℝ) (u : ℝ) : ℝ := (1 - ρ) * u + ρ * cutFun a u

/-- The derivative of `cutPath` in `u`. -/
def cutPathSlope (ρ : ℝ) (a : Fin (k + 1) → ℝ) (u : ℝ) : ℝ := (1 - ρ) + ρ * cutSlope a u

/-- The slope of a gap is not negative. -/
theorem gapSlope_nonneg (a : Fin (k + 1) → ℝ) (i : Fin k) (u : ℝ) : 0 ≤ gapSlope a i u := by
  unfold gapSlope
  split
  · exact le_rfl
  · exact deriv_middleStep_nonneg _

/-- The derivative of the flattening function is non-negative. -/
theorem cutSlope_nonneg (a : Fin (k + 1) → ℝ) (u : ℝ) : 0 ≤ cutSlope a u :=
  Finset.sum_nonneg fun i _ => gapSlope_nonneg a i u

/-- The derivative of the term of a gap. -/
theorem hasDerivAt_gapTerm (a : Fin (k + 1) → ℝ) (i : Fin k) (u : ℝ) :
    HasDerivAt (gapTerm a i) (gapSlope a i u) u := by
  unfold gapTerm gapSlope
  split_ifs with h
  · simp only [h, sub_self, zero_mul]
    exact hasDerivAt_const _ _
  · have hne : a i.succ - a i.castSucc ≠ 0 := sub_ne_zero.2 h
    have hs := (contDiff_middleStep.differentiable (by simp)
      ((u - a i.castSucc) / (a i.succ - a i.castSucc))).hasDerivAt
    have h2 := (hs.comp u (((hasDerivAt_id u).sub_const (a i.castSucc)).div_const
      (a i.succ - a i.castSucc))).const_mul (a i.succ - a i.castSucc)
    refine h2.congr_deriv ?_
    field_simp

/-- The derivative of the flattening function. -/
theorem hasDerivAt_cutFun (a : Fin (k + 1) → ℝ) (u : ℝ) :
    HasDerivAt (cutFun a) (cutSlope a u) u :=
  (HasDerivAt.fun_sum fun i _ => hasDerivAt_gapTerm a i u).const_add (a 0)

/-- The derivative of the interpolation. -/
theorem hasDerivAt_cutPath (ρ : ℝ) (a : Fin (k + 1) → ℝ) (u : ℝ) :
    HasDerivAt (cutPath ρ a) (cutPathSlope ρ a u) u := by
  have h := ((hasDerivAt_id u).const_mul (1 - ρ)).add ((hasDerivAt_cutFun a u).const_mul ρ)
  exact h.congr_deriv (by rw [cutPathSlope, mul_one])

/-- The flattening function depends smoothly on parameters, when each gap between neighbouring
cuts is identically zero or nowhere zero. -/
theorem contDiff_cutFun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E → Fin (k + 1) → ℝ} (hA : ContDiff ℝ ∞ A)
    (hgap : ∀ i : Fin k, (∀ e, A e i.succ = A e i.castSucc) ∨
      ∀ e, A e i.succ ≠ A e i.castSucc) :
    ContDiff ℝ ∞ fun p : ℝ × E => cutFun (A p.2) p.1 := by
  have hc : ∀ j, ContDiff ℝ ∞ fun p : ℝ × E => A p.2 j := fun j =>
    (contDiff_pi.1 hA j).comp contDiff_snd
  refine (hc 0).add (ContDiff.sum fun i _ => ?_)
  rcases hgap i with h | h
  · simp only [gapTerm, h, sub_self, zero_mul]
    exact contDiff_const
  · exact ((hc _).sub (hc _)).mul (contDiff_middleStep.comp
      ((contDiff_fst.sub (hc _)).div ((hc _).sub (hc _)) fun p => sub_ne_zero.2 (h p.2)))

/-- The interpolation depends smoothly on parameters. -/
theorem contDiff_cutPath {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : E → ℝ} (hR : ContDiff ℝ ∞ R) {A : E → Fin (k + 1) → ℝ} (hA : ContDiff ℝ ∞ A)
    (hgap : ∀ i : Fin k, (∀ e, A e i.succ = A e i.castSucc) ∨
      ∀ e, A e i.succ ≠ A e i.castSucc) :
    ContDiff ℝ ∞ fun p : ℝ × E => cutPath (R p.2) (A p.2) p.1 :=
  ((contDiff_const.sub (hR.comp contDiff_snd)).mul contDiff_fst).add
    ((hR.comp contDiff_snd).mul (contDiff_cutFun hA hgap))

/-- The slope of a gap vanishes only for an empty gap or outside its middle third. -/
theorem gapSlope_eq_zero_iff {a : Fin (k + 1) → ℝ} (ha : Monotone a) {i : Fin k} {u : ℝ}
    (h : gapSlope a i u = 0) :
    a i.succ = a i.castSucc ∨ 3 * (u - a i.castSucc) ≤ a i.succ - a i.castSucc ∨
      2 * (a i.succ - a i.castSucc) ≤ 3 * (u - a i.castSucc) := by
  by_contra hc
  simp only [not_or, not_le] at hc
  obtain ⟨hne, h1, h2⟩ := hc
  rw [gapSlope, if_neg hne] at h
  have hg : 0 < a i.succ - a i.castSucc :=
    sub_pos.2 (lt_of_le_of_ne (ha (Fin.castSucc_lt_succ (i := i)).le) (Ne.symm hne))
  refine (deriv_middleStep_pos ?_ ?_).ne' h
  · rw [← mul_div_assoc, lt_div_iff₀ hg]
    linarith
  · rw [← mul_div_assoc, div_lt_iff₀ hg]
    linarith

/-- If, at `u`, the gaps before the cut `j` are passed and those after it are not reached, the
flattening function is `a j` at `u`. -/
theorem cutFun_eq_of_gaps {a : Fin (k + 1) → ℝ} {u : ℝ} (j : Fin (k + 1))
    (hlt : ∀ i : Fin k, i.castSucc < j → gapTerm a i u = a i.succ - a i.castSucc)
    (hge : ∀ i : Fin k, j ≤ i.castSucc → gapTerm a i u = 0) : cutFun a u = a j := by
  induction k with
  | zero => simp [cutFun, Fin.fin_one_eq_zero j]
  | succ k ih =>
    have hsum : cutFun a u = cutFun (fun i : Fin (k + 1) => a i.castSucc) u +
        gapTerm a (Fin.last k) u := by
      unfold cutFun
      rw [Fin.sum_univ_castSucc, ← add_assoc]
      rfl
    induction j using Fin.lastCases with
    | last =>
      rw [hsum, ih (Fin.last k)
        (fun i _ => hlt i.castSucc (Fin.castSucc_lt_last _))
        (fun i hi => absurd hi (not_le.2 (Fin.castSucc_lt_last i))),
        hlt (Fin.last k) (Fin.castSucc_lt_last _), Fin.succ_last]
      ring
    | cast j =>
      rw [hsum, hge (Fin.last k) (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last j)), add_zero]
      exact ih j (fun i hi => hlt i.castSucc (Fin.castSucc_lt_castSucc_iff.2 hi))
        fun i hi => hge i.castSucc (Fin.castSucc_le_castSucc_iff.2 hi)

/-- The term of a gap vanishes up to its first third. -/
theorem gapTerm_eq_zero {a : Fin (k + 1) → ℝ} {i : Fin k} {u : ℝ}
    (ha : Monotone a) (h : 3 * (u - a i.castSucc) ≤ a i.succ - a i.castSucc) :
    gapTerm a i u = 0 := by
  rcases (ha (Fin.castSucc_lt_succ (i := i)).le).eq_or_lt with he | hlt
  · simp [gapTerm, he]
  · rw [gapTerm, middleStep_of_le, mul_zero]
    rwa [← mul_div_assoc, div_le_one (sub_pos.2 hlt)]

/-- The term of a gap is the gap from its last third on. -/
theorem gapTerm_eq_gap {a : Fin (k + 1) → ℝ} {i : Fin k} {u : ℝ}
    (ha : Monotone a) (h : 2 * (a i.succ - a i.castSucc) ≤ 3 * (u - a i.castSucc)) :
    gapTerm a i u = a i.succ - a i.castSucc := by
  rcases (ha (Fin.castSucc_lt_succ (i := i)).le).eq_or_lt with he | hlt
  · simp [gapTerm, he]
  · rw [gapTerm, middleStep_of_ge, mul_one]
    rwa [← mul_div_assoc, le_div_iff₀ (sub_pos.2 hlt)]

/-- Near a cut the flattening function is that cut: at distance at most a third of each of the
non-zero gaps. -/
theorem cutFun_eq_of_abs_sub_le {a : Fin (k + 1) → ℝ} (ha : Monotone a) (j : Fin (k + 1)) {u : ℝ}
    (h : ∀ i : Fin k, a i.succ ≠ a i.castSucc → 3 * |u - a j| ≤ a i.succ - a i.castSucc) :
    cutFun a u = a j := by
  refine cutFun_eq_of_gaps j (fun i hi => ?_) fun i hi => ?_
  · by_cases he : a i.succ = a i.castSucc
    · simp [gapTerm, he]
    · refine gapTerm_eq_gap ha ?_
      have h1 := ha (Fin.castSucc_lt_iff_succ_le.1 hi)
      have h2 := (abs_le.1 (le_refl |u - a j|)).1
      have h3 := h i he
      linarith
  · by_cases he : a i.succ = a i.castSucc
    · simp [gapTerm, he]
    · refine gapTerm_eq_zero ha ?_
      have h1 := ha hi
      have h2 := (abs_le.1 (le_refl |u - a j|)).2
      have h3 := h i he
      linarith

/-- The flattening function fixes the cuts. -/
theorem cutFun_apply_cut {a : Fin (k + 1) → ℝ} (ha : Monotone a) (j : Fin (k + 1)) :
    cutFun a (a j) = a j :=
  cutFun_eq_of_abs_sub_le ha j fun i _ => by
    have := ha (Fin.castSucc_lt_succ (i := i)).le
    simp only [sub_self, abs_zero, mul_zero]
    linarith

/-- The flattening function is the first cut up to that cut. -/
theorem cutFun_of_le {a : Fin (k + 1) → ℝ} (ha : Monotone a) {u : ℝ} (h : u ≤ a 0) :
    cutFun a u = a 0 := by
  refine cutFun_eq_of_gaps 0 (fun i hi => absurd hi (Fin.not_lt_zero _)) fun i _ => ?_
  refine gapTerm_eq_zero ha ?_
  have := ha (Fin.zero_le i.castSucc)
  have := ha (Fin.castSucc_lt_succ (i := i)).le
  linarith

/-- The flattening function is the last cut from that cut on. -/
theorem cutFun_of_ge {a : Fin (k + 1) → ℝ} (ha : Monotone a) {u : ℝ} (h : a (Fin.last k) ≤ u) :
    cutFun a u = a (Fin.last k) := by
  refine cutFun_eq_of_gaps (Fin.last k) (fun i _ => ?_)
    fun i hi => absurd hi (not_le.2 (Fin.castSucc_lt_last i))
  refine gapTerm_eq_gap ha ?_
  have := ha (Fin.le_last i.succ)
  have := ha (Fin.castSucc_lt_succ (i := i)).le
  linarith

/-- Where the derivative of the flattening function vanishes, its value is one of the cuts. -/
theorem exists_cutFun_eq_of_cutSlope_eq_zero {a : Fin (k + 1) → ℝ} (ha : Monotone a) {u : ℝ}
    (h : cutSlope a u = 0) : ∃ j, cutFun a u = a j := by
  classical
  have hall : ∀ i, gapSlope a i u = 0 := fun i =>
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ => gapSlope_nonneg a i u).1 h i (Finset.mem_univ i)
  let s : Finset (Fin k) := {i | a i.succ ≠ a i.castSucc ∧
    2 * (a i.succ - a i.castSucc) ≤ 3 * (u - a i.castSucc)}
  rcases s.eq_empty_or_nonempty with hs | hs
  · refine ⟨0, cutFun_eq_of_gaps 0 (fun i hi => absurd hi (Fin.not_lt_zero _)) fun i _ => ?_⟩
    rcases gapSlope_eq_zero_iff ha (hall i) with he | h1 | h2
    · simp [gapTerm, he]
    · exact gapTerm_eq_zero ha h1
    · by_cases he : a i.succ = a i.castSucc
      · simp [gapTerm, he]
      · have hi : i ∈ s := by simp [s, he, h2]
        rw [hs] at hi
        exact absurd hi (Finset.notMem_empty i)
  · obtain ⟨m, hm, hmax⟩ : ∃ m ∈ s, ∀ i ∈ s, i ≤ m :=
      ⟨s.max' hs, s.max'_mem hs, fun i hi => s.le_max' i hi⟩
    obtain ⟨hmne, hm2⟩ : a m.succ ≠ a m.castSucc ∧
        2 * (a m.succ - a m.castSucc) ≤ 3 * (u - a m.castSucc) := by simpa [s] using hm
    refine ⟨m.succ, cutFun_eq_of_gaps _ (fun i hi => gapTerm_eq_gap ha ?_) fun i hi => ?_⟩
    · rcases (Fin.le_castSucc_iff.2 hi).eq_or_lt with he | hlt
      · rw [Fin.castSucc_inj] at he
        rw [he]
        exact hm2
      · have h1 := ha (Fin.castSucc_lt_iff_succ_le.1 hlt)
        have h2 := ha (Fin.castSucc_lt_succ (i := i)).le
        have h3 := ha (Fin.castSucc_lt_succ (i := m)).le
        linarith
    · by_cases he : a i.succ = a i.castSucc
      · simp [gapTerm, he]
      · refine gapTerm_eq_zero ha ?_
        rcases gapSlope_eq_zero_iff ha (hall i) with he' | h1 | h2
        · exact absurd he' he
        · exact h1
        · exact absurd (hmax i (by simp [s, he, h2]))
            (not_le.2 (Fin.succ_le_castSucc_iff.1 hi))

/-- The interpolation fixes the cuts. -/
theorem cutPath_apply_cut {a : Fin (k + 1) → ℝ} (ha : Monotone a) (ρ : ℝ) (j : Fin (k + 1)) :
    cutPath ρ a (a j) = a j := by
  rw [cutPath, cutFun_apply_cut ha]
  ring

/-- At time `0` the interpolation is the identity. -/
theorem cutPath_zero (a : Fin (k + 1) → ℝ) : cutPath 0 a = id := by
  funext u
  simp [cutPath]

/-- At time `1` the interpolation is the flattening function. -/
theorem cutPath_one (a : Fin (k + 1) → ℝ) : cutPath 1 a = cutFun a := by
  funext u
  simp [cutPath]

/-- The derivative of the interpolation is non-negative for times in `[0, 1]`. -/
theorem cutPathSlope_nonneg {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (a : Fin (k + 1) → ℝ) (u : ℝ) :
    0 ≤ cutPathSlope ρ a u := by
  have := mul_nonneg h0 (cutSlope_nonneg a u)
  rw [cutPathSlope]
  linarith

/-- The interpolation is monotone for times in `[0, 1]`. -/
theorem monotone_cutPath {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (a : Fin (k + 1) → ℝ) :
    Monotone (cutPath ρ a) :=
  monotone_of_deriv_nonneg (fun u => (hasDerivAt_cutPath ρ a u).differentiableAt) fun u => by
    rw [(hasDerivAt_cutPath ρ a u).deriv]
    exact cutPathSlope_nonneg h0 h1 a u

/-- Where the derivative of the interpolation vanishes, its value is one of the cuts. -/
theorem exists_cutPath_eq_of_slope_eq_zero {a : Fin (k + 1) → ℝ} (ha : Monotone a) {ρ u : ℝ}
    (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (h : cutPathSlope ρ a u = 0) : ∃ j, cutPath ρ a u = a j := by
  have hm := mul_nonneg h0 (cutSlope_nonneg a u)
  rw [cutPathSlope] at h
  have hρ : ρ = 1 := by linarith
  subst hρ
  obtain ⟨j, hj⟩ := exists_cutFun_eq_of_cutSlope_eq_zero ha (u := u) (by linarith)
  exact ⟨j, by rw [cutPath_one, hj]⟩

end CobordismProgram.LongManifold

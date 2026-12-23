/-
Two families of curves run one after the other, periodically.
-/
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Two families run one after the other with period one

`periodicGlue A B` runs along `A` during the first half of each unit of time and along `B` during
the second one.  When each of the two families continues the other one near its ends, it is as
smooth as they are, and near every time it is one of them.

## Main definitions and results

* `FiniteTypeFoundations.periodicGlue`, `FiniteTypeFoundations.Continues`.
* `FiniteTypeFoundations.Continues.contDiff_periodicGlue`: the glued family is smooth.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace FiniteTypeFoundations

variable {X E : Type*}

/-- The family which is `A`, run with doubled speed, during the first half of each unit of time
and `B` during the second one. -/
def periodicGlue (A B : ℝ × X → E) (p : ℝ × X) : E :=
  if Int.fract p.1 ≤ 1 / 2 then A (2 * Int.fract p.1, p.2) else B (2 * Int.fract p.1 - 1, p.2)

/-- Within the distance `δ` of their ends each of the two families continues the other one. -/
def Continues (A B : ℝ × X → E) (δ : ℝ) : Prop :=
  0 < δ ∧ δ ≤ 1 / 2 ∧ ∀ t x, |t| < δ → A (1 + t, x) = B (t, x) ∧ B (1 + t, x) = A (t, x)

theorem periodicGlue_periodic (A B : ℝ × X → E) (s : ℝ) (x : X) :
    periodicGlue A B (s + 1, x) = periodicGlue A B (s, x) := by
  simp only [periodicGlue, Int.fract_add_one]

variable {A B : ℝ × X → E} {δ : ℝ}

/-- Around the first half of a unit of time the glued family is the first one. -/
theorem Continues.glue_eq_left (h : Continues A B δ) (n : ℤ) {s : ℝ} (x : X)
    (hs : s - n ∈ Ioo (-(δ / 2)) ((1 + δ) / 2)) :
    periodicGlue A B (s, x) = A (2 * (s - n), x) := by
  obtain ⟨hδ, hδ', hc⟩ := h
  obtain ⟨h₁, h₂⟩ := hs
  rcases lt_or_ge (s - n) 0 with h0 | h0
  · have hf : Int.fract s = s - n + 1 :=
      Int.fract_eq_iff.2 ⟨by linarith, by linarith, n - 1, by push_cast; ring⟩
    rw [periodicGlue, if_neg (by simp only [hf]; linarith), hf,
      show 2 * (s - n + 1) - 1 = 1 + 2 * (s - n) by ring]
    exact (hc _ _ (abs_lt.2 ⟨by linarith, by linarith⟩)).2
  · have hf : Int.fract s = s - n := Int.fract_eq_iff.2 ⟨h0, by linarith, n, by ring⟩
    rcases le_or_gt (s - n) (1 / 2) with hh | hh
    · rw [periodicGlue, if_pos (by simpa only [hf] using hh), hf]
    · rw [periodicGlue, if_neg (by simpa only [hf, not_le] using hh), hf,
        show 2 * (s - n) = 1 + (2 * (s - n) - 1) by ring]
      exact ((hc _ _ (abs_lt.2 ⟨by linarith, by linarith⟩)).1.trans (by ring_nf)).symm

/-- Around the second half of a unit of time the glued family is the second one. -/
theorem Continues.glue_eq_right (h : Continues A B δ) (n : ℤ) {s : ℝ} (x : X)
    (hs : s - n ∈ Ioo ((1 - δ) / 2) (1 + δ / 2)) :
    periodicGlue A B (s, x) = B (2 * (s - n) - 1, x) := by
  obtain ⟨hδ, hδ', hc⟩ := h
  obtain ⟨h₁, h₂⟩ := hs
  rcases lt_or_ge (s - n) 1 with h1 | h1
  · have hf : Int.fract s = s - n := Int.fract_eq_iff.2 ⟨by linarith, h1, n, by ring⟩
    rcases le_or_gt (s - n) (1 / 2) with hh | hh
    · rw [periodicGlue, if_pos (by simpa only [hf] using hh), hf,
        show 2 * (s - n) = 1 + (2 * (s - n) - 1) by ring]
      exact (hc _ _ (abs_lt.2 ⟨by linarith, by linarith⟩)).1.trans (by ring_nf)
    · rw [periodicGlue, if_neg (by simpa only [hf, not_le] using hh), hf]
  · have hf : Int.fract s = s - n - 1 :=
      Int.fract_eq_iff.2 ⟨by linarith, by linarith, n + 1, by push_cast; ring⟩
    rw [periodicGlue, if_pos (by simp only [hf]; linarith), hf,
      show 2 * (s - n) - 1 = 1 + 2 * (s - n - 1) by ring]
    exact (hc _ _ (abs_lt.2 ⟨by linarith, by linarith⟩)).2.symm

/-- On the first half the glued family is the first one. -/
theorem Continues.glue_half_left (h : Continues A B δ) {t : ℝ} (x : X) (ht : t ∈ Icc (0 : ℝ) 1) :
    periodicGlue A B (t / 2, x) = A (t, x) := by
  rw [h.glue_eq_left 0 x ⟨by push_cast; linarith [ht.1, h.1], by push_cast; linarith [ht.2, h.1]⟩]
  push_cast
  ring_nf

/-- On the second half the glued family is the second one. -/
theorem Continues.glue_half_right (h : Continues A B δ) {t : ℝ} (x : X)
    (ht : t ∈ Icc (0 : ℝ) 1) : periodicGlue A B ((t + 1) / 2, x) = B (t, x) := by
  rw [h.glue_eq_right 0 x
    ⟨by push_cast; linarith [ht.1, h.1], by push_cast; linarith [ht.2, h.1]⟩]
  push_cast
  ring_nf

/-- Every time lies in one of the halves. -/
theorem exists_half (s : ℝ) : (∃ n : ℤ, ∃ t ∈ Icc (0 : ℝ) 1, s = t / 2 + n) ∨
    ∃ n : ℤ, ∃ t ∈ Icc (0 : ℝ) 1, s = (t + 1) / 2 + n := by
  have h₀ := Int.fract_nonneg s
  have h₁ := Int.fract_lt_one s
  have e : s = Int.fract s + ⌊s⌋ := (Int.fract_add_floor s).symm
  rcases le_total (Int.fract s) (1 / 2) with h | h
  · exact .inl ⟨⌊s⌋, 2 * Int.fract s, ⟨by linarith, by linarith⟩, by linarith⟩
  · exact .inr ⟨⌊s⌋, 2 * Int.fract s - 1, ⟨by linarith, by linarith⟩, by linarith⟩

section Smooth

variable [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Near a time of the first half the glued family is the first one. -/
theorem Continues.eventuallyEq_left (h : Continues A B δ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (n : ℤ) (x : X) : periodicGlue A B =ᶠ[𝓝 (t / 2 + n, x)]
      fun p => A (2 * (p.1 - n), p.2) := by
  refine Filter.eventually_of_mem (U := {p | p.1 - n ∈ Ioo (-(δ / 2)) ((1 + δ) / 2)})
    ((isOpen_Ioo.preimage (continuous_fst.sub continuous_const)).mem_nhds ?_)
    fun p hp => h.glue_eq_left n p.2 hp
  have := h.1
  simp only [mem_preimage, Pi.sub_apply, add_sub_cancel_right]
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

omit [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Near a time of the second half the glued family is the second one. -/
theorem Continues.eventuallyEq_right (h : Continues A B δ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (n : ℤ) (x : X) : periodicGlue A B =ᶠ[𝓝 ((t + 1) / 2 + n, x)]
      fun p => B (2 * (p.1 - n) - 1, p.2) := by
  refine Filter.eventually_of_mem (U := {p | p.1 - n ∈ Ioo ((1 - δ) / 2) (1 + δ / 2)})
    ((isOpen_Ioo.preimage (continuous_fst.sub continuous_const)).mem_nhds ?_)
    fun p hp => h.glue_eq_right n p.2 hp
  have := h.1
  simp only [mem_preimage, Pi.sub_apply, add_sub_cancel_right]
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- The glued family of smooth families is smooth. -/
theorem Continues.contDiff_periodicGlue (h : Continues A B δ) (hA : ContDiff ℝ ∞ A)
    (hB : ContDiff ℝ ∞ B) : ContDiff ℝ ∞ (periodicGlue A B) := by
  refine contDiff_iff_contDiffAt.2 fun ⟨s, x⟩ => ?_
  rcases exists_half s with ⟨n, t, ht, rfl⟩ | ⟨n, t, ht, rfl⟩
  · exact ((hA.comp ((contDiff_const.mul (contDiff_fst.sub contDiff_const)).prodMk
      contDiff_snd)).contDiffAt).congr_of_eventuallyEq (h.eventuallyEq_left ht n x)
  · exact ((hB.comp (((contDiff_const.mul (contDiff_fst.sub contDiff_const)).sub
      contDiff_const).prodMk contDiff_snd)).contDiffAt).congr_of_eventuallyEq
      (h.eventuallyEq_right ht n x)

/-- In the first half the derivative is that of the first family, the time counted twice. -/
theorem Continues.fderiv_left (h : Continues A B δ) (hA : ContDiff ℝ ∞ A) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (n : ℤ) (x : X) (r : ℝ) (v : X) :
    fderiv ℝ (periodicGlue A B) (t / 2 + n, x) (r, v) = fderiv ℝ A (t, x) (2 * r, v) := by
  have h₁ : HasFDerivAt (fun p : ℝ × X => p.1 - (n : ℝ)) (ContinuousLinearMap.fst ℝ ℝ X)
      (t / 2 + n, x) := (ContinuousLinearMap.fst ℝ ℝ X).hasFDerivAt.sub_const (n : ℝ)
  have h₂ : HasFDerivAt (fun p : ℝ × X => 2 * (p.1 - (n : ℝ)))
      ((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ X) (t / 2 + n, x) := h₁.const_smul (2 : ℝ)
  have hd := HasFDerivAt.prodMk h₂
    (ContinuousLinearMap.snd ℝ ℝ X).hasFDerivAt
  have hc := (hA.differentiable (by norm_num) _).hasFDerivAt.comp (t / 2 + (n : ℝ), x) hd
  rw [(h.eventuallyEq_left ht n x).fderiv_eq, show (fun p : ℝ × X => A (2 * (p.1 - n), p.2)) =
      A ∘ fun p : ℝ × X => (2 * (p.1 - n), p.2) from rfl]
  refine (congrArg (fun L => L (r, v)) hc.fderiv).trans ?_
  simp [show 2 * (t / 2) = t by ring]

/-- In the second half the derivative is that of the second family, the time counted twice. -/
theorem Continues.fderiv_right (h : Continues A B δ) (hB : ContDiff ℝ ∞ B) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (n : ℤ) (x : X) (r : ℝ) (v : X) :
    fderiv ℝ (periodicGlue A B) ((t + 1) / 2 + n, x) (r, v) = fderiv ℝ B (t, x) (2 * r, v) := by
  have h₁ : HasFDerivAt (fun p : ℝ × X => p.1 - (n : ℝ)) (ContinuousLinearMap.fst ℝ ℝ X)
      ((t + 1) / 2 + n, x) := (ContinuousLinearMap.fst ℝ ℝ X).hasFDerivAt.sub_const (n : ℝ)
  have h₂ : HasFDerivAt (fun p : ℝ × X => 2 * (p.1 - (n : ℝ)))
      ((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ X) ((t + 1) / 2 + n, x) := h₁.const_smul (2 : ℝ)
  have hd := HasFDerivAt.prodMk (h₂.sub_const (1 : ℝ))
    (ContinuousLinearMap.snd ℝ ℝ X).hasFDerivAt
  have hc := (hB.differentiable (by norm_num) _).hasFDerivAt.comp ((t + 1) / 2 + (n : ℝ), x) hd
  rw [(h.eventuallyEq_right ht n x).fderiv_eq,
    show (fun p : ℝ × X => B (2 * (p.1 - n) - 1, p.2)) =
      B ∘ fun p : ℝ × X => (2 * (p.1 - n) - 1, p.2) from rfl]
  refine (congrArg (fun L => L (r, v)) hc.fderiv).trans ?_
  simp [show 2 * ((t + 1) / 2) - 1 = t by ring]

end Smooth

end FiniteTypeFoundations

end

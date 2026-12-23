/-
Turns of the frames at the ends of a strip in the middle of the strip.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.ChangePaths
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Symmetries

/-!
# Turns in the middle of the strip

The official frames at the ends of a strip turn the first component through a number of whole turns,
with constant speed. We move these turns into the middle of the strip, where they are the same at
all ends.

## Main definitions

* `FloerAnalysis.Orientation.middleTurn`: whole turns in the middle of the interval.
* `FloerAnalysis.Orientation.movedTurn`: whole turns that are moved there.

## Main results

* `FloerAnalysis.Orientation.exists_turnPath`: **turns are moved to the middle**.
-/

open Set HeegaardFloer
open scoped ContDiff

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ}

/-- A step from zero to one in the middle of the interval `[0, 1]`. -/
def middleStep (s : ℝ) : ℝ := Real.smoothTransition (5 * s - 2)

theorem contDiff_middleStep : ContDiff ℝ ∞ middleStep :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem middleStep_of_le {s : ℝ} (hs : 5 * s ≤ 2) : middleStep s = 0 :=
  Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 hs)

theorem middleStep_of_ge {s : ℝ} (hs : 3 ≤ 5 * s) : middleStep s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem middleStep_mem (s : ℝ) : middleStep s ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The first component turns `k` times, in the middle of the interval `[0, 1]`. -/
def middleTurn (k : ℤ) (s : ℝ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  TR.endRotation (shiftEnd k 0) (middleStep s)

/-- Off the middle the turns are one. -/
theorem middleTurn_of_notMem (k : ℤ) {s : ℝ} (hs : 5 * s ≤ 2 ∨ 3 ≤ 5 * s) :
    (middleTurn k s : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) = 1 := by
  obtain hs | hs := hs
  · rw [middleTurn, middleStep_of_le hs, TR.endRotation_zero]
  · rw [middleTurn, middleStep_of_ge hs]
    exact ContinuousLinearMap.ext fun v => endRotation_shiftEnd_edge k (.inr rfl) v

/-- The first component turns `k` times, with constant speed for `σ = 0` and in the middle of the
interval `[0, 1]` for `1 / 2 ≤ σ`. -/
def movedTurn (k : ℤ) (σ s : ℝ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  TR.endRotation (shiftEnd k 0) (s + min (2 * σ) 1 * (middleStep s - s))

theorem movedTurn_zero (k : ℤ) (s : ℝ) :
    (movedTurn k 0 s : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) = TR.endRotation (shiftEnd k 0) s := by
  simp [movedTurn]

theorem movedTurn_of_ge (k : ℤ) {σ : ℝ} (hσ : 1 ≤ 2 * σ) (s : ℝ) :
    (movedTurn k σ s : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) = middleTurn k s := by
  rw [movedTurn, min_eq_right hσ, one_mul, add_sub_cancel, middleTurn]

/-- Turns with constant speed, moved towards the middle. -/
theorem endRotation_mul_turn (k : ℤ) (φ : Fin d → ℝ) (σ s : ℝ) :
    TR.endRotation (shiftEnd k φ) s *
        TR.endRotation (shiftEnd k 0) (min (2 * σ) 1 * (middleStep s - s)) =
      TR.endRotation φ s * movedTurn k σ s := by
  ext v i
  simp only [movedTurn, mul_apply_eq_comp, TR.endRotation_apply, shiftEnd]
  rw [← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  split <;> push_cast [Pi.zero_apply] <;> ring

/-- Paths of changes with another parameter. -/
theorem IsFramePath.comp_parameter {W : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {l m : ℝ → ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (h : IsFramePath W l m) {f : ℝ → ℝ}
    (hf : Continuous f) (hm : MapsTo f (Icc 0 1) (Icc 0 1)) :
    IsFramePath (fun σ => W (f σ)) (fun σ => l (f σ)) fun σ => m (f σ) where
  isSupContinuousC1 :=
    have h1 {F : Type _} [NormedAddCommGroup F] {S : ℝ → ℝ × ℝ → F}
        (hS : IsSupContinuous S (Icc 0 1)) : IsSupContinuous (fun σ => S (f σ)) (Icc 0 1) :=
      fun _ hσ ε hε => (hf.continuousWithinAt.tendsto_nhdsWithin hm).eventually (hS _ (hm hσ) ε hε)
    ⟨h1 h.isSupContinuousC1.1, fun v => h1 (h.isSupContinuousC1.2 v)⟩
  contDiffOn _ hσ := h.contDiffOn _ (hm hσ)
  isUnit _ hσ := h.isUnit _ (hm hσ)
  commute _ hσ := h.commute _ (hm hσ)
  mem_realVectors _ hσ := h.mem_realVectors _ (hm hσ)
  left _ hσ := h.left _ (hm hσ)
  right _ hσ := h.right _ (hm hσ)
  isUnit_end _ hσ := h.isUnit_end _ (hm hσ)

/-- One path of changes after another one. -/
theorem IsFramePath.mul_after {W W' : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {l l' m m' : ℝ → ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (h : IsFramePath W l m)
    (h' : IsFramePath W' l' m') :
    IsFramePath (fun σ p => W (min (2 * σ) 1) p * W' (max (2 * σ - 1) 0) p)
      (fun σ s => l (min (2 * σ) 1) s * l' (max (2 * σ - 1) 0) s)
      fun σ s => m (min (2 * σ) 1) s * m' (max (2 * σ - 1) 0) s :=
  (h.comp_parameter (by fun_prop) fun _ hσ => ⟨le_min (by linarith [hσ.1]) zero_le_one,
    min_le_right _ _⟩).mul (h'.comp_parameter (by fun_prop) fun _ hσ => ⟨le_max_right _ _,
      max_le (by linarith [hσ.2]) zero_le_one⟩)

/-- **Turns are moved to the middle** of the strip, at the right end. -/
theorem exists_turnPath (k : ℤ) :
    ∃ Z : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ), IsFramePath Z (fun _ _ => 1)
        (fun σ s => TR.endRotation (shiftEnd k 0) (σ * (middleStep s - s))) ∧
      (∀ p, Z 0 p = 1) ∧ ∀ σ t, Z σ (0, t) = 1 ∧ Z σ (1, t) = 1 := by
  let θ : Fin d → ℝ := shiftEnd k 0
  let U (p : ℝ × ℝ) := TR.endRotation θ (Real.smoothTransition p.2 * p.1)
  let h (q : ℝ × ℝ) : ℝ := q.2 + q.1 * (middleStep q.2 - q.2)
  have hi (s x : ℝ) : Ring.inverse (TR.endRotation θ s) * TR.endRotation θ (s + x) =
      TR.endRotation θ x := by
    have hu := isUnit_endRotation θ s
    refine hu.mul_right_inj.1 ?_
    rw [← mul_assoc, Ring.mul_inverse_cancel _ hu, one_mul]
    ext v i
    simp [mul_add, Complex.exp_add, mul_assoc]
  have hU : ContDiff ℝ ∞ U := contDiff_endRotation' contDiff_const
    ((Real.smoothTransition.contDiff.comp contDiff_snd).mul contDiff_fst)
  have hl : EndLimit U (fun _ => 1) (-1) := (EndLimit.const 1 (-1)).congr (T₀ := 0) fun p _ hp => by
    have h1 : p.2 ≤ 0 := by simpa using hp
    simp only [U]
    rw [Real.smoothTransition.zero_of_nonpos h1, zero_mul, TR.endRotation_zero]
  have hr : EndLimit U (TR.endRotation θ) 1 :=
    (EndLimit.of_fst (TR.contDiff_endRotation θ).contDiffOn 1).congr (T₀ := 1) fun p _ hp => by
      have h1 : 1 ≤ p.2 := by simpa using hp
      simp only [U]
      rw [Real.smoothTransition.one_of_one_le h1, one_mul]
  have h0 (σ : ℝ) : h (σ, 0) = 0 := by simp [h, middleStep_of_le]
  have h1 (σ : ℝ) : h (σ, 1) = 1 := by simp [h, middleStep_of_ge (s := 1) (by norm_num)]
  have he (σ t : ℝ) : Ring.inverse (U (0, t)) * U (h (σ, 0), t) = 1 ∧
      Ring.inverse (U (1, t)) * U (h (σ, 1), t) = 1 := by
    rw [h0, h1]
    exact ⟨Ring.inverse_mul_cancel _ (isUnit_endRotation _ _),
      Ring.inverse_mul_cancel _ (isUnit_endRotation _ _)⟩
  have key := isFramePath_moved (V := fun _ => 1) (vm := fun _ => 1) (vp := fun _ => 1) (h := h)
    (k := fun _ => 1) (W := fun σ p => Ring.inverse (U p) * U (h (σ, p.1), p.2)) hU.contDiffOn
    contDiffOn_const (fun p _ => ⟨isUnit_endRotation _ _, commute_endRotation _ _⟩)
    (fun p _ => ⟨isUnit_one, .one_left _⟩) hl hr (.const 1 (-1)) (.const 1 1)
    (fun s _ => ⟨isUnit_one, isUnit_endRotation _ _⟩) (fun s _ => ⟨isUnit_one, isUnit_one⟩)
    (contDiff_snd.add (contDiff_fst.mul ((contDiff_middleStep.comp contDiff_snd).sub contDiff_snd)))
    contDiff_const (fun σ hσ s hs => ?_) (fun σ _ s _ => right_mem_Icc.2 zero_le_one)
    (fun σ p => by simp) ?_
  · refine ⟨fun σ p => Ring.inverse (U p) * U (h (σ, p.1), p.2), ?_, fun p => ?_, he⟩
    · convert key using 2
      · simp
      · funext s
        simp only [h, hi, Ring.inverse_one, mul_one]
        rfl
    · simp only [h, zero_mul, add_zero]
      exact Ring.inverse_mul_cancel _ (isUnit_endRotation _ _)
  · have := middleStep_mem s
    simp only [h]
    constructor <;> nlinarith [hσ.1, hσ.2, hs.1, hs.2, this.1, this.2]
  · rintro σ - ⟨s, t⟩ - (rfl | rfl) v hv
    · rw [(he σ t).1, Ring.inverse_one]
      exact ⟨hv, hv⟩
    · rw [(he σ t).2, Ring.inverse_one]
      exact ⟨hv, hv⟩

end FloerAnalysis.Orientation

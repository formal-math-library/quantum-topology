import Canon.Lemmas.DefectTQFT.Gray.Drawing.CompCell

/-!
# The share of the steps done by a time

A step moves only in the middle half of its unit of time. The share of the steps done by a time
adds up over the steps how far each has moved; the drawing of a sequence only depends on it, it is
monotone, so it is constant between two times with the same share, and it adds up over composites.

## Main definitions and results

* `DefectTQFT.stepShare`, `DefectTQFT.stepShare_add`.
* `DefectTQFT.StepSequence.drawingAt_congr_share`.
* `DefectTQFT.exists_shareSplit`: the map into two windows keeps both shares.
* `DefectTQFT.StepSequence.exists_drawing_shareColumns`.
-/

noncomputable section

open Finset

namespace DefectTQFT

universe u

/-- The share of the first `m` steps done by the time `s`. -/
def stepShare (m : ℕ) (s : ℝ) : ℝ := ∑ i ∈ range m, ramp ((i : ℝ) + 1 / 4) (i + 3 / 4) s

/-- The share done by a time is monotone. -/
theorem monotone_stepShare (m : ℕ) : Monotone (stepShare m) := fun _ _ h =>
  sum_le_sum fun i _ => monotone_ramp (by linarith) h

/-- Before the first step has moved nothing is done. -/
theorem stepShare_of_le (m : ℕ) {s : ℝ} (h : s ≤ 1 / 4) : stepShare m s = 0 :=
  sum_eq_zero fun i _ => ramp_of_le (by linarith) (by linarith [i.cast_nonneg (α := ℝ)])

/-- After the last step has moved all are done. -/
theorem stepShare_of_ge {m : ℕ} {s : ℝ} (h : (m : ℝ) - 1 / 4 ≤ s) : stepShare m s = m := by
  refine (sum_congr rfl (g := fun _ : ℕ => (1 : ℝ)) fun i hi => ?_).trans (by simp)
  have : (i : ℝ) + 1 ≤ m := by exact_mod_cast mem_range.1 hi
  exact ramp_of_ge (by linarith) (by linarith)

/-- Of no steps nothing is done. -/
theorem stepShare_zero (s : ℝ) : stepShare 0 s = 0 := sum_range_zero _

/-- The share of consecutive steps adds up. -/
theorem stepShare_add (m n : ℕ) (s : ℝ) :
    stepShare (m + n) s = stepShare m s + stepShare n (s - m) := by
  rw [stepShare, sum_range_add, stepShare, stepShare]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  simp only [ramp]
  push_cast
  ring_nf

/-- The share is never negative. -/
theorem stepShare_nonneg (m : ℕ) (s : ℝ) : 0 ≤ stepShare m s :=
  sum_nonneg fun _ _ => (ramp_mem _ _ _).1

/-- The share is at most the number of steps. -/
theorem stepShare_le (m : ℕ) (s : ℝ) : stepShare m s ≤ m :=
  (sum_le_sum fun _ _ => (ramp_mem _ _ _).2).trans_eq (by simp)

/-- Between two times with the same share the share is the same. -/
theorem stepShare_eq_of_mem {m : ℕ} {s t r : ℝ} (h : stepShare m s = stepShare m t)
    (hr : r ∈ Set.uIcc s t) : stepShare m r = stepShare m s := by
  rcases le_total s t with hst | hst
  · rw [Set.uIcc_of_le hst] at hr
    exact le_antisymm ((monotone_stepShare m hr.2).trans_eq h.symm) (monotone_stepShare m hr.1)
  · rw [Set.uIcc_of_ge hst] at hr
    exact le_antisymm (monotone_stepShare m hr.2) (h.trans_le (monotone_stepShare m hr.1))

/-- A coordinate beyond the unit interval is not seen by the share. -/
theorem stepShare_clamp (m : ℕ) (v : ℝ) :
    stepShare m ((1 - max 0 (min 1 v)) * m) = stepShare m ((1 - v) * m) := by
  rcases le_total v 0 with h | h
  · rw [max_eq_left ((min_le_right _ _).trans h), stepShare_of_ge (by linarith),
      stepShare_of_ge (by nlinarith [m.cast_nonneg (α := ℝ)])]
  rcases le_total 1 v with h' | h'
  · rw [min_eq_left h', max_eq_right zero_le_one, stepShare_of_le m (by linarith),
      stepShare_of_le m (by nlinarith [m.cast_nonneg (α := ℝ)])]
  · rw [min_eq_right h', max_eq_right h]

/-- Two shares of a composite add up to that of the composite, so only see it. -/
theorem stepShare_eq_of_add {m n : ℕ} {t t' : ℝ}
    (h : stepShare (m + n) t = stepShare (m + n) t') :
    stepShare m t = stepShare m t' ∧ stepShare n (t - m) = stepShare n (t' - m) := by
  rw [stepShare_add, stepShare_add] at h
  rcases le_total t t' with hle | hle <;>
  · have := monotone_stepShare m hle
    have := monotone_stepShare n (sub_le_sub_right hle (m : ℝ))
    constructor <;> linarith

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b : D.Label 3}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  (glyph : Glyph A G) {f g : SurfaceWord A.data a b}

namespace StepSequence

/-- A drawing only depends on the share of its steps that is done. -/
theorem drawingAt_congr_share : ∀ {g : SurfaceWord A.data a b} (X : StepSequence G f g)
    {s t : ℝ}, stepShare X.gens.length s = stepShare X.gens.length t → ∀ x,
      X.drawingAt glyph s x = X.drawingAt glyph t x
  | _, .nil, _, _, _, _ => rfl
  | _, .cons p k, s, t, h, x => by
    set n := p.gens.length with hn
    have hlen : (StepSequence.cons p k).gens.length = n + 1 := by simp [gens, hn]
    rw [hlen] at h
    have key : ∀ s t, s ≤ t → stepShare (n + 1) s = stepShare (n + 1) t →
        (StepSequence.cons p k).drawingAt glyph s x =
          (StepSequence.cons p k).drawingAt glyph t x := by
      intro s t hst h
      rw [stepShare_add, stepShare_add] at h
      have h₁ : stepShare n s = stepShare n t := by
        linarith [monotone_stepShare n hst, monotone_stepShare 1 (sub_le_sub_right hst (n : ℝ))]
      have h₂ : stepShare 1 (s - n) = stepShare 1 (t - n) := by linarith
      have hk : s - n = t - n ∨ (s - n ≤ 1 / 4 ∧ t - n ≤ 1 / 4) ∨
          (3 / 4 ≤ s - n ∧ 3 / 4 ≤ t - n) := by
        simp only [stepShare, sum_range_one, Nat.cast_zero, zero_add, ramp] at h₂
        grind
      simp only [drawingAt, ← hn]
      split_ifs with hs ht ht
      · exact drawingAt_congr_share p h₁ x
      · rw [drawingAt_congr_share p (s := s) (t := n) ?_ x,
          drawingAt_of_quarter_le glyph p (by linarith) x,
          k.drawing_of_le_quarter glyph (by grind) x]
        rw [← hn, h₁, stepShare_of_ge (s := t) (by linarith),
          stepShare_of_ge (s := (n : ℝ)) (by linarith)]
      · linarith
      · rcases hk with hk | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [hk]
        · rw [k.drawing_of_le_quarter glyph h1, k.drawing_of_le_quarter glyph h2]
        · rw [k.drawing_of_quarter_le glyph h1, k.drawing_of_quarter_le glyph h2]
    rcases le_total s t with hst | hst
    exacts [key s t hst h, (key t s hst h.symm).symm]

end StepSequence

/-- The share done by a time is straight in the first and in the last quarter. -/
theorem isQuarterStraight_stepShare (m : ℕ) : IsQuarterStraight m (stepShare m) :=
  ⟨fun t ht => (stepShare_of_le m ht).trans (stepShare_of_le m (by norm_num)).symm,
    fun t ht => (stepShare_of_ge ht).trans (stepShare_of_ge (by linarith)).symm⟩

/-- Two sequences drawn one after the other are carried into two windows in which each has done
the same share. -/
theorem exists_shareSplit (m n : ℕ) : ∃ V : ℝ → ℝ, IsPiecewiseAffine V ∧ StrictMono V ∧
    (∀ y ≤ 0, V y = y) ∧ (∀ y, 1 ≤ y → V y = y + 1) ∧
    (∀ {α : Type u} (φ ψ : ℝ → α), IsQuarterStraight m φ → IsQuarterStraight n ψ → φ m = ψ 0 →
      ∀ y, (if (1 - y) * (m + n) ≤ (m : ℝ) then φ ((1 - y) * (m + n))
          else ψ ((1 - y) * (m + n) - m)) =
        if 1 ≤ V y then φ ((1 - innerCoord (V y - 1)) * m)
        else ψ ((1 - innerCoord (V y)) * n)) ∧
    ∀ y, stepShare m ((1 - innerCoord (V y - 1)) * m) = stepShare m ((1 - y) * (m + n)) ∧
      stepShare n ((1 - innerCoord (V y)) * n) = stepShare n ((1 - y) * (m + n) - m) := by
  obtain ⟨V, h1, h2, h3, h4, h5⟩ := exists_timeSplit m n
  refine ⟨V, h1, h2, h3, h4, fun φ ψ a b c y => h5 φ ψ a b c y, fun y => ?_⟩
  have q0 : stepShare n 0 = 0 := stepShare_of_le n (by norm_num)
  have hs := congrArg ULift.down (h5 (fun t => ULift.up.{u} (stepShare m t))
    (fun t => ULift.up.{u} ((m : ℝ) + stepShare n t))
    ⟨fun t ht => congrArg ULift.up ((isQuarterStraight_stepShare m).1 t ht),
      fun t ht => congrArg ULift.up ((isQuarterStraight_stepShare m).2 t ht)⟩
    ⟨fun t ht => congrArg ULift.up (by rw [(isQuarterStraight_stepShare n).1 t ht]),
      fun t ht => congrArg ULift.up (by rw [(isQuarterStraight_stepShare n).2 t ht])⟩
    (congrArg ULift.up (by rw [stepShare_of_ge (by linarith), q0, add_zero])) y)
  set σ := (1 - y) * ((m : ℝ) + n)
  simp only [innerCoord]
  have lo : ∀ t : ℝ, t ≤ 0 → stepShare n t = 0 := fun t ht => stepShare_of_le n (by linarith)
  have hi : ∀ t : ℝ, (m : ℝ) ≤ t → stepShare m t = m := fun t ht => stepShare_of_ge (by linarith)
  simp only [apply_ite ULift.down] at hs
  by_cases hv : 1 ≤ V y
  · rw [if_pos hv] at hs
    rw [lo ((1 - (2 * V y - 1 / 2)) * n)
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) n.cast_nonneg)]
    split_ifs at hs with hσ
    · exact ⟨hs.symm, (lo _ (by linarith)).symm⟩
    · have := stepShare_le m ((1 - (2 * (V y - 1) - 1 / 2)) * m)
      have := stepShare_nonneg n (σ - m)
      rw [hi σ (le_of_not_ge hσ)]
      constructor <;> linarith
  · rw [if_neg hv] at hs
    rw [hi ((1 - (2 * (V y - 1) - 1 / 2)) * m)
      (le_mul_of_one_le_left m.cast_nonneg (by linarith))]
    split_ifs at hs with hσ
    · rw [lo (σ - m) (by linarith)]
      have := stepShare_le m σ
      have := stepShare_nonneg n ((1 - (2 * V y - 1 / 2)) * n)
      constructor <;> linarith
    · exact ⟨(hi σ (le_of_not_ge hσ)).symm, by linarith⟩

namespace StepSequence

/-- A composite is drawn in two windows in each of which the piece has done its share. -/
theorem exists_drawing_shareColumns {f g h : SurfaceWord A.data a b} (X : StepSequence G f g)
    (Y : StepSequence G g h) : ∃ V : ℝ → ℝ, IsPiecewiseAffine V ∧ StrictMono V ∧
      (∀ y ≤ 0, V y = y) ∧ (∀ y, 1 ≤ y → V y = y + 1) ∧
      (∀ x y, (X.comp Y).drawing glyph x y =
        if 1 ≤ V y then X.drawing glyph x (innerCoord (V y - 1))
        else Y.drawing glyph x (innerCoord (V y))) ∧
      ∀ y, stepShare X.gens.length ((1 - innerCoord (V y - 1)) * X.gens.length) =
          stepShare X.gens.length ((1 - y) * (X.gens.length + Y.gens.length)) ∧
        stepShare Y.gens.length ((1 - innerCoord (V y)) * Y.gens.length) =
          stepShare Y.gens.length
            ((1 - y) * (X.gens.length + Y.gens.length) - X.gens.length) := by
  obtain ⟨V, h1, h2, h3, h4, h5, h6⟩ := exists_shareSplit.{u} X.gens.length Y.gens.length
  refine ⟨V, h1, h2, h3, h4, fun x y => ?_, h6⟩
  simp only [StepSequence.drawing, drawingAt_comp, length_gens_comp, Nat.cast_add]
  refine h5 _ _ (X.isQuarterStraight glyph x) (Y.isQuarterStraight glyph x) ?_ y
  exact (X.drawingAt_of_quarter_le glyph (by linarith) x).trans
    (Y.drawingAt_of_le_quarter glyph (by norm_num) x).symm

end StepSequence

end DefectTQFT

end

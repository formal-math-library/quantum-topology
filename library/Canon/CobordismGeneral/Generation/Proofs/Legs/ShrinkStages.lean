import Canon.CobordismGeneral.Generation.Proofs.Legs.StarShrink

/-!
# The stages of the shrink of a star family

Over the parameters times the interval the shrink first moves the positions, then raises the factor
of the last time to the given one, then lowers the scale to zero; so the factor is the given one
wherever the scale is less than one.

## Main definitions

* `CobordismGeneral.Generation.shrinkPhase`: the three phases of the interval.
* `CobordismGeneral.Generation.shrinkStage`: the stages.

## Main results

* `CobordismGeneral.Generation.shrinkStage_start`, `shrinkStage_finish`: the ends.
* `CobordismGeneral.Generation.shrinkStage_scale_or_factor`: the factor below scale one.
-/

open Set Canon Canon.Bordism CobordismLow

noncomputable section

namespace CobordismGeneral.Generation

variable {P : Type} [TopologicalSpace P]

/-- The phase from `i / 3` to `(i + 1) / 3` of the interval, as a time from zero to one. -/
def shrinkPhase (i : ℕ) : C(unitInterval, ℝ) :=
  ⟨fun t ↦ max 0 (min 1 (3 * (t : ℝ) - i)), by fun_prop⟩

/-- A phase lies between zero and one. -/
theorem shrinkPhase_mem (i : ℕ) (t : unitInterval) : shrinkPhase i t ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- The three phases have not begun at the start. -/
theorem shrinkPhase_zero (i : ℕ) : shrinkPhase i 0 = 0 := by
  simp [shrinkPhase]

/-- They are over at the end. -/
theorem shrinkPhase_one {i : ℕ} (hi : i ≤ 2) : shrinkPhase i 1 = 1 := by
  have h : (i : ℝ) ≤ 2 := by exact_mod_cast hi
  simp only [shrinkPhase, ContinuousMap.coe_mk, Icc.coe_one]
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

/-- A phase which has begun follows phases which are over. -/
theorem shrinkPhase_eq_one_of_ne_zero {i : ℕ} {t : unitInterval}
    (h : shrinkPhase (i + 1) t ≠ 0) : shrinkPhase i t = 1 := by
  have h' : 0 < 3 * (t : ℝ) - (i + 1 : ℕ) := lt_of_not_ge fun hle ↦ h <| by
    simp only [shrinkPhase, ContinuousMap.coe_mk]
    exact max_eq_left ((min_le_right _ _).trans hle)
  push_cast at h'
  simp only [shrinkPhase, ContinuousMap.coe_mk]
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

/-- **The stages of the shrink** with the factor `L`: the positions move, the factor rises to `L`
and the scale falls to zero, one after the other. -/
def shrinkStage (L : C(P, ℝ)) (hL : ∀ s, 1 ≤ L s) : BlowStage P (P × unitInterval) where
  base := ContinuousMap.fst
  shift := (shrinkPhase 0).comp ContinuousMap.snd
  scale := ⟨fun w ↦ 1 - shrinkPhase 2 w.2, by fun_prop⟩
  factor := ⟨fun w ↦ 1 + shrinkPhase 1 w.2 * (L w.1 - 1), by fun_prop⟩
  shift_mem w := shrinkPhase_mem 0 w.2
  scale_mem w := by
    obtain ⟨h₀, h₁⟩ := shrinkPhase_mem 2 w.2
    exact ⟨sub_nonneg.2 h₁, sub_le_self _ h₀⟩
  one_le_factor w := le_add_of_nonneg_right
    (mul_nonneg (shrinkPhase_mem 1 w.2).1 (sub_nonneg.2 (hL w.1)))
  shift_eq_one w hw := shrinkPhase_eq_one_of_ne_zero fun h ↦ by
    have h₂ : shrinkPhase 2 w.2 ≠ 0 := fun h' ↦ hw (by
      change 1 - shrinkPhase 2 w.2 = 1
      rw [h', sub_zero])
    exact zero_ne_one (h.symm.trans (shrinkPhase_eq_one_of_ne_zero h₂))

variable (L : C(P, ℝ)) (hL : ∀ s, 1 ≤ L s)

/-- **The start**: positions, times and factor are those given. -/
theorem shrinkStage_start (s : P) : (shrinkStage L hL).shift (s, 0) = 0 ∧
    (shrinkStage L hL).scale (s, 0) = 1 ∧ (shrinkStage L hL).factor (s, 0) = 1 := by
  refine ⟨shrinkPhase_zero 0, ?_, ?_⟩
  · change 1 - shrinkPhase 2 0 = 1
    rw [shrinkPhase_zero, sub_zero]
  · change 1 + shrinkPhase 1 0 * (L s - 1) = 1
    rw [shrinkPhase_zero, zero_mul, add_zero]

/-- **The end**: moved positions, the factor `L` and scale zero. -/
theorem shrinkStage_finish (s : P) : (shrinkStage L hL).shift (s, 1) = 1 ∧
    (shrinkStage L hL).scale (s, 1) = 0 ∧ (shrinkStage L hL).factor (s, 1) = L s := by
  refine ⟨shrinkPhase_one (by norm_num), ?_, ?_⟩
  · change 1 - shrinkPhase 2 1 = 0
    rw [shrinkPhase_one le_rfl, sub_self]
  · change 1 + shrinkPhase 1 1 * (L s - 1) = L s
    rw [shrinkPhase_one (by norm_num)]
    ring

/-- Where the scale is not one the factor is the given one. -/
theorem shrinkStage_scale_or_factor (w : P × unitInterval) :
    (shrinkStage L hL).scale w = 1 ∨ (shrinkStage L hL).factor w = L w.1 :=
  (em (shrinkPhase 2 w.2 = 0)).imp
    (fun h ↦ show 1 - shrinkPhase 2 w.2 = 1 by rw [h, sub_zero])
    fun h ↦ show 1 + shrinkPhase 1 w.2 * (L w.1 - 1) = L w.1 by
      rw [shrinkPhase_eq_one_of_ne_zero h]
      ring

end CobordismGeneral.Generation

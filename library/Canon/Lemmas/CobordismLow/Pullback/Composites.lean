import Canon.Lemmas.CobordismLow.Padding
import Canon.Lemmas.CobordismLow.Pullback.Backwards
import Canon.Lemmas.CobordismLow.Pullback.Pieces
import Canon.Lemmas.CobordismLow.Pullback.Steps

/-!
# Composites of a framed 1-bordism with its dual

The composites of a framed 1-bordism, the 1-bordism run backwards and the sheets of twice its
length are pull-backs of the 1-bordism along sums of clamped times.

## Main results

* `CobordismLow.FramedBordism.IsCollared.clamps`: the values of clamped times.
* `CobordismLow.FramedBordism.isAlong_comp_rightDual`,
  `CobordismLow.FramedBordism.isAlong_rightDual_comp`: the two composites with the dual.
* `CobordismLow.FramedBordism.isAlong_comp_rightDual_comp`,
  `CobordismLow.FramedBordism.isAlong_rightDual_comp_rightDual`: the two triple composites.
-/

noncomputable section

namespace CobordismLow

namespace FramedBordism

variable {X Y : FramedPoints} {M : FramedBordism X Y} {δ : ℝ}

/-- The values of the clamped time and of its translates by one and two lengths. -/
theorem IsCollared.clamps (hM : M.IsCollared δ) (t : ℝ) :
    let c := clamp δ M.length
    let P : ℝ → Prop := fun t ↦ 0 ≤ c t ∧ c t ≤ M.length ∧ (t ≤ 0 → c t = 0) ∧
      (M.length ≤ t → c t = M.length) ∧ (t ≤ δ / 2 → c t ≤ δ / 2) ∧
        (M.length - δ / 2 ≤ t → M.length - δ / 2 ≤ c t) ∧
          (δ / 2 ≤ t → t ≤ M.length - δ / 2 → c t = t)
    0 < δ ∧ 8 * δ ≤ M.length ∧ P t ∧ P (t - M.length) ∧ P (t - 2 * M.length) := by
  have hδ := hM.pos
  have hℓ := hM.le_length
  have h3 := clamp_eq_self (ℓ := M.length) hδ (t := δ / 2) ⟨le_rfl, by linarith⟩
  have h4 := clamp_eq_self (ℓ := M.length) hδ (t := M.length - δ / 2) ⟨by linarith, le_rfl⟩
  have hm := monotone_clamp hδ hℓ
  have key : ∀ t, 0 ≤ clamp δ M.length t ∧ clamp δ M.length t ≤ M.length := fun t ↦
    ⟨(clamp_of_nonpos hδ hℓ (min_le_right t 0)).symm.trans_le (hm (min_le_left t 0)),
      (hm (le_max_left t M.length)).trans_eq (clamp_of_le hδ hℓ (le_max_right t M.length))⟩
  intro c P
  have hP : ∀ t, P t := fun t ↦ ⟨(key t).1, (key t).2, clamp_of_nonpos hδ hℓ, clamp_of_le hδ hℓ,
    fun h ↦ (hm h).trans_eq h3, fun h ↦ h4.symm.trans_le (hm h),
    fun h h' ↦ clamp_eq_self hδ ⟨h, h'⟩⟩
  exact ⟨hδ, hℓ, hP _, hP _, hP _⟩

/-- The 1-bordism run backwards. -/
theorem isAlong_rightDual (hM : M.IsCollared δ) :
    IsAlong hM (fun t ↦ M.length - t) (M.rightDual hM).toSurface :=
  isAlong_along isRegular_sub_snd fun _ _ ↦ rfl

/-- The 1-bordism followed by its dual. -/
theorem isAlong_comp_rightDual (hM : M.IsCollared δ) :
    IsAlong hM (fun t ↦ clamp δ M.length t - clamp δ M.length (t - M.length))
      (M.comp (M.rightDual hM)).toSurface := by
  refine (isAlong_self hM).comp (isAlong_rightDual hM) (fun t _ ↦ ?_) fun t _ ↦ ?_ <;>
  · have := hM.clamps t
    unfold SameValue
    grind

/-- The dual followed by the 1-bordism. -/
theorem isAlong_rightDual_comp (hM : M.IsCollared δ) :
    IsAlong hM (fun t ↦ M.length - (clamp δ M.length t - clamp δ M.length (t - M.length)))
      ((M.rightDual hM).comp M).toSurface := by
  have hr : (M.rightDual hM).length = M.length := rfl
  refine (isAlong_rightDual hM).comp (isAlong_self hM) (fun t _ ↦ ?_) fun t _ ↦ ?_ <;>
  · have := hM.clamps t
    unfold SameValue
    grind

/-- The 1-bordism after a sheet of twice its length. -/
theorem isAlong_cylinder_comp (hM : M.IsCollared δ) (h : 0 ≤ 2 * M.length) :
    IsAlong hM (fun t ↦ clamp δ M.length (t - 2 * M.length))
      ((cylinder X (2 * M.length) h).comp M).toSurface := by
  have hr : (cylinder X (2 * M.length) h).length = 2 * M.length := rfl
  refine IsAlong.comp (isAlong_source hM) (isAlong_self hM) (fun t _ ↦ ?_) fun t _ ↦ ?_ <;>
  · have := hM.clamps t
    unfold SameValue
    grind

/-- The 1-bordism before a sheet of twice its length. -/
theorem isAlong_comp_cylinder (hM : M.IsCollared δ) (h : 0 ≤ 2 * M.length) :
    IsAlong hM (clamp δ M.length) (M.comp (cylinder Y (2 * M.length) h)).toSurface := by
  refine IsAlong.comp (isAlong_self hM) (isAlong_target hM) (fun t _ ↦ ?_) fun t _ ↦ ?_ <;>
  · have := hM.clamps t
    unfold SameValue
    grind

/-- The dual after a sheet of twice the length. -/
theorem isAlong_cylinder_comp_rightDual (hM : M.IsCollared δ) (h : 0 ≤ 2 * M.length) :
    IsAlong hM (fun t ↦ M.length - clamp δ M.length (t - 2 * M.length))
      ((cylinder Y (2 * M.length) h).comp (M.rightDual hM)).toSurface := by
  have hr : (cylinder Y (2 * M.length) h).length = 2 * M.length := rfl
  refine IsAlong.comp (isAlong_target hM) (isAlong_rightDual hM) (fun t _ ↦ ?_) fun t _ ↦ ?_ <;>
  · have := hM.clamps t
    unfold SameValue
    grind

/-- The dual before a sheet of twice the length. -/
theorem isAlong_rightDual_comp_cylinder (hM : M.IsCollared δ) (h : 0 ≤ 2 * M.length) :
    IsAlong hM (fun t ↦ M.length - clamp δ M.length t)
      ((M.rightDual hM).comp (cylinder X (2 * M.length) h)).toSurface := by
  have hr : (M.rightDual hM).length = M.length := rfl
  refine IsAlong.comp (isAlong_rightDual hM) (isAlong_source hM) (fun t _ ↦ ?_) fun t _ ↦ ?_ <;>
  · have := hM.clamps t
    unfold SameValue
    grind

/-- The 1-bordism, its dual and the 1-bordism again. -/
theorem isAlong_comp_rightDual_comp (hM : M.IsCollared δ) :
    IsAlong hM (fun t ↦ clamp δ M.length t - clamp δ M.length (t - M.length) +
      clamp δ M.length (t - 2 * M.length)) ((M.comp (M.rightDual hM)).comp M).toSurface := by
  have hr : (M.comp (M.rightDual hM)).length = M.length + M.length := rfl
  refine (isAlong_comp_rightDual hM).comp (isAlong_self hM) (fun t _ ↦ ?_) fun t _ ↦ ?_ <;>
  · have := hM.clamps t
    unfold SameValue
    grind

/-- The dual, the 1-bordism and the dual again. -/
theorem isAlong_rightDual_comp_rightDual (hM : M.IsCollared δ) :
    IsAlong hM (fun t ↦ M.length - (clamp δ M.length t - clamp δ M.length (t - M.length) +
      clamp δ M.length (t - 2 * M.length)))
        (((M.rightDual hM).comp M).comp (M.rightDual hM)).toSurface := by
  have hr : ((M.rightDual hM).comp M).length = M.length + M.length := rfl
  refine (isAlong_rightDual_comp hM).comp (isAlong_rightDual hM) (fun t _ ↦ ?_) fun t _ ↦ ?_ <;>
  · have := hM.clamps t
    unfold SameValue
    grind

end FramedBordism

end CobordismLow

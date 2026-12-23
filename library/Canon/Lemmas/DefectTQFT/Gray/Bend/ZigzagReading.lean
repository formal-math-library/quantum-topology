/-
The sequences read by a zigzag at its three levels.
-/
import Canon.Lemmas.DefectTQFT.Gray.Bend.ZigzagMark

/-!
# The sequences of a zigzag

Along the middle coordinate in thirds a zigzag shows a diagram at the bottom and at the top and,
in between, the diagram, its dagger and the diagram again one after another; the mirrored zigzag
shows the dagger, the diagram and the dagger.

## Main results

* `DefectTQFT.zigzagLevel_clamp_low`, `DefectTQFT.zigzagLevel_clamp_high`: the two bands of a
  zigzag do not see the level beyond them.
* `DefectTQFT.zigzag_read_bottom`, `DefectTQFT.zigzag_read_middle`,
  `DefectTQFT.zigzag_read_top`.
* `DefectTQFT.drawing_zigzag_middle`, `DefectTQFT.drawing_mirrorZigzag_middle`.
-/

noncomputable section

open Set

namespace DefectTQFT

universe u

/-- Up to the middle layer the collapsed level is the nearest one of the unit interval. -/
theorem zigzagLevel_clamp_low {Z : ℝ} (hZ : Z ≤ 5 / 2) :
    zigzagLevel (3 / 2) (max 0 (min (7 / 2) Z)) = max 0 (min 1 Z) := by
  simp only [zigzagLevel]; grind

/-- From the middle layer on the collapsed level is the nearest one of the second unit. -/
theorem zigzagLevel_clamp_high {Z : ℝ} (hZ : -3 / 2 ≤ Z) :
    zigzagLevel (3 / 2) (max 0 (min (7 / 2) (5 / 2 + Z))) = 1 + max 0 (min 1 Z) := by
  simp only [zigzagLevel]; grind

section Read

variable {θ η y Z : ℝ} (hη : 0 < η) (hηθ : 3 * η ≤ θ) (hθ : θ ≤ 1 / 4)
include hη hηθ hθ

/-- A reading of a zigzag follows from the middle of the interval. -/
theorem zigzag_read {ρ : ℝ → ℝ} (hlow : ∀ u ≤ η, ρ u ≤ θ) (hhigh : ∀ u, 1 - η ≤ u → 1 - θ ≤ ρ u)
    (hmid : y ∈ Icc η (1 - η) → ∀ Y, zigzagCoord (4 / η) θ (y, Z) = Y →
      marginClamp θ (zigzagHeight (3 / 2) Y (max 0 (min (7 / 2) Z))) = marginClamp θ (ρ y)) :
    marginClamp θ (zigzagHeight (3 / 2) (zigzagCoord (4 / η) θ (y, Z))
      (max 0 (min (7 / 2) Z))) = marginClamp θ (ρ y) ∧
      (marginClamp θ (ρ y) ∈ Ioo θ (1 - θ) → y ∈ Icc η (1 - η)) := by
  rcases le_or_gt y η with h | h
  · rw [marginClamp_zigzag_low hη hηθ hθ h, marginClamp_eq_low (hlow y h)]
    exact ⟨rfl, fun h' => absurd h'.1 (lt_irrefl θ)⟩
  rcases le_or_gt (1 - η) y with h' | h'
  · rw [marginClamp_eq_high hθ (hhigh y h')]
    refine ⟨?_, fun h'' => absurd h''.2 (lt_irrefl _)⟩
    rcases le_or_gt y 1 with h1 | h1
    · exact marginClamp_zigzag_high hη hηθ hθ h' h1
    refine marginClamp_eq_high hθ ?_
    have hK : (5 : ℝ) ≤ 4 / η := by rw [le_div_iff₀ hη]; linarith
    rw [(zigzagCoord_outside (θ := θ) hK (.inr h1.le)).2, if_neg (by linarith), zigzagHeight]
    refine le_max_of_le_right ?_
    nlinarith [le_max_left (0 : ℝ) (zigzagLevel (3 / 2) (max 0 (min (7 / 2) Z)) - 1)]
  · exact ⟨hmid ⟨h.le, h'.le⟩ _ rfl, fun _ => ⟨h.le, h'.le⟩⟩

omit hηθ hθ in
/-- In the middle of the interval the coordinate is the shifted one. -/
theorem zigzagCoord_of_mem (hy : y ∈ Icc η (1 - η)) :
    zigzagCoord (4 / η) θ (y, Z) = y + zigzagShift θ y Z := by
  have hc : max 0 (min 1 y) = y := by
    rw [min_eq_right (by linarith [hy.2]), max_eq_right (by linarith [hy.1])]
  have hs := zigzagShift_mem (c := y) ⟨by linarith [hy.1], by linarith [hy.2]⟩ θ Z
  have h4 : ∀ u, η ≤ u → 4 ≤ 4 / η * u := fun u hu => by
    rw [div_mul_eq_mul_div, le_div_iff₀ hη]; linarith
  rw [zigzagCoord, hc]
  exact legRamp_of_mem (h4 y hy.1) (h4 _ (by linarith [hy.2])) (by linarith [hs.1, hy.1])
    (by linarith [hs.2, hy.2])

/-- At the bottom a zigzag shows its right leg. -/
theorem zigzag_read_bottom (hZ : Z ≤ 0) :
    marginClamp θ (zigzagHeight (3 / 2) (zigzagCoord (4 / η) θ (y, Z))
      (max 0 (min (7 / 2) Z))) = marginClamp θ y ∧
      (marginClamp θ y ∈ Ioo θ (1 - θ) → 2 < zigzagCoord (4 / η) θ (y, Z)) := by
  obtain ⟨e, k⟩ := zigzag_read (ρ := fun u => u) (y := y) (Z := Z) hη hηθ hθ
    (fun u hu => by linarith) (fun u hu => by linarith) fun hy Y hY => by
    rw [zigzagCoord_of_mem hη hy, zigzagShift_bottom
      ⟨by linarith [hy.1], by linarith [hy.2]⟩ (by linarith) hZ] at hY
    have eL : zigzagLevel (3 / 2) 0 = 0 := by norm_num [zigzagLevel]
    have hu : min Y (0 - |Y - 1|) ≤ y := by
      refine (min_le_right _ _).trans ?_
      linarith [abs_nonneg (Y - 1), hy.1]
    subst hY
    rw [max_eq_left ((min_le_right _ _).trans hZ), zigzagHeight, eL,
      max_eq_left (show (0 : ℝ) - 1 ≤ 0 by norm_num), add_zero, show y + 2 - 2 = y by ring,
      max_eq_right hu]
  refine ⟨e, fun h => ?_⟩
  have hy := k h
  rw [zigzagCoord_of_mem hη hy, zigzagShift_bottom
    ⟨by linarith [hy.1], by linarith [hy.2]⟩ (by linarith) hZ]
  linarith [hy.1]

/-- At the top a zigzag shows its left leg. -/
theorem zigzag_read_top (hZ : 7 / 2 ≤ Z) :
    marginClamp θ (zigzagHeight (3 / 2) (zigzagCoord (4 / η) θ (y, Z))
      (max 0 (min (7 / 2) Z))) = marginClamp θ y ∧
      (marginClamp θ y ∈ Ioo θ (1 - θ) → zigzagCoord (4 / η) θ (y, Z) < 1) := by
  obtain ⟨e, k⟩ := zigzag_read (ρ := fun u => u) (y := y) (Z := Z) hη hηθ hθ
    (fun u hu => by linarith) (fun u hu => by linarith) fun hy Y hY => by
    rw [zigzagCoord_of_mem hη hy, zigzagShift_top
      ⟨by linarith [hy.1], by linarith [hy.2]⟩ (by linarith) (by linarith) hZ, add_zero] at hY
    have eL : zigzagLevel (3 / 2) (7 / 2) = 2 := by norm_num [zigzagLevel]
    subst hY
    rw [min_eq_left hZ, max_eq_right (by norm_num), zigzagHeight, eL,
      abs_of_nonpos (by linarith [hy.2]), min_eq_left (by linarith),
      max_eq_left (by rw [max_eq_right (by norm_num : (0 : ℝ) ≤ 2 - 1)]; linarith)]
  refine ⟨e, fun h => ?_⟩
  have hy := k h
  rw [zigzagCoord_of_mem hη hy, zigzagShift_top
    ⟨by linarith [hy.1], by linarith [hy.2]⟩ (by linarith) (by linarith) hZ]
  linarith [hy.2]

/-- In between a zigzag shows its legs in thirds. -/
theorem zigzag_read_middle (hZ : Z ∈ Icc 1 (5 / 2)) :
    marginClamp θ (zigzagHeight (3 / 2) (zigzagCoord (4 / η) θ (y, Z))
      (max 0 (min (7 / 2) Z))) = marginClamp θ (zigzagHeight (3 / 2) (3 * y) 1) ∧
      (marginClamp θ (zigzagHeight (3 / 2) (3 * y) 1) ∈ Ioo θ (1 - θ) →
        zigzagCoord (4 / η) θ (y, Z) = 3 * y) := by
  have eL : zigzagLevel (3 / 2) 1 = 1 := by norm_num [zigzagLevel]
  have eZ : zigzagLevel (3 / 2) (max 0 (min (7 / 2) Z)) = 1 := by
    rw [zigzagLevel_clamp_low hZ.2, min_eq_left hZ.1, max_eq_right zero_le_one]
  have h3 : ∀ u, u ∈ Icc η (1 - η) → zigzagCoord (4 / η) θ (u, Z) = 3 * u := fun u hu => by
    rw [zigzagCoord_of_mem hη hu, zigzagShift_middle
      ⟨by linarith [hu.1], by linarith [hu.2]⟩ (by linarith)
      ⟨by linarith [hZ.1], by linarith [hZ.2]⟩]
    ring
  have low : ∀ u ≤ η, zigzagHeight (3 / 2) (3 * u) 1 ≤ θ := fun u hu => by
    rw [zigzagHeight, eL]
    exact max_le ((min_le_left _ _).trans (by linarith)) (by simp; linarith)
  have high : ∀ u, 1 - η ≤ u → 1 - θ ≤ zigzagHeight (3 / 2) (3 * u) 1 := fun u hu => by
    rw [zigzagHeight, eL]
    exact le_max_of_le_right (by simp; linarith)
  obtain ⟨e, k⟩ := zigzag_read (ρ := fun u => zigzagHeight (3 / 2) (3 * u) 1) (y := y) (Z := Z)
    hη hηθ hθ low high fun hy Y hY => by
      rw [h3 y hy] at hY
      simp only [zigzagHeight, eZ, eL, ← hY]
  exact ⟨e, fun h => h3 y (k h)⟩

end Read

section Apply

variable {L : Fin 4 → Type u} {draw : ℝ → ℝ → Mark L} {r : ℝ × ℝ → ℝ} {up : Set (ℝ × ℝ)}
  {x y z : ℝ}

/-- A level picture where it is upright. -/
theorem levelMark_of_mem (h : (y, z) ∈ up) :
    levelMark draw r up ![x, y, z] = draw x (r (y, z)) :=
  if_pos h

/-- A level picture where it is reversed. -/
theorem levelMark_of_notMem (h : (y, z) ∉ up) :
    levelMark draw r up ![x, y, z] = (draw x (r (y, z))).reverseLine :=
  if_neg h

end Apply

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b : D.Label 3}
  {f g : SurfaceWord A.data a b} (X : FoldedSequence f g)

/-- A diagram, its dagger and the diagram again are the middle of a zigzag. -/
theorem drawing_zigzag_middle (x y : ℝ) :
    (StepSequence.comp X (StepSequence.comp (FoldedSequence.dagger X) X)).drawing
        FoldedLabel.glyph x y =
      zigzagMark (X.drawing FoldedLabel.glyph) ![x, 3 * y, 1] := by
  have eL : zigzagLevel (3 / 2) 1 = 1 := by norm_num [zigzagLevel]
  have hd : (StepSequence.gens (FoldedSequence.dagger X)).length = X.gens.length :=
    FoldedSequence.length_gens_dagger X
  have plain : ∀ v, v ≤ 0 ∨ 1 ≤ v → (X.drawing FoldedLabel.glyph x v).reverseLine =
      X.drawing FoldedLabel.glyph x v := fun v hv => by
    rcases hv with hv | hv
    · rw [X.drawing_of_nonpos _ hv, SurfaceWord.reverseLine_drawing_eq]
    · rw [X.drawing_of_one_le _ hv, SurfaceWord.reverseLine_drawing_eq]
  have lhs : (StepSequence.comp X (StepSequence.comp (FoldedSequence.dagger X) X)).drawing
      FoldedLabel.glyph x y =
      if 2 / 3 ≤ y then X.drawing FoldedLabel.glyph x (3 * y - 2)
      else if 3 * y / 2 < 1 / 2 then X.drawing FoldedLabel.glyph x (2 * (3 * y / 2))
      else (X.drawing FoldedLabel.glyph x (2 - 2 * (3 * y / 2))).reverseLine := by
    rw [← drawing_dagger_comp]
    simp only [StepSequence.drawing, StepSequence.length_gens_comp, hd, Nat.cast_add,
      StepSequence.drawingAt_comp FoldedLabel.glyph X]
    rcases Nat.eq_zero_or_pos X.gens.length with hn | hpos
    · obtain _ | ⟨p, s⟩ := X
      · simp [StepSequence.gens]
        intro
        simp [StepSequence.drawingAt, StepSequence.comp, FoldedSequence.dagger]
      · simp [StepSequence.gens] at hn
    have hn : (0 : ℝ) < X.gens.length := by exact_mod_cast hpos
    by_cases h : 2 / 3 ≤ y
    · rw [if_pos h, if_pos (by nlinarith)]
      congr 1; ring
    · rw [if_neg h, if_neg (by nlinarith [not_le.1 h])]
      congr 1; ring
  have eZ : zigzagLevel (3 / 2) (max (0 : ℝ) (min (7 / 2) 1)) = 1 := by norm_num [zigzagLevel]
  rw [lhs, zigzagMark]
  rcases le_or_gt (2 / 3) y with h | h
  · rw [if_pos h, levelMark_of_mem (show 3 * y ∉ Ioo 1 2 from fun hh => by linarith [hh.2])]
    simp only [zigzagHeight, eZ, sub_self, max_self, add_zero]
    rw [max_eq_right]
    exact (min_le_right _ _).trans (by rw [abs_of_nonneg (by linarith)]; linarith)
  rw [if_neg h.not_ge]
  rcases lt_or_ge (3 * y) 1 with h' | h'
  · rw [if_pos (by linarith),
      levelMark_of_mem (show 3 * y ∉ Ioo 1 2 from fun hh => by linarith [hh.1])]
    simp only [zigzagHeight, eZ, sub_self, max_self, add_zero]
    rw [abs_of_nonpos (by linarith), min_eq_left (by linarith), max_eq_left (by linarith)]
    congr 1; ring
  · rw [if_neg (by linarith)]
    rcases h'.eq_or_lt with e | e
    · rw [levelMark_of_mem (show 3 * y ∉ Ioo 1 2 from fun hh => by linarith [hh.1])]
      simp only [zigzagHeight, eZ, sub_self, max_self, add_zero]
      norm_num [← e]
      exact plain _ (.inr le_rfl)
    · rw [levelMark_of_notMem (show ¬3 * y ∉ Ioo 1 2 from fun hh => hh ⟨e, by linarith⟩)]
      simp only [zigzagHeight, eZ, sub_self, max_self, add_zero]
      rw [abs_of_nonneg (by linarith), min_eq_right (by linarith), max_eq_left (by linarith)]
      congr 2; ring

/-- The dagger, the diagram and the dagger again are the middle of a mirrored zigzag. -/
theorem drawing_mirrorZigzag_middle (x y : ℝ) :
    (StepSequence.comp (FoldedSequence.dagger X)
      (StepSequence.comp X (FoldedSequence.dagger X))).drawing
        FoldedLabel.glyph x y =
      mirrorZigzagMark (X.drawing FoldedLabel.glyph) ![x, 3 * y, 1] := by
  have eL : zigzagLevel (3 / 2) 1 = 1 := by norm_num [zigzagLevel]
  have hd : (StepSequence.gens (FoldedSequence.dagger X)).length = X.gens.length :=
    FoldedSequence.length_gens_dagger X
  have plain : ∀ v, v ≤ 0 ∨ 1 ≤ v → (X.drawing FoldedLabel.glyph x v).reverseLine =
      X.drawing FoldedLabel.glyph x v := fun v hv => by
    rcases hv with hv | hv
    · rw [X.drawing_of_nonpos _ hv, SurfaceWord.reverseLine_drawing_eq]
    · rw [X.drawing_of_one_le _ hv, SurfaceWord.reverseLine_drawing_eq]
  have lhs : (StepSequence.comp (FoldedSequence.dagger X)
      (StepSequence.comp X (FoldedSequence.dagger X))).drawing FoldedLabel.glyph x y =
      if 2 / 3 ≤ y then (X.drawing FoldedLabel.glyph x (3 - 3 * y)).reverseLine
      else if 1 / 2 ≤ 3 * y / 2 then X.drawing FoldedLabel.glyph x (2 * (3 * y / 2) - 1)
      else (X.drawing FoldedLabel.glyph x (1 - 2 * (3 * y / 2))).reverseLine := by
    rw [← drawing_comp_dagger]
    simp only [StepSequence.drawing, StepSequence.length_gens_comp, hd, Nat.cast_add,
      StepSequence.drawingAt_comp FoldedLabel.glyph (FoldedSequence.dagger X),
      FoldedSequence.drawingAt_dagger (fun s => FoldedLabel.glyph_dagger s)]
    rcases Nat.eq_zero_or_pos X.gens.length with hn | hpos
    · obtain _ | ⟨p, s⟩ := X
      · simp [StepSequence.gens]
        intro
        simp [StepSequence.drawingAt, StepSequence.comp, FoldedSequence.dagger,
          SurfaceWord.reverseLine_drawing_eq]
      · simp [StepSequence.gens] at hn
    have hn : (0 : ℝ) < X.gens.length := by exact_mod_cast hpos
    by_cases h : 2 / 3 ≤ y
    · rw [if_pos h, if_pos (by nlinarith)]
      congr 2; ring
    · rw [if_neg h, if_neg (by nlinarith [not_le.1 h])]
      congr 1; ring
  have eZ : zigzagLevel (3 / 2) (max (0 : ℝ) (min (7 / 2) 1)) = 1 := by norm_num [zigzagLevel]
  rw [lhs, mirrorZigzagMark]
  rcases lt_or_ge (3 * y) 1 with h' | h'
  · rw [if_neg (by linarith), if_neg (by linarith),
      levelMark_of_notMem (show 3 * y ∉ Icc 1 2 from fun hh => by linarith [hh.1])]
    simp only [zigzagHeight, eZ, sub_self, max_self, add_zero]
    rw [max_eq_right]
    · congr 2; ring
    exact (min_le_right _ _).trans (by rw [abs_of_nonneg (by linarith)]; linarith)
  rcases le_or_gt (2 / 3) y with h | h
  · rw [if_pos h]
    rcases h.eq_or_lt with e | e
    · rw [levelMark_of_mem (show 3 * y ∈ Icc 1 2 from ⟨by linarith, by linarith⟩)]
      simp only [zigzagHeight, eZ, sub_self, max_self, add_zero]
      norm_num [← e]
      exact plain _ (.inr le_rfl)
    · rw [levelMark_of_notMem (show 3 * y ∉ Icc 1 2 from fun hh => by linarith [hh.2])]
      simp only [zigzagHeight, eZ, sub_self, max_self, add_zero]
      rw [abs_of_nonpos (by linarith), min_eq_left (by linarith), max_eq_left (by linarith)]
  · rw [if_neg h.not_ge, if_pos (by linarith),
      levelMark_of_mem (show 3 * y ∈ Icc 1 2 from ⟨h', by linarith⟩)]
    simp only [zigzagHeight, eZ, sub_self, max_self, add_zero]
    rw [abs_of_nonneg (by linarith), min_eq_right (by linarith), max_eq_left (by linarith)]
    congr 1; ring

end DefectTQFT

end

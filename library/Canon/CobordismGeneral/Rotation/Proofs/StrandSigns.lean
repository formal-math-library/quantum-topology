import Canon.CobordismGeneral.Rotation.Proofs.BandSigns

/-!
# The numbers of the strands and of the bands they end in

Over the middle intervals the straight extension of the lowest strand of the kink and that of the
first band are the same bordism at every point of the path between them, so they have the same
number in a sign reading; so do the highest strand and the last band.

## Main results

* `CobordismGeneral.Rotation.straightSign_congr`: straight arcs that agree over the intervals
  have the same number.
* `CobordismGeneral.Rotation.straightSign_lowStraight`, `straightSign_highStraight`: the strands
  and the bands.
-/

open CategoryTheory Opposite HigherBord HigherCat

noncomputable section

namespace CobordismGeneral.Rotation

variable {n r : ℕ} (R : SignReading (PBordFrGamma (n + 2) (n + 2)))

/-- Two straight arcs that agree on an open set, outside which both are on one and the same side
of the intervals, have the same number. -/
theorem straightSign_congr (X Y : StraightArc r) (J : VertexBox n (op (zeroIndex (n + 2))))
    {W : Set ℝ} (hW : IsOpen W) (hp : ∀ a ∈ W, X.pos a = Y.pos a)
    (hh : ∀ a ∈ W, X.height a = Y.height a) (hθ : ∀ a ∈ W, X.angle a = Y.angle a)
    (hout : ∀ a ∉ W,
      (X.height a ≤ (J 0).a 0 (ExtSimplex.vertex 0) ∧
          Y.height a ≤ (J 0).a 0 (ExtSimplex.vertex 0)) ∨
        ((J 0).b 0 (ExtSimplex.vertex 0) ≤ X.height a ∧
          (J 0).b 0 (ExtSimplex.vertex 0) ≤ Y.height a)) :
    straightSign R X J = straightSign R Y J := by
  have hJ : ![J, J] = fun _ => J := funext fun i => by fin_cases i <;> rfl
  have hcell : straightCell ![X, Y] ![J, J] = straightCell ![X, X] ![J, J] := by
    refine straightTuple_congr ![X, Y] ![X, X] ![J, J] hW (fun i a ha => ?_) (fun i a ha => ?_)
      (fun i a ha => ?_) fun a ha E hE => ?_
    · fin_cases i
      · rfl
      · exact (hp a ha).symm
    · fin_cases i
      · rfl
      · exact (hh a ha).symm
    · fin_cases i
      · rfl
      · exact (hθ a ha).symm
    · have hb : (J 0).b (Fin.last _) (ExtSimplex.vertex 0) = (J 0).b 0 (ExtSimplex.vertex 0) := rfl
      rw [hJ]
      rcases hout a ha with h | h
      · refine Or.inl fun i => ?_
        rcases hE with rfl | rfl <;> fin_cases i <;> first | exact h.1 | exact h.2
      · refine Or.inr fun i => ?_
        rcases hE with rfl | rfl <;> fin_cases i <;> first | exact h.1 | exact h.2
  have h := val_straightCell R X Y J J
  rw [hcell, val_straightCell_const] at h
  grind

/-- Outside a parameter interval at whose ends the height is past the middle interval, so are the
parameters beyond them. -/
theorem StraightArc.height_outside (X : StraightArc r) {c d u v a : ℝ} (hc : X.height c ≤ u)
    (hd : v ≤ X.height d) (ha : a ∉ Set.Ioo c d) :
    X.height a ≤ u ∧ a ≤ c ∨ v ≤ X.height a ∧ d ≤ a := by
  have hm : StrictMono X.height := strictMono_of_deriv_pos X.deriv_height_pos
  by_cases h : c < a
  · have hda : d ≤ a := not_lt.1 fun had => ha ⟨h, had⟩
    exact Or.inr ⟨hd.trans (hm.monotone hda), hda⟩
  · exact Or.inl ⟨(hm.monotone (not_lt.1 h)).trans hc, not_lt.1 h⟩

/-- Strands and bands that are the kink near the middle have the same number there. -/
theorem straightSign_eq_of_kink (X Y : StraightArc r) {m : ℝ}
    (hp : ∀ a, X.pos a = Y.pos a) (hθ : ∀ a, X.angle a = Y.angle a)
    (hX : ∀ a ∈ Set.Icc (m - 1 / 2) (m + 1 / 2), X.height a = kinkHeight a)
    (hY : ∀ a ∈ Set.Icc (m - 1 / 2) (m + 1 / 2), Y.height a = kinkHeight a)
    (h₁ : kinkHeight (m - 1 / 2) ≤ -(1 / 16)) (h₂ : 1 / 16 ≤ kinkHeight (m + 1 / 2)) :
    straightSign R X (bandBox n) = straightSign R Y (bandBox n) := by
  have hl : m - 1 / 2 ∈ Set.Icc (m - 1 / 2) (m + 1 / 2) := Set.left_mem_Icc.2 (by linarith)
  have hr : m + 1 / 2 ∈ Set.Icc (m - 1 / 2) (m + 1 / 2) := Set.right_mem_Icc.2 (by linarith)
  refine straightSign_congr R X Y (bandBox n) isOpen_Ioo (fun a _ => hp a)
    (fun a ha => (hX a (Set.Ioo_subset_Icc_self ha)).trans
      (hY a (Set.Ioo_subset_Icc_self ha)).symm) (fun a _ => hθ a) fun a ha => ?_
  have hx := X.height_outside (u := -(1 / 16)) (v := 1 / 16) (by rw [hX _ hl]; exact h₁)
    (by rw [hX _ hr]; exact h₂) ha
  have hy := Y.height_outside (u := -(1 / 16)) (v := 1 / 16) (by rw [hY _ hl]; exact h₁)
    (by rw [hY _ hr]; exact h₂) ha
  have ea : (bandBox n 0).a 0 (ExtSimplex.vertex 0) = -(1 / 16) := by
    show (middleIntervals 0).a 1 (ExtSimplex.vertex 0) = _
    simp [middleIntervals]; norm_num
  have eb : (bandBox n 0).b 0 (ExtSimplex.vertex 0) = 1 / 16 := by
    show (middleIntervals 0).b 1 (ExtSimplex.vertex 0) = _
    simp [middleIntervals]
  rw [ea, eb]
  rcases hx with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rcases hy with ⟨g, g'⟩ | ⟨g, g'⟩
  · exact Or.inl ⟨h, g⟩
  · linarith
  · linarith
  · exact Or.inr ⟨h, g⟩

/-- The lowest strand ends in the first band. -/
theorem straightSign_lowStraight :
    straightSign R lowStraight (bandBox n) = straightSign R (firstArc zero_le_one) (bandBox n) := by
  obtain ⟨h1, h2, -, -⟩ := sixteenth_lt_abs_kinkMix_ends (zero_le_one : (0 : ℝ) ≤ 1)
  refine straightSign_eq_of_kink R _ _ (m := 0) (fun _ => rfl) (fun _ => rfl)
    (fun a ha => lowHeight_eq ?_) (fun a ha => bandHeight_eq ha.1 ha.2) ?_ ?_
  · linarith [ha.2]
  · rw [zero_sub]; exact h1.le
  · rw [zero_add]; exact h2.le

/-- The highest strand starts in the last band. -/
theorem straightSign_highStraight :
    straightSign R highStraight (bandBox n) = straightSign R (lastArc zero_le_one) (bandBox n) := by
  obtain ⟨-, -, h1, h2⟩ := sixteenth_lt_abs_kinkMix_ends (zero_le_one : (0 : ℝ) ≤ 1)
  exact straightSign_eq_of_kink R _ _ (m := 2 * Real.pi) (fun _ => rfl) (fun _ => rfl)
    (fun a ha => highHeight_eq ha.1) (fun a ha => bandHeight_eq ha.1 ha.2) h1.le h2.le

end CobordismGeneral.Rotation

end

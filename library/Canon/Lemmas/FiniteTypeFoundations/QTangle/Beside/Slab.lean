import Canon.FiniteTypeFoundations.QTangleIntegral.Presents
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Beside.Basic

/-!
# The picture of a level with vertical strands beside it

A level with vertical strands on its two sides is drawn by the slab of the level with those
strands added.

## Main results

* `FiniteTypeFoundations.levelSlab_of_isPadding`: the slab of a padded level.
-/

namespace FiniteTypeFoundations

open Kontsevich
open Autonomous.WordCat (Slab)

/-- The numbers of signs of the cuts of a level. -/
theorem signList_lengths (l : Level) :
    (Level.signList l.top).length = l.shape.above.length ∧
      (Level.signList l.bottom).length = l.shape.below.length :=
  ⟨by rw [QTangleDecomposition.length_signList, l.unsigned_top],
    by rw [QTangleDecomposition.length_signList, l.unsigned_bottom]⟩

/-- The slab of a level with the signs `L` on its left and `R` on its right. -/
theorem levelSlab_of_isPadding {l l' : Level} {L R : List Bool}
    (ht : Level.signList l'.top = L ++ Level.signList l.top ++ R)
    (hb : Level.signList l'.bottom = L ++ Level.signList l.bottom ++ R)
    (h : Level.Shape.IsPadding L.length R.length l.shape l'.shape) :
    (levelSlab l').toList =
      (levelSlab l).toList.map fun s => (s.addLeft (L.map not)).addRight (R.map not) := by
  obtain ⟨n1, n2⟩ := signList_lengths l
  obtain ⟨sh, top, bottom, hu, hu', ho⟩ := l
  obtain ⟨sh', top', bottom', hv, hv', ho'⟩ := l'
  simp only at ht hb h n1 n2
  have take' : ∀ (M : List Bool) (i : ℕ), i ≤ M.length →
      ((L ++ M ++ R).map not).take (L.length + i) = L.map not ++ (M.map not).take i := by
    intro M i hi
    simp [List.take_append, List.take_of_length_le, hi]
  have drop' : ∀ (M : List Bool) (i : ℕ), i ≤ M.length →
      ((L ++ M ++ R).map not).drop (L.length + i) = (M.map not).drop i ++ R.map not := by
    intro M i hi
    simp [List.drop_append, List.drop_of_length_le, hi]
  have getD' : ∀ (M : List Bool) (i : ℕ), i < M.length →
      ((L ++ M ++ R).map not).getD (L.length + i) true = (M.map not).getD i true := by
    intro M i hi
    rw [List.map_append, List.map_append, List.append_assoc,
      List.getD_append_right _ _ _ _ (by simp), List.length_map, Nat.add_sub_cancel_left,
      List.getD_append _ _ _ _ (by simpa using hi)]
  cases h with
  | @crossing pos t t' i o q hi hi' htt =>
    obtain ⟨e1, e2⟩ := Level.Shape.width_crossing pos t i hi
    simp only [levelSlab, ht, hb, Option.toList_some, List.map_cons, List.map_nil,
      Slab.addLeft, Slab.addRight, take' (Level.signList top) i (by omega),
      getD' (Level.signList bottom) i (by omega)]
    rw [show L.length + i + 1 = L.length + (i + 1) by omega,
      getD' (Level.signList bottom) (i + 1) (by omega),
      show L.length + i + 2 = L.length + (i + 2) by omega,
      drop' (Level.signList top) (i + 2) (by omega)]
  | @cap t t' i o q hi hi' htt =>
    obtain ⟨e1, e2⟩ := Level.Shape.width_cap t i hi
    simp only [levelSlab, ht, hb, Option.toList_some, List.map_cons, List.map_nil,
      Slab.addLeft, Slab.addRight, take' (Level.signList top) i (by omega),
      drop' (Level.signList top) i (by omega),
      getD' (Level.signList bottom) i (by omega)]
  | @cup t t' i o q hi hi' htt =>
    obtain ⟨e1, e2⟩ := Level.Shape.width_cup t i hi
    simp only [levelSlab, ht, hb, Option.toList_some, List.map_cons, List.map_nil,
      Slab.addLeft, Slab.addRight, take' (Level.signList bottom) i (by omega),
      drop' (Level.signList bottom) i (by omega),
      getD' (Level.signList top) i (by omega)]
  | @move rev A B C t t' i o q hi hi' htt => rfl

end FiniteTypeFoundations

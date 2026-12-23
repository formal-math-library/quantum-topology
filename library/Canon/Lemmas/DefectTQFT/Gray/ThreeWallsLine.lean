/-
A line on which three walls end.
-/
import Canon.DefectTQFT.Gray.Diagram
import Canon.DefectTQFT.Gray.Reading
import Canon.Lemmas.DefectTQFT.Gray.ThreeWallsFold

/-!
# A line on which three walls end

## Main statements

* `DefectTQFT.ThreeWalls.exists_lineLabel`: in a reading of the data of three walls around a line,
  the line separates the empty word from the word of the walls.
-/

noncomputable section

namespace DefectTQFT.ThreeWalls

/-- The line on which the three walls begin: downwards, with no surface before it and the three
walls after it. -/
theorem exists_lineLabel : ∃ (A : AdjacencyReading data) (a : A.data.D3)
    (g : SurfaceWord A.data a a) (l : LineLabel (SurfaceWord.id (D := A.data) a) g),
    l.sign = -1 := by
  obtain ⟨A, hs, ht, hf⟩ := exists_reading
  let w : SurfaceWord A.data (2 : Fin 3) (2 : Fin 3) :=
    ⟨letters, by simp [letters, IsChainFrom, DefectData₃.signedEnd, AdjacencyReading.data, hs, ht,
      src, tgt]; exact ⟨rfl, rfl, rfl, rfl⟩⟩
  exact ⟨A, (2 : Fin 3), w, ⟨(), -1, hf.trans (if_neg (by decide)).symm⟩, rfl⟩

end DefectTQFT.ThreeWalls

end

/-
A layer across the strands of a region.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.LayerWord
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.BlockValue

/-!
# A layer across the strands of a region

The strands of a region, one per triangle and one per slot, stand in the order of the sweep as the
letters of a block.  Each has the crossing by a layer that its kind and its place give.

## Main definitions

* `FieldTheoryResults.Orbifold.regionLetter`: a strand of a region with its crossings by a layer.

## Main results

* `FieldTheoryResults.Orbifold.regionLetter_fst`: its letter is that of the region.
* `FieldTheoryResults.Orbifold.map_regionOrder_blockLetters`: in order they are the letters of a block.
-/

open CategoryTheory MonoidalCategory BraidedCategory DefectTQFT DefectTQFT.SpecialOrbifoldDatum
open DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (rowTable rowClockwise)

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)
  {g : ℕ} (sl : Fin g → C) (i : Fin 2)

/-- **A strand of a region with its crossings by a layer**: the lines of a gap know whether it is
at a rim. -/
def regionLetter : RegionStrand g → LineLetter (C := C) D.T
  | .inl (.inr (j, false)) => ⟨(D.T, true), layerGapLine D i (decide (j = Fin.last g)),
      layerGapLineBar D i (decide (j = 0))⟩
  | .inl (.inr (j, true)) => ⟨(D.T, false),
      layerGapDual D i (decide (j = 0)) (decide (j = Fin.last g)),
      layerGapDualBar D i (decide (j = Fin.last g))⟩
  | .inl (.inl (_, true)) => ⟨(D.T, true), layerSlotLine D i, layerSlotLineBar D i⟩
  | .inl (.inl (_, false)) => ⟨(D.T, false), layerSlotDual D i, layerSlotDualBar D i⟩
  | .inr s => ⟨(sl s, false), layerSlotObject D ((sl s)ᘁ : C) i,
      layerSlotObjectBar D ((sl s)ᘁ : C) i⟩

/-- The letter of a strand is that of the region. -/
theorem regionLetter_fst (x : RegionStrand g) :
    (regionLetter D sl i x).1 = regionFactor D.T sl x := by
  rcases x with (⟨j, _ | _⟩ | ⟨j, _ | _⟩) | s <;>
    simp [regionLetter, regionFactor, pageFactor, regionEmb, regionTri, rowTable, rowClockwise]

/-- The letters of a block, gap and slot by gap and slot. -/
theorem blockLetters_eq : ∀ {n : ℕ} (sl : Fin n → C) (first : Bool),
    blockLetters D sl i first = gapLetters D i first (decide (0 = Fin.last n)) ++
      (List.finRange n).flatMap fun s =>
        slotLetters D i (sl s) ++ gapLetters D i false (decide (s.succ = Fin.last n))
  | 0, _, _ => by simp [blockLetters]
  | n + 1, sl, first => by
    have h0 : decide (0 = Fin.last (n + 1)) = false := by simp [Fin.ext_iff]
    rw [blockLetters, blockLetters_eq (fun s => sl s.succ) false, List.finRange_succ, h0]
    simp [List.flatMap_map, ← Fin.succ_last, Fin.succ_inj]

/-- **The strands of a region in the order of the sweep are the letters of a block.** -/
theorem map_regionOrder_blockLetters :
    (regionOrder g).map (regionLetter D sl i) = blockLetters D sl i true := by
  simp [blockLetters_eq, regionOrder, List.map_flatMap, gapLetters, slotLetters, regionLetter,
    Fin.succ_ne_zero]

end FieldTheoryResults.Orbifold

end

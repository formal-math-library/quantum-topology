/-
The reference of a region at the seam and the value of a diagram there on the letters of the region.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Cut.SeamSlab
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.BlockValue

/-!
# The value of a leaf on the letters of its region

The strands of the reference stand at the seam in one order, which depends on the number of slots
alone, and a diagram between them gives an operator of the letters of the region in the order of
the sweep: its value conjugated by the reordering.

## Main definitions

* `FieldTheoryResults.Orbifold.blockBoundary`, `blockSlots`: the strands and the lines over the slots.
* `FieldTheoryResults.Orbifold.regionValue`: the operator.
-/

open CategoryTheory MonoidalCategory Set Autonomous RibbonGraphB
open DefectTQFT.SurgeryHQFT.OpenBook DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Coordinates (seamPlace)
open DefectTQFT.BookPicture (signedIso)
open TangleB.RibbonCat (signedObj)

universe v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {g : ℕ} {C : Type u}

/-- The order of the strands of the reference at the seam. -/
def seamOrder (g : ℕ) : List (RegionStrand g) :=
  (exists_seamOrder (g := g) (by omega)).choose

/-- The strands of the reference at the seam. -/
def blockBoundary (X : C) (sl : Fin g → C) : Boundary C where
  pts := range fun y => (seamPlace (g + 2) (regionEmb (show 1 + g ≤ g + 2 by omega) y),
    ((1 : ℝ), (0 : ℝ)), regionFactor X sl y)
  finite := finite_range _
  mem_openSquare := by rintro _ ⟨y, rfl⟩; exact Coordinates.seamPlace_mem _
  framing_ne_zero := by rintro _ ⟨y, rfl⟩; simp
  position_injective := by
    rintro _ ⟨y, rfl⟩ _ ⟨y', rfl⟩ h
    simp only [regionEmb_injective _ (seamPlace_injective _ h)]

/-- The boundary is centred. -/
theorem isCentred_blockBoundary (X : C) (sl : Fin g → C) :
    (blockBoundary X sl).IsCentred := by
  rintro _ ⟨y, rfl⟩
  exact ⟨by simp [seamPlace], rfl⟩

variable [Category.{v} C]

/-- The lines over the slots of the reference. -/
def blockSlots (sl : Fin g → C) : Figure C :=
  ⨆ k : Fin g, curveFigureOn (Icc (0 : ℝ) 1)
    (fun u => ((seamPlace (g + 2) (.inr ⟨1 + k, by omega⟩)).1,
      (seamPlace (g + 2) (.inr ⟨1 + k, by omega⟩)).2, u)) (fun _ => (1, 0, 0))
    (outward false) (sl k)

variable [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] in
/-- Its word in the order of the seam. -/
theorem colWord_blockBoundary (X : C) (sl : Fin g → C) :
    (blockBoundary X sl).colWord.map signedObj =
      (seamOrder g).map (labelLetter (regionFactor X sl)) := by
  obtain ⟨hl, hmem, -⟩ := (exists_seamOrder (g := g) (by omega)).choose_spec
  rw [colWord_eq_of_pairwise (fun y => (seamPlace (g + 2)
    (regionEmb (show 1 + g ≤ g + 2 by omega) y)).2) (regionFactor X sl) id
    (congrArg range (funext fun y => by simp [seamPlace])) hl
    fun y => iff_of_true (hmem y) (mem_range_self y), List.map_map]
  rfl

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] in
/-- The strands of a region in the order of the sweep show its letters. -/
theorem regionObj_eq (X : C) (sl : Fin g → C) :
    listObj (labelLetter (regionFactor X sl)) (regionOrder g) =
      listObj sweepObj (regionWord X sl) := by
  refine listObj_eq_of_map_eq ?_
  have h := map_regionOrder X sl (zero_add g).le
  simp only [zero_add, Fin.eta] at h
  rw [← h, List.map_map]
  rfl

/-- **The value of a leaf on the letters of its region.** -/
def regionValue (hθ : TensorCat.IsRibbon θ) (X : C) (sl : Fin g → C)
    (D : Diagram (blockBoundary X sl) (blockBoundary X sl)) :
    listObj sweepObj (regionWord X sl) ⟶ listObj sweepObj (regionWord X sl) :=
  eqToHom (regionObj_eq X sl).symm ≫
    inv (layerMap (labelLetter (regionFactor X sl))
      (exists_seamOrder (g := g) (by omega)).choose_spec.2.2) ≫
    ((Boundary.evalObjIso _ ≪≫ signedIso (labelLetter (regionFactor X sl))
        (colWord_blockBoundary X sl)).inv ≫
      D.presentedVal hθ (isCentred_blockBoundary X sl) (isCentred_blockBoundary X sl) ≫
      (Boundary.evalObjIso _ ≪≫ signedIso (labelLetter (regionFactor X sl))
        (colWord_blockBoundary X sl)).hom) ≫
    layerMap (labelLetter (regionFactor X sl))
      (exists_seamOrder (g := g) (by omega)).choose_spec.2.2 ≫
    eqToHom (regionObj_eq X sl)

end FieldTheoryResults.Orbifold

end

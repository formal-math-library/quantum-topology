/-
The window of a region with any number of segments between its ends.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.RowProjection.RegionZero
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Assembly.RowWindow

/-!
# A region of any length descends to its window of pipes

An operator of a region, on the segments of its window, averages to an endomorphism of the
product of the pipes of the window, whether segments lie between the two ends or none.  With two
loops of opposite sheets round it the operator descends, scaled, to that average.  When segments
lie between, and when none do, the average is that of the block of the region.

## Main definitions

* `FieldTheoryResults.Orbifold.windowAverage`: the average of an operator of a region on its window.

## Main results

* `FieldTheoryResults.Orbifold.windowAverage_succ`, `windowAverage_zero`: as averages on the block.
* `FieldTheoryResults.Orbifold.smul_loop_loop_rowProj`: the looped operator descends to the average.
-/

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory DefectTQFT
  DefectTQFT.SpecialOrbifoldDatum DefectTQFT.SpecialOrbifoldDatum.CrossingObject

attribute [local instance] CrossingObject.monoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}
  {D : SpecialOrbifoldDatum k θ}

variable [IsIdempotentComplete C] [IsAlgClosed k] [TensorCat.IsFusion k C]

/-- **The average of an operator of a region** on the product of the pipes of its window. -/
def windowAverage {g : ℕ} (S : Fin (g + 2) → C)
    (E : regionStrands D (slotsObj fun s : Fin g => pipeStrands D (S ⟨s + 1, by omega⟩)) ⟶
      regionStrands D (slotsObj fun s : Fin g => pipeStrands D (S ⟨s + 1, by omega⟩))) :
    slotsObj (fun s => pipeObject D (S s)) ⟶ slotsObj fun s => pipeObject D (S s) :=
  averageMap (rowIncl S ≫ regionSegmentsOp D S E ≫ rowProj S)

/-- With segments between, the average is that of the block. -/
theorem windowAverage_succ {m : ℕ} (S : Fin (m + 3) → C)
    (E : regionStrands D (slotsObj fun s : Fin (m + 1) => pipeStrands D (S ⟨s + 1, by omega⟩)) ⟶
      regionStrands D (slotsObj fun s : Fin (m + 1) => pipeStrands D (S ⟨s + 1, by omega⟩))) :
    windowAverage (g := m + 1) S E = (rowBlockObject S).hom ≫ averageMap
        (segmentsIncl D (S 0) (S ⟨0 + (m + 1) + 1, by omega⟩)
            (fun s : Fin (m + 1) => S ⟨s + 1, by omega⟩) ≫
          regionEmbed D (S 0) (S ⟨0 + (m + 1) + 1, by omega⟩) E ≫
            segmentsProj D (S 0) (S ⟨0 + (m + 1) + 1, by omega⟩)
              (fun s : Fin (m + 1) => S ⟨s + 1, by omega⟩)) ≫ (rowBlockObject S).inv := by
  rw [windowAverage, rowIncl_eq_segmentsIncl S, rowProj_eq_segmentsProj S,
    ← averageMap_naturality]
  simp [regionSegmentsOp]

/-- With none between, the average is that of the block with the unit in the middle. -/
theorem windowAverage_zero (S : Fin 2 → C)
    (E : regionStrands D (𝟙_ C) ⟶ regionStrands D (𝟙_ C)) :
    windowAverage (g := 0) S E = (rowBlockObjectZero S).hom ≫ averageMap
        (segmentsInclZero D (S 0) (S 1) ≫ regionEmbed D (S 0) (S 1) E ≫
          segmentsProjZero D (S 0) (S 1)) ≫ (rowBlockObjectZero S).inv := by
  rw [windowAverage, rowIncl_eq_segmentsInclZero S, rowProj_eq_segmentsProjZero S,
    ← averageMap_naturality]
  simp only [regionSegmentsOp, Category.assoc, Iso.inv_hom_id_assoc]
  rfl

/-- **A looped operator of a region descends to its average on the window.** -/
theorem smul_loop_loop_rowProj : ∀ {g : ℕ} (S : Fin (g + 2) → C)
    (E : regionStrands D (slotsObj fun s : Fin g => pipeStrands D (S ⟨s + 1, by omega⟩)) ⟶
      regionStrands D (slotsObj fun s : Fin g => pipeStrands D (S ⟨s + 1, by omega⟩))),
    let L := regionLoop D (segmentsCross D fun s : Fin g => S ⟨s + 1, by omega⟩)
      (segmentsCrossBar D fun s : Fin g => S ⟨s + 1, by omega⟩)
    ((D.phi ^ 4 : kˣ) : k) • (regionSegmentsOp D S (L 0 (L 1 E)) ≫ rowProj S) =
      rowProj S ≫ (windowAverage S E).1
  | 0, S, E => by
    intro L
    have h := smul_loop_loop_segmentsProj_zero D (fun s : Fin 0 => S ⟨s + 1, by omega⟩)
      (S 0) (S 1) E
    rw [windowAverage_zero, rowProj_eq_segmentsProjZero S]
    simp only [comp_fst, Category.assoc]
    have e : (rowBlockObjectZero S).inv.1 ≫ (rowBlockObjectZero (D := D) S).hom.1 = 𝟙 _ :=
      congrArg Subtype.val (rowBlockObjectZero S).inv_hom_id
    rw [reassoc_of% e, ← reassoc_of% h]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Linear.comp_smul, Linear.smul_comp]
    rfl
  | m + 1, S, E => by
    intro L
    have h := smul_loop_loop_segmentsProj D (S 0) (S ⟨0 + (m + 1) + 1, by omega⟩)
      (fun s : Fin (m + 1) => S ⟨s + 1, by omega⟩) E
    rw [windowAverage_succ, rowProj_eq_segmentsProj S]
    simp only [comp_fst, Category.assoc]
    have e : (rowBlockObject S).inv.1 ≫ (rowBlockObject (D := D) S).hom.1 = 𝟙 _ :=
      congrArg Subtype.val (rowBlockObject S).inv_hom_id
    have hc : segmentsCross D (fun s : Fin (m + 1) => S ⟨s + 1, by omega⟩) =
        fun j => slotsCrossing fun s : Fin (m + 1) => segmentCross D (S ⟨s + 1, by omega⟩) j :=
      funext fun j => segmentsCross_eq D _ j
    have hb : segmentsCrossBar D (fun s : Fin (m + 1) => S ⟨s + 1, by omega⟩) =
        fun j =>
          slotsCrossingBar fun s : Fin (m + 1) => segmentCrossBar D (S ⟨s + 1, by omega⟩) j :=
      funext fun j => segmentsCrossBar_eq D _ j
    rw [reassoc_of% e, ← reassoc_of% h]
    simp only [L, hc, hb, Category.assoc, Iso.inv_hom_id_assoc,
      Linear.comp_smul, Linear.smul_comp]

end FieldTheoryResults.Orbifold

end

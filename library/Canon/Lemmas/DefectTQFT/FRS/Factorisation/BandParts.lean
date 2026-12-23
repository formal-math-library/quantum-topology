/-
The outside of the band of a band layout as a part of sheets.
-/
import Canon.Lemmas.DefectTQFT.FRS.Existence.SheetPartRestrict
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.BandEdge
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CutSheetPart

/-!
# The outside of a band as a part

The outside of the band `|a| ≤ 1/4` of a band layout holds the boundary and the bulk insertions:
it is a part of the sheet twice and, through the rest, of the sheet and of the sheet cut along
the circle.

## Main definitions

* `DefectTQFT.FRS.BandLayout.outsidePart`, `DefectTQFT.FRS.BandLayout.cutPart`: the two parts.
-/

open CategoryTheory Set
open scoped Manifold

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}
  {f : ℝ × ℝ × ℝ → X.carrier} {ε : ℝ} {i j i' j' : C} {φ : bulkFields k A i j}
  {φ' : bulkFields k A i' j'} {hf : IsCircleCollar X f ε} {D : Double X}

namespace BandLayout

variable (B : BandLayout hf D)

omit [RightRigidCategory C] in
/-- The boundary is outside the band. -/
theorem boundary_subset_outside : (𝓡∂ 2).boundary X.carrier ⊆ B.outside := fun _ hx h =>
  disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary
    (hf.bandSet_subset_interior B.width_pos
      ((mul_le_mul_of_nonneg_left (by norm_num : (1 / 4 : ℝ) ≤ 3) B.width_pos.le).trans_lt
        B.width_mul) h) hx

omit [RightRigidCategory C] in
/-- The bulk insertions are outside the band. -/
theorem bulkPt_mem_outside (b : X.Bulk) : X.bulkPt b ∈ B.outside := fun ⟨q, hq, e⟩ =>
  B.bulk_free b ⟨q, ⟨hq.1, hq.2.trans (by norm_num)⟩, e⟩

/-- The outside of the band as a part of the sheet twice. -/
abbrev outsidePart : SheetPart X X :=
  SheetPart.ofOpen B.outside B.isOpen_outside B.boundary_subset_outside B.bulkPt_mem_outside

/-- The outside of the band as a part of the sheet and of the sheet cut along the circle. -/
abbrev cutPart (Y : CircleCut X f ε i j i' j' φ φ') : SheetPart X Y.sheet :=
  (Y.sheetPart hf).restrict B.outside B.isOpen_outside B.boundary_subset_outside
    B.bulkPt_mem_outside

omit [RightRigidCategory C] in
theorem source_outsidePart : B.outsidePart.toPart.source = B.outside :=
  SheetPart.ofOpen_source _ _ _ _

omit [RightRigidCategory C] in
theorem target_outsidePart : B.outsidePart.toPart.target = B.outside := by
  rw [← B.outsidePart.toPart.image_source_eq_target, B.source_outsidePart, SheetPart.coe_ofOpen,
    image_id]

omit [RightRigidCategory C] in
theorem source_cutPart (Y : CircleCut X f ε i j i' j' φ φ') :
    (B.cutPart Y).toPart.source = B.outside := by
  refine inter_eq_right.2 fun x hx => ?_
  show x ∈ (Y.restPart hf).source
  rw [Y.restPart_source]
  exact fun he => hx (IsCircleCollar.equator_subset_bandSet (f := f) (r := B.width)
    (by norm_num : (0 : ℝ) ≤ 1 / 4) he)

end BandLayout

end DefectTQFT.FRS

end

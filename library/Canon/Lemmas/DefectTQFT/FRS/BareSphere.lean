/-
The round sphere without insertions.
-/
import Canon.DefectTQFT.FRS.Double
import Canon.Lemmas.DefectTQFT.FRS.RoundSpherePair

/-!
# The bare sphere

The round sphere without insertions is a world sheet, and two round spheres without marked points
are a double of it.

## Main definitions

* `DefectTQFT.FRS.BareSphere.sheet`: the round sphere without insertions.
* `DefectTQFT.FRS.BareSphere.double`: its double.
-/

open scoped Manifold ContDiff Topology
open CategoryTheory MonoidalCategory MonObj BordismB DGGPR Set AlgebraicTopology
open DefectTQFT.RoundSphere DefectTQFT.RoundSheets

noncomputable section

universe w v u

namespace DefectTQFT.FRS.BareSphere

variable (k : Type w) [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  (A : C) [MonObj A]

/-- The round sphere without insertions. -/
def sheet : WorldSheet k A where
  carrier := Sheet
  orientation := sheetOrientation
  Bulk := Empty
  bulkPt := Empty.elim
  bulkPt_interior b := b.elim
  bulkPt_injective b := b.elim
  bulkVec b := b.elim
  bulkVec_ne_zero b := b.elim
  bulkLeft := Empty.elim
  bulkRight := Empty.elim
  bulkField b := b.elim
  bulkField_mem b := b.elim
  Bdry := Empty
  bdryPt := Empty.elim
  bdryPt_boundary b := b.elim
  bdryPt_injective b := b.elim
  bdryVec b := b.elim
  bdryVec_ne_zero b := b.elim
  bdryVec_tangent b := b.elim
  bdryColour := Empty.elim
  bdrySource := Empty.elim
  bdryTarget := Empty.elim
  bdryField b := b.elim
  bdryField_mem b := b.elim
  segmentLabel x := absurd x.2.1 (notMem_boundary_sheet x.1)
  isLocallyConstant_segmentLabel := IsLocallyConstant.iff_eventually_eq _ |>.2 fun x =>
    absurd x.2.1 (notMem_boundary_sheet x.1)
  segmentLabel_near b := b.elim

/-- A round sphere without marked points. -/
def unmarked : DecoratedSurface C where
  toExtendedSurface := CGP.extendedSphere
  marks := ∅
  finite_marks := Set.finite_empty
  injOn_pt := Set.injOn_empty _

/-- The double of the sphere without insertions: two round spheres. -/
def double : Double (sheet k A) where
  height _ := 1
  isBoundaryDefining :=
    { contMDiff := contMDiff_const
      nonneg := fun _ => zero_le_one
      eq_zero_iff := fun x => iff_of_false one_ne_zero (notMem_boundary_sheet x)
      mfderiv_ne_zero := fun x hx => absurd hx (notMem_boundary_sheet x) }
  surface := unmarked.sum unmarked
  incl := incl
  contMDiff_incl := contMDiff_incl
  injective_incl := by
    rintro (p | p) (q | q) h
    · exact congrArg Sum.inl (toSheet.injective (congrArg Prod.fst h))
    · have h2 : (1 : ℝ) = -1 := congrArg Prod.snd h
      norm_num at h2
    · have h2 : (-1 : ℝ) = 1 := congrArg Prod.snd h
      norm_num at h2
    · exact congrArg Sum.inr (flip.injective (toSheet.injective (congrArg Prod.fst h)))
  injective_mfderiv_incl := injective_mfderiv_incl
  range_incl := by
    ext ⟨x, t⟩
    constructor
    · rintro ⟨p | p, h⟩
      · obtain rfl : (1 : ℝ) = t := congrArg Prod.snd h
        exact one_pow 2
      · obtain rfl : (-1 : ℝ) = t := congrArg Prod.snd h
        exact neg_one_sq
    · intro h
      rcases sq_eq_one_iff.1 h with rfl | rfl
      · exact ⟨Sum.inl (toSheet.symm x), Prod.ext (toSheet.apply_symm_apply x) rfl⟩
      · exact ⟨Sum.inr (flip.symm (toSheet.symm x)), Prod.ext
          ((congrArg toSheet (flip.apply_symm_apply _)).trans (toSheet.apply_symm_apply x)) rfl⟩
  upper_orientation := by
    rintro (p | p) h
    · exact preservesAt_fst_inl p
    · exact absurd (show (0 : ℝ) < -1 from h) (by norm_num)
  lower_orientation := by
    rintro (p | p) h
    · exact absurd (show (1 : ℝ) < 0 from h) (by norm_num)
    · exact preservesAt_fst_inr p
  lagrangian_eq := by
    have h : Subsingleton (singularCohomologyB ℝ (S2 ⊕ S2) ℝ 1) := inferInstance
    exact SetLike.ext fun a => iff_of_true ((h.elim a 0) ▸ zero_mem _) ((h.elim a 0) ▸ zero_mem _)
  marks_bulk b := b.elim
  marks_bulk_opposite b := b.elim
  marks_bdry b := b.elim
  marks_over := by
    rintro _ (⟨_, h, -⟩ | ⟨_, h, -⟩) <;> exact absurd h (Set.notMem_empty _)

end DefectTQFT.FRS.BareSphere

end

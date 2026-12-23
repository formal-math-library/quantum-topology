/-
The world sheet without points, its double and its fillings.
-/
import Canon.DefectTQFT.FRS.Double
import Canon.DGGPR.DecoratedCobordism
import Canon.Manifold.Orientation.Sum

/-!
# The empty world sheet

The world sheet without points has the empty surface as a double, and the empty bordism, with the
empty graph and any weight, as a filling of it.

## Main definitions

* `DefectTQFT.FRS.EmptySheet.sheet`, `double`, `bordism`, `filling`.
-/

open CategoryTheory MonoidalCategory MonObj Set AlgebraicTopology BordismB
open scoped ContDiff Manifold

noncomputable section

universe w v u

namespace DefectTQFT.FRS.EmptySheet

variable (k : Type w) [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  (A : C) [MonObj A]

/-- The world sheet without points. -/
def sheet : WorldSheet k A :=
  letI : ChartedSpace (EuclideanHalfSpace 2) Empty := ChartedSpace.empty _ _
  { carrier := Empty
    orientation := Manifold.Orientation.ofIsEmpty
    Bulk := Empty
    bulkPt := Empty.elim
    bulkPt_interior := fun b => b.elim
    bulkPt_injective := fun b => b.elim
    bulkVec := fun b => b.elim
    bulkVec_ne_zero := fun b => b.elim
    bulkLeft := Empty.elim
    bulkRight := Empty.elim
    bulkField := fun b => b.elim
    bulkField_mem := fun b => b.elim
    Bdry := Empty
    bdryPt := Empty.elim
    bdryPt_boundary := fun b => b.elim
    bdryPt_injective := fun b => b.elim
    bdryVec := fun b => b.elim
    bdryVec_ne_zero := fun b => b.elim
    bdryVec_tangent := fun b => b.elim
    bdryColour := Empty.elim
    bdrySource := Empty.elim
    bdryTarget := Empty.elim
    bdryField := fun b => b.elim
    bdryField_mem := fun b => b.elim
    segmentLabel := fun x => Empty.elim x.1
    isLocallyConstant_segmentLabel := fun _ => isOpen_discrete _
    segmentLabel_near := fun b => b.elim }

instance : IsEmpty (sheet k A).carrier := inferInstanceAs (IsEmpty Empty)

/-- The empty surface as the double of the sheet without points. -/
def double : Double (sheet k A) :=
  let S : ClosedOrientedManifold 2 := ClosedOrientedManifold.empty 2
  let j : C(S.carrier, (sheet k A).carrier × ℝ) := ⟨isEmptyElim, continuous_of_discreteTopology⟩
  { height := isEmptyElim
    isBoundaryDefining :=
      ⟨fun x => isEmptyElim x, fun x => isEmptyElim x, fun x => isEmptyElim x,
        fun x => isEmptyElim x⟩
    surface :=
      { surface := S
        lagrangian := LinearMap.range (singularCohomologyB.map ℝ ℝ 1
          (⟨fun s => isEmptyElim s, continuous_of_discreteTopology⟩ :
            C(S.carrier, {p : (sheet k A).carrier × ℝ // p.2 ^ 2 ≤ isEmptyElim p.1})))
        isLagrangian := ClosedOrientedManifold.isLagrangian_of_isEmpty _ _
        marks := ∅
        finite_marks := finite_empty
        injOn_pt := injOn_empty _ }
    incl := j
    contMDiff_incl := fun s => isEmptyElim s
    injective_incl := fun s => isEmptyElim s
    injective_mfderiv_incl := fun s => isEmptyElim s
    range_incl := eq_of_subset_of_subset (fun _ ⟨s, _⟩ => isEmptyElim s)
      (fun p _ => isEmptyElim p.1)
    upper_orientation := fun s => isEmptyElim s
    lower_orientation := fun s => isEmptyElim s
    lagrangian_eq := congrArg (fun g => LinearMap.range (singularCohomologyB.map ℝ ℝ 1 g))
      (ContinuousMap.ext fun s => isEmptyElim s)
    marks_bulk := fun b => (b : Empty).elim
    marks_bulk_opposite := fun b => (b : Empty).elim
    marks_bdry := fun b => (b : Empty).elim
    marks_over := fun _ hm => (notMem_empty _ hm).elim }

instance : IsEmpty (double k A).surface.surface.carrier :=
  inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty 2).carrier)

/-- The empty bordism. -/
def bordism : BordismB (DGGPR.DecoratedSurface.empty (C := C)).surface
    (double k A).surface.surface :=
  letI : ChartedSpace (EuclideanHalfSpace (2 + 1)) Empty := ChartedSpace.empty _ _
  { carrier := Empty
    orientation := Manifold.Orientation.ofIsEmpty
    inCollar := isEmptyElim
    outCollar := isEmptyElim
    isLocalDiffeomorph_inCollar := fun p => isEmptyElim p
    injective_inCollar := fun p => isEmptyElim p
    preserves_inCollar := fun p => isEmptyElim p
    isLocalDiffeomorph_outCollar := fun p => isEmptyElim p
    injective_outCollar := fun p => isEmptyElim p
    reverses_outCollar := fun p => isEmptyElim p
    disjoint_range := by simp [range_eq_empty]
    boundary_eq := Set.ext fun z => Empty.elim z }

instance : IsEmpty (bordism k A).carrier := inferInstanceAs (IsEmpty Empty)

theorem isConnectingManifold [RightRigidCategory C] :
    (double k A).IsConnectingManifold (bordism k A) isEmptyElim where
  contMDiff z := isEmptyElim z
  injective z := isEmptyElim z
  preserves z := isEmptyElim z
  range_eq := eq_of_subset_of_subset (fun _ ⟨z, _⟩ => isEmptyElim z) (fun p _ => isEmptyElim p.1)
  outEnd s := isEmptyElim s

/-- The drawing with neither ribbons nor coupons. -/
def drawing [RightRigidCategory C] :
    RibbonGraphB.Diagram (C := C) RibbonGraphB.Boundary.empty RibbonGraphB.Boundary.empty where
  graph :=
    { ribbons := 0, coupons := 0, dir := isEmptyElim, annular := isEmptyElim
      legs := isEmptyElim
      legs_nodup := fun c => isEmptyElim c
      legs_disjoint := fun c => isEmptyElim c
      annular_not_leg := fun r => isEmptyElim r }
  colouring := ⟨isEmptyElim, fun c => isEmptyElim c⟩
  strand := isEmptyElim
  framing := isEmptyElim
  plaque := isEmptyElim
  boundary_covered top a ha := absurd ha (by cases top <;> simp [RibbonGraphB.Boundary.empty])
  plaque_upward c := isEmptyElim c
  strand_contDiff r := isEmptyElim r
  framing_contDiff r := isEmptyElim r
  plaque_contDiff c := isEmptyElim c
  framing_independent r := isEmptyElim r
  plaque_immersion c := isEmptyElim c
  annular_periodic r := isEmptyElim r
  strand_injective r := isEmptyElim r
  plaque_injective c := isEmptyElim c
  strand_plaque r := isEmptyElim r
  legs_attached c := isEmptyElim c
  strand_mem_openCube r := isEmptyElim r
  plaque_mem_openCube c := isEmptyElim c
  free_end b := isEmptyElim b.1

/-- The empty bordism with the empty graph and the weight `n`. -/
def filling [RightRigidCategory C] (n : ℤ) :
    DGGPR.DecoratedCobordism DGGPR.DecoratedSurface.empty (double k A).surface where
  toBordismB := bordism k A
  graph :=
    { bottom := RibbonGraphB.Boundary.empty
      top := RibbonGraphB.Boundary.empty
      diagram := drawing
      nhd := ∅
      chart := fun h => (not_nonempty_empty h).elim
      isOpen_nhd := isOpen_empty
      support_subset_nhd := fun p hp => by
        rcases hp.1 with h | h <;> obtain ⟨i, -⟩ := mem_iUnion.1 h <;> exact Fin.elim0 i
      contMDiffOn_chart := fun h => (not_nonempty_empty h).elim
      injOn_chart := fun h => (not_nonempty_empty h).elim
      preservesAt_chart := fun h => (not_nonempty_empty h).elim
      bottom_end := fun a ha => absurd ha (by simp [RibbonGraphB.Boundary.empty])
      marks_bottom := fun p hp => (notMem_empty p hp).elim
      top_end := fun a ha => absurd ha (by simp [RibbonGraphB.Boundary.empty])
      marks_top := fun p hp => (notMem_empty p hp).elim }
  weight := n

end DefectTQFT.FRS.EmptySheet

end

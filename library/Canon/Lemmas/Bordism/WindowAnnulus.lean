import Canon.Geometry.Manifold.Bordism.OpenClosed
import Canon.Lemmas.Bordism.AnnulusManifold

/-!
# An annulus with two windows

The annulus `S¹ × [0, 1]` of `Canon.Lemmas.Bordism.AnnulusManifold`, whose face `∂₀` is empty and
whose face `∂₁` is the whole boundary, as an open-closed cobordism: it has no black boundary and
two windows.

* `WindowAnnulus.annulus`: the annulus with colours `a` and `b` on its two boundary circles.
* `WindowAnnulus.annulusHomRep`: the annulus as a representative of a morphism from the empty
  object to the empty object.
-/

open Set Topology Manifold ChartedSpace SquareTwoBordism ColouredUnitSquare Filter
open scoped ContDiff

noncomputable section

namespace WindowAnnulus

/-! ### The coloured annulus -/

/-- The annulus `S¹ × [0, 1]` as an `S`-coloured open-closed cobordism without black boundary:
the whole boundary is coloured, the circle `{u = 0}` by `a` and the circle `{u = 1}` by `b`.
Its two boundary circles are windows. -/
def annulus {S : Type} (a b : S) : OpenClosedCobordism.{0} S where
  carrier := Ann
  faces := janichStructure
  orientation := orientation
  colouring c := if continuous_side.connectedComponentsLift c then a else b

/-- The colouring gives the points `innerPt z` of the circle `{u = 0}` the colour `a`. -/
theorem colouring_innerPt {S : Type} (a b : S) (z : UnitAddCircle) :
    (annulus a b).colouring (.mk (innerPt z)) = a := by
  show (if continuous_side.connectedComponentsLift (.mk (innerPt z)) then a else b) = a
  rw [show (ConnectedComponents.mk (innerPt z)) = ((innerPt z : janichStructure.face 1) :
    ConnectedComponents (janichStructure.face 1)) from rfl,
    Continuous.connectedComponentsLift_apply_coe]
  simp [side, innerPt, rc, pt]

/-- The colouring gives the points `outerPt z` of the circle `{u = 1}` the colour `b`. -/
theorem colouring_outerPt {S : Type} (a b : S) (z : UnitAddCircle) :
    (annulus a b).colouring (.mk (outerPt z)) = b := by
  show (if continuous_side.connectedComponentsLift (.mk (outerPt z)) then a else b) = b
  rw [show (ConnectedComponents.mk (outerPt z)) = ((outerPt z : janichStructure.face 1) :
    ConnectedComponents (janichStructure.face 1)) from rfl,
    Continuous.connectedComponentsLift_apply_coe]
  norm_num [side, outerPt, rc, pt]

/-- The colouring gives the circle `{u = 0}` the colour `a`. -/
theorem colouring_of_rc_eq_zero {S : Type} (a b : S) (x : (annulus a b).faces.face 1)
    (h : rc x.1 = 0) : (annulus a b).colouring (.mk x) = a := by
  rw [eq_innerPt x h]
  exact colouring_innerPt a b _

/-- The colouring gives the circle `{u = 1}` the colour `b`. -/
theorem colouring_of_rc_eq_one {S : Type} (a b : S) (x : (annulus a b).faces.face 1)
    (h : rc x.1 = 1) : (annulus a b).colouring (.mk x) = b := by
  rw [eq_outerPt x h]
  exact colouring_outerPt a b _

/-- Objects of length `0` have an empty black boundary between them. -/
theorem isEmpty_blackBoundary {S : Type} {x y : OpenClosedObject S} (hx : x.length = 0)
    (hy : y.length = 0) : IsEmpty (x.blackBoundary y) :=
  ⟨fun ⟨_, hq⟩ => by
    rcases hq with hq | hq
    · obtain ⟨-, ⟨j, rfl⟩, -⟩ := hq
      exact (hx ▸ j).elim0
    · obtain ⟨-, ⟨j, rfl⟩, -⟩ := hq
      exact (hy ▸ j).elim0⟩

/-- The coloured annulus as a representative of a morphism between objects of length `0`
(the empty object): a connected, non-empty cobordism without black boundary. -/
def annulusHomRep {S : Type} (a b : S) (x y : OpenClosedObject S) (hx : x.length = 0)
    (hy : y.length = 0) : OpenClosedObject.HomRep.{0} x y :=
  haveI := isEmpty_blackBoundary hx hy
  { cob := annulus a b
    chart := isEmptyElim
    isBoundaryChart := ⟨Subset.rfl, by
        convert isClopen_empty
        ext p
        exact (show p.1 ∈ (∅ : Set Ann) from p.2).elim,
      by
        ext p
        exact iff_of_false (fun ⟨q, _⟩ => isEmptyElim q) (notMem_empty p),
      ⟨fun _ => 0, fun p hp => absurd hp (notMem_empty p), isEmptyElim⟩, isEmptyElim⟩
    equips_source := fun j => (hx ▸ j).elim0
    equips_target := fun j => (hy ▸ j).elim0 }

end WindowAnnulus

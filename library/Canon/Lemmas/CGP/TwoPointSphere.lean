/-
The sphere with two marked points of opposite signs and the same colour.
-/
import Canon.CGP.Sphere

/-!
# The sphere with two marked points of the same colour

For a weight module `V`, homogeneous of degree `d`, the sphere with a positive point and a
negative point coloured by `V` is a decorated surface: its class is the polar class of value `d`.

## Main definitions and results

* `CGP.twoPointSphere V d hV`: the sphere with the positive point `(-1, 0, 0)` and the negative
  point `(1, 0, 0)`, both coloured by `V`.
* `CGP.marks_sphere_zero`: the marked points of the sphere `Ŝ_0`.
* `CGP.sphereLeftMark_mem_marks_sphere`, `CGP.sphereRightMark_mem_marks_sphere`,
  `CGP.sphereTopMark_mem_marks_sphere`: the marked points of the spheres `Ŝ_k`.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB QuantumGroup.UnrolledSl2

noncomputable section

namespace CGP

variable {r : ℕ}

/-- Two marked points of the sphere of the same colour: a positive point at `(-1, 0, 0)` and a
negative point at `(1, 0, 0)`, both coloured by `V` and framed by the vector `(0, 1, 0)`. -/
def twoPointMarks (V : WeightModuleB r) (d : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (hV : WeightModuleB.hasDegree r d V) : Set (MarkedPoint r (ClosedOrientedManifold.sphere 2)) :=
  {sphereMark r leftPole leftPole_one true V d hV,
    sphereMark r rightPole rightPole_one false V d hV}

/-- The pole `(1, 0, 0)` is the position of one of the two marked points `twoPointMarks`. -/
theorem rightPole_mem_twoPointMarks (V : WeightModuleB r)
    (d : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (hV : WeightModuleB.hasDegree r d V) :
    rightPole ∈ MarkedPoint.pt '' twoPointMarks V d hV :=
  ⟨_, Or.inr rfl, rfl⟩

/-- The pole `(-1, 0, 0)` is the position of one of the two marked points `twoPointMarks`. -/
theorem leftPole_mem_twoPointMarks (V : WeightModuleB r)
    (d : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (hV : WeightModuleB.hasDegree r d V) :
    leftPole ∈ MarkedPoint.pt '' twoPointMarks V d hV :=
  ⟨_, Or.inl rfl, rfl⟩

/-- The sphere with two marked points of the same colour: the sphere `S²` of space with the base
point `(0, 0, -1)`, the positive point `(-1, 0, 0)` and the negative point `(1, 0, 0)`, both
coloured by the module `V`, homogeneous of degree `d`, and framed by the vector `(0, 1, 0)`, the
zero Lagrangian subspace, and the class that takes the value `d` on the positive loops around
the negative point and `-d` on those around the positive point. -/
def twoPointSphere (V : WeightModuleB r) (d : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (hV : WeightModuleB.hasDegree r d V) : DecoratedSurface r where
  toExtendedSurface := extendedSphere
  numComponentsB := 1
  base := fun _ => bottomPole
  existsUnique_base := fun x =>
    ⟨0, by rw [PreconnectedSpace.connectedComponent_eq_univ x]; trivial,
      fun j _ => Subsingleton.elim _ _⟩
  marks := twoPointMarks V d hV
  finite_marks := (Set.finite_singleton _).insert _
  injOn_pt := by
    rintro x (rfl | rfl) y (rfl | rfl) h
    · rfl
    · exact absurd h.symm rightPole_ne_leftPole
    · exact absurd h rightPole_ne_leftPole
    · rfl
  base_notMem := by
    rintro - ⟨x, (rfl | rfl), h⟩
    · exact bottomPole_ne_leftPole h.symm
    · exact bottomPole_ne_rightPole h.symm
  cohomologyClass := polarClass _ (rightPole_mem_twoPointMarks V d hV)
    (leftPole_mem_twoPointMarks V d hV) _ (subsingleton_preimage_range_const bottomPole) d
  exists_loop := by
    rintro p (rfl | rfl)
    · exact exists_loop_polarClass_left _ _ _ _ d (((Set.finite_singleton _).insert _).image _)
    · exact exists_loop_polarClass_right _ _ _ _ d (((Set.finite_singleton _).insert _).image _)

variable [NeZero r]

/-- The marked points of the sphere `Ŝ_0` are the two points coloured by `V_0`. -/
theorem marks_sphere_zero : (sphere r 0).marks = {sphereLeftMark r, sphereRightMark r} := by
  ext p
  constructor
  · rintro (h | ⟨h, -⟩)
    · exact h
    · exact absurd rfl h
  · exact fun h => Or.inl h

/-- The marked point `sphereLeftMark` is one of the marked points of the decorated sphere `sphere r
k`, for every `k`. -/
theorem sphereLeftMark_mem_marks_sphere (k : ℤ) : sphereLeftMark r ∈ (sphere r k).marks :=
  Or.inl (Or.inl rfl)

/-- The marked point `sphereRightMark` is one of the marked points of the decorated sphere `sphere r
k`, for every `k`. -/
theorem sphereRightMark_mem_marks_sphere (k : ℤ) : sphereRightMark r ∈ (sphere r k).marks :=
  Or.inl (Or.inr rfl)

/-- For `k ≠ 0` the marked point `sphereTopMark r k` is one of the marked points of the decorated
sphere `sphere r k`. -/
theorem sphereTopMark_mem_marks_sphere {k : ℤ} (hk : k ≠ 0) :
    sphereTopMark r k ∈ (sphere r k).marks :=
  Or.inr ⟨hk, rfl⟩

end CGP

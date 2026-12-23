/-
The grading of the Reeb chords of a conormal torus and a fibre sphere by a connecting path.
-/
import Canon.KnotContact.ChordGrading
import Canon.KnotContact.LinkChord

/-!
# The grading of mixed chords by a connecting path

A chord between two components of a Legendrian link has a degree only after a path between the
components has been chosen, with a field of Legendrian planes along it.  The capping path of the
chord leads over this path, and the degree is the Maslov index of the tangent planes along the
capping path, as for a chord from one component to itself.

## Main definitions

* `KnotContact.ConnectingPath K p`: the paths between the conormal torus of `K` and the fibre sphere
  over `p`.
* `KnotContact.LinkChord.HasGrading δ c k`: the chord `c` has degree `k` for the path `δ`.
-/

open scoped RealInnerProductSpace

noncomputable section

namespace KnotContact

/-- The complex plane that tangent vectors `v` of `ST*ℝ³` at the point `x` span after the Lagrangian
projection. -/
def projectedSpan (x : Phase) (S : Set Phase) : Submodule ℝ (EuclideanSpace ℂ (Fin 3)) :=
  Submodule.span ℝ ((fun v => complexVector x.2 (fderiv ℝ lagrangianProjection x v)) '' S)

/-- The vectors `v 0` and `v 1` span a Legendrian plane at the point `x` of `ST*ℝ³`: an isotropic
plane in the contact hyperplane. -/
structure IsLegendrianFrame (x : Phase) (v : Fin 2 → Phase) : Prop where
  /-- The point is a unit covector. -/
  norm_eq : ‖x.2‖ = 1
  /-- The vectors are tangent to the unit cotangent bundle. -/
  tangent : ∀ i, ⟪x.2, (v i).2⟫ = 0
  /-- The form `p dq` vanishes on them. -/
  contact : ∀ i, ⟪x.2, (v i).1⟫ = 0
  /-- So does the form `d(p dq)`. -/
  isotropic : ⟪(v 0).1, (v 1).2⟫ = ⟪(v 1).1, (v 0).2⟫
  /-- The vectors span a plane. -/
  linearIndependent : LinearIndependent ℝ v

variable (K : SpaceKnot) (p : Space)

/-- A path that connects the two components of the link of the unit conormal torus of `K` and the
fibre sphere over `p`: a path in `ST*ℝ³` from a point of the torus to a point of the sphere, with a
continuous field of Legendrian planes along it, from the tangent plane of the torus to that of the
sphere.

See more: ens-complete-knot-invariant p.10
Convention: the planes are given by continuous frames. -/
structure ConnectingPath where
  /-- The points of the path. -/
  point : C(unitInterval, Phase)
  /-- The frames of the planes. -/
  frame : C(unitInterval, Fin 2 → Phase)
  /-- The planes are Legendrian. -/
  isLegendrianFrame : ∀ t, IsLegendrianFrame (point t) (frame t)
  /-- The path begins on the torus. -/
  source_mem : point 0 ∈ unitConormal K
  /-- The first plane is tangent to the torus. -/
  source_tangent : ∀ i, frame 0 i ∈ tangentConeAt ℝ (unitConormal K) (point 0)
  /-- The path ends on the fibre sphere. -/
  target_mem : point 1 ∈ unitFibre p
  /-- The last plane is tangent to the sphere. -/
  target_tangent : ∀ i, frame 1 i ∈ tangentConeAt ℝ (unitFibre p) (point 1)

/-- The tangent plane of the Lagrangian projection of the link, at the point `x` of the link. -/
def linkPlane (x : Phase) : Submodule ℝ (EuclideanSpace ℂ (Fin 3)) :=
  projectedSpan x (tangentConeAt ℝ (unitConormal K ∪ unitFibre p) x)

variable {K p}

namespace ConnectingPath

/-- The function `θ` lifts the squared phases of the tangent planes of the projected link to real
numbers, continuously on the link and along the connecting path. -/
structure IsGrading (δ : ConnectingPath K p) (θ : Phase → ℝ) : Prop where
  /-- The lift is continuous on the link. -/
  continuousOn : ContinuousOn θ (unitConormal K ∪ unitFibre p)
  /-- It lifts the squared phases of the tangent planes of the link. -/
  hasSquaredPhase : ∀ x ∈ unitConormal K ∪ unitFibre p, EmbeddedKahler.HasSquaredPhase
    (sphereVolume x.2) (linkPlane K p x) (Circle.exp (2 * Real.pi * θ x))
  /-- A continuous lift along the connecting path joins its values at the ends of the path. -/
  exists_path : ∃ φ : C(unitInterval, ℝ), φ 0 = θ (δ.point 0) ∧ φ 1 = θ (δ.point 1) ∧
    ∀ t, EmbeddedKahler.HasSquaredPhase (sphereVolume (δ.point t).2)
      (projectedSpan (δ.point t) (Set.range (δ.frame t))) (Circle.exp (2 * Real.pi * φ t))

end ConnectingPath

/-- The chord `c` of the link has degree `k` in the Legendrian algebra for the connecting path `δ`.
The tangent planes along the capping path of the chord are closed to a loop by the positive rotation
of the last plane to the first one, and `k` is the Maslov index of this loop minus one.  The capping
path leads from the end of the chord to its start on the link and, if these are on different
components, over the connecting path; `θ` lifts the squared phases of the planes along it.

See more: ens-complete-knot-invariant p.10 ; ens-complete-knot-invariant p.11
Convention: signs as for the chords of the torus, `KnotContact.ReebChord.HasGrading`. -/
def LinkChord.HasGrading (δ : ConnectingPath K p) (c : LinkChord K p) (k : ℤ) : Prop :=
  ∃ θ : Phase → ℝ, δ.IsGrading θ ∧ EmbeddedKahler.HasMaslovDegree (sphereTangent c.start.2) 0
    (linkPlane K p c.finish) (θ c.finish) (linkPlane K p c.start) (θ c.start) (k + 1)

end KnotContact

end

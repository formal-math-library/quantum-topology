/-
The unit conormal torus of a knot in Euclidean three-space, its Reeb chords and their degrees.
-/
import Canon.Knot.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Conormal tori in `ST*ℝ³`

The inner product identifies covectors of `ℝ³` with vectors, so the unit cotangent bundle is the
set of the pairs `(q, p)` with `‖p‖ = 1`, with the contact form `p dq`.  Its Reeb flow translates
`q` along `p`, so a Reeb chord of the conormal of a knot is a segment that meets the knot at right
angles at both ends.  Its degree is the Morse index of the squared distance at the segment.

## Main definitions

* `KnotContact.unitConormal K`, `KnotContact.conormalCone K`: the unit conormal lift and the cone
  over it.
* `KnotContact.reebFlow`, `KnotContact.ReebChord K`: the Reeb flow and the Reeb chords.
* `KnotContact.ReebChord.degree`, `KnotContact.HasNondegenerateChords`: degrees and nondegeneracy.
-/

open scoped RealInnerProductSpace Manifold

noncomputable section

namespace KnotContact

/-- Euclidean three-space. -/
abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

/-- The pairs of a point and a covector of three-space, written as a vector. -/
abbrev Phase : Type := Space × Space

/-- The knots of three-space. -/
abbrev SpaceKnot : Type := Knot.Link 𝓘(ℝ, Space) Space 1

/-- The cross product of three-space. -/
def cross (v w : Space) : Space :=
  WithLp.toLp 2 (crossProduct v.ofLp w.ofLp)

variable (K : SpaceKnot)

/-- The unit conormal lift `Λ_K` of a knot: the unit covectors at the points of the knot that
vanish on its tangent lines.

See more: eens-knot-contact-homology p.2
See more: eens-knot-contact-homology p.9
Convention: a covector is the vector that represents it for the inner product of `ℝ³`; the knot is parametrised with period `2π`, and the set does not depend on the parametrisation. -/
def unitConormal : Set Phase :=
  {x | ∃ s, K 0 s = x.1 ∧ ‖x.2‖ = 1 ∧ ⟪x.2, deriv (K 0) s⟫ = 0}

/-- The cone over the unit conormal lift in `T*ℝ³` without its zero section.  It is the Lagrangian
`ℝ × Λ_K` of the symplectisation under `(t, (q, p)) ↦ (q, e^t p)`.

See more: eens-knot-contact-homology p.2
Convention: the symplectisation of `ST*ℝ³` is read as `T*ℝ³` without its zero section, with `d(p dq)`. -/
def conormalCone : Set Phase :=
  {x | x.2 ≠ 0 ∧ ∃ s, K 0 s = x.1 ∧ ⟪x.2, deriv (K 0) s⟫ = 0}

/-- The Reeb flow of the contact form `p dq` of the unit cotangent bundle: `q` moves along `p`.

See more: standard textbooks
Convention: on a covector that is not a unit one the formula is the same. -/
def reebFlow (τ : ℝ) (x : Phase) : Phase :=
  (x.1 + τ • x.2, x.2)

/-- A Reeb chord of the unit conormal lift: a segment of the Reeb flow, of positive length, that
begins and ends on it.  It is given by its starting point and its length.

See more: eens-knot-contact-homology p.2
See more: eens-knot-contact-homology p.11
Convention: a chord is oriented by the flow, so a segment normal to the knot at both ends gives two chords. -/
@[ext]
structure ReebChord where
  /-- The point of the lift where the chord begins. -/
  start : Phase
  /-- The time for which the chord follows the flow. -/
  length : ℝ
  /-- The time is positive. -/
  length_pos : 0 < length
  /-- The chord begins on the lift. -/
  start_mem : start ∈ unitConormal K
  /-- The chord ends on the lift. -/
  finish_mem : reebFlow length start ∈ unitConormal K

variable {K}

/-- The point of the lift where a chord ends. -/
def ReebChord.finish (c : ReebChord K) : Phase :=
  reebFlow c.length c.start

/-- A parameter of a point of the knot. -/
def parameter (K : SpaceKnot) (q : Space) : ℝ :=
  Function.invFun (K 0) q

/-- The Hessian of `(s, t) ↦ ‖γ s - γ t‖² / 2` at the parameters of the two ends of a chord,
`γ` being the knot. -/
def ReebChord.hessian (c : ReebChord K) : Matrix (Fin 2) (Fin 2) ℝ :=
  let s := parameter K c.start.1
  let t := parameter K c.finish.1
  let v := deriv (K 0) s
  let w := deriv (K 0) t
  let d := c.start.1 - c.finish.1
  !![⟪v, v⟫ + ⟪d, deriv (deriv (K 0)) s⟫, -⟪v, w⟫;
    -⟪v, w⟫, ⟪w, w⟫ - ⟪d, deriv (deriv (K 0)) t⟫]

/-- The degree of a Reeb chord of the unit conormal lift of a knot: the Morse index of the
squared distance on pairs of points of the knot at the two ends of the chord.

See more: ens-complete-knot-invariant p.11
Convention: the grading of the Legendrian algebra for the vanishing Maslov class, by the formula proved at the cited place; the index of a degenerate critical point is read from the determinant and trace of the Hessian, and is used only for nondegenerate ones. -/
def ReebChord.degree (c : ReebChord K) : ℕ :=
  if c.hessian.det < 0 then 1 else if c.hessian.trace < 0 then 2 else 0

/-- The unit conormal lift is in general position for the Lagrangian projection, the one along the
lines of the Reeb flow: the self-intersections of its image are transverse double points.

See more: eens-knot-contact-homology p.9
See more: eens-knot-contact-homology p.10
Convention: self-intersections are double points, as for general position on p. 9: no line of the flow meets the lift in three points; the two sheets at one are transverse exactly if the ends of the chord are a nondegenerate critical point of the squared distance on pairs of points of the knot. -/
structure HasNondegenerateChords (K : SpaceKnot) : Prop where
  /-- Each line of the flow meets the lift in at most two points. -/
  encard_le_two (x : Phase) : (unitConormal K ∩ Set.range fun τ => reebFlow τ x).encard ≤ 2
  /-- The chords are nondegenerate. -/
  det_ne_zero (c : ReebChord K) : c.hessian.det ≠ 0

end KnotContact

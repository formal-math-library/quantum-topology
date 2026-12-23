/-
The Legendrian link of the unit conormal torus of a knot and the unit fibre sphere over a point,
with its Reeb chords and their degrees.
-/
import Canon.KnotContact.CauchyRiemann

/-!
# The conormal torus and a fibre sphere

For a knot `K` and a point `p` off it the link is `Λ_K ∪ Λ_p` in `ST*ℝ³`.  A Reeb chord of the link
is a straight segment between two points of `K ∪ {p}` that is normal to `K` where it meets it.  The
degree of a chord from `K` to itself is its Morse index, that of a chord to `K` from `p` is the
Morse index of the distance to `p` on `K`, and that of a chord to `p` from `K` is one more.

## Main definitions

* `KnotContact.unitFibre p`, `KnotContact.fibreCone p`: the fibre sphere and the cone over it.
* `KnotContact.LinkChord K p`: the Reeb chords of the link, with their degrees.
* `KnotContact.linkFrame K p`: the frame of the cone over the link.
-/

open scoped RealInnerProductSpace

noncomputable section

namespace KnotContact

/-- The unit cotangent fibre over the point `p`, the Legendrian sphere `Λ_p`. Its tangent vectors at
`(p, u)` are the pairs `(0, w)` with `w` orthogonal to `u`, so the canonical one-form vanishes on
them: `Checks.LagrangianProjection.mem_tangentConeAt_unitFibre`.

See more: ens-complete-knot-invariant p.10
Convention: covectors are vectors by the inner product of `ℝ³`. -/
def unitFibre (p : Space) : Set Phase :=
  {x | x.1 = p ∧ ‖x.2‖ = 1}

/-- The cone over the fibre sphere: the covectors at `p` other than zero. -/
def fibreCone (p : Space) : Set Phase :=
  {x | x.1 = p ∧ x.2 ≠ 0}

variable (K : SpaceKnot) (p : Space)

/-- A Reeb chord of the Legendrian link of the unit conormal torus of `K` and the fibre sphere
over `p`: a segment of the Reeb flow of positive length that begins and ends on the link. The chords
are the binormal chords of `K` and `p`, the oriented segments between two different points of
`K ∪ {p}` that are perpendicular to `K` at every end on `K`: `KnotContact.LinkChord.bijOn_ends`.

See more: ens-complete-knot-invariant p.10
Convention: a chord is given by its starting point and its length; it goes from the component where it begins to the component where it ends. -/
@[ext]
structure LinkChord where
  /-- The point where the chord begins. -/
  start : Phase
  /-- The time for which the chord follows the flow. -/
  length : ℝ
  /-- The time is positive. -/
  length_pos : 0 < length
  /-- The chord begins on the link. -/
  start_mem : start ∈ unitConormal K ∪ unitFibre p
  /-- The chord ends on the link. -/
  finish_mem : reebFlow length start ∈ unitConormal K ∪ unitFibre p

variable {K p}

namespace LinkChord

/-- The point where a chord ends. -/
def finish (c : LinkChord K p) : Phase :=
  reebFlow c.length c.start

/-- The chord goes to `K` from `K`. -/
def IsPure (c : LinkChord K p) : Prop :=
  c.start ∈ unitConormal K ∧ c.finish ∈ unitConormal K

/-- The chord goes to `K` from `p`. -/
def IsToKnot (c : LinkChord K p) : Prop :=
  c.start ∈ unitFibre p ∧ c.finish ∈ unitConormal K

/-- The chord goes to `p` from `K`. -/
def IsFromKnot (c : LinkChord K p) : Prop :=
  c.start ∈ unitConormal K ∧ c.finish ∈ unitFibre p

/-- A pure chord as a chord of the conormal torus. -/
def toReebChord (c : LinkChord K p) (h : c.IsPure) : ReebChord K :=
  ⟨c.start, c.length, c.length_pos, h.1, h.2⟩

end LinkChord

variable (K p) in
/-- The second derivative of half the squared distance to `p` along the knot, at the point `q`
of the knot. -/
def footHessian (q : Space) : ℝ :=
  ⟪deriv (K 0) (parameter K q), deriv (K 0) (parameter K q)⟫ +
    ⟪q - p, deriv (deriv (K 0)) (parameter K q)⟫

open Classical in
/-- The degree of a chord of the link: the Morse index of the corresponding critical point of
the distance, raised by one for a chord to `p` from `K`.  That index, of half the squared distance
on the knot or on pairs of its points, is the one of `Manifold.morseIndexB`
(`Checks.LinkChordIndex.degree_eq_morseIndex`). The degree is the grading by a connecting path whose
planes do not turn and that begins where the knot is curved against its covector
(`KnotContact.LinkChord.hasGrading_iff`).  That is for nondegenerate chords, which some knot in
every isotopy class and some point have (`KnotContact.exists_halfTurns`).  A path that begins where
the knot is curved in the direction of its covector shifts the degrees of the mixed chords by one
(`KnotContact.ConnectingPath.hasShift_of_linearIndependent`).

See more: ens-complete-knot-invariant p.11
Convention: the grading of mixed chords by the connecting path of the source, in which those to the knot have the index and those from it one more; the indices are read at nondegenerate points. -/
def LinkChord.degree (c : LinkChord K p) : ℕ :=
  if h : c.IsPure then (c.toReebChord h).degree
  else if c.IsFromKnot then (if footHessian K p c.start.1 < 0 then 2 else 1)
  else if footHessian K p c.finish.1 < 0 then 1 else 0

variable (K p)

/-- The link of the unit conormal torus of `K` and the fibre sphere over `p` is in general position
for the Lagrangian projection, the one along the lines of the Reeb flow: the point is off the knot
and the self-intersections of the image of the link are transverse double points.  That the clauses
say this is `ComplementaryLemmas.GeneralPosition.hasNondegenerateLinkChords_iff_projection`.

See more: ens-complete-knot-invariant p.10
See more: eens-knot-contact-homology p.9
Convention: no line of the flow meets the link in three points, so no line through `p` meets the knot at right angles twice; the two sheets at a double point are transverse exactly if the chord between them is a nondegenerate critical point of the squared distance. -/
structure HasNondegenerateLinkChords : Prop where
  /-- The point is off the knot. -/
  notMem : ∀ s, K 0 s ≠ p
  /-- Each line of the flow meets the link in at most two points. -/
  encard_le_two (x : Phase) :
    ((unitConormal K ∪ unitFibre p) ∩ Set.range fun τ => reebFlow τ x).encard ≤ 2
  /-- The chords of the torus are nondegenerate. -/
  pure (c : ReebChord K) : c.hessian.det ≠ 0
  /-- The critical points of the distance to the point are nondegenerate. -/
  mixed : ∀ s, ⟪K 0 s - p, deriv (K 0) s⟫ = 0 → footHessian K p (K 0 s) ≠ 0

open Classical in
/-- The frame of the cone over the link: that of the cone over the conormal torus, and at `p` the
negatives of the three vertical unit vectors times the length of the covector.  This orientation
of the fibre is the one for which the parities of the mixed chords are those of their degrees, and
both frames are invariant under translation in the symplectisation. -/
def linkFrame (x : Phase) : (Fin 3 → ℝ) →L[ℝ] Phase :=
  if x.1 = p then
    (-‖x.2‖) • ((ContinuousLinearMap.inr ℝ Space Space).comp
      (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap)
  else coneFrame K x

/-- The boundary condition at a point of the cone over the link, in the complex frame of `J`. -/
def linkCondition (J : Phase → Phase →L[ℝ] Phase) (x : Phase) : (Fin 3 → ℝ) →L[ℝ] Vec :=
  (complexFrame J x).inverse.comp (linkFrame K p x)

end KnotContact

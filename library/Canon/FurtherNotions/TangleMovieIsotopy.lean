/-
Movies of tangle diagrams that present isotopic cobordisms between tangles.
-/
import Canon.BarNatan.TangleIsotopy
import Canon.FurtherNotions.SurfaceMovie

/-!
# Isotopic cobordisms between tangles

A cobordism between two tangles in a disc is a surface in the disc times the vertical line times the
interval of the times.  Besides the two tangles it is bounded by the vertical lines over their
common ends, and its isotopies fix this boundary.  Once strands at rest join the ends outside the
disc, it is the part over the disc of a link cobordism that rests elsewhere, and its isotopies are
the isotopies of that link cobordism that move nothing elsewhere.  In this form cobordisms between
tangles appear here, as the movies of tangle diagrams are movies of parts of link diagrams.

## Main definitions

* `FurtherNotions.IsotopicOver`: isotopy of link cobordisms that rest outside a region.
* `FurtherNotions.AreIsotopicOver`: two movies of link diagrams are movies of link cobordisms that are
  isotopic over one disc.
* `FurtherNotions.PresentIsotopic`: two movies of tangle diagrams present isotopic cobordisms between
  tangles.
-/

open BarNatan Knot Set
open scoped Manifold ContDiff

namespace FurtherNotions

/-- Two link cobordisms are **isotopic over the region** `D` of the plane.  Outside the vertical
cylinder over `D` the first one is the product of its first link with the times, and an isotopy
relative to the boundary, as in `Knot.LinkCobordism.IsotopicB`, that also fixes every point outside
this cylinder carries it to the second one. -/
def IsotopicOver {n₀ n₁ : ℕ}
    {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
    {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
    (D : Set (EuclideanSpace ℝ (Fin 2))) (S S' : LinkCobordism L₀ L₁) : Prop :=
  (∀ x ∉ vertCylinder D, ∀ t, (x, t) ∈ S.carrier ↔ x ∈ L₀.carrier) ∧
    ∃ ψ : ℝ → (EuclideanSpace ℝ (Fin 3) × ℝ) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ),
        𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ)⟯ (EuclideanSpace ℝ (Fin 3) × ℝ),
      ContDiff ℝ ∞ (fun p : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) => ψ p.1 p.2) ∧
        (∀ p, ψ 0 p = p) ∧ (∀ u, ∀ p ∉ vertCylinder D ×ˢ Ioo 0 1, ψ u p = p) ∧
        ψ 1 '' S.carrier = S'.carrier ∧
        ∀ V φ, IsPositiveChart S.carrier S.coframe V φ →
          IsPositiveChart S'.carrier S'.coframe V (ψ 1 ∘ φ)

/-- The set `D` is a **disc around the crossings** in `P`: the image of the closed unit disc under a
diffeomorphism of the plane, which contains, in the frame `F` of the diagram `X`, these crossings
and no others. -/
def IsDiscAround {X : OrientedTangleDiagram []} (F : Frame X.toCode) (P : Set (Fin X.numCrossings))
    (D : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  (∃ g : EuclideanSpace ℝ (Fin 2) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ EuclideanSpace ℝ (Fin 2), g '' Metric.closedBall 0 1 = D) ∧
    ∀ c, F.dartPoint (c, 0) ∈ D ↔ c ∈ P

/-- Two movies of link diagrams are movies of two link cobordisms, between the same links, that are
**isotopic over one disc**.  It contains the crossings in `P` of the first diagram, the crossings in
`Q` of the last one, and no others.  The frames show the plane diagrams of the movies, with their
regions. -/
def AreIsotopicOver {X Y : OrientedTangleDiagram []} (P : Set (Fin X.numCrossings))
    (Q : Set (Fin Y.numCrossings)) (m m' : TangleMovie X Y) : Prop :=
  ∃ (M M' : BarNatan.Movie X Y) (D : Set (EuclideanSpace ℝ (Fin 2))) (F₀ : Frame X.toCode)
    (F₁ : Frame Y.toCode) (S S' : LinkCobordism F₀.link F₁.link)
    (J J' : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Frame Z)),
    M.toTangle = m ∧ M'.toTangle = m' ∧ IsDiscAround F₀ P D ∧ IsDiscAround F₁ Q D ∧
      X.IsPlaneRecord F₀ ∧ Y.IsPlaneRecord F₁ ∧ IsMovieOf M.toKnot F₀ J F₁ S ∧ M.HasPlaneFrames J ∧
      IsMovieOf M'.toKnot F₀ J' F₁ S' ∧ M'.HasPlaneFrames J' ∧ IsotopicOver D S S'

/-- The crossings of a composite diagram that belong to the tangle diagram `X` in the free hole. -/
def innerCrossings {s s' : List Bool} (E : TangleContext s s') (X : OrientedTangleDiagram s) :
    Set (Fin (E.fill X).numCrossings) :=
  {c | (finSigmaFinEquiv (n := fun i => (withActive X E.piece i).numCrossings).symm c).1 = 0}

/-- Two movies of tangle diagrams **present isotopic cobordisms between tangles**.  By
`FurtherNotions.presentIsotopic_iff_cans` they are movies of surfaces in a can `D × ℝ × [0, 1]`, with
the vertical lines over the ends as extra boundary, and an isotopy that rests near the boundary of
the can carries the one surface to the other.  The disc `D` contains the crossings of the tangle
diagrams and no others, and the ends are the points where strands cross its rim.  By
`FurtherNotions.isDiscAround_innerCrossings_iff` a disc outside which the cobordism rests contains the
crossings of the tangle diagram and no others after the movie if and only if it does so before it;
so, by `FurtherNotions.presentIsotopic_iff_isDiscAround_or`, this need be asked at one end only.  The
definition sees the cans inside link cobordisms: whatever surroundings join the ends to a link
diagram, the two movies, placed there into the free hole, are movies of link cobordisms that rest
outside such a disc, and an isotopy that moves nothing outside it carries the one to the other.  By
`FurtherNotions.IsotopicOver.of_isPartOf` what rests outside the disc plays no part in such isotopies,
and by `BarNatan.exists_homotopy_of_mirrored` one surroundings is enough for functoriality up to
sign over dotted cobordisms.

Convention: the cobordisms between tangles are seen as the moving parts of link cobordisms, as strands at rest outside a disc join their ends, in every way; isotopies fix all points outside the disc. 

See more: bar-natan-tangles-cobordisms p.32
See more: bar-natan-tangles-cobordisms p.33 -/
def PresentIsotopic {s : List Bool} {X Y : OrientedTangleDiagram s} (m m' : TangleMovie X Y) : Prop :=
  ∀ (E : TangleContext s []) (M M' : TangleMovie (E.fill X) (E.fill Y)), E.IsPlaced m M →
    E.IsPlaced m' M' → AreIsotopicOver (innerCrossings E X) (innerCrossings E Y) M M'

end FurtherNotions

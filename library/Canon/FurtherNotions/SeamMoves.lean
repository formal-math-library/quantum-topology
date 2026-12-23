/-
The elementary moves between markings of a surface, after Bakalov and Kirillov.
-/
import Canon.Surface.GraphMarking.Support
import Canon.Surface.HomeoDehnTwist
import Canon.Surface.Primitive

/-!
# The moves of the Lego–Teichmüller game

A marking of a surface consists of cuts, which leave spheres with holes, and of a graph on each of
these spheres.  The graphs are those of a family `𝒢`.  Bakalov and Kirillov take stars with a
distinguished edge, `FurtherTheory.IsStandardGraph`.  Straight triangles,
`FurtherTheory.IsStraightTriangle`, give the pants decompositions with seams: the cuts leave pairs
of pants, and in each of them three arcs join the marked points of the boundary circles pairwise and
bound a disc.  Four kinds of moves lead from one marking to another.

## Main definitions

* `FurtherNotions.IsDehnTwistMove`: a Dehn twist about a cut or along the boundary.
* `FurtherNotions.IsBraidingMove`: a half twist of one pair of pants.
* `FurtherNotions.IsAssociativityMove`: the exchange of the cut of a sphere with four holes.
* `FurtherNotions.IsSMove`: the exchange of meridian and longitude of a torus with one hole.
-/

open scoped Manifold ContDiff
open Metric Set Surface Surface.Planar FurtherTheory

noncomputable section

namespace FurtherNotions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {X : ESurface I S}
  {𝒢 : GraphFamily}

/-- The map `φ` is a chart of a piece of `M`, from the disc of radius `R` with holes about the
points of `a`.  The edges of `M` there are the images of the arcs in `G`, and the distinguished ones
those of the arcs in `D`. -/
def HasGraph (M : Marking X 𝒢) (φ : ℂ → S) (R : ℝ) (a : Finset ℂ) (G D : Set (Set ℂ)) : Prop :=
  IsPieceChart X M.curves (M.points ∪ X.markedPoints) R a φ ∧
    seamsIn M.edges (φ '' openHoledDisc R a) = (fun s => φ '' s) '' G ∧
    seamsIn M.distinguished (φ '' openHoledDisc R a) = (fun s => φ '' s) '' D

/-- A **braiding move**, the B-move.  A chart of one pair of pants carries a standard graph, with
its distinguished edge, to `M` there, and the preimage of this graph under the half twist `b` to
`M'`.  So `M'` is `b⁻¹(M)` in this pair of pants.  The half twist fixes the outer circle pointwise
and moves the two holes counterclockwise about each other, each without turning, so the lowest point
of one goes to that of the other.  Outside this pair of pants `M` and `M'` agree.  Between markings
by stars these are, up to isotopy, the B-moves of the complex of maximal markings
(`FurtherNotions.SeamMoves.exists_isBraidingMove_iff_isBMove`).

See more: bakalov-kirillov-lego-teichmuller-game p.8
See more: bakalov-kirillov-lego-teichmuller-game p.9
Convention: p.8's figure is lost: B is M → b⁻¹(M) of p.9, b the counterclockwise half twist that translates the last two circles, the holes, its hand fixed by T on p.13. Glued into larger surfaces. 𝒢 holds the standard graphs m₀: by default the source's stars, or seams, which have no distinguished edge. -/
def IsBraidingMove (M M' : Marking X 𝒢) : Prop :=
  ∃ (G D : Set (Set ℂ)) (φ : ℂ → S), 𝒢 2 pantsHoles G D ∧ HasGraph M φ 2 pantsHoles G D ∧
    HasGraph M' φ 2 pantsHoles ((fun s => halfTwist ⁻¹' s) '' G) ((fun s => halfTwist ⁻¹' s) '' D) ∧
    Marking.AgreeOutside (φ '' openHoledDisc 2 pantsHoles) M M'

/-- The map `φ` is a chart of a sphere with four holes, from the disc of radius `4` with holes about
`-2`, `0` and `2`.  Two pairs of pants of `M` form this sphere along the cut that is the image of
the circle `|z - b| = 2`.  The lowest point of that circle is marked too, and no edge of `M` enters
the upper half.  The distinguished edges inside, if any, are those which end at the cut. -/
def HasCutAt (M : Marking X 𝒢) (φ : ℂ → S) (b : ℂ) : Prop :=
  IsPieceChart X (M.curves \ {φ '' sphere b 2}) (M.points ∪ X.markedPoints) 4 {-2, 0, 2} φ ∧
    φ '' sphere b 2 ∈ M.curves ∧ φ (b - 2 * Complex.I) ∈ M.points ∧
    (∀ A ∈ M.edges, Disjoint A (φ '' (openHoledDisc 4 {-2, 0, 2} ∩ {z | 0 < z.im}))) ∧
    ∀ A ∈ seamsIn M.distinguished (φ '' openHoledDisc 4 {-2, 0, 2}), φ (b - 2 * Complex.I) ∈ A

/-- An **associativity move**, the A-move, also called fusion.  In a chart of a sphere with four
holes, which has three of them in a row inside the outer circle, the cut of `M` runs around the
first two and the cut of `M'` around the last two.  The edges of both lie in the closed lower half
plane and join lowest points, which determines them up to isotopy.  Outside the sphere with four
holes `M` and `M'` agree.

Convention: for markings by any graphs: the source's stars, or seams. The figure is lost: holes on the real axis, edges in the lower half, the cut around the first or the last two, the edges to it distinguished, which fits A² = id on p.17. Glued in; circles of the sphere may be glued in pairs.

In both pieces the distinguished edge is the one to the cut.  Nothing above depends on this rule:
`Surface.legoGraph_connected` is about seams, which have no distinguished edges, and its graph is
the same with any other rule, `FurtherNotions.SeamMoves.legoGraph_eq_of_rule`.  For stars any other rule
gives the same moves up to Z-moves, which change the distinguished edges:
`FurtherNotions.SeamMoves.exists_zMoves_iff_of_rule`.

For stars on a sphere with four holes the moves, read in either direction, are the source's paths
`F⁻¹F` of generalised F-moves, which leave the distinguished edges free, up to isotopy:
`FurtherNotions.SeamMoves.exists_isAssociativityMove_iff`.  No two plain F-moves do it:
`FurtherNotions.SeamMoves.not_isFMove`.  With this rule a second move leads back to `M` with its
distinguished edges, the source's `A² = id`: `FurtherNotions.SeamMoves.exists_second_move`.

See more: bakalov-kirillov-lego-teichmuller-game p.16 -/
def IsAssociativityMove (M M' : Marking X 𝒢) : Prop :=
  ∃ φ : ℂ → S, HasCutAt M φ (-1) ∧ HasCutAt M' φ 1 ∧
    Marking.AgreeOutside (φ '' openHoledDisc 4 {-2, 0, 2}) M M'

variable [FiniteDimensional ℝ E] [T2Space S]

/-- A **Dehn twist move**: `M'` is the image of `M` under the left-handed Dehn twist about a cut of
`M`, or about a curve parallel to a boundary circle of the surface.  Between markings by seams two
braiding moves lead back from `M'` to `M`, as the source writes the inverse of its path `T` as a
product of two braidings: `FurtherNotions.exists_isBraidingMove_of_isDehnTwistMove`.  The twist fixes
the boundary pointwise.  The pieces of the markings may carry any graphs.

On the torus with one hole the twist about the cut satisfies the source's relation `(ST)³ = S²` with
the S-moves, `FurtherNotions.exists_isDehnTwistMove_isSMove`, and the twist about the boundary is the
inverse of `S⁴`, `FurtherNotions.exists_isSMove_isDehnTwistMove`.

See more: standard textbooks
See more: bakalov-kirillov-lego-teichmuller-game p.18
See more: bakalov-kirillov-lego-teichmuller-game p.13
Convention: an edge of its own, as on p.18, from M to t⁻¹(M), the ends of the path T of p.13. Left-handed, so M' = t⁻¹(M) for the right-handed twist t, which turns a boundary circle counterclockwise, seen as a hole. Moves may be read in both directions. By any graphs: stars, or seams. -/
def IsDehnTwistMove (M M' : Marking X 𝒢) : Prop :=
  ∃ (c : Set S) (t : homeoGroup X.orientation (∅ : Set S)),
    (c ∈ M.curves ∨ ∃ d, IsBoundaryCircle I d ∧ CoboundAnnulus c d) ∧
      IsLeftDehnTwist X.orientation c (HomeoMod.mk t) ∧ Marking.IsImage (t : S ≃ₜ S) M M'

/-- An **S-move**.  A pair of pants of `M` has the cut `c` on two sides, so it forms a torus with
one hole.  The curve which runs from one side of `c` to the other, below both holes in the chart,
closes up to a curve `b`, which crosses `c` once, in the marked point.  Then `M'` is `s⁻¹(M)` for
`s = L_c ∘ L_b ∘ L_c`, where `L` is the left-handed Dehn twist.  So on the torus with one hole it
leads from the marking `ψ` to `s ∘ ψ` for the `s` which the source describes by its matrix:
`FurtherNotions.isSMove_iff_exists_matrix`.  The source's relations hold: `S²` is a braiding move,
`FurtherNotions.exists_isSMove_isBraidingMove`, and `(ST)³ = S²` for the Dehn twist move `T` about the
cut, `FurtherNotions.exists_isDehnTwistMove_isSMove`.  In a larger surface the S-moves are, up to
isotopy, those of a torus with one hole glued in along its boundary circle:
`FurtherNotions.isSMove_iff_exists_torus`.

See more: bakalov-kirillov-lego-teichmuller-game p.14
Convention: p.14's figure is lost: ψ → s∘ψ is M → s⁻¹(M), s = L_c L_b L_c with L the left-handed twist, its hand fixed by T of p.13 and (ST)³ = S² of p.15. Both chart holes lie over c, b joins their lowest points; the outer circle is the torus's hole. By any graphs: stars, or seams with no distinguished edge. -/
def IsSMove (M M' : Marking X 𝒢) : Prop :=
  ∃ c ∈ M.curves, ∃ (G D : Set (Set ℂ)) (φ : ℂ → S), 𝒢 2 pantsHoles G D ∧
    HasGraph M φ 2 pantsHoles G D ∧ φ leftPoint ∈ c ∧ φ rightPoint ∈ c ∧
    ∃ s t : homeoGroup X.orientation (∅ : Set S),
      IsLeftDehnTwist X.orientation c (HomeoMod.mk s) ∧
      IsLeftDehnTwist X.orientation (φ '' segment ℝ leftPoint rightPoint) (HomeoMod.mk t) ∧
      Marking.IsImage ((s * t * s : homeoGroup X.orientation (∅ : Set S)) : S ≃ₜ S) M' M

end FurtherNotions

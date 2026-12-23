/-
The elementary moves between the maximal markings of a surface, after Bakalov and Kirillov.
-/
import Canon.Surface.GraphMarking.Support
import Canon.Surface.HomeoDehnTwist
import Mathlib.Data.Sym.Sym2
import Mathlib.Order.Category.Preord

/-!
# The moves of the Lego–Teichmüller game

A marking of a surface is maximal when its cuts leave spheres with at most three holes.  Five kinds
of moves lead from one such marking to another.  Each of them changes the marking in one piece, or
in two neighbouring ones, as a picture on a standard surface shows.

## Main definitions

* `FurtherTheorems.MaximalMarkings.MaximalMarkingClass X`: the maximal markings up to isotopy.
* `FurtherTheorems.MaximalMarkings.cutMoves X`: the Z-, F- and A-moves between them.
* `FurtherTheorems.MaximalMarkings.moves X`: all five kinds of moves, the edges of their complex.
* `FurtherTheorems.MaximalMarkings.subdivisionOrder X`: all markings, ordered by subdivision.
* `FurtherTheorems.MaximalMarkings.subdivisions m`: the maximal subdivisions of a marking.
-/

open scoped Manifold ContDiff
open Metric Set Surface Surface.Planar FurtherTheory

noncomputable section

namespace FurtherTheorems.MaximalMarkings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {X : ESurface I S}

/-- The map `φ` draws the marking `M` on a standard sphere, a disc with holes on the real axis: it
is a chart of a subsurface which consists of pieces of `M`.  The cuts of `M` inside it are the
images of the curves in `C`.  Its edges are the images of connected sets in the closed lower half
plane, and those of the sets in `D` are distinguished. -/
def IsDrawnBelow (M : Marking X) (R : ℝ) (a : Finset ℂ) (C D : Set (Set ℂ)) (φ : ℂ → S) : Prop :=
  (∃ G D, IsStandardGraph R a G D) ∧
    IsPieceChart X {c ∈ M.curves | ¬ c ⊆ φ '' openHoledDisc R a} (M.points ∪ X.markedPoints) R a φ ∧
    ⋃₀ C ⊆ openHoledDisc R a ∧
    {c ∈ M.curves | c ⊆ φ '' openHoledDisc R a} = (fun c => φ '' c) '' C ∧
    ∀ A ∈ seamsIn M.edges (φ '' openHoledDisc R a), ∃ s ⊆ holedDisc R a ∩ {z | z.im ≤ 0},
      IsPreconnected s ∧ φ '' s = A ∧ (A ∈ M.distinguished ↔ s ∈ D)

/-- The *Z-move*: in one piece another edge becomes the distinguished one. -/
def IsZMove (M M' : Marking X) : Prop :=
  M.curves = M'.curves ∧ M.points = M'.points ∧ M.edges = M'.edges ∧
    ∃ A ∈ M.distinguished, ∃ B ∉ M.distinguished,
      M'.distinguished = insert B (M.distinguished \ {A})

/-- The *F-move*: a cut with different pieces on its two sides disappears, and the edges which end
there are contracted.  The cut is drawn around the last holes in a row.  So the edge to it is the
last one of the piece outside, whose first one leads to the outer circle, and it is the first one of
the piece inside.  A closed sphere with one cut becomes one without cuts. -/
def IsFMove (M M' : Marking X) : Prop :=
  (∃ (R : ℝ) (a : Finset ℂ) (b r : ℝ) (φ : ℂ → S), (∀ z ∈ a, z.re < b + r) ∧
    Marking.AgreeOutside (φ '' openHoledDisc R a) M M' ∧
    IsDrawnBelow M R a {sphere (b : ℂ) r}
      {s | -R * Complex.I ∈ s ∨ b - r * Complex.I ∈ s ∧ s ⊆ closedBall (b : ℂ) r} φ ∧
    IsDrawnBelow M' R a ∅ {s | -R * Complex.I ∈ s} φ) ∨
  ∃ (U : Set S) (c : Set S), IsOfType U 0 0 0 ∧ Marking.AgreeOutside U M M' ∧
    {d ∈ M.curves | d ⊆ U} = {c} ∧ {d ∈ M'.curves | d ⊆ U} = ∅

/-- The *A-move*: in a sphere with four holes, the cut around the first two holes in a row of three
is exchanged for the cut around the last two.  The edges to the cut are distinguished. -/
def IsAMove (M M' : Marking X) : Prop :=
  ∃ φ, Marking.AgreeOutside (φ '' openHoledDisc 4 {-2, 0, 2}) M M' ∧
    IsDrawnBelow M 4 {-2, 0, 2} {sphere (-1) 2} {s | -1 - 2 * Complex.I ∈ s} φ ∧
    IsDrawnBelow M' 4 {-2, 0, 2} {sphere 1 2} {s | 1 - 2 * Complex.I ∈ s} φ

/-- The *B-move*: `M'` is the image of `M` under the inverse of the half twist of a trinion which
turns the last two boundary circles counterclockwise about each other. -/
def IsBMove (M M' : Marking X) : Prop :=
  ∃ φ, Marking.AgreeOutside (φ '' openHoledDisc 2 pantsHoles) M M' ∧
    IsDrawnBelow M 2 pantsHoles ∅ {s | -2 * Complex.I ∈ s} (φ ∘ halfTwist) ∧
    IsDrawnBelow M' 2 pantsHoles ∅ {s | -2 * Complex.I ∈ s} φ

/-- The *S-move*: a torus with one hole is made of one trinion, the last two circles of which are
glued to a cut `c`, so that their lowest points lie on it.  The curve `b` runs below both holes from
one side of `c` to the other and closes up.  Then `M'` is the image of `M` under the inverse of
`s = L_c ∘ L_b ∘ L_c`, where `L` is the left-handed Dehn twist. -/
def IsSMove [FiniteDimensional ℝ E] [T2Space S] (M M' : Marking X) : Prop :=
  ∃ c ∈ M.curves, ∃ φ, IsDrawnBelow M 2 pantsHoles ∅ {s | -2 * Complex.I ∈ s} φ ∧
    φ leftPoint ∈ c ∧ φ rightPoint ∈ c ∧
    ∃ s t : homeoGroup X.orientation (∅ : Set S),
      IsLeftDehnTwist X.orientation c (HomeoMod.mk s) ∧
      IsLeftDehnTwist X.orientation (φ '' segment ℝ leftPoint rightPoint) (HomeoMod.mk t) ∧
      Marking.IsImage ((s * t * s : homeoGroup X.orientation (∅ : Set S)) : S ≃ₜ S) M' M

variable (X) in
/-- The set of the **maximal markings** of an e-surface, up to isotopy.  A marking is maximal when
each piece that its cuts leave is a sphere with at most three holes: a trinion, a cylinder, a disc
or a closed sphere.

See more: bakalov-kirillov-lego-teichmuller-game p.16 -/
def MaximalMarkingClass : Type _ :=
  {a : MarkingClass X // ∃ M : Marking X, ⟦M⟧ = a ∧
    ∀ U : Set S, IsCutComponent I M.curves U → ∃ n ≤ 3, IsOfType U 0 0 n}

/-- The marking class underlying a maximal one. -/
abbrev MaximalMarkingClass.toMarkingClass (a : MaximalMarkingClass X) : MarkingClass X :=
  a.1

/-- The unordered pairs of maximal markings, up to isotopy, which the relation `r` joins. -/
def joinedPairs (r : Marking X → Marking X → Prop) : Set (Sym2 (MaximalMarkingClass X)) :=
  {e | ∃ a b : MaximalMarkingClass X, e = s(a, b) ∧
    Relation.Map r (⟦·⟧) (⟦·⟧) a.toMarkingClass b.toMarkingClass}

variable (X) in
/-- The **Z-, F- and A-moves** between the maximal markings of an e-surface: the Z-move changes the
distinguished edge of one piece, the F-move removes a cut, and the A-move exchanges the cut of a
sphere with four holes.  Elsewhere the marking stays as it is: this is how moves of small surfaces
are glued into larger ones.

See more: bakalov-kirillov-lego-teichmuller-game p.16
See more: bakalov-kirillov-lego-teichmuller-game p.8
Convention: an edge is the unordered pair of its ends. The figures are lost. Standard spheres have their first circle outside, the others in a row on the real axis and the graph below. In A both edges to the cut are distinguished, which fits A² = id on p.17; Z-moves lead to any other choice, and A is F⁻¹F for the generalised F-moves of p.10. -/
def cutMoves : Set (Sym2 (MaximalMarkingClass X)) :=
  joinedPairs fun M M' => IsZMove M M' ∨ IsFMove M M' ∨ IsAMove M M'

variable (X) in
/-- The **moves** between the maximal markings of an e-surface, which are the edges of the complex
of maximal markings.  Beside the Z-, F- and A-moves there are the B-move, a half twist of one
trinion, and the S-move, which exchanges meridian and longitude of a torus with one hole.

See more: bakalov-kirillov-lego-teichmuller-game p.16
See more: bakalov-kirillov-lego-teichmuller-game p.8
See more: bakalov-kirillov-lego-teichmuller-game p.14
Convention: an edge is the unordered pair of its ends. The figures are lost. B is M → b⁻¹(M), where b turns the last two circles of a trinion about each other. S is M → s⁻¹(M) for s = L_c L_b L_c, which fits (ST)³ = S² on p.15; the first circle of the trinion is the hole of the torus. -/
def moves [FiniteDimensional ℝ E] [T2Space S] : Set (Sym2 (MaximalMarkingClass X)) :=
  cutMoves X ∪ joinedPairs fun M M' => IsBMove M M' ∨ IsSMove M M'

variable (X) in
/-- The set `M(Σ)` of all markings of an e-surface, up to isotopy, ordered by **subdivision**.  Here
`m ≤ m'` means that `m'` is a subdivision of `m`: a sequence of F-moves and Z-moves leads from `m'`
to `m`.

See more: bakalov-kirillov-lego-teichmuller-game p.17
See more: bakalov-kirillov-lego-teichmuller-game p.6 -/
def subdivisionOrder : Preord where
  carrier := MarkingClass X
  str :=
    { le := fun m m' => Relation.ReflTransGen (Relation.Map (fun M M' : Marking X =>
        IsFMove M M' ∨ IsZMove M M') (⟦·⟧) (⟦·⟧)) m' m
      le_refl := fun _ => .refl
      le_trans := fun _ _ _ h h' => h'.trans h }

/-- The set `Sub(m)` of the **maximal subdivisions** of a marking `m`: the maximal markings from
which a sequence of F-moves and Z-moves leads to `m`.

See more: bakalov-kirillov-lego-teichmuller-game p.17 -/
def subdivisions (m : subdivisionOrder X) : Set (MaximalMarkingClass X) :=
  {a | m ≤ a.toMarkingClass}

end FurtherTheorems.MaximalMarkings

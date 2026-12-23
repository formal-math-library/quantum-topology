/-
Comparisons of Bar-Natan's formal complex of a link diagram with the disoriented complex.
-/
import Canon.BarNatan.Bracket
import Canon.ClarkMorrisonWalker.StepEntry
import Canon.Export.LinkHom.AlternatingFunctor
import Canon.Export.LinkHom.PointColouring
import Canon.Lemmas.ClarkMorrisonWalker.StateSurfaceColours

/-!
# Comparisons with the formal complex

Orienting the circles of a smoothing without end points alternately turns Bar-Natan's cobordisms
into disoriented cobordisms without seams.  A comparison of a link diagram carries the image of
its formal complex isomorphically to its disoriented complex, smoothing by smoothing.

## Main definitions

* `Export.FormalComparison`: the comparisons of a diagram.
* `Export.FormalComparison.IsColouredBy`: a comparison that is made of coloured annuli.
* `Export.IsLiftUpToUnit`: chain maps that are images of formal ones up to a unit.
-/

open CategoryTheory BarNatan ClarkMorrisonWalker Sum

namespace Export

variable (R : Type) [CommRing R] (ω : Rˣ)

/-- A **comparison** of the formal Khovanov complex of a link diagram, carried by the functor that
orients alternately, with the disoriented complex of the diagram: an isomorphism of the two cubes.
It has at every vertex, that is at every state, an isomorphism from the alternately oriented
circles of the smoothing to the disoriented smoothing, of degree zero in both directions, and
carries each signed edge of the one cube to that of the other.  The inverses are the isomorphism
from the disoriented complex, with its marks, to the one with all marks forgotten.

Each cube keeps the signs of its own source: an edge of the formal cube counts the `1`-smoothed
crossings before the one that changes, an edge of the disoriented cube the disoriented crossings
after it.  So the isomorphisms at the states take up these signs together with the units by which
the morphisms differ.

See more: clark-morrison-walker-functoriality p.61 ; clark-morrison-walker-functoriality p.62
See more: clark-morrison-walker-functoriality p.63
Convention: it is taken state by state (same states, degrees and shifts in both complexes), both cubes' crossings ordered by number; none is singled out, the source's isomorphism not being canonical; `DisCob R ω` is DisAb₀ of closed disoriented smoothings over any ring and unit in place of ℤ[1/2][ω]. -/
structure FormalComparison (X : OrientedTangleDiagram []) where
  /-- The isomorphism at a state. -/
  iso : ∀ s : X.State, (DisCob.of (DisorientedSmoothing.ofCircles (X.smoothing s).Loop) : DisCob R ω) ≅
    DisCob.of (X.toCode.1.disorientedSmoothing X.toCode.2 s)
  /-- The isomorphism has degree zero. -/
  hom_mem : ∀ s : X.State, (iso s).hom ∈ DisCob.ofDegree R ω 0
    (DisorientedSmoothing.ofCircles (X.smoothing s).Loop)
    (X.toCode.1.disorientedSmoothing X.toCode.2 s)
  /-- Its inverse has degree zero. -/
  inv_mem : ∀ s : X.State, (iso s).inv ∈ DisCob.ofDegree R ω 0
    (X.toCode.1.disorientedSmoothing X.toCode.2 s)
    (DisorientedSmoothing.ofCircles (X.smoothing s).Loop)
  /-- Edges go to edges. -/
  comm : ∀ s t : X.State, IsCubeEdge s t →
    (Cob3l.toDotted R 0 ⋙ alternatingFunctor R ω).map
        ((Cob3l.quotient 0).map (cubeEdge X.cubeFreeMap Fin.instLinearOrder s t)) ≫ (iso t).hom =
      (iso s).hom ≫ X.toCode.1.edgeMap X.toCode.2 R ω s t

variable {R ω}

/-- The point `p` is one of those of a cell of a state: a circle without marks has all the points
lying on it, a side of a mark the dart there. -/
def IsPointOf (X : OrientedTangleDiagram []) (s : X.State) (p : CodePoint X.toCode) :
    (X.toCode.1.disorientedSmoothing X.toCode.2 s).Circle ⊕
        (X.toCode.1.disorientedSmoothing X.toCode.2 s).Mark × Bool → Prop
  | inl C => X.toCode.1.LiesOnPiece X.toCode.2 s p (inl C)
  | inr (m, b) =>
    p = inl (X.toCode.1.markDart X.toCode.2 s ((X.toCode.1.markEquiv X.toCode.2 s).symm m, b)).1

/-- The point of a cell of a state: a circle without marks has the one chosen on it, a side of a
mark the dart there. -/
noncomputable def cellPointOf (X : OrientedTangleDiagram []) (s : X.State) :
    (X.toCode.1.disorientedSmoothing X.toCode.2 s).Circle ⊕
        (X.toCode.1.disorientedSmoothing X.toCode.2 s).Mark × Bool → CodePoint X.toCode
  | inl C => X.toCode.1.pieceRep X.toCode.2 s (inl C)
  | inr (m, b) =>
    inl (X.toCode.1.markDart X.toCode.2 s ((X.toCode.1.markEquiv X.toCode.2 s).symm m, b)).1

/-- The circle of the smoothing of a state through a point. -/
def loopThrough (X : OrientedTangleDiagram []) (s : X.State) :
    CodePoint X.toCode → (X.smoothing s).Loop
  | inl d => inr (inr ⟨Quotient.mk _ (inl (inr ⟨d.1, d.2⟩)), fun y _ hy => by
      obtain ⟨q, -⟩ := ArcDiagram.exists_eq_inl_inl_of_substSeam_eq hy
      exact q.elim0⟩)
  | inr l => inl l

/-- The piece of boundary of a surface at a cell of its source. -/
def sourcePiece {S T : DisorientedSmoothing} (Y : DisorientedSurface S T) :
    S.Circle ⊕ S.Mark × Bool → BoundaryPiece S T Y.Seam
  | inl C => inl C
  | inr (m, b) => sidePiece Y.seamOf (inl m) b

/-- The piece of boundary of a surface at a cell of its target. -/
def targetPiece {S T : DisorientedSmoothing} (Y : DisorientedSurface S T) :
    T.Circle ⊕ T.Mark × Bool → BoundaryPiece S T Y.Seam
  | inl C => inr (inl C)
  | inr (m, b) => sidePiece Y.seamOf (inr m) b

/-- A comparison is **coloured by `k`** if at every state it is in each direction a unit multiple
of disoriented annuli without dots, one from each alternately oriented circle of the smoothing to
the disoriented circle over it, whose regions can be given colours, opposite across each seam, that
are `false` at the alternately oriented end and, at the other end, `k p` at every circle and side
of a mark and every point `p` of it.  So `k` is one colour on all points of a circle without marks
and says where the disoriented circles run against the oriented circles that replace them.  For
the winding colour of a drawing (`Export.IsWindingColour`) these circles are oriented alternately,
outermost clockwise.

The source has no name for this property, which is an auxiliary one of this library: it records of a
comparison how the source's proof makes it, circle by circle, and what Corollary 4.3 says of the
surfaces.

See more: clark-morrison-walker-functoriality p.62 ; clark-morrison-walker-functoriality p.8
See more: clark-morrison-walker-functoriality p.63
Convention: `k` is a parameter, a generalisation: `true` where disoriented circles run against the ones replacing them; for the winding colour those alternate, outermost clockwise, the source's all reversed, as good. Annuli: dotless degree-0 surfaces, one component per smoothing circle; units free. -/
def FormalComparison.IsColouredBy {X : OrientedTangleDiagram []} (κ : FormalComparison R ω X)
    (k : CodePoint X.toCode → Bool) : Prop :=
  ∀ s : X.State, ∃ colour : (X.toCode.1.disorientedSmoothing X.toCode.2 s).Circle ⊕
      (X.toCode.1.disorientedSmoothing X.toCode.2 s).Mark × Bool → Bool,
  (∀ a p, IsPointOf X s p a → colour a = k p) ∧
  (∃ (u : Rˣ) (Y : DisorientedSurface (DisorientedSmoothing.ofCircles (X.smoothing s).Loop)
      (X.toCode.1.disorientedSmoothing X.toCode.2 s)),
    (κ.iso s).hom = (u : R) • DisCob.ofSurface Y ∧ (∀ r, Y.dots r = 0) ∧ Y.degree = 0 ∧
      Y.IsColouredBy (fun _ => false) colour ∧
      Function.Bijective (fun l => Y.compOf (Y.regionOf (inl l))) ∧
      ∀ a p, IsPointOf X s p a → Y.compOf (Y.regionOf (targetPiece Y a)) =
        Y.compOf (Y.regionOf (inl (loopThrough X s p)))) ∧
  ∃ (u : Rˣ) (Y : DisorientedSurface (X.toCode.1.disorientedSmoothing X.toCode.2 s)
      (DisorientedSmoothing.ofCircles (X.smoothing s).Loop)),
    (κ.iso s).inv = (u : R) • DisCob.ofSurface Y ∧ (∀ r, Y.dots r = 0) ∧ Y.degree = 0 ∧
      Y.IsColouredBy colour (fun _ => false) ∧
      Function.Bijective (fun l => Y.compOf (Y.regionOf (inr (inl l)))) ∧
      ∀ a p, IsPointOf X s p a → Y.compOf (Y.regionOf (sourcePiece Y a)) =
        Y.compOf (Y.regionOf (inr (inl (loopThrough X s p))))

/-- A chain map of disoriented complexes is, under two comparisons, **a lift up to a unit** of a
formal chain map, given by its entries between the states: one unit times the alternately
oriented entry, carried through the comparisons, is its entry for every two states.

The source has no name for this either.  There is one unit for the whole map, because chain maps are
compared up to a unit and not entry by entry; the units by which the single morphisms of the two
cubes differ are in the comparisons.  The formal entries may be any family: that they are those of a
chain map is not asked.

See more: clark-morrison-walker-functoriality p.61
Convention: the formal map enters by its entries, read as zero between states of different degrees by the same rule as the entries of the disoriented map; equality is on the nose and not up to homotopy. -/
def IsLiftUpToUnit {X Y : OrientedTangleDiagram []} (κ : FormalComparison R ω X)
    (κ' : FormalComparison R ω Y) (φ : recordComplex R ω X ⟶ recordComplex R ω Y)
    (f : ∀ (a : X.State) (a' : Y.State),
      Cob3l.of (X.smoothing a) ⟶ Cob3l.of (Y.smoothing a')) : Prop :=
  ∃ u : Rˣ, ∀ a a', chainEntry φ a a' =
    (u : R) • ((κ.iso a).inv ≫
      (Cob3l.toDotted R 0 ⋙ alternatingFunctor R ω).map (f a a') ≫ (κ'.iso a').hom)

end Export

/-
Comparisons of a link diagram that are twisted at the oriented state.
-/
import Canon.Export.LinkHom.FormalComparison

/-!
# Twisted comparisons

On the oriented resolution the comparison of the alternately oriented circles with those of the
link is a cylinder on each circle, cut by a seam where the two orientations differ.  A twisted
comparison is this surface itself, and backwards the same surface upside down, which fixes the
units that a coloured comparison leaves free.
A colouring is read on a circle at every point of it.

## Main definition

* `Export.FormalComparison.IsTwistedBy`: a comparison twisted by a colour at the oriented state.
-/

open CategoryTheory BarNatan ClarkMorrisonWalker Sum

namespace Export

/-- The regions of the surface `Y` are annuli without dots, that is they have two boundary curves
and Euler characteristic zero, and they make up cylinders: one between the circle `alt (over C)` and
the circle `res C` for each `C`, cut by one closed seam if `c C` is true, its fringe on the side
of `alt`, and by none if not. -/
def IsColourCylinder {S T : DisorientedSmoothing} {A B : Type} (Y : DisorientedSurface S T)
    (alt : A → BoundaryPiece S T Y.Seam) (res : B → BoundaryPiece S T Y.Seam)
    (over : B → A) (c : B → Bool) : Prop :=
  (∀ r, Y.dots r = 0 ∧ Y.euler r = 0 ∧ Nat.card (Y.BoundaryCurve r) = 2) ∧
    Function.Bijective (fun l => Y.compOf (Y.regionOf (alt l))) ∧
    (∀ C, Y.compOf (Y.regionOf (res C)) = Y.compOf (Y.regionOf (alt (over C)))) ∧
    ∃ e : Y.Seam ≃ {C : B // c C = true}, ∀ z,
      Y.regionOf (inr (inr (z, true))) = Y.regionOf (alt (over (e z).1)) ∧
        Y.regionOf (inr (inr (z, false))) = Y.regionOf (res (e z).1)

variable {R : Type} [CommRing R] {ω : Rˣ}

/-- A comparison is **twisted by `k` at the oriented state** if there, in both directions and with
no scalar, it is the class of the cylinders that exchange each circle of the oriented resolution
for the circle without marks on the same points of the diagram.  The colour `k` is one on the points
of each circle, and the cylinder has one closed seam, with its fringe on the side without marks, if
this colour is `true`, and none if it is `false`.

This is the isomorphism by which the source orients the circles alternately, with the unit one.
For the winding colour of a drawing (`Export.IsWindingColour`) a seam lies where the circle of the
link and the alternately oriented one run in opposite directions.

See more: clark-morrison-walker-functoriality p.61 ; clark-morrison-walker-functoriality p.62 ; clark-morrison-walker-functoriality p.63
Convention: `k` is any colour, a generalisation; the source's is the winding colour, `true` on outermost counterclockwise circles, so alternate is clockwise outside, the source's orientations all reversed. The free unit of the source is one, fringes facing the side without marks both ways; other states are left to `IsColouredBy`. -/
def FormalComparison.IsTwistedBy {X : OrientedTangleDiagram []} (κ : FormalComparison R ω X)
    (k : CodePoint X.toCode → Bool) : Prop :=
  let s : X.State := X.toCode.1.orientedState X.toCode.2
  ∃ (Y : DisorientedSurface (DisorientedSmoothing.ofCircles (X.smoothing s).Loop)
      (X.toCode.1.disorientedSmoothing X.toCode.2 s))
    (over : (X.toCode.1.disorientedSmoothing X.toCode.2 s).Circle → (X.smoothing s).Loop)
    (c : (X.toCode.1.disorientedSmoothing X.toCode.2 s).Circle → Bool),
    (∀ p C, X.toCode.1.LiesOnPiece X.toCode.2 s p (inl C) →
      loopThrough X s p = over C ∧ k p = c C) ∧
    (κ.iso s).hom = DisCob.ofSurface Y ∧ IsColourCylinder Y inl (inr ∘ inl) over c ∧
    ∃ Y', (κ.iso s).inv = DisCob.ofSurface Y' ∧ IsColourCylinder Y' (inr ∘ inl) inl over c

end Export

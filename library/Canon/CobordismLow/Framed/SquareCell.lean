import Canon.Lemmas.CobordismLow.Companions.Cells

/-!
# The cells of squares of framed bordisms

A square from a bordism `f` to a bordism `g` has a bijection at either end and, in the middle, an
isomorphism of the bordisms over them. It gives an invertible 2-cell between the composites of
`f` and `g` with the arcs over the two bijections. This is how the symmetric monoidal structure of
disjoint union turns its bijections into natural equivalences.

## Main definitions

* `CobordismLow.FramedTwoCell.sheetSlide`: the slide of a bordism past sheets of length one.
* `CobordismLow.FramedTwoCell.squareCell`: the transfer of the slide along a relabelling.
* `CobordismLow.FramedBordism.SquareCore`: maps of the points of a bordism.
* `CobordismLow.FramedBordism.SquareCore.IsOver`: the cores given by relabellings.
* `CobordismLow.FramedPoints.coreCell`: the 2-cell of a square.
-/

open CategoryTheory Bicategory Set

noncomputable section

namespace CobordismLow

variable {X X' Y Y' : FramedPoints}

namespace FramedTwoCell

open FramedPoints
open FramedBordism (Relabelling)

/-- A bordism slides past sheets of length one. -/
def sheetSlide (f : X ⟶ Y) :
    f ≫ sheetHom Y ≅ sheetHom X ≫ f :=
  slideVia (sheetTriv X) (sheetTriv Y) f

variable {φ : X.Bijection X'} {ψ : Y.Bijection Y'} {f : X ⟶ Y} {g : X' ⟶ Y'}

/-- The cell of a relabelling of bordisms over bijections of their ends. -/
def squareCell (r : Relabelling φ ψ f g) :
    f ≫ arcsHom ψ ≅ arcsHom φ ≫ g :=
  transferIso ((Relabelling.refl f).glue (Relabelling.arcs ψ)) ((Relabelling.arcs φ).glue r)
    (sheetSlide f)

/-- The cell of a relabelling depends only on its map. -/
theorem squareCell_congr {r r' : Relabelling φ ψ f g}
    (h : EqOn r.toFun r'.toFun (FramedBordism.toSurface f).carrier) :
    squareCell r = squareCell r' :=
  Iso.ext (transfer_congr (fun _ _ ↦ rfl) (Relabelling.glue_congr (fun _ _ ↦ rfl) h) _)

end FramedTwoCell

namespace FramedBordism

/-- A core of a square from one bordism to another: a map of the points of the first. -/
abbrev SquareCore (M : FramedBordism X Y) (_N : FramedBordism X' Y') : Type :=
  M.toSurface.carrier → SurfaceSpace

namespace SquareCore

variable {M : FramedBordism X Y} {N : FramedBordism X' Y'}

/-- The core of a map of positions. -/
def ofMap (F : SurfaceSpace → SurfaceSpace) : SquareCore M N :=
  fun q ↦ F q

/-- The core lies over two bijections: it is the map of a relabelling over them. -/
def IsOver (φ : X.Bijection X') (ψ : Y.Bijection Y') (p : SquareCore M N) : Prop :=
  ∃ r : Relabelling φ ψ M N, p = ofMap r.toFun

/-- A core of a relabelling lies over its bijections. -/
theorem isOver_ofMap {φ : X.Bijection X'} {ψ : Y.Bijection Y'} (r : Relabelling φ ψ M N) :
    IsOver φ ψ (ofMap r.toFun : SquareCore M N) :=
  ⟨r, rfl⟩

end SquareCore

end FramedBordism

namespace FramedPoints

open FramedBordism FramedTwoCell

/-- The 2-cell of a square: for bijections `φ` and `ψ` of the ends and the map `p` of a
relabelling of `f` onto `g` over them, the invertible 2-cell from `f` followed by the arcs over
`ψ` to the arcs over `φ` followed by `g`. It is the slide of `f` past sheets of length one, carried
along arcs and `p`, and depends only on the values of `p` on `f`, by `coreCell_eq`.

See more: schommer-pries-thesis-2d-extended-tqft p.210
Convention: this is the 2-cell into which an isomorphism of 1-bordisms is turned; for one over bijections φ and ψ of the ends it goes, in diagrammatic order, from f followed by the arcs over ψ to the arcs over φ followed by g, the arcs being the 1-bordisms into which the bijections are promoted. -/
def coreCell {f : X ⟶ Y} {g : X' ⟶ Y'} (φ : X.Bijection X') (ψ : Y.Bijection Y')
    (p : SquareCore f g) (h : SquareCore.IsOver φ ψ p) :
    f ≫ arcsHom ψ ≅ arcsHom φ ≫ g :=
  squareCell h.choose

/-- The cell of a core is computed by any relabelling with its map. -/
theorem coreCell_eq {f : X ⟶ Y} {g : X' ⟶ Y'} {φ : X.Bijection X'} {ψ : Y.Bijection Y'}
    {p : SquareCore f g} (h : SquareCore.IsOver φ ψ p) (r : Relabelling φ ψ f g)
    (hr : p = SquareCore.ofMap r.toFun) : coreCell φ ψ p h = squareCell r :=
  squareCell_congr fun q hq ↦ congrFun (h.choose_spec.symm.trans hr) ⟨q, hq⟩

end FramedPoints

end CobordismLow

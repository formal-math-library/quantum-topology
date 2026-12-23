/-
Decorated spheres between two parallel diagrams.
-/
import Canon.DefectTQFT.Bord.Bordism
import Canon.DefectTQFT.Gray.Drawing

/-!
# Spheres between two parallel 2-morphisms

Two parallel 2-morphisms of the Gray category of a defect theory are drawn on the bottom and on the
top of a cube whose other faces they share. The boundary of the cube is a decorated sphere. A theory
has a value on each surface that represents it.

## Main definitions

* `DefectTQFT.SphereDiagram glyph X X'`: a surface that represents the sphere between `X` and `X'`.
-/

namespace DefectTQFT

universe u

variable {D : DefectData.{u} 3} {A : AdjacencyReading D}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  {a b : A.data.D3} {f g : SurfaceWord A.data a b}

/-- A sphere `S_{X,X'}` of two parallel sequences `X` and `X'` of generators that are drawn by
`glyph`: a decorated surface with an isomorphism onto the boundary of the unit cube, decorated with
the diagram of `X` on the bottom, that of `X'` on the top and their common side faces on the rest,
and oriented as the boundary of the cube, outward normal last. Each generator is drawn as a line
between its two words or as a fold, otherwise there are no spheres.

See more: carqueville-meusburger-schaumann-3d-defect-tqft p.32
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.31

Convention: `G` and its drawing `glyph` are those of lines for `T'`, of lines and folds for `T`; the boundary of the cube stands for the round sphere by radial projection, and any surface with a piecewise linear isomorphism onto the picture of the two classes is a representative, as diagrams are up to isotopy. -/
structure SphereDiagram (glyph : Glyph A G) (X X' : StepSequence G f g) : Type u where
  /-- The decorated surface. -/
  obj : DefectObj D
  /-- Its isomorphism onto the picture. -/
  chart : obj.complex.PictureIso cubeBoundary (sphereMark glyph X X') fun q => [cubeOutward q]
  isLineOrFold : glyph.IsLineOrFold

end DefectTQFT

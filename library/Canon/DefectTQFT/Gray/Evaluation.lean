/-
The operations that a defect theory gives to presented diagrams.
-/
import Canon.DefectTQFT.Gray.Presentation
import Canon.DefectTQFT.Gray.Operations
import Canon.DefectTQFT.Bord.Category
import Canon.Lemmas.DefectTQFT.Gray.TensorValue

/-!
# The Gray operations of a defect theory

The cells of dimension below three are labels, words and sequences, whatever the theory. The
3-morphisms between two sequences form the value of the theory on their sphere, and the
identities, compositions and tensorator are its values on the presented balls.

## Main definitions

* `DefectTQFT.Presentation.cellOperations`: these operations, for any family of generators.
* `DefectTQFT.Presentation.operations`: those of `T'_Z`, for lines.
-/

noncomputable section

open CategoryTheory

namespace DefectTQFT

universe v u

open TensorValue

/-- The operations that a theory gives to presented diagrams of any family of generators: the cells
below dimension three are bulk labels, words and sequences of steps, a 3-morphism is a vector of
`Z` on the sphere of its source and target, the identity and the tensorator are the vectors of the
product ball and of the crossing cube, and the three compositions of 3-morphisms are the values of
`Z` on the balls with two holes. For lines these are `T'_Z`; with folds they are part of `T_Z`. -/
def Presentation.cellOperations {D : DefectData.{u} 3} {A : AdjacencyReading D}
    {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
    {glyph : Glyph A G} (P : Presentation glyph) {k : Type v} [Field k]
    (Z : DefectObj D ⥤ ModuleCat.{v} k) [Z.Monoidal] : GrayOperations.{v, u, u, u} k False where
  Obj := A.data.D3
  Hom₁ := SurfaceWord A.data
  Hom₂ f g := StepSequence G f g
  Hom₃ X X' := Z.obj (P.sphere X X')
  addCommGroup X X' := inferInstanceAs (AddCommGroup (Z.obj (P.sphere X X')))
  module X X' := inferInstanceAs (Module k (Z.obj (P.sphere X X')))
  id₁ := SurfaceWord.id
  comp₁ := SurfaceWord.comp
  id₂ _ := .nil
  comp₂ X Y := X.comp Y
  box₂ X Y := X.box Y
  id₃ X := vec Z (P.idBall X).toHom
  comp₃ {_ _ _ _ X Y W} := bilin Z (P.vcomp X Y W).toHom
  hcomp₃ {_ _ _ _ _ X X' Y Y'} := bilin Z (P.hcomp X X' Y Y').toHom
  box₃ {_ _ _ _ _ _ _ X X' Y Y'} := bilin Z (P.box X X' Y Y').toHom
  tensorator X Y := vec Z (P.crossing X Y).toHom

/-- The structure `T'_Z` of a defect theory `Z`, for representing diagrams `P`: the objects are the
bulk labels, the 1-morphisms the composable words of oriented surface labels, the 2-morphisms the
sequences of lines between them, each line with an orientation and with the surfaces around it
that the folding map prescribes, and the 3-morphisms from `X` to `X'` the vectors of `Z` on the
sphere of `X` and `X'`. Composition of 1-morphisms is concatenation, that of 2-morphisms puts the
lines of the first before those of the second, and the Gray product those of the front factor
before those of the other. The identity and the tensorator are the vectors of the product ball and
of the crossing cube, and the three compositions of 3-morphisms are the values of `Z` on the balls
with two holes.

See more: carqueville-meusburger-schaumann-3d-defect-tqft p.33
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.35
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.37

Convention: spaces of 3-morphisms are formed with the chosen representing diagrams and spheres, the limit over all choices being isomorphic to each of its terms; `P` is any such choice. -/
def Presentation.operations {D : DefectData.{u} 3} {A : AdjacencyReading D}
    (P : Presentation (LineLabel.glyph (A := A))) {k : Type v} [Field k]
    (Z : DefectObj D ⥤ ModuleCat.{v} k) [Z.Monoidal] : GrayOperations.{v, u, u, u} k False :=
  P.cellOperations Z

end DefectTQFT

end

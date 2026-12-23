/-
The operations of the Gray category of a defect theory.
-/
import Canon.DefectTQFT.Gray.Operations
import Canon.Lemmas.DefectTQFT.Gray.Realise.ReadingUnique
import Canon.Lemmas.DefectTQFT.Gray.SphereLimit

/-!
# The Gray category of a defect theory

The cells of dimension below three are labels, words and sequences, whatever the theory. The
3-morphisms between two sequences form the limit of the values of the theory on all spheres between
them, and the identities, compositions and tensorator are given by its values on balls.

## Main definitions

* `DefectTQFT.diagramOperations`: these operations, for any family of steps.
* `DefectTQFT.tPrime (Z := Z)`: the operations of `T'_Z`; `tPrime O Z` for lines with orientations
  in `O`.
* `DefectTQFT.tensorator Z X Y`: the tensorator of two sequences of lines.
-/

noncomputable section

open CategoryTheory

namespace DefectTQFT

open TensorValue

universe v u

variable {D : DefectData.{u} 3} {k : Type v} [Field k]

/-- The source, target and folding maps of defect data. They can be read off the spheres around
surfaces and lines in exactly one way. -/
def DefectData.reading (D : DefectData.{u} 3) : AdjacencyReading D :=
  (exists_forall_adjacencyReading_eq D).choose

/-- The operations that a theory `Z` gives to the diagrams with steps of the family `G`. A
3-morphism from `X` to `X'` is an element of the limit of the values of `Z` on the spheres between
them. The identity and the tensorator are the elements that agree with `Z` on every cube over `X`
and on every cube in which `X` and `Y` cross, and the three compositions are the bilinear maps that
agree with `Z` on every box with two small cubes removed in which the two 3-morphisms stand on each
other, side by side, or one behind the other. By the lemmas quoted there is exactly one such map in
each case. -/
def diagramOperations {A : AdjacencyReading D}
    {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
    {glyph : Glyph A G} (hglyph : glyph.IsLineOrFold) (Z : DefectObj D ⥤ ModuleCat.{v} k)
    [Z.Braided] : GrayOperations.{max u v, u, u, u} k False where
  Obj := A.data.D3
  Hom₁ := SurfaceWord A.data
  Hom₂ f g := StepSequence G f g
  Hom₃ X X' := threeMorphisms glyph Z X X'
  id₁ := SurfaceWord.id
  comp₁ := SurfaceWord.comp
  id₂ _ := .nil
  comp₂ X Y := X.comp Y
  box₂ X Y := X.box Y
  id₃ X := (existsUnique_identity hglyph Z X : ∃! φ : threeMorphisms glyph Z X X,
    ∀ r (V : DefectBordism (DefectObj.empty D) r.obj),
      V.IsBall (productMark glyph X) ![1, 1, 1] r.chart → φ.1 r = vec Z V.toHom).choose
  comp₃ {_ _ _ _ X Y W} := (existsUnique_vcomp hglyph Z X Y W :
    ∃! Φ : threeMorphisms glyph Z X Y →ₗ[k] threeMorphisms glyph Z Y W →ₗ[k]
        threeMorphisms glyph Z X W,
      ∀ φ ψ r s t (V : DefectBordism (r.obj.tensor s.obj) t.obj),
        V.IsBallWithHoles (vcompMark glyph X Y W) ![1, 1, 2] t.chart r.chart 0 s.chart
          (Pi.single 2 1) → (Φ φ ψ).1 t = bilin Z V.toHom (φ.1 r) (ψ.1 s)).choose
  hcomp₃ {_ _ _ _ _ X X' Y Y'} := (existsUnique_hcomp hglyph Z X X' Y Y' :
    ∃! Φ : threeMorphisms glyph Z X X' →ₗ[k] threeMorphisms glyph Z Y Y' →ₗ[k]
        threeMorphisms glyph Z (X.comp Y) (X'.comp Y'),
      ∀ φ ψ r s t (V : DefectBordism (r.obj.tensor s.obj) t.obj),
        V.IsBallWithHoles (hcompMark (cellPicture glyph X X') (cellPicture glyph Y Y')) ![1, 2, 1]
          t.chart r.chart (Pi.single 1 1) s.chart 0 →
          (Φ φ ψ).1 t = bilin Z V.toHom (φ.1 r) (ψ.1 s)).choose
  box₃ {_ _ _ _ _ _ _ X X' Y Y'} := (existsUnique_box hglyph Z X X' Y Y' :
    ∃! Φ : threeMorphisms glyph Z X X' →ₗ[k] threeMorphisms glyph Z Y Y' →ₗ[k]
        threeMorphisms glyph Z (X.box Y) (X'.box Y'),
      ∀ φ ψ r s t (V : DefectBordism (r.obj.tensor s.obj) t.obj),
        V.IsBallWithHoles (boxMark glyph X X' Y Y') ![2, 2, 1] t.chart r.chart
          (Pi.single 0 1 + Pi.single 1 1) s.chart 0 →
          (Φ φ ψ).1 t = bilin Z V.toHom (φ.1 r) (ψ.1 s)).choose
  tensorator {_ _ _ f f' h h'} X Y := (existsUnique_crossing hglyph Z X Y :
    ∃! φ : threeMorphisms glyph Z
        ((X.box (.nil (f := h))).comp (StepSequence.box (.nil (f := f')) Y))
        ((StepSequence.box (.nil (f := f)) Y).comp (X.box (.nil (f := h')))),
      ∀ r (V : DefectBordism (DefectObj.empty D) r.obj),
        V.IsBall (crossingMark glyph X Y) ![2, 2, 1] r.chart → φ.1 r = vec Z V.toHom).choose

/-- The structure `T'_Z` of a defect theory `Z`. The objects are the bulk labels, the 1-morphisms
the composable words of oriented surface labels, the 2-morphisms the sequences of lines between
them, each line in one of its two orientations and with the surfaces around it that the folding map
prescribes, and the 3-morphisms from `X` to `X'` the elements of the limit of the spaces `Z(S)` over
all spheres `S` between `X` and `X'`. Composition of 1-morphisms is concatenation, that of
2-morphisms puts the lines of the first before those of the second, and the Gray product those of
the front factor before those of the other. The identities, the three compositions of 3-morphisms
and the tensorator are the values of `Z` on the balls of `diagramOperations`, mapped to the limit.

For a set `O` of orientations `tPrime O Z` is the full part of `T'_Z` on the diagrams in which all
lines have an orientation in `O`.

See more: carqueville-meusburger-schaumann-3d-defect-tqft p.33
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.36
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.37
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.35
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.34

Convention: lines may have both orientations, as on p.31, unless a set `O` is given, such as `{-1}`, downwards, for the lines of (3.4); composites are written in the order in which the cells are traversed, and the tensorator goes from `X`, the cell in front, acting first to `X` acting last. -/
def tPrime (O : Set ℤˣ := Set.univ) (Z : DefectObj D ⥤ ModuleCat.{v} k) [Z.Braided] :
    GrayOperations.{max u v, u, u, u} k False :=
  diagramOperations (A := D.reading) (LineLabel.isLineOrFold_glyphOn O) Z

/-- The tensorator of a 2-morphism `X` on the front factor and a 2-morphism `Y` on the back one:
the value at `1 ∈ k = Z(∅)` of the cube in which the two cross, a bordism from the empty surface
to the sphere between the composite in which `X` acts first and the one in which `Y` acts first,
read as a 3-morphism between these composites.

See more: carqueville-meusburger-schaumann-3d-defect-tqft p.37
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.37

Convention: `X` is the front factor, traversed first, which the source calls `Y`; the tensorator starts at the composite in which it acts first, as the source's does. -/
def tensorator {A : AdjacencyReading D} (Z : DefectObj D ⥤ ModuleCat.{v} k) [Z.Braided]
    {a b c : A.data.D3} {f f' : SurfaceWord A.data a b} {g g' : SurfaceWord A.data b c}
    (X : StepSequence LineLabel f f') (Y : StepSequence LineLabel g g') :
    threeMorphisms LineLabel.glyph Z
      ((X.box (.nil (f := g))).comp (StepSequence.box (.nil (f := f')) Y))
      ((StepSequence.box (.nil (f := f)) Y).comp (X.box (.nil (f := g')))) :=
  (diagramOperations LineLabel.isLineOrFold_glyph Z).tensorator X Y

end DefectTQFT

end

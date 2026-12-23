/-
The Gray category of the diagrams of a defect theory.
-/
import Canon.CategoryTheory.Tricategory.Gray
import Canon.DefectTQFT.Gray.ThreeMorphisms
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

/-!
# The Gray category of a defect theory

The cells of the Gray category of a defect theory `Z` below dimension three are diagrams in the
defect data, its 3-morphisms are the vectors of `Z` on the spheres between two diagrams, and they
are composed by the values of `Z` on balls with smaller balls removed. A Gray category with these
cells and compositions is determined up to isomorphism by `Z`; the structure `GrayRealisation` holds
the identifications that show that a Gray category is of this form.

## Main definitions

* `DefectTQFT.IsEvaluation Z P w v`: the value of `Z` on every bordism with the property `P`.
* `DefectTQFT.GrayRealisation glyph Z T`: the identifications of a Gray category `T` with the one
  of the diagrams drawn by `glyph` and of the vectors of `Z` on spheres.
-/

noncomputable section

open CategoryTheory MonoidalCategory Bicategory Functor.LaxMonoidal
open scoped TensorProduct

namespace DefectTQFT

universe v u

attribute [local instance 2000] MonoidalCategory.toMonoidalCategoryStruct

variable {D : DefectData.{u} 3} {A : AdjacencyReading D}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  {k : Type v} [Field k]

/-- The value of `Z` at `w` on the bordisms with the property `P`: there are such bordisms, and `Z`
maps `w` to `v` for each of them. -/
def IsEvaluation {M N : DefectObj D} (Z : DefectObj D ⥤ ModuleCat.{v} k)
    (P : DefectBordism M N → Prop) (w : Z.obj M) (v : Z.obj N) : Prop :=
  (∃ B, P B) ∧ ∀ B, P B → Z.map B.toHom w = v

/-- Identifications of the Gray category `T` with that of the defect theory `Z` whose 2-morphisms
are the diagrams of generators drawn by `glyph`; for diagrams of lines this is `T'_Z`.

The objects of `T` are the bulk labels, its 1-morphisms the stacks of parallel surfaces and its
2-morphisms the sequences of generators in such stacks, composed as diagrams. The 3-morphisms from
`X` to `X'` are the vectors of `Z` on the sphere `S_{X,X'}`: each surface that represents the sphere
has an isomorphism with the space of 3-morphisms, and these isomorphisms are compatible with the
values of `Z` on the cylinders between the surfaces.

The identity of `X` is the value of `Z` on the cube over `X`. The composites of two 3-morphisms are
the values at their vectors on a box in which two cubes are removed, the second above, beside and
behind the first. The tensorator is the value on the cube in which the two diagrams cross.

See more: carqueville-meusburger-schaumann-3d-defect-tqft p.33
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.35
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.37

Convention: cubes stand for round balls by radial projection and are piecewise linear; any bordism isomorphic to a picture represents it; boxes are rescaled keeping faces and the lines across surfaces; removed cubes are equal and centred; composites are written in the order of diagrams. -/
structure GrayRealisation (glyph : Glyph A G) (Z : DefectObj D ⥤ ModuleCat.{v} k) [Z.Braided]
    (T : GrayCategory.{v, u, u, u}) [∀ a b (f g : T.Hom a b), Preadditive (f ⟶ g)]
    [∀ a b (f g : T.Hom a b), Linear k (f ⟶ g)] where
  /-- The objects are the bulk labels. -/
  obj : A.data.D3 ≃ T.Obj
  /-- The 1-morphisms are the words of oriented surface labels. -/
  hom {a b : A.data.D3} : SurfaceWord A.data a b ≃ T.Hom (obj a) (obj b)
  /-- The 2-morphisms are the sequences of generators. -/
  hom₂ {a b : A.data.D3} {f g : SurfaceWord A.data a b} : StepSequence G f g ≃ (hom f ⟶ hom g)
  nonempty_sphere {a b : A.data.D3} {f g : SurfaceWord A.data a b} (X X' : StepSequence G f g) :
    Nonempty (SphereDiagram glyph X X')
  /-- The 3-morphisms are the vectors of `Z` on each surface that represents the sphere. -/
  hom₃ {a b : A.data.D3} {f g : SurfaceWord A.data a b} {X X' : StepSequence G f g}
    (r : SphereDiagram glyph X X') : Z.obj r.obj ≃ₗ[k] (hom₂ X ⟶ hom₂ X')
  hom₃_map {a b : A.data.D3} {f g : SurfaceWord A.data a b} {X X' : StepSequence G f g}
    {r r' : SphereDiagram glyph X X'} {t : r.obj ⟶ r'.obj} (ht : r.IsTransition r' t)
    (x : Z.obj r.obj) : hom₃ r' (Z.map t x) = hom₃ r x
  hom_id (a : A.data.D3) : hom (SurfaceWord.id a) = T.id (obj a)
  hom_comp {a b c : A.data.D3} (f : SurfaceWord A.data a b) (g : SurfaceWord A.data b c) :
    hom (f.comp g) = (T.comp _ _ _).obj (hom f, hom g)
  hom₂_nil {a b : A.data.D3} (f : SurfaceWord A.data a b) :
    hom₂ (.nil : StepSequence G f f) = 𝟙 (hom f)
  hom₂_comp {a b : A.data.D3} {f g h : SurfaceWord A.data a b} (X : StepSequence G f g)
    (Y : StepSequence G g h) : hom₂ (X.comp Y) = hom₂ X ≫ hom₂ Y
  hom₂_box {a b c : A.data.D3} {f f' : SurfaceWord A.data a b} {g g' : SurfaceWord A.data b c}
    (X : StepSequence G f f') (Y : StepSequence G g g') :
    HEq (hom₂ (X.box Y)) (T.grayProduct (hom₂ X) (hom₂ Y))
  id_eq {a b : A.data.D3} {f g : SurfaceWord A.data a b} {X : StepSequence G f g}
    (r : SphereDiagram glyph X X) : ∃ v,
      IsEvaluation Z (·.IsBall (productMark glyph X) ![1, 1, 1] r.chart) (ε Z (1 : k)) v ∧
        hom₃ r v = 𝟙 (hom₂ X)
  comp_eq {a b : A.data.D3} {f g : SurfaceWord A.data a b} {X Y W : StepSequence G f g}
    (r : SphereDiagram glyph X Y) (s : SphereDiagram glyph Y W) (t : SphereDiagram glyph X W)
    (x : Z.obj r.obj) (y : Z.obj s.obj) : ∃ v,
      IsEvaluation Z
        (·.IsBallWithHoles (vcompMark glyph X Y W) ![1, 1, 2] t.chart r.chart 0 s.chart
          (Pi.single 2 1))
        (μ Z r.obj s.obj (x ⊗ₜ[k] y)) v ∧ hom₃ t v = hom₃ r x ≫ hom₃ s y
  hcomp_eq {a b : A.data.D3} {f g h : SurfaceWord A.data a b} {X X' : StepSequence G f g}
    {Y Y' : StepSequence G g h} (r : SphereDiagram glyph X X') (s : SphereDiagram glyph Y Y')
    (t : SphereDiagram glyph (X.comp Y) (X'.comp Y')) (x : Z.obj r.obj) (y : Z.obj s.obj) : ∃ v,
      IsEvaluation Z
        (·.IsBallWithHoles (hcompMark (cellPicture glyph X X') (cellPicture glyph Y Y'))
          ![1, 2, 1] t.chart r.chart (Pi.single 1 1) s.chart 0)
        (μ Z r.obj s.obj (x ⊗ₜ[k] y)) v ∧ HEq (hom₃ t v) (hom₃ r x ▷ hom₂ Y ≫ hom₂ X' ◁ hom₃ s y)
  box_eq {a b c : A.data.D3} {f f' : SurfaceWord A.data a b} {g g' : SurfaceWord A.data b c}
    {X X' : StepSequence G f f'} {Y Y' : StepSequence G g g'} (r : SphereDiagram glyph X X')
    (s : SphereDiagram glyph Y Y') (t : SphereDiagram glyph (X.box Y) (X'.box Y'))
    (x : Z.obj r.obj) (y : Z.obj s.obj) : ∃ v,
      IsEvaluation Z
        (·.IsBallWithHoles (boxMark glyph X X' Y Y') ![2, 2, 1] t.chart r.chart
          (Pi.single 0 1 + Pi.single 1 1) s.chart 0)
        (μ Z r.obj s.obj (x ⊗ₜ[k] y)) v ∧ HEq (hom₃ t v) (T.grayProduct₂ (hom₃ r x) (hom₃ s y))
  tensorator_eq {a b c : A.data.D3} {f f' : SurfaceWord A.data a b} {g g' : SurfaceWord A.data b c}
    (X : StepSequence G f f') (Y : StepSequence G g g')
    (r : SphereDiagram glyph
      ((X.box (.nil (f := g))).comp (StepSequence.box (.nil (f := f')) Y))
      ((StepSequence.box (.nil (f := f)) Y).comp (X.box (.nil (f := g'))))) : ∃ v,
      IsEvaluation Z (·.IsBall (crossingMark glyph X Y) ![2, 2, 1] r.chart) (ε Z (1 : k)) v ∧
        HEq (hom₃ r v) (T.tensorator (hom₂ X) (hom₂ Y)).hom

end DefectTQFT

end

/-
The zigzag cell in the homotopy bicategory of a symmetric monoidal target.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.BendEquivalence
import Canon.Lemmas.FusionFieldTheory.Boundary.Snake

/-!
# The zigzag cell of a target

For an object `x`, an object `y`, a coevaluation `c : e ⟶ y ⊗ x` and an evaluation
`ev : x ⊗ y ⟶ e`, a comparison of the identity of `x` with the snake of `c` and `ev` gives the
frame of the zigzag cell of boundaries `e ⟶ x` and `e ⟶ y`: products of boundaries are the tensor
products of 1-morphisms, and the comparisons are associativity, interchange and the units.

## Main definitions

* `FusionFieldTheory.Boundary.snakeFrame`: the frame.
-/

universe u

open CategoryTheory HigherCat CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Boundary

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} {hC : IsSymmetricMonoidalComplete C}
  {e x y q m t : LabelBicat hC oneLabel} {ue : TensorObj hC e e e} {uz : TensorObj hC e x x}
  {ux : TensorObj hC x e x} {wq : TensorObj hC y x q} {wm : TensorObj hC x y m}
  {wt : TensorObj hC m x t} {wt' : TensorObj hC x q t} {zu : TripleObj hC e e e}
  {zt : TripleObj hC x y x}

/-- The evaluation beside `x`, after the triple product. -/
abbrev evBesideSelf (wt : TensorObj hC m x t) (uz : TensorObj hC e x x) (ev : m ⟶ e) : t ⟶ x :=
  (TensorObj.tensor wt uz).obj (ev, 𝟙 x)

/-- The snake of a coevaluation and an evaluation. -/
abbrev snakeArrow (ux : TensorObj hC x e x) (wt : TensorObj hC m x t) (wt' : TensorObj hC x q t)
    (uz : TensorObj hC e x x) (c : e ⟶ q) (ev : m ⟶ e) : x ⟶ x :=
  (TensorObj.tensor ux wt').obj (𝟙 x, c) ≫ evBesideSelf wt uz ev

variable (ue wm uz) in
/-- Boundaries beside a pair, closed by the evaluation. -/
abbrev closingTensor (ev : m ⟶ e) : (e ⟶ x) × (e ⟶ y) ⥤ (e ⟶ e) :=
  Bicategory.compose (TensorObj.tensor ue wm) ((Functor.const _).obj ev)

variable (ue wt' wt uz) in
/-- A boundary beside a boundary of a pair, closed by the evaluation beside `x`. -/
abbrev beforeTensor (ev : m ⟶ e) : (e ⟶ x) × (e ⟶ q) ⥤ (e ⟶ x) :=
  Bicategory.compose (TensorObj.tensor ue wt') ((Functor.const _).obj (evBesideSelf wt uz ev))

/-- The two bracketings of three boundaries, closed by the evaluation, agree naturally. -/
def bracketingIso (hu : TripleObj.Bracketing zu ue ue ue ue)
    (ht : TripleObj.Bracketing zt wm wt wq wt') (ev : m ⟶ e) :
    let M := (e ⟶ x) × (e ⟶ y) × (e ⟶ x)
    let F : M ⥤ (e ⟶ x) := CategoryTheory.Prod.fst _ _
    let G : M ⥤ (e ⟶ y) := CategoryTheory.Prod.snd _ _ ⋙ CategoryTheory.Prod.fst _ _
    let H : M ⥤ (e ⟶ x) := CategoryTheory.Prod.snd _ _ ⋙ CategoryTheory.Prod.snd _ _
    Bicategory.compose (TensorObj.tensorAt ue wt' F (TensorObj.tensorAt ue wq G H))
        ((Functor.const M).obj (evBesideSelf wt uz ev)) ≅
      TensorObj.tensorAt ue uz
        (Bicategory.compose (TensorObj.tensorAt ue wm F G) ((Functor.const M).obj ev)) H :=
  Bicategory.composeCongr (TensorObj.tensorAssoc hu ht _ _ _).symm
      (TensorObj.tensorConst ev (𝟙 x)).symm ≪≫
    TensorObj.tensorCompose _ _ _ _ ≪≫
    TensorObj.tensorCongr (Iso.refl _) (Bicategory.composeIdRight _)

/-- A boundary is itself beside the coevaluation, closed, when the snake is the identity. -/
def besideCoevaluationIso (c : e ⟶ q) (ev : m ⟶ e) (θ : 𝟙 x ≅ snakeArrow ux wt wt' uz c ev)
    (hr : TensorObj.tensorAt ue ux (𝟭 (e ⟶ x)) ((Functor.const _).obj (𝟙 e)) ≅ 𝟭 _) :
    𝟭 (e ⟶ x) ≅
      Bicategory.compose (TensorObj.tensorAt ue wt' (𝟭 (e ⟶ x)) ((Functor.const _).obj c))
        ((Functor.const _).obj (evBesideSelf wt uz ev)) :=
  (Bicategory.composeIdRight _).symm ≪≫
    Bicategory.composeCongr (Iso.refl _) ((Functor.const _).mapIso θ) ≪≫
    Bicategory.composeCongr (Iso.refl _) (Bicategory.composeConst _ _).symm ≪≫
    (Bicategory.composeAssoc _ _ _).symm ≪≫
    Bicategory.composeCongr
      (Bicategory.composeCongr hr.symm (TensorObj.tensorConst (𝟙 x) c).symm ≪≫
        TensorObj.tensorCompose _ _ _ _ ≪≫
        TensorObj.tensorCongr (Bicategory.composeIdRight _) (Bicategory.composeIdLeft _))
      (Iso.refl _)

/-- The frame of the zigzag cell of a coevaluation and an evaluation whose snake is the
identity, up to `θ`. -/
def snakeFrame (hu : TripleObj.Bracketing zu ue ue ue ue)
    (ht : TripleObj.Bracketing zt wm wt wq wt') (c : e ⟶ q) (ev : m ⟶ e)
    (θ : 𝟙 x ≅ snakeArrow ux wt wt' uz c ev)
    (hl : TensorObj.tensorAt ue uz ((Functor.const (e ⟶ x)).obj (𝟙 e)) (𝟭 _) ≅ 𝟭 _)
    (hr : TensorObj.tensorAt ue ux (𝟭 (e ⟶ x)) ((Functor.const _).obj (𝟙 e)) ≅ 𝟭 _) :
    SnakeFrame (e ⟶ x) (e ⟶ y) c (𝟙 e) where
  pairing := TensorObj.tensor ue wq
  before := beforeTensor ue uz wt wt' ev
  closing := closingTensor ue wm ev
  after := TensorObj.tensor ue uz
  assoc u v w := (bracketingIso hu ht ev).hom.app (u, (v, w))
  assoc_naturality {u u' v v' w w'} f g h :=
    (bracketingIso (uz := uz) hu ht ev).hom.naturality (X := (u, (v, w))) (Y := (u', (v', w')))
      (Prod.mkHom f (Prod.mkHom g h))
  start u := (besideCoevaluationIso c ev θ hr).hom.app u
  start_naturality f := (besideCoevaluationIso c ev θ hr).hom.naturality f
  finish w := hl.hom.app w
  finish_naturality h := hl.hom.naturality h

end FusionFieldTheory.Boundary

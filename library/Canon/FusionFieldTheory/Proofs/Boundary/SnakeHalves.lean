/-
A zigzag under the unit from the two halves of a snake, as arrows over two labels.
-/
import Canon.FusionFieldTheory.Proofs.Boundary.SnakeTriangle
import Canon.FusionFieldTheory.Proofs.Extension.TripleReading
import Canon.FusionFieldTheory.Proofs.LaxCoslice.TensorReading

/-!
# The two halves of a snake

The lower half of a snake is an arrow over two labels with components the identity and a square
`β` of the coevaluation; the upper half one with components a square `ε` of the evaluation and the
identity; the middle ends are the images of one 1-morphism over three labels. The zigzag of `β` and
`ε` under the unit is any arrow which, read at the ends, is the composite of their folds.

## Main results

* `FusionFieldTheory.Boundary.besideCell_homMk`, `closedCell_homMk`: the two triangles as tensor
  products of arrows.
* `FusionFieldTheory.Boundary.bracketed_comp_closed_eq`: the zigzag from the halves.
-/

universe u

open CategoryTheory HigherCat CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.BicatCoslice
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Boundary

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} {hC : IsSymmetricMonoidalComplete C}
  {e x y q m t : LabelBicat hC oneLabel} {ue : TensorObj hC e e e} {uz : TensorObj hC e x x}
  {ux : TensorObj hC x e x} {wq : TensorObj hC y x q} {wm : TensorObj hC x y m}
  {wt : TensorObj hC m x t} {wt' : TensorObj hC x q t} {zu : TripleObj hC e e e}
  {zt : TripleObj hC x y x} {c : e ⟶ q} {ev : m ⟶ e} {u w : e ⟶ x} {v : e ⟶ y}
  (hu : TripleObj.Bracketing zu ue ue ue ue) (ht : TripleObj.Bracketing zt wm wt wq wt')
  (hl : TensorObj.tensorAt ue uz ((Functor.const (e ⟶ x)).obj (𝟙 e)) (𝟭 _) ≅ 𝟭 _)
  (hr : TensorObj.tensorAt ue ux (𝟭 (e ⟶ x)) ((Functor.const _).obj (𝟙 e)) ≅ 𝟭 _)

/-- A composite of two images of pairs under a functor, after two cells. -/
private theorem regroup {D A B : Type*} [Category D] [Category A] [Category B] (T : A × B ⥤ D)
    {X Y : D} {x x' x'' : A} {y y' y'' : B} (p : X ⟶ Y) (r : Y ⟶ T.obj (x, y)) (f : x ⟶ x')
    (g : y ⟶ y') (f' : x' ⟶ x'') (g' : y' ⟶ y'') :
    (p ≫ r ≫ T.map (Prod.mkHom f g)) ≫ T.map (Prod.mkHom f' g') =
      p ≫ r ≫ T.map (Prod.mkHom (f ≫ f') (g ≫ g')) := by
  simp [← Functor.map_comp]

/-- The composite of two halves between their readings. -/
private theorem chase {D : Type*} [Category D] {A A₁ B B₁ M P P₁ E E₁ X : D} {R : A ⟶ B}
    {g' : B ⟶ B₁} {aU : A ⟶ A₁} {T₁ : A₁ ⟶ B₁} (hE₁ : R ≫ g' = aU ≫ T₁) {S : P ⟶ E} {g : P ⟶ P₁}
    {T₂ : P₁ ⟶ E₁} {aU' : E ⟶ E₁} (hE₂ : S ≫ aU' = g ≫ T₂) {cL : B ⟶ M} {cH : M ⟶ P}
    {as : B₁ ⟶ P₁} (h₃ : g' ≫ as = cL ≫ cH ≫ g) {χ : A ⟶ E} (hf : (R ≫ cL) ≫ cH ≫ S = χ)
    {l : E₁ ⟶ X} {rr : A₁ ⟶ X} (hχ : χ ≫ aU' ≫ l = aU ≫ rr) :
    aU ≫ T₁ ≫ as ≫ T₂ ≫ l = aU ≫ rr := by
  rw [← reassoc_of% hE₁, reassoc_of% h₃, ← reassoc_of% hE₂, ← hχ, ← hf]
  simp only [Category.assoc]

/-- The triangle of a boundary beside a square of the coevaluation as a tensor product. -/
theorem besideCell_homMk (β : c ⟶ (TensorObj.tensor ue wq).obj (v, w)) (u : e ⟶ x) :
    adjustHom (hr.inv.app u) ≫
        tensorHom ue ux wt' (𝟙 (⟨x, u⟩ : BicatCoslice e))
          (homMk (X := ⟨e, 𝟙 e⟩) (Y := ⟨q, (TensorObj.tensor ue wq).obj (v, w)⟩) c
            ((λ_ c).hom ≫ β)) =
      homMk (X := ⟨x, u⟩)
        (Y := ⟨t, (TensorObj.tensor ue wt').obj (u, (TensorObj.tensor ue wq).obj (v, w))⟩)
        ((TensorObj.tensor ux wt').obj (𝟙 x, c)) (besideCell wt' hr β u) := by
  rw [id_eq_homMk, tensorHom_homMk]
  exact adjustHom_comp_homMk _ _ _

/-- The triangle of a square of the evaluation beside a boundary as a tensor product. -/
theorem closedCell_homMk (ε : (TensorObj.tensor ue wm).obj (u, v) ≫ ev ⟶ 𝟙 e) (w : e ⟶ x) :
    tensorHom ue wt uz
          (homMk (X := ⟨m, (TensorObj.tensor ue wm).obj (u, v)⟩) (Y := ⟨e, 𝟙 e⟩) ev ε)
          (𝟙 (⟨x, w⟩ : BicatCoslice e)) ≫
        adjustHom (f := (TensorObj.tensor ue uz).obj (𝟙 e, w)) (f' := w) (hl.hom.app w) =
      homMk (X := ⟨t, (TensorObj.tensor ue wt).obj ((TensorObj.tensor ue wm).obj (u, v), w)⟩)
        (Y := ⟨x, w⟩) (evBesideSelf wt uz ev) (closedCell wt hl ε w) := by
  rw [id_eq_homMk, tensorHom_homMk]
  exact (homMk_comp_adjustHom _ _ _).trans (congrArg
    (homMk (X := ⟨t, (TensorObj.tensor ue wt).obj ((TensorObj.tensor ue wm).obj (u, v), w)⟩)
      (Y := ⟨x, w⟩) (evBesideSelf wt uz ev)) (Category.assoc _ _ _))

/-- **The composite of the two triangles from the two halves of a snake**: it is any arrow which,
read at the ends, is the composite of the folds of the halves. -/
theorem bracketed_comp_closed_eq {u : e ⟶ x}
    (β : c ⟶ (TensorObj.tensor ue wq).obj (v, u))
    (ε : (TensorObj.tensor ue wm).obj (u, v) ≫ ev ⟶ 𝟙 e)
    {U : ue.pair ⟶ ux.pair} {U' : ue.pair ⟶ uz.pair} {F : zu.triple ⟶ zt.triple}
    (i₁ : (labelHom hC fstLabel ue.fst_eq ux.fst_eq).obj U ≅ u)
    (i₂ : (labelHom hC sndLabel ue.snd_eq ux.snd_eq).obj U ≅ 𝟙 e)
    (i₁' : (labelHom hC fstLabel ue.fst_eq uz.fst_eq).obj U' ⟶ 𝟙 e)
    (i₂' : (labelHom hC sndLabel ue.snd_eq uz.snd_eq).obj U' ⟶ u)
    (jh : (labelHom hC headLabel zu.head_eq zt.head_eq).obj F ⟶ u)
    (jm : (labelHom hC midLabel zu.mid_eq zt.mid_eq).obj F ⟶ v)
    (jl : (labelHom hC lastLabel zu.last_eq zt.last_eq).obj F ⟶ u)
    (r : (⟨ux.pair, U⟩ : BicatCoslice ue.pair) ⟶
      ⟨wt'.pair, (labelHom hC foldLast hu.outerRight ht.outerRight).obj F⟩)
    (s : (⟨wt.pair, (labelHom hC foldHead hu.outerLeft ht.outerLeft).obj F⟩ :
        BicatCoslice ue.pair) ⟶ ⟨uz.pair, U'⟩)
    (hr₁ : labelImage fstLabel ue.fst_eq ux.fst_eq wt'.fst_eq r ≫
        adjustHom ((labelHomComp hC (h := headLabel) (SegalGamma.hom_ext (by decide +revert))
          hu.outerRight ht.outerRight ue.fst_eq wt'.fst_eq zu.head_eq zt.head_eq).hom.app F ≫ jh) =
      adjustHom i₁.hom)
    (hr₂ : labelImage sndLabel ue.snd_eq ux.snd_eq wt'.snd_eq r ≫
        adjustHom ((labelHomComp hC (h := SegalGamma.ofFun ![0, 1, 1])
            (SegalGamma.hom_ext (by decide +revert)) hu.outerRight ht.outerRight ue.snd_eq
            wt'.snd_eq (TripleObj.obj_lastFold hu) (TripleObj.obj_lastFold ht)).hom.app F ≫
          (TensorObj.labelIso ue wq (g := lastPair) (SegalGamma.hom_ext (by decide +revert))
            (SegalGamma.hom_ext (by decide +revert)) (SegalGamma.hom_ext (by decide +revert))
            hu.right ht.right zu.mid_eq zt.mid_eq zu.last_eq zt.last_eq
            (TripleObj.obj_lastFold hu) (TripleObj.obj_lastFold ht)).inv.app F ≫
          (TensorObj.tensor ue wq).map (Prod.mkHom jm jl)) =
      adjustHom i₂.hom ≫ homMk (X := ⟨e, 𝟙 e⟩)
        (Y := ⟨q, (TensorObj.tensor ue wq).obj (v, u)⟩) c ((λ_ c).hom ≫ β))
    (hs₁ : labelImage fstLabel ue.fst_eq wt.fst_eq uz.fst_eq s ≫ adjustHom i₁' =
      adjustHom ((labelHomComp hC (h := SegalGamma.ofFun ![1, 1, 0])
            (SegalGamma.hom_ext (by decide +revert)) hu.outerLeft ht.outerLeft ue.fst_eq
            wt.fst_eq (TripleObj.obj_headFold hu) (TripleObj.obj_headFold ht)).hom.app F ≫
          (TensorObj.labelIso ue wm (g := headPair) (SegalGamma.hom_ext (by decide +revert))
            (SegalGamma.hom_ext (by decide +revert)) (SegalGamma.hom_ext (by decide +revert))
            hu.left ht.left zu.head_eq zt.head_eq zu.mid_eq zt.mid_eq
            (TripleObj.obj_headFold hu) (TripleObj.obj_headFold ht)).inv.app F ≫
          (TensorObj.tensor ue wm).map (Prod.mkHom jh jm)) ≫
        homMk (Y := ⟨e, 𝟙 e⟩) ev ε)
    (hs₂ : labelImage sndLabel ue.snd_eq wt.snd_eq uz.snd_eq s ≫ adjustHom i₂' =
      adjustHom ((labelHomComp hC (h := lastLabel) (SegalGamma.hom_ext (by decide +revert))
          hu.outerLeft ht.outerLeft ue.snd_eq wt.snd_eq zu.last_eq zt.last_eq).hom.app F ≫ jl))
    (Z : (⟨x, (labelHom hC gammaFold ue.fold_eq ux.fold_eq).obj U⟩ : BicatCoslice e) ⟶
      ⟨x, (labelHom hC gammaFold ue.fold_eq uz.fold_eq).obj U'⟩)
    (hfold : (labelImage gammaFold ue.fold_eq ux.fold_eq wt'.fold_eq r ≫
        adjustHom ((labelHomComp hC (h := foldThree) (SegalGamma.hom_ext (by decide +revert))
          hu.outerRight ht.outerRight ue.fold_eq wt'.fold_eq (TripleObj.obj_foldThree hu)
          (TripleObj.obj_foldThree ht)).hom.app F)) ≫
        adjustHom ((labelHomComp hC (h := foldThree) (SegalGamma.hom_ext (by decide +revert))
          hu.outerLeft ht.outerLeft ue.fold_eq wt.fold_eq (TripleObj.obj_foldThree hu)
          (TripleObj.obj_foldThree ht)).inv.app F) ≫
          labelImage gammaFold ue.fold_eq wt.fold_eq uz.fold_eq s = Z)
    (W : (⟨x, u⟩ : BicatCoslice e) ⟶ ⟨x, u⟩)
    (hZ : Z ≫ adjustHom (foldReading ue uz U' i₁' i₂') ≫
        adjustHom (f := (TensorObj.tensor ue uz).obj (𝟙 e, u)) (f' := u) (hl.hom.app u) =
      adjustHom (foldReading ue ux U i₁.hom i₂.hom) ≫
        adjustHom (f := (TensorObj.tensor ue ux).obj (u, 𝟙 e)) (f' := u) (hr.hom.app u) ≫ W) :
    homMk (X := ⟨x, u⟩)
          (Y := ⟨t, (TensorObj.tensor ue wt).obj ((TensorObj.tensor ue wm).obj (u, v), u)⟩)
          ((TensorObj.tensor ux wt').obj (𝟙 x, c)) (bracketedCell hu ht hr β u) ≫
        homMk (Y := ⟨x, u⟩) (evBesideSelf wt uz ev) (closedCell wt hl ε u) =
      W := by
  have E₁ := labelImage_fold_reading ue ux wt' r
    (hr₁.trans (Category.comp_id _).symm) hr₂
  have E₂ := labelImage_fold_reading ue wt uz s hs₁
    (hs₂.trans (Category.comp_id _).symm)
  have h := Extension.leftReading_eq hu ht F jh jm jl
  rw [Extension.labelIso_inv_app ue wt, Extension.labelIso_inv_app ue wt'] at h
  have E₃ := ((regroup (TensorObj.tensor ue wt) _ _ _ _ _ _).symm.trans h).trans
    ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (regroup (TensorObj.tensor ue wt') _ _ _ _ _ _)))
  have hread : IsIso (foldReading ue ux U i₁.hom i₂.hom) := by
    exact ((TensorObj.pairIso ue ux).app U).symm.trans
      ((TensorObj.tensor ue ux).mapIso (Iso.prod i₁ i₂)) |>.isIso_hom
  have : IsIso (adjustHom (foldReading ue ux U i₁.hom i₂.hom)) :=
    ⟨⟨adjustHom (inv (foldReading ue ux U i₁.hom i₂.hom)),
      (adjustHom_comp _ _).trans ((congrArg adjustHom (IsIso.hom_inv_id _)).trans (adjustHom_id _)),
      (adjustHom_comp _ _).trans ((congrArg adjustHom (IsIso.inv_hom_id _)).trans
        (adjustHom_id _))⟩⟩
  have key := (cancel_epi (adjustHom (foldReading ue ux U i₁.hom i₂.hom))).1
    (chase (D := BicatCoslice e) E₁ E₂
      (as := adjustHom ((TripleObj.assocIso hu ht).inv.app (u, (v, u))))
      (((adjustHom_comp _ _).trans (congrArg adjustHom
          ((Iso.inv_comp_eq (Iso.app _ F)).1
            (E₃.trans (Category.assoc _ _ _)).symm))).trans
        ((adjustHom_comp _ _).symm.trans (congrArg (_ ≫ ·) (adjustHom_comp _ _).symm)))
      hfold (l := adjustHom (f := (TensorObj.tensor ue uz).obj (𝟙 e, u)) (f' := u) (hl.hom.app u))
      (rr := adjustHom (f := (TensorObj.tensor ue ux).obj (u, 𝟙 e)) (f' := u) (hr.hom.app u) ≫ W)
      hZ)
  refine (congrArg₂ (· ≫ ·)
    (((congrArg (· ≫ adjustHom ((TripleObj.assocIso hu ht).inv.app (u, (v, u))))
        (besideCell_homMk hr β u)).trans (homMk_comp_adjustHom _ _ _)).symm)
    (closedCell_homMk hl ε u).symm).trans ?_
  refine ((Category.assoc _ _ _).trans (Category.assoc _ _ _)).trans
    ((congrArg (_ ≫ ·) key).trans ?_)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ W) ((adjustHom_comp _ _).trans
    ((congrArg adjustHom (hr.inv_hom_id_app u)).trans (adjustHom_id _)))).trans
        (Category.id_comp _))

end FusionFieldTheory.Boundary

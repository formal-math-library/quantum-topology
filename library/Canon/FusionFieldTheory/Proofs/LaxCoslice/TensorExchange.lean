import Canon.FusionFieldTheory.Proofs.Boundary.TensorTranslations
import Canon.FusionFieldTheory.Proofs.LaxCoslice.TensorAssociativity

/-!
# The exchange of objects under the units

The exchange in the monoidal category of objects under the units is, along the comparisons of
tensor products, the exchange of the factors of tensor products of 1-morphisms.

## Main results

* `FusionFieldTheory.UnderUnits.unitTensor_swap`: the pair of units is fixed by the exchange.
* `FusionFieldTheory.UnderUnits.braidIso_comp_tensorIso`: **the exchange.**
* `FusionFieldTheory.UnderUnits.braidIso_comp_tensorIso_exchange`: at two orders of one pair.
-/

universe u

open CategoryTheory HigherCat CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.UnderUnits

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} {hC : IsSymmetricMonoidalComplete C}
  {U : ∀ m : SegalGamma, LabelBicat hC m}
  (hU : ∀ {m m' : SegalGamma} (g : m ⟶ m'), (labelMap hC g).obj (U m) = U m')

/-- The pair of units is fixed by the exchange. -/
theorem unitTensor_swap : (unitTensor hU).swap = unitTensor hU :=
  Boundary.swap_eq_self _ (U noLabel) (hU _)

variable {a b c : LabelBicat hC oneLabel}

/-- The cell of the exchange at the components of a pair. -/
private theorem swapIso_app_pair (w : TensorObj hC a b c) (F : U twoLabel ⟶ w.pair)
    {f : U oneLabel ⟶ a} {g : U oneLabel ⟶ b}
    (κ : (TensorObj.pairFun (unitTensor hU) w).obj F ≅ (f, g)) :
    (TensorObj.tensor (unitTensor hU) w).map κ.hom ≫
        (TensorObj.swapIso (unitTensor hU) w).hom.app (f, g) =
      ((TensorObj.pairIso (unitTensor hU) w).hom.app F ≫
        (TensorObj.labelIso (unitTensor hU).swap w.swap (g := TensorObj.swapLabel) (g₀ := sndLabel)
          (g₁ := fstLabel) (h := gammaFold) (SegalGamma.hom_ext (by decide +revert))
          (SegalGamma.hom_ext (by decide +revert)) (SegalGamma.hom_ext (by decide +revert))
          rfl rfl (unitTensor hU).snd_eq w.snd_eq (unitTensor hU).fst_eq w.fst_eq
          (unitTensor hU).fold_eq w.fold_eq).inv.app F) ≫
        (TensorObj.tensor (unitTensor hU).swap w.swap).map
          (Prod.mkHom ((CategoryTheory.Prod.snd _ _).map κ.hom)
            ((CategoryTheory.Prod.fst _ _).map κ.hom)) := by
  refine ((TensorObj.swapIso (unitTensor hU) w).hom.naturality κ.hom).trans ?_
  refine congrArg (· ≫ _) ?_
  exact congrArg (fun t ↦ NatTrans.app t F) (((Functor.whiskeringLeft _ _ _).obj
    (TensorObj.pairFun (unitTensor hU) w)).map_preimage _)

open MonoidalCategory in
/-- **The exchange** of objects under the units is the exchange of the tensor product. -/
theorem braidIso_comp_tensorIso (w : TensorObj hC a b c) (f : U oneLabel ⟶ a)
    (g : U oneLabel ⟶ b) :
    ((segalDiagram hU).braidIso (⟨a, f⟩ : BicatCoslice (U oneLabel))
          (⟨b, g⟩ : BicatCoslice (U oneLabel))).hom ≫
        (tensorIso hU w.swap g f).hom =
      (tensorIso hU w f g).hom ≫
        (BicatCoslice.cellIso ((TensorObj.swapIso (unitTensor hU) w).app (f, g) ≪≫
          eqToIso (congrArg (fun v : TensorObj hC (U oneLabel) (U oneLabel) (U oneLabel) ↦
            (TensorObj.tensor v w.swap).obj (g, f)) (unitTensor_swap hU)))).hom := by
  let F : U twoLabel ⟶ w.pair :=
    (TensorObj.pairFun (unitTensor hU) w).asEquivalence.inverse.obj (f, g)
  let κ : (TensorObj.pairFun (unitTensor hU) w).obj F ≅ (f, g) :=
    (TensorObj.pairFun (unitTensor hU) w).asEquivalence.counitIso.app (f, g)
  let κ₀ : (labelHom hC fstLabel (hU fstLabel) w.fst_eq).obj F ≅ f :=
    (CategoryTheory.Prod.fst _ _).mapIso κ
  let κ₁ : (labelHom hC sndLabel (hU sndLabel) w.snd_eq).obj F ≅ g :=
    (CategoryTheory.Prod.snd _ _).mapIso κ
  let s : @HigherCat.GammaSplit 2 (SegalGamma.segalMorphism 2 1) (SegalGamma.segalMorphism 2 0)
      gammaFold := ⟨TensorObj.swapLabel, SegalGamma.hom_ext (by decide +revert),
        SegalGamma.hom_ext (by decide +revert), SegalGamma.hom_ext (by decide +revert)⟩
  let κf : (labelHom hC gammaFold (hU gammaFold) w.fold_eq).obj F ≅
      (TensorObj.tensor (unitTensor hU) w).obj (f, g) :=
    ((TensorObj.pairIso (unitTensor hU) w).app F).symm ≪≫
      (TensorObj.tensor (unitTensor hU) w).mapIso κ
  have e₁ : (segalDiagram hU).fold (W := (⟨w.pair, F⟩ : BicatCoslice (U twoLabel)))
      SegalDiagram.split₂ (readingIso hU fstLabel w.fst_eq κ₀).hom
        (readingIso hU sndLabel w.snd_eq κ₁).hom =
      (tensorIso hU w f g).hom ≫ (readingIso hU gammaFold w.fold_eq κf).hom := by
    have hJ : (eqToHom (push_obj_mk hU gammaFold w.fold_eq F) ≫
          (BicatCoslice.cellIso κf).hom) ≫ (readingIso hU gammaFold w.fold_eq κf).hom = 𝟙 _ :=
      (readingIso hU gammaFold w.fold_eq κf).inv_hom_id
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) hJ).trans (Category.comp_id _)))).symm
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (SegalSnake.fold_split₂_id (segalDiagram hU) _))
    exact ((congrArg₂ ((segalDiagram hU).fold SegalDiagram.split₂) (Category.comp_id _)
      (Category.comp_id _)).symm.trans ((segalDiagram hU).map_comp_fold _ _ _ _ _).symm)
  have e₂ := fold_readingIso hU (k := 2) s w.swap rfl w.snd_eq w.fst_eq w.fold_eq F κ₁ κ₀
  have hb := (segalDiagram hU).braidIso_fold SegalDiagram.split₂ s
      (W := (⟨w.pair, F⟩ : BicatCoslice (U twoLabel)))
    (readingIso hU _ w.fst_eq κ₀).hom (readingIso hU _ w.snd_eq κ₁).hom
  rw [e₁, e₂] at hb
  refine (cancel_mono (readingIso hU gammaFold w.fold_eq
    (((TensorObj.labelIso (unitTensor hU) w.swap s.fst_eq s.snd_eq s.fold_eq (hU s.map) rfl
        (hU _) w.snd_eq (hU _) w.fst_eq (hU gammaFold) w.fold_eq).app F).symm ≪≫
      (TensorObj.tensor (unitTensor hU) w.swap).mapIso (Iso.prod κ₁ κ₀))).hom).1 ?_
  refine (Category.assoc _ _ _).trans (hb.trans
    (Eq.trans ?_ (Category.assoc _ _ _).symm))
  refine congrArg ((tensorIso hU w f g).hom ≫ ·) ?_
  have cast : ∀ (ue : TensorObj hC (U oneLabel) (U oneLabel) (U oneLabel))
      (h : ue = unitTensor hU) (hp : (labelMap hC TensorObj.swapLabel).obj (U twoLabel) = ue.pair),
      (TensorObj.labelIso ue w.swap s.fst_eq s.snd_eq s.fold_eq hp rfl (hU _) w.snd_eq (hU _)
          w.fst_eq (hU gammaFold) w.fold_eq).inv.app F ≫
        (TensorObj.tensor ue w.swap).map (Prod.mkHom κ₁.hom κ₀.hom) ≫
          eqToHom (congrArg (fun v : TensorObj hC (U oneLabel) (U oneLabel) (U oneLabel) ↦
            (TensorObj.tensor v w.swap).obj (g, f)) h) =
      (TensorObj.labelIso (unitTensor hU) w.swap s.fst_eq s.snd_eq s.fold_eq (hU s.map) rfl
          (hU _) w.snd_eq (hU _) w.fst_eq (hU gammaFold) w.fold_eq).inv.app F ≫
        (TensorObj.tensor (unitTensor hU) w.swap).map (Prod.mkHom κ₁.hom κ₀.hom) := by
    rintro ue rfl hp
    simp
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine congrArg (· ≫ _) ?_
  refine Eq.trans ?_ (congrArg Iso.hom (BicatCoslice.cellIso_trans _ _))
  refine congrArg (fun i ↦ (BicatCoslice.cellIso i).hom) (Iso.ext ?_)
  have hs := swapIso_app_pair hU w F κ
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, 
    Functor.mapIso_inv, Iso.app_hom, eqToIso.hom, Category.assoc]
  refine (cancel_epi ((TensorObj.tensor (unitTensor hU) w).map κ.hom)).1 ?_
  refine ((TensorObj.tensor (unitTensor hU) w).mapIso κ).hom_inv_id_assoc _ |>.trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine Eq.trans ?_ (congrArg (· ≫ _) hs.symm)
  simp only [Category.assoc]
  refine Eq.trans (Category.comp_id _).symm (congrArg (_ ≫ ·) ?_)
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _)))
  refine Eq.trans ?_ (congrArg (· ≫ _) (cast (unitTensor hU).swap (unitTensor_swap hU) rfl).symm)
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (Iso.hom_inv_id_assoc
    ((TensorObj.tensor (unitTensor hU) w.swap).mapIso (Iso.prod κ₁ κ₀)) _).symm)
  exact (Iso.inv_hom_id_app _ _).symm

/-- The exchange, at two orders of one pair. -/
theorem braidIso_comp_tensorIso_exchange {wq : TensorObj hC a b c} {wm : TensorObj hC b a c}
    (hwm : wm.swap = wq) (v : U oneLabel ⟶ a) (u : U oneLabel ⟶ b) :
    ((segalDiagram hU).braidIso (⟨a, v⟩ : BicatCoslice (U oneLabel))
          (⟨b, u⟩ : BicatCoslice (U oneLabel))).hom ≫ (tensorIso hU wm u v).hom =
      (tensorIso hU wq v u).hom ≫
        (BicatCoslice.cellIso
          ((Boundary.exchangeIso (unitTensor_swap hU) hwm).app (v, u))).hom := by
  obtain rfl : wq.swap = wm := by rw [← hwm, Boundary.swap_swap]
  refine (braidIso_comp_tensorIso hU wq v u).trans (congrArg (_ ≫ ·) ?_)
  refine congrArg (fun i ↦ (BicatCoslice.cellIso i).hom) (Iso.ext ?_)
  simp [Boundary.exchangeIso, eqToHom_app]

end FusionFieldTheory.UnderUnits

import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.DualityTransport

/-!
# Lifting cells along a bending beside an identity

If bending before a 1-morphism `h` beside an object is an equivalence, every cell into the fold of
a 1-morphism of pairs with identity first component, followed by `h`, is up to an isomorphism the
fold of a cell of pairs with invertible first component.

## Main results

* `FusionFieldTheory.exists_bend_lift`
* `FusionFieldTheory.isEquivalence_bendBefore_evaluation`: the bendings to which it applies.
-/

universe u

open CategoryTheory HigherCat
open CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} {hC : IsSymmetricMonoidalComplete C}
  {x v z t t' q : LabelBicat hC oneLabel}

/-- Bending before `h` lifts cells to cells of pairs with invertible first component. -/
theorem exists_bend_lift (wS : TensorObj hC x v t) (wL : TensorObj hC x z t') (h : t' ⟶ q)
    [(TensorObj.bendBefore wS.swap wL.swap h).IsEquivalence] {g₀ : wS.pair ⟶ wL.pair}
    (i₀ : (labelHom hC fstLabel wS.fst_eq wL.fst_eq).obj g₀ ≅ 𝟙 x) {s : t ⟶ q}
    (δ : s ⟶ (labelHom hC gammaFold wS.fold_eq wL.fold_eq).obj g₀ ≫ h) :
    ∃ (g : wS.pair ⟶ wL.pair) (θ : g ⟶ g₀)
      (i : s ≅ (labelHom hC gammaFold wS.fold_eq wL.fold_eq).obj g ≫ h),
      IsIso ((labelHom hC fstLabel wS.fst_eq wL.fst_eq).map θ) ∧
        δ = i.hom ≫ (labelHom hC gammaFold wS.fold_eq wL.fold_eq).map θ ▷ h := by
  let E := TensorObj.pairFun wS wL
  let F := labelHom hC gammaFold wS.fold_eq wL.fold_eq
  let W : (v ⟶ z) ⥤ (x ⟶ x) × (v ⟶ z) := ((Functor.const _).obj (𝟙 x)).prod' (𝟭 _)
  let Ψ : (v ⟶ z) ⥤ (wS.pair ⟶ wL.pair) := W ⋙ E.inv
  let Ω : (v ⟶ z) ⥤ (t ⟶ q) := (Ψ ⋙ F) ⋙ (Bicategory.postcomposing t t' q).obj h
  let K {a b : LabelBicat hC oneLabel} (f : a ⟶ b) := (Functor.const (v ⟶ z)).obj f
  let eΩ : Ω ≅ TensorObj.bendBefore wS.swap wL.swap h :=
    (Bicategory.composeConstRight (TensorObj.tensorAt wS wL (K (𝟙 x)) (𝟭 _)) h).symm ≪≫
      Bicategory.composeCongr (TensorObj.tensorSwap wS wL (K (𝟙 x)) (𝟭 _)) (Iso.refl _)
  have : Ω.IsEquivalence := Functor.isEquivalence_of_iso eΩ.symm
  let h₀ := (labelHom hC sndLabel wS.snd_eq wL.snd_eq).obj g₀
  let k : Ψ.obj h₀ ≅ g₀ :=
    E.inv.mapIso (Iso.prod i₀ (Iso.refl h₀)).symm ≪≫ (E.asEquivalence.unitIso.app g₀).symm
  let i₁ : Ω.obj (Ω.objPreimage s) ≅ s := Ω.objObjPreimageIso s
  let η := Ω.preimage (X := Ω.objPreimage s) (Y := h₀) (i₁.hom ≫ δ ≫ (F.mapIso k).inv ▷ h)
  refine ⟨Ψ.obj (Ω.objPreimage s), Ψ.map η ≫ k.hom, i₁.symm, ?_, ?_⟩
  · have h₁ : IsIso ((E.map (Ψ.map η)).1) := by
      show IsIso (E.map (E.inv.map (W.map η))).1
      rw [Functor.fun_inv_map]
      have hc := fun X : (x ⟶ x) × (v ⟶ z) ↦ ((isIso_prod_iff _ _).1
        (show IsIso (E.asEquivalence.counit.app X) from inferInstance)).1
      have hc' := fun X : (x ⟶ x) × (v ⟶ z) ↦ ((isIso_prod_iff _ _).1
        (show IsIso (E.asEquivalence.counitInv.app X) from inferInstance)).1
      have hW : IsIso (W.map η).1 := inferInstanceAs (IsIso (𝟙 (𝟙 x)))
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ (hc _)
        (@IsIso.comp_isIso _ _ _ _ _ _ _ hW (hc' _))
    rw [Functor.map_comp]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ h₁ inferInstance
  · refine ((Iso.inv_comp_eq i₁).2 ?_).symm
    have hη : F.map (Ψ.map η) ▷ h = i₁.hom ≫ δ ≫ (F.mapIso k).inv ▷ h := Ω.map_preimage _
    show F.map (Ψ.map η ≫ k.hom) ▷ h = _
    rw [Functor.map_comp, Bicategory.comp_whiskerRight, hη]
    refine (Category.assoc _ _ _).trans (congrArg (i₁.hom ≫ ·) ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (δ ≫ ·) ?_).trans (Category.comp_id _))
    exact ((Bicategory.comp_whiskerRight _ _ _).symm.trans
      (congrArg (· ▷ h) ((F.mapIso k).inv_hom_id))).trans (Bicategory.id_whiskerRight _ _)

/-- An evaluation followed by an invertible 1-morphism is one. -/
theorem isEvaluation_comp {y m u u' : LabelBicat hC oneLabel} {w : TensorObj hC y x m}
    {ev : m ⟶ u} (hev : IsEvaluation w ev) {v : u ⟶ u'} (hv : IsInvertible v) :
    IsEvaluation w (ev ≫ v) := by
  obtain ⟨v', ⟨k₁⟩, ⟨k₂⟩⟩ := hv
  exact hev.of_iso w (isInvertible_id _) (isInvertible_id _) (j := v')
    ⟨v, ⟨k₂.symm⟩, ⟨k₁.symm⟩⟩
    ((Bicategory.rightUnitor ev).symm ≪≫ Bicategory.whiskerLeftIso ev k₁ ≪≫
      (Bicategory.associator _ _ _).symm ≪≫ (Bicategory.leftUnitor _).symm ≪≫
      Bicategory.whiskerRightIso (TensorObj.idIso w).symm _)

/-- Three labels in the reverse order. -/
abbrev revThree : threeLabel ⟶ threeLabel := SegalGamma.ofFun ![3, 2, 1]

/-- Images of images of an object along equal maps of labels are equal. -/
theorem labelMap_obj_eq {a b c k : SegalGamma} {g : k ⟶ a} {g' : a ⟶ c} {h : k ⟶ b}
    {h' : b ⟶ c} (e : g ≫ g' = h ≫ h') (p : LabelBicat hC k) :
    (labelMap hC g').obj ((labelMap hC g).obj p) = (labelMap hC h').obj ((labelMap hC h).obj p) :=
  (labelMap_obj_comp hC e _).symm.trans (labelMap_obj_comp hC rfl _)

/-- An evaluation of the first two of three objects, beside an invertible 1-morphism of the last,
bends by an equivalence. -/
theorem isEquivalence_bendBefore_evaluation (p : LabelBicat hC threeLabel)
    {y m c u o : LabelBicat hC oneLabel} (wP : TensorObj hC x y m)
    (hP : wP.pair = (labelMap hC headPair).obj p) (wF : TensorObj hC m c t')
    (hF : wF.pair = (labelMap hC foldHead).obj p) (wL : TensorObj hC x z t')
    (hL : wL.pair = (labelMap hC foldLast).obj p) (wR : TensorObj hC u o o)
    (wS : TensorObj hC x v t) {ev : m ⟶ u} (hev : IsEvaluation wP.swap ev) {jb : c ⟶ o}
    (hjb : IsInvertible jb) {n : wF.pair ⟶ wR.pair}
    (i₀ : (labelHom hC fstLabel wF.fst_eq wR.fst_eq).obj n ≅ ev)
    (i₁ : (labelHom hC sndLabel wF.snd_eq wR.snd_eq).obj n ≅ jb) :
    (TensorObj.bendBefore wS.swap wL.swap
      ((labelHom hC gammaFold wF.fold_eq wR.fold_eq).obj n)).IsEquivalence := by
  let pB : TensorObj hC c y z :=
    ⟨(labelMap hC TensorObj.swapLabel).obj ((labelMap hC lastPair).obj p),
      ((labelMap_obj_comp hC (h := sndLabel) (SegalGamma.hom_ext (by decide)) _).symm.trans
        (labelMap_obj_eq (h := foldHead) (h' := sndLabel) (SegalGamma.hom_ext (by decide))
          p)).trans (hF ▸ wF.snd_eq),
      ((labelMap_obj_comp hC (h := fstLabel) (SegalGamma.hom_ext (by decide)) _).symm.trans
        (labelMap_obj_eq (h := headPair) (h' := sndLabel) (SegalGamma.hom_ext (by decide))
          p)).trans (hP ▸ wP.snd_eq),
      ((labelMap_obj_comp hC (h := gammaFold) (SegalGamma.hom_ext (by decide)) _).symm.trans
        (labelMap_obj_eq (h := foldLast) (h' := sndLabel) (SegalGamma.hom_ext (by decide))
          p)).trans (hL ▸ wL.snd_eq)⟩
  let ρ : TripleObj hC c y x :=
    ⟨(labelMap hC revThree).obj p,
      (labelMap_obj_eq (h := foldHead) (h' := sndLabel) (SegalGamma.hom_ext (by decide)) p).trans
        (hF ▸ wF.snd_eq),
      (labelMap_obj_eq (h := headPair) (h' := sndLabel) (SegalGamma.hom_ext (by decide)) p).trans
        (hP ▸ wP.snd_eq),
      (labelMap_obj_eq (h := headPair) (h' := fstLabel) (SegalGamma.hom_ext (by decide)) p).trans
        (hP ▸ wP.fst_eq)⟩
  have hz : TripleObj.Bracketing ρ pB wL.swap wP.swap wF.swap :=
    ⟨labelMap_obj_eq (SegalGamma.hom_ext (by decide)) p,
      (labelMap_obj_eq (SegalGamma.hom_ext (by decide)) p).trans
        (congrArg (labelMap hC TensorObj.swapLabel).obj hL.symm),
      (labelMap_obj_eq (SegalGamma.hom_ext (by decide)) p).trans
        (congrArg (labelMap hC TensorObj.swapLabel).obj hP.symm),
      (labelMap_obj_eq (SegalGamma.hom_ext (by decide)) p).trans
        (congrArg (labelMap hC TensorObj.swapLabel).obj hF.symm)⟩
  exact hev.isEquivalence_bendBefore wS.swap wL.swap hz (pbo := wR.swap) hjb
    (((TensorObj.pairIso wF wR).app n).symm ≪≫
      (TensorObj.tensor wF wR).mapIso (Iso.prod i₀ i₁) ≪≫
      (TensorObj.swapIso wF wR).app (ev, jb))

/-- The same, with the first bracketing and the target given by their named images. -/
theorem isEquivalence_bendBefore_evaluation_images (p : LabelBicat hC threeLabel)
    {y m c u o : LabelBicat hC oneLabel} (wP : TensorObj hC x y m)
    (hP : wP.pair = (labelMap hC headPair).obj p) {F R : LabelBicat hC twoLabel}
    (hF : F = (labelMap hC foldHead).obj p) (e₀ : (labelMap hC fstLabel).obj F = m)
    (e₁ : (labelMap hC sndLabel).obj F = c) (e₂ : (labelMap hC gammaFold).obj F = t')
    (r₀ : (labelMap hC fstLabel).obj R = u) (r₁ : (labelMap hC sndLabel).obj R = o)
    (r₂ : (labelMap hC gammaFold).obj R = o) (wL : TensorObj hC x z t')
    (hL : wL.pair = (labelMap hC foldLast).obj p) (wS : TensorObj hC x v t) {ev : m ⟶ u}
    (hev : IsEvaluation wP.swap ev) {jb : c ⟶ o} (hjb : IsInvertible jb) {n : F ⟶ R}
    (i₀ : (labelHom hC fstLabel e₀ r₀).obj n ≅ ev) (i₁ : (labelHom hC sndLabel e₁ r₁).obj n ≅ jb) :
    (TensorObj.bendBefore wS.swap wL.swap
      ((labelHom hC gammaFold e₂ r₂).obj n)).IsEquivalence :=
  isEquivalence_bendBefore_evaluation p wP hP ⟨F, e₀, e₁, e₂⟩ hF wL hL ⟨R, r₀, r₁, r₂⟩ wS hev hjb
    i₀ i₁

end FusionFieldTheory

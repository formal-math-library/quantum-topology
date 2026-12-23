import Canon.FusionFieldTheory.Proofs.Extension.ElbowPairing
import Canon.FusionFieldTheory.Proofs.Extension.TripleReading

/-!
# The associator of objects under the units

Folding the components of an object under the units is the comparison of their tensor product,
followed by the reading of the fold.  So the associator of the monoidal category of objects under
the units is, along the comparisons of tensor products, the associator of the tensor product of
1-morphisms.

## Main results

* `FusionFieldTheory.UnderUnits.fold_readingIso`: folding two readings.
* `FusionFieldTheory.UnderUnits.tensorIso_assoc`: **the associator.**
-/

universe u

open CategoryTheory HigherCat CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory

namespace BicatCoslice

variable {B : Type*} [Bicategory B] {o x : B} {f f' f'' : o ⟶ x}

/-- Composite cells give composite isomorphisms. -/
theorem cellIso_trans (i : f ≅ f') (j : f' ≅ f'') :
    cellIso (i ≪≫ j) = cellIso i ≪≫ cellIso j :=
  Iso.ext ((cellIso_hom_comp i (𝟙 x) ((ρ_ f').hom ≫ j.hom)).trans
    (congrArg (homMk (X := (⟨x, f⟩ : BicatCoslice o)) (Y := ⟨x, f''⟩) (𝟙 x)) (by simp))).symm

end BicatCoslice

namespace UnderUnits

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} {hC : IsSymmetricMonoidalComplete C}
  {U : ∀ m : SegalGamma, LabelBicat hC m}
  (hU : ∀ {m m' : SegalGamma} (g : m ⟶ m'), (labelMap hC g).obj (U m) = U m')

/-- The image of an object read at a 1-morphism isomorphic to that of the image. -/
def readingIso {k k' : SegalGamma} (g : k ⟶ k') {x : LabelBicat hC k} {a : LabelBicat hC k'}
    (hx : (labelMap hC g).obj x = a) {F : U k ⟶ x} {f : U k' ⟶ a}
    (κ : (labelHom hC g (hU g) hx).obj F ≅ f) :
    (⟨a, f⟩ : BicatCoslice (U k')) ≅ (push hU g).obj ⟨x, F⟩ :=
  BicatCoslice.cellIso κ.symm ≪≫ eqToIso (push_obj_mk hU g hx F).symm

/-- A reading along a composite, followed by the comparison of composites. -/
theorem readingIso_comp {k k' k'' : SegalGamma} {g : k ⟶ k'} {g' : k' ⟶ k''} {h : k ⟶ k''}
    (e : g ≫ g' = h) {x : LabelBicat hC k} {p : LabelBicat hC k'} {a : LabelBicat hC k''}
    (hx : (labelMap hC g).obj x = p) (hp : (labelMap hC g').obj p = a)
    (hxh : (labelMap hC h).obj x = a) (F : U k ⟶ x) {f : U k'' ⟶ a}
    (κ : (labelHom hC h (hU h) hxh).obj F ≅ f) :
    (readingIso hU h hxh κ).hom ≫ eqToHom (push_obj_push hU e _).symm =
      (readingIso hU g' hp
          ((labelHomComp hC e (hU g) hx (hU g') hp (hU h) hxh).app F ≪≫ κ)).hom ≫
        eqToHom (congrArg (push hU g').obj (push_obj_mk hU g hx F).symm) := by
  have e' : ∀ {K K' : (U k ⟶ x) ⥤ (U k'' ⟶ a)} (hK : K = K') (κ : K'.obj F ≅ f),
      BicatCoslice.cellIso ((eqToIso hK).app F ≪≫ κ).symm =
        BicatCoslice.cellIso κ.symm ≪≫
          eqToIso (congrArg (fun K : (U k ⟶ x) ⥤ (U k'' ⟶ a) ↦
            (⟨a, K.obj F⟩ : BicatCoslice (U k''))) hK.symm) := by
    intro K K' hK κ
    subst hK
    rw [eqToIso_refl, show (Iso.refl K).app F = Iso.refl _ from rfl, Iso.refl_trans, eqToIso_refl,
      Iso.trans_refl]
  simp only [readingIso, labelHomComp, e', Iso.trans_hom, eqToIso.hom, Category.assoc,
    eqToHom_trans]

/-- Folding at an image, the comparisons as equalities of objects. -/
theorem fold_comp_eqToHom {P : SegalGamma ⥤ Cat} (hP : SegalDiagram P) {k m : ℕ}
    {a b c : @Quiver.Hom SegalGamma _ m (1 : ℕ)} (s : GammaSplit a b c)
    (h : @Quiver.Hom SegalGamma _ k m) {a' b' c' : @Quiver.Hom SegalGamma _ k (1 : ℕ)}
    (ha : h ≫ a = a') (hb : h ≫ b = b') (hc : h ≫ c = c') (t : GammaSplit a' b' c')
    {W : gammaLevel P k} {x y : gammaLevel P 1} (ix : x ⟶ (gammaPr P a').obj W)
    (iy : y ⟶ (gammaPr P b').obj W)
    (ea : (gammaPr P a').obj W = (gammaPr P a).obj ((gammaPr P h).obj W))
    (eb : (gammaPr P b').obj W = (gammaPr P b).obj ((gammaPr P h).obj W))
    (ec : (gammaPr P c').obj W = (gammaPr P c).obj ((gammaPr P h).obj W)) :
    hP.fold t ix iy ≫ eqToHom ec = hP.fold s (ix ≫ eqToHom ea) (iy ≫ eqToHom eb) := by
  simpa [SegalDiagram.cmp] using hP.fold_comp s h ha hb hc t ix iy

/-- **Folding two readings.** -/
theorem fold_readingIso {k : ℕ} {g₀ g₁ h : @Quiver.Hom SegalGamma _ k (1 : ℕ)}
    (s : GammaSplit g₀ g₁ h) {x : LabelBicat hC (k : SegalGamma)} {a b c : LabelBicat hC oneLabel}
    (w : TensorObj hC a b c) (hx : (labelMap hC s.map).obj x = w.pair)
    (hx₀ : (labelMap hC g₀).obj x = a) (hx₁ : (labelMap hC g₁).obj x = b)
    (hxh : (labelMap hC h).obj x = c) (F : U (k : SegalGamma) ⟶ x) {f : U oneLabel ⟶ a}
    {f' : U oneLabel ⟶ b} (κ₀ : (labelHom hC g₀ (hU g₀) hx₀).obj F ≅ f)
    (κ₁ : (labelHom hC g₁ (hU g₁) hx₁).obj F ≅ f') :
    (segalDiagram hU).fold (W := (⟨x, F⟩ : BicatCoslice (U (k : SegalGamma)))) s
        (readingIso hU g₀ hx₀ κ₀).hom (readingIso hU g₁ hx₁ κ₁).hom =
      (tensorIso hU w f f').hom ≫
        (readingIso hU h hxh (((TensorObj.labelIso (unitTensor hU) w s.fst_eq s.snd_eq s.fold_eq
            (hU s.map) hx (hU g₀) hx₀ (hU g₁) hx₁ (hU h) hxh).app F).symm ≪≫
          (TensorObj.tensor (unitTensor hU) w).mapIso (Iso.prod κ₀ κ₁))).hom := by
  let hP := segalDiagram hU
  let G := (labelHom hC s.map (hU s.map) hx).obj F
  let μ₀ := (labelHomComp hC s.fst_eq (hU s.map) hx (hU fstLabel) w.fst_eq (hU g₀) hx₀).app F ≪≫ κ₀
  let μ₁ := (labelHomComp hC s.snd_eq (hU s.map) hx (hU sndLabel) w.snd_eq (hU g₁) hx₁).app F ≪≫ κ₁
  let κ : (TensorObj.pairFun (unitTensor hU) w).obj G ≅ (f, f') := Iso.prod μ₀ μ₁
  let κh : (labelHom hC h (hU h) hxh).obj F ≅ _ :=
    ((TensorObj.labelIso (unitTensor hU) w s.fst_eq s.snd_eq s.fold_eq
        (hU s.map) hx (hU g₀) hx₀ (hU g₁) hx₁ (hU h) hxh).app F).symm ≪≫
      (TensorObj.tensor (unitTensor hU) w).mapIso (Iso.prod κ₀ κ₁)
  let κf := ((TensorObj.pairIso (unitTensor hU) w).app G).symm ≪≫
    (TensorObj.tensor (unitTensor hU) w).mapIso κ
  have hκ : (labelHomComp hC s.fold_eq (hU s.map) hx (hU gammaFold) w.fold_eq (hU h) hxh).app F ≪≫
      κh = κf := by
    refine Iso.ext ?_
    have e := Extension.labelIso_inv_app (unitTensor hU) w s.fst_eq s.snd_eq s.fold_eq
      (hU s.map) hx (hU g₀) hx₀ (hU g₁) hx₁ (hU h) hxh F
    refine Eq.trans (congrArg (fun t ↦ _ ≫ t ≫ _) e) ?_
    refine Eq.trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) ((TensorObj.tensor (unitTensor hU) w).map_comp _ _).symm))))) ?_
    exact Iso.hom_inv_id_assoc
      ((labelHomComp hC s.fold_eq (hU s.map) hx (hU gammaFold) w.fold_eq (hU h) hxh).app F) _
  let X : gammaLevel (diagram hU) k := (⟨x, F⟩ : BicatCoslice (U (k : SegalGamma)))
  let G' : gammaLevel (diagram hU) 2 := (⟨w.pair, G⟩ : BicatCoslice (U twoLabel))
  have gen : ∀ {Y : gammaLevel (diagram hU) 2} (e : G' = Y)
      {u v : gammaLevel (diagram hU) 1}
      (i : u ⟶ (gammaPr (diagram hU) (SegalGamma.segalMorphism 2 0)).obj G')
      (j : v ⟶ (gammaPr (diagram hU) (SegalGamma.segalMorphism 2 1)).obj G'),
      hP.fold (W := Y) SegalDiagram.split₂ (i ≫ eqToHom (congrArg (fun Y ↦ (gammaPr _ _).obj Y) e))
          (j ≫ eqToHom (congrArg (fun Y ↦ (gammaPr _ _).obj Y) e)) =
        hP.tensorFunctor.map (Prod.mkHom i j) ≫ hP.pairIso.hom.app G' ≫
          eqToHom (congrArg (fun Y ↦ (gammaPr (diagram hU) gammaFold).obj Y) e) := by
    rintro _ rfl u v i j
    rw [← SegalSnake.fold_split₂_id hP G']
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (Category.comp_id _)).symm
    exact ((hP.map_comp_fold _ _ _ _ _).trans
      (congrArg₂ (hP.fold SegalDiagram.split₂) rfl rfl)).symm
  have c₀ := readingIso_comp hU s.fst_eq hx w.fst_eq hx₀ F κ₀
  have c₁ := readingIso_comp hU s.snd_eq hx w.snd_eq hx₁ F κ₁
  have ch := readingIso_comp hU s.fold_eq hx w.fold_eq hxh F κh
  rw [hκ] at ch
  have h₁ := fold_comp_eqToHom hP SegalDiagram.split₂ s.map s.fst_eq s.snd_eq s.fold_eq s
    (W := X)
    (readingIso hU g₀ hx₀ κ₀).hom (readingIso hU g₁ hx₁ κ₁).hom
    (push_obj_push hU s.fst_eq X).symm (push_obj_push hU s.snd_eq X).symm
    (push_obj_push hU s.fold_eq X).symm
  have h₂ := h₁.trans ((congrArg₂ (hP.fold SegalDiagram.split₂) c₀ c₁).trans
    (gen (push_obj_mk hU s.map hx F).symm _ _))
  refine (cancel_mono (eqToHom (push_obj_push hU s.fold_eq X).symm)).1 (h₂.trans ?_)
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ch)).symm
  refine Eq.trans ?_ (congrArg (·.hom ≫ _) (tensorIsoOfPair_eq hU w κ))
  have hJ : (eqToHom (push_obj_mk hU gammaFold w.fold_eq G) ≫ (BicatCoslice.cellIso κf).hom) ≫
      (readingIso hU gammaFold w.fold_eq κf).hom = 𝟙 _ :=
    (readingIso hU gammaFold w.fold_eq κf).inv_hom_id
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine Eq.trans ?_ (congrArg (· ≫ _) ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) hJ).trans (Category.comp_id _))))).symm)
  exact (Category.assoc _ _ _).symm

variable {a b c d e t : LabelBicat hC oneLabel} {zt : TripleObj hC a b c} {l : TensorObj hC a b d}
  {ol : TensorObj hC d c t} {r : TensorObj hC b c e} {or' : TensorObj hC a e t}
  {zu : TripleObj hC (U oneLabel) (U oneLabel) (U oneLabel)}
  (hu : TripleObj.Bracketing zu (unitTensor hU) (unitTensor hU) (unitTensor hU) (unitTensor hU))
  (ht : TripleObj.Bracketing zt l ol r or')

open MonoidalCategory in
/-- **The associator**: along the comparisons of tensor products it is the associator of the
tensor product of 1-morphisms. -/
theorem tensorIso_assoc (hzu : zu.triple = U threeLabel) (f₁ : U oneLabel ⟶ a)
    (f₂ : U oneLabel ⟶ b) (f₃ : U oneLabel ⟶ c) :
    (segalDiagram hU).tensorFunctor.map (Prod.mkHom (tensorIso hU l f₁ f₂).hom
          (𝟙 (⟨c, f₃⟩ : BicatCoslice (U oneLabel)))) ≫
        (tensorIso hU ol ((TensorObj.tensor (unitTensor hU) l).obj (f₁, f₂)) f₃).hom ≫
          (BicatCoslice.cellIso ((TripleObj.assocIso hu ht).app (f₁, (f₂, f₃)))).hom =
      ((segalDiagram hU).assocIso (⟨a, f₁⟩ : BicatCoslice (U oneLabel))
          (⟨b, f₂⟩ : BicatCoslice (U oneLabel)) (⟨c, f₃⟩ : BicatCoslice (U oneLabel))).hom ≫
        (segalDiagram hU).tensorFunctor.map (Prod.mkHom
          (𝟙 (⟨a, f₁⟩ : BicatCoslice (U oneLabel))) (tensorIso hU r f₂ f₃).hom) ≫
          (tensorIso hU or' f₁ ((TensorObj.tensor (unitTensor hU) r).obj (f₂, f₃))).hom := by
  have hE : (TripleObj.tripleFun zu zt).IsEquivalence := inferInstance
  obtain ⟨p, h₁, h₂, h₃⟩ := zu
  subst hzu
  let hP := segalDiagram hU
  let zu : TripleObj hC (U oneLabel) (U oneLabel) (U oneLabel) := ⟨U threeLabel, h₁, h₂, h₃⟩
  let E := TripleObj.tripleFun zu zt
  have : E.IsEquivalence := hE
  let F := E.inv.obj (f₁, (f₂, f₃))
  let κ := E.asEquivalence.counitIso.app (f₁, (f₂, f₃))
  let κ₁ : (labelHom hC headLabel (hU _) zt.head_eq).obj F ≅ f₁ :=
    (CategoryTheory.Prod.fst _ _).mapIso κ
  let κ₂ : (labelHom hC midLabel (hU _) zt.mid_eq).obj F ≅ f₂ :=
    (CategoryTheory.Prod.fst _ _).mapIso ((CategoryTheory.Prod.snd _ _).mapIso κ)
  let κ₃ : (labelHom hC lastLabel (hU _) zt.last_eq).obj F ≅ f₃ :=
    (CategoryTheory.Prod.snd _ _).mapIso ((CategoryTheory.Prod.snd _ _).mapIso κ)
  let s₁ : GammaSplit (m := 3) headLabel midLabel (SegalGamma.ofFun ![1, 1, 0]) :=
    ⟨headPair, SegalGamma.hom_ext (by decide), SegalGamma.hom_ext (by decide),
      SegalGamma.hom_ext (by decide)⟩
  let s₂ : GammaSplit (m := 3) midLabel lastLabel (SegalGamma.ofFun ![0, 1, 1]) :=
    ⟨lastPair, SegalGamma.hom_ext (by decide), SegalGamma.hom_ext (by decide),
      SegalGamma.hom_ext (by decide)⟩
  let s₃ : GammaSplit (m := 3) (SegalGamma.ofFun ![1, 1, 0]) lastLabel foldThree :=
    ⟨foldHead, SegalGamma.hom_ext (by decide), SegalGamma.hom_ext (by decide),
      SegalGamma.hom_ext (by decide)⟩
  let s₄ : GammaSplit (m := 3) headLabel (SegalGamma.ofFun ![0, 1, 1]) foldThree :=
    ⟨foldLast, SegalGamma.hom_ext (by decide), SegalGamma.hom_ext (by decide),
      SegalGamma.hom_ext (by decide)⟩
  have key := hP.assocIso_fold s₁ s₂ s₃ s₄
    (W := (⟨zt.triple, F⟩ : BicatCoslice (U threeLabel)))
    (readingIso hU headLabel zt.head_eq κ₁).hom (readingIso hU midLabel zt.mid_eq κ₂).hom
    (readingIso hU lastLabel zt.last_eq κ₃).hom
  let κl : (labelHom hC (SegalGamma.ofFun ![1, 1, 0]) (hU _)
      (TripleObj.obj_headFold ht)).obj F ≅ _ :=
    ((TensorObj.labelIso (unitTensor hU) l s₁.fst_eq s₁.snd_eq s₁.fold_eq (hU _) ht.left (hU _)
      zt.head_eq (hU _) zt.mid_eq (hU _) (TripleObj.obj_headFold ht)).app F).symm ≪≫
        (TensorObj.tensor (unitTensor hU) l).mapIso (Iso.prod κ₁ κ₂)
  let κr : (labelHom hC (SegalGamma.ofFun ![0, 1, 1]) (hU _)
      (TripleObj.obj_lastFold ht)).obj F ≅ _ :=
    ((TensorObj.labelIso (unitTensor hU) r s₂.fst_eq s₂.snd_eq s₂.fold_eq (hU _) ht.right (hU _)
      zt.mid_eq (hU _) zt.last_eq (hU _) (TripleObj.obj_lastFold ht)).app F).symm ≪≫
        (TensorObj.tensor (unitTensor hU) r).mapIso (Iso.prod κ₂ κ₃)
  let κL : (labelHom hC foldThree (hU _) (TripleObj.obj_foldThree ht)).obj F ≅ _ :=
    ((TensorObj.labelIso (unitTensor hU) ol s₃.fst_eq s₃.snd_eq s₃.fold_eq (hU _) ht.outerLeft
      (hU _) (TripleObj.obj_headFold ht) (hU _) zt.last_eq (hU _)
      (TripleObj.obj_foldThree ht)).app F).symm ≪≫
        (TensorObj.tensor (unitTensor hU) ol).mapIso (Iso.prod κl κ₃)
  let κR : (labelHom hC foldThree (hU _) (TripleObj.obj_foldThree ht)).obj F ≅ _ :=
    ((TensorObj.labelIso (unitTensor hU) or' s₄.fst_eq s₄.snd_eq s₄.fold_eq (hU _) ht.outerRight
      (hU _) zt.head_eq (hU _) (TripleObj.obj_lastFold ht) (hU _)
      (TripleObj.obj_foldThree ht)).app F).symm ≪≫
        (TensorObj.tensor (unitTensor hU) or').mapIso (Iso.prod κ₁ κr)
  have hL := fold_readingIso hU s₁ l ht.left zt.head_eq zt.mid_eq (TripleObj.obj_headFold ht) F
    κ₁ κ₂
  have hR := fold_readingIso hU s₂ r ht.right zt.mid_eq zt.last_eq (TripleObj.obj_lastFold ht) F
    κ₂ κ₃
  have hoL := fold_readingIso hU s₃ ol ht.outerLeft (TripleObj.obj_headFold ht) zt.last_eq
    (TripleObj.obj_foldThree ht) F κl κ₃
  have hoR := fold_readingIso hU s₄ or' ht.outerRight zt.head_eq (TripleObj.obj_lastFold ht)
    (TripleObj.obj_foldThree ht) F κ₁ κr
  have eL : hP.fold s₃ (hP.fold (W := (⟨zt.triple, F⟩ : BicatCoslice (U threeLabel))) s₁
      (readingIso hU headLabel zt.head_eq κ₁).hom (readingIso hU midLabel zt.mid_eq κ₂).hom)
      (readingIso hU lastLabel zt.last_eq κ₃).hom =
      hP.tensorFunctor.map (Prod.mkHom (tensorIso hU l f₁ f₂).hom (𝟙 _)) ≫
        (tensorIso hU ol _ f₃).hom ≫
          (readingIso hU foldThree (TripleObj.obj_foldThree ht) κL).hom := by
    exact (congrArg (fun i ↦ hP.fold s₃ i _) hL).trans
      (((congrArg₂ (hP.fold s₃) rfl (Category.id_comp _).symm).trans
        (hP.map_comp_fold s₃ _ _ _ _).symm).trans (congrArg (_ ≫ ·) hoL))
  have eR : hP.fold s₄ (readingIso hU headLabel zt.head_eq κ₁).hom
      (hP.fold (W := (⟨zt.triple, F⟩ : BicatCoslice (U threeLabel))) s₂
        (readingIso hU midLabel zt.mid_eq κ₂).hom (readingIso hU lastLabel zt.last_eq κ₃).hom) =
      hP.tensorFunctor.map (Prod.mkHom (𝟙 _) (tensorIso hU r f₂ f₃).hom) ≫
        (tensorIso hU or' f₁ _).hom ≫
          (readingIso hU foldThree (TripleObj.obj_foldThree ht) κR).hom := by
    exact (congrArg (fun i ↦ hP.fold s₄ _ i) hR).trans
      (((congrArg₂ (hP.fold s₄) (Category.id_comp _).symm rfl).trans
        (hP.map_comp_fold s₄ _ _ _ _).symm).trans (congrArg (_ ≫ ·) hoR))
  have hκ : κL = κR ≪≫ ((TripleObj.assocIso hu ht).app (f₁, (f₂, f₃))).symm :=
    Iso.ext ((Extension.leftReading_eq hu ht F κ₁.hom κ₂.hom κ₃.hom).trans
      (Category.assoc _ _ _).symm)
  have hrd : (readingIso hU foldThree (TripleObj.obj_foldThree ht) κL).hom =
      (BicatCoslice.cellIso ((TripleObj.assocIso hu ht).app (f₁, (f₂, f₃)))).hom ≫
        (readingIso hU foldThree (TripleObj.obj_foldThree ht) κR).hom := by
    rw [hκ]
    have e : (κR ≪≫ ((TripleObj.assocIso hu ht).app (f₁, (f₂, f₃))).symm).symm =
        (TripleObj.assocIso hu ht).app (f₁, (f₂, f₃)) ≪≫ κR.symm := Iso.ext rfl
    exact (congrArg (fun i ↦ (BicatCoslice.cellIso i).hom ≫ _) e).trans
      ((congrArg (·.hom ≫ _) (BicatCoslice.cellIso_trans _ _)).trans (Category.assoc _ _ _))
  rw [eL, eR, hrd] at key
  refine (cancel_mono (readingIso hU foldThree (TripleObj.obj_foldThree ht) κR).hom).1 ?_
  exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans
    key.symm)).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm

end UnderUnits

end FusionFieldTheory

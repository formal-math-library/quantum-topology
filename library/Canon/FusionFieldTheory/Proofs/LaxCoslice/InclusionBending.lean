import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.DualityTransport
import Canon.FusionFieldTheory.Proofs.LaxCoslice.Inclusions

/-!
# Bending through the inclusions of the components of a pair

A 1-morphism out of the unit into a pair is made of a 1-morphism into the first component, beside
the unit, and a 1-morphism from the image of none into the second.  Its fold followed by a pairing
is the first one followed by the bending of the second, naturally in both, and exchanging the
components exchanges the two kinds of presentation.

## Main definitions and results

* `FusionFieldTheory.UnderUnits.inclusionHom`, `inclusionBend`, `inclusionFoldIso`.
* `FusionFieldTheory.UnderUnits.inclusionSwapIso`: exchanging the components.
-/

universe u

open CategoryTheory HigherCat
open CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.UnderUnits

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} {hC : IsSymmetricMonoidalComplete C}
  {x y m q : LabelBicat hC oneLabel}

/-- An object beside the image of none. -/
def besideNone (x : LabelBicat hC oneLabel) :
    TensorObj hC x ((labelMap hC unitLabel).obj x) x :=
  ⟨(labelMap hC inlLabel).obj x,
    (labelMap_obj_comp hC inlLabel_fst x).symm.trans (obj_idLabel x),
    (labelMap_obj_comp hC inlLabel_snd x).symm,
    (labelMap_obj_comp hC inlLabel_fold x).symm.trans (obj_idLabel x)⟩

/-- The 1-morphisms of pairs out of an object beside none with identity first component. -/
def inclusionMap (w : TensorObj hC x y m) :
    ((labelMap hC unitLabel).obj x ⟶ y) ⥤ ((besideNone x).pair ⟶ w.pair) :=
  ((Functor.const _).obj (𝟙 x)).prod' (𝟭 _) ⋙ (TensorObj.pairFun (besideNone x) w).inv

/-- The fold of such a 1-morphism followed by a pairing. -/
def inclusionBend (w : TensorObj hC x y m) (ev : m ⟶ q) :
    ((labelMap hC unitLabel).obj x ⟶ y) ⥤ (x ⟶ q) :=
  (inclusionMap w ⋙ labelHom hC gammaFold (besideNone x).fold_eq w.fold_eq) ⋙
    (Bicategory.postcomposing x m q).obj ev

universe v₁' u₁' v₂' u₂' v₃' u₃' v₄' u₄' v₅' u₅' in
/-- Pairs with a constant first factor, read after exchanging the factors. -/
def constSwapIso {A : Type u₁'} [Category.{v₁'} A] {A' : Type u₂'} [Category.{v₂'} A']
    {M : Type u₃'} [Category.{v₃'} M] {D : Type u₄'} [Category.{v₄'} D] {D' : Type u₅'}
    [Category.{v₅'} D'] {P : A' × A ⥤ M} {H : M ⥤ D} {T : A × A' ⥤ D}
    (i : P ⋙ H ≅ (CategoryTheory.Prod.snd A' A).prod' (CategoryTheory.Prod.fst A' A) ⋙ T)
    (c : A') (F : D ⥤ D') :
    ((((Functor.const A).obj c).prod' (𝟭 A) ⋙ P) ⋙ H) ⋙ F ≅
      ((𝟭 A).prod' ((Functor.const A).obj c) ⋙ T) ⋙ F :=
  Functor.isoWhiskerRight (Functor.isoWhiskerLeft (((Functor.const _).obj c).prod' (𝟭 _)) i) F

/-- It is the bending before the pairing. -/
def inclusionBendIso (w : TensorObj hC x y m) (ev : m ⟶ q) :
    inclusionBend w ev ≅ TensorObj.bendBefore (besideNone x).swap w.swap ev :=
  constSwapIso (TensorObj.swapIso (besideNone x) w) (𝟙 x)
      ((Bicategory.postcomposing x m q).obj ev) ≪≫
    (Bicategory.composeConstRight _ ev).symm

section Generic

universe w v u' w₀ v₀ u₀ v₁ u₁ v₂ u₂ v₃ u₃ v₄ u₄ v₅ u₅ v₆ u₆

variable {A₁ : Type u₁} [Category.{v₁} A₁] {A₂ : Type u₂} [Category.{v₂} A₂]
  {B₁ : Type u₃} [Category.{v₃} B₁] {B₂ : Type u₄} [Category.{v₄} B₂]
  {D₁ : Type u₅} [Category.{v₅} D₁] {D₂ : Type u₆} [Category.{v₆} D₂]

/-- Products of functors compose factorwise. -/
def prodComposeIso {F : A₁ ⥤ B₁} {F' : B₁ ⥤ D₁} {G : A₂ ⥤ B₂} {G' : B₂ ⥤ D₂} {H : A₁ ⥤ D₁}
    {K : A₂ ⥤ D₂} (i : F ⋙ F' ≅ H) (j : G ⋙ G' ≅ K) : F.prod G ⋙ F'.prod G' ≅ H.prod K :=
  NatIso.ofComponents (fun p ↦ Iso.prod (i.app p.1) (j.app p.2))
    fun φ ↦ Prod.ext (i.hom.naturality φ.1) (j.hom.naturality φ.2)

variable {B : Type u'} [Bicategory.{w, v} B] {a b c d : B}

/-- A 1-morphism followed by identities. -/
def compConstIdIso : (𝟭 (a ⟶ b)).prod ((Functor.const A₂).obj (𝟙 b)) ⋙
    Bicategory.compFunctor a b b ≅ CategoryTheory.Prod.fst _ _ :=
  NatIso.ofComponents (fun p ↦ Bicategory.rightUnitor p.1)
    fun {p p'} φ ↦ by
      change (φ.1 ▷ 𝟙 b ≫ p'.1 ◁ 𝟙 (𝟙 b)) ≫ (ρ_ p'.1).hom = (ρ_ p.1).hom ≫ φ.1
      simp

/-- A constant 1-morphism followed by another. -/
def compConstLeftIso (g : a ⟶ b) : ((Functor.const A₁).obj g).prod (𝟭 (b ⟶ c)) ⋙
    Bicategory.compFunctor a b c ≅
      CategoryTheory.Prod.snd _ _ ⋙ (Bicategory.precomposing a b c).obj g :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun φ ↦ by simp [Bicategory.compFunctor]

/-- A composite followed by a 1-morphism. -/
def compPostIso (F : A₂ ⥤ (b ⟶ c)) (h : c ⟶ d) :
    ((𝟭 (a ⟶ b)).prod F ⋙ Bicategory.compFunctor a b c) ⋙
        (Bicategory.postcomposing a c d).obj h ≅
      (𝟭 (a ⟶ b)).prod (F ⋙ (Bicategory.postcomposing b c d).obj h) ⋙
        Bicategory.compFunctor a b d :=
  NatIso.ofComponents (fun p ↦ Bicategory.associator _ _ _)
    fun {p p'} φ ↦ by
      change (φ.1 ▷ F.obj p.2 ≫ p'.1 ◁ F.map φ.2) ▷ h ≫ (α_ p'.1 (F.obj p'.2) h).hom =
        (α_ p.1 (F.obj p.2) h).hom ≫ φ.1 ▷ (F.obj p.2 ≫ h) ≫ p'.1 ◁ F.map φ.2 ▷ h
      simp

/-- The first component of a lift along a pair of functors. -/
def liftFstIso {P : A₁ ⥤ B₁} {P' : A₁ ⥤ B₂} [(P.prod' P').IsEquivalence] (Z : A₂ ⥤ B₁)
    (Z' : A₂ ⥤ B₂) : (Z.prod' Z' ⋙ (P.prod' P').inv) ⋙ P ≅ Z :=
  Functor.isoWhiskerRight (Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (P.prod' P').asEquivalence.counitIso ≪≫
      Functor.rightUnitor _) (CategoryTheory.Prod.fst _ _)

/-- The second component of a lift along a pair of functors. -/
def liftSndIso {P : A₁ ⥤ B₁} {P' : A₁ ⥤ B₂} [(P.prod' P').IsEquivalence] (Z : A₂ ⥤ B₁)
    (Z' : A₂ ⥤ B₂) : (Z.prod' Z' ⋙ (P.prod' P').inv) ⋙ P' ≅ Z' :=
  Functor.isoWhiskerRight (Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (P.prod' P').asEquivalence.counitIso ≪≫
      Functor.rightUnitor _) (CategoryTheory.Prod.snd _ _)

/-- The constant second factor, read as a constant first factor. -/
def constSndIso (F : A₁ ⥤ B₁) (c : B₂) (G : B₂ ⥤ D₂) (K : A₁ ⥤ D₁) :
    F.prod' ((Functor.const A₁).obj c) ⋙ CategoryTheory.Prod.snd _ _ ⋙ G ≅
      ((Functor.const A₁).obj (G.obj c)).prod' K ⋙ CategoryTheory.Prod.fst _ _ :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ by simp

/-- The free first factor, read as a free second factor. -/
def constFstIso (F : A₁ ⥤ B₁) (c : B₂) (c' : D₁) :
    F.prod' ((Functor.const A₁).obj c) ⋙ CategoryTheory.Prod.fst _ _ ≅
      ((Functor.const A₁).obj c').prod' (𝟭 A₁) ⋙ CategoryTheory.Prod.snd _ _ ⋙ F :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ by simp

/-- Functors with the same two components are isomorphic. -/
def isoOfComponents {P : D₁ ⥤ B₁} {P' : D₁ ⥤ B₂} [(P.prod' P').IsEquivalence] {F F' : A₁ ⥤ D₁}
    (i : F ⋙ P ≅ F' ⋙ P) (j : F ⋙ P' ≅ F' ⋙ P') : F ≅ F' :=
  ((Functor.FullyFaithful.ofFullyFaithful (P.prod' P')).whiskeringRight _).preimageIso
    (NatIso.ofComponents (fun s ↦ Iso.prod (i.app s) (j.app s))
      fun φ ↦ Prod.ext (i.hom.naturality φ) (j.hom.naturality φ))

variable {B₀ : Type u₀} [Bicategory.{w₀, v₀} B₀] {a₀ b₀ c₀ : B₀}
  {H : (a₀ ⟶ c₀) ⥤ (a ⟶ c)} {L : (a ⟶ b) ⥤ (a₀ ⟶ b₀)}
  {H₁ : (a₀ ⟶ b₀) ⥤ (a ⟶ b)} {H₂ : (b₀ ⟶ c₀) ⥤ (b ⟶ c)}
  (N : Bicategory.compFunctor a₀ b₀ c₀ ⋙ H ≅ H₁.prod H₂ ⋙ Bicategory.compFunctor a b c)
  (j : L ⋙ H₁ ≅ 𝟭 (a ⟶ b)) (M : A₂ ⥤ (b₀ ⟶ c₀)) (h : c ⟶ d)

/-- A functor which commutes with composition, followed by a 1-morphism, when it is the identity
on the first factor. -/
def foldPostIso : ((L.prod M ⋙ Bicategory.compFunctor a₀ b₀ c₀) ⋙ H) ⋙
      (Bicategory.postcomposing a c d).obj h ≅
    (𝟭 (a ⟶ b)).prod ((M ⋙ H₂) ⋙ (Bicategory.postcomposing b c d).obj h) ⋙
      Bicategory.compFunctor a b d :=
  Functor.isoWhiskerRight
      (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ N ≪≫
        (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (prodComposeIso j (Iso.refl _))
          (Bicategory.compFunctor _ _ _))
      _ ≪≫
    compPostIso _ h

/-- The components of that comparison. -/
theorem foldPostIso_hom_app (f : a ⟶ b) (t : A₂) :
    (foldPostIso N j M h).hom.app (f, t) =
      (N.hom.app (L.obj f, M.obj t)) ▷ h ≫ (j.hom.app f ▷ H₂.obj (M.obj t)) ▷ h ≫
        (α_ f (H₂.obj (M.obj t)) h).hom := by
  change (𝟙 _ ≫ N.hom.app (L.obj f, M.obj t) ≫ 𝟙 _ ≫
      (j.hom.app f ▷ H₂.obj (M.obj t) ≫ f ◁ 𝟙 _)) ▷ h ≫ (α_ _ _ _).hom = _
  simp
  erw [Category.comp_id]
  rfl

end Generic

section Units

variable {U : ∀ k : SegalGamma, LabelBicat hC k}
  (hU : ∀ {k k' : SegalGamma} (g : k ⟶ k'), (labelMap hC g).obj (U k) = U k')

/-- The units over two labels, as a pair of units. -/
def unitPair : TensorObj hC (U oneLabel) (U oneLabel) (U oneLabel) :=
  ⟨U twoLabel, hU fstLabel, hU sndLabel, hU gammaFold⟩

/-- The image along none of a 1-morphism out of the unit. -/
abbrev noneImage (f : U oneLabel ⟶ x) : U oneLabel ⟶ (labelMap hC unitLabel).obj x :=
  (labelHom hC unitLabel (hU unitLabel) rfl).obj f

/-- The images along none of 1-morphisms out of the unit are constant. -/
def noneImageConst (f : U oneLabel ⟶ x) :
    labelHom hC unitLabel (hU unitLabel) (rfl : _ = (labelMap hC unitLabel).obj x) ≅
      (Functor.const _).obj (noneImage hU f) :=
  (labelHomComp hC (g := gammaToZero 1) (g' := SegalGamma.unitHom oneLabel) rfl (hU _) rfl (hU _)
      (labelMap_obj_comp hC rfl x).symm (hU _) rfl).symm ≪≫
    Functor.isoWhiskerRight
      (NatIso.ofComponents (F := labelHom hC (gammaToZero 1) (hU _) rfl)
        (G := (Functor.const _).obj ((labelHom hC (gammaToZero 1) (hU _) rfl).obj f))
        (fun _ ↦ (unique_cell_gammaZero hC _ _).1.some)
        fun _ ↦ (unique_cell_gammaZero hC _ _).2.elim _ _) _ ≪≫
    NatIso.ofComponents (fun _ ↦ (labelHomComp hC (g := gammaToZero 1)
      (g' := SegalGamma.unitHom oneLabel) rfl (hU _) rfl (hU _)
      (labelMap_obj_comp hC rfl x).symm (hU _) rfl).app f) (fun _ ↦ by simp)

/-- An object beside none has itself as first component, also for 1-morphisms. -/
def inlFstIso : labelHom hC inlLabel (hU inlLabel) (rfl : _ = (besideNone x).pair) ⋙
      labelHom hC fstLabel (hU fstLabel) (besideNone x).fst_eq ≅ 𝟭 (U oneLabel ⟶ x) :=
  labelHomComp hC inlLabel_fst _ _ _ _ (obj_idLabel _) (obj_idLabel x) ≪≫
    labelHomOfId _ _ _ _

/-- An object beside none has itself as fold, also for 1-morphisms. -/
def inlFoldIso : labelHom hC inlLabel (hU inlLabel) (rfl : _ = (besideNone x).pair) ⋙
      labelHom hC gammaFold (hU gammaFold) (besideNone x).fold_eq ≅ 𝟭 (U oneLabel ⟶ x) :=
  labelHomComp hC inlLabel_fold _ _ _ _ (obj_idLabel _) (obj_idLabel x) ≪≫
    labelHomOfId _ _ _ _

/-- An object beside none has its image along none as second component, also for
1-morphisms. -/
def inlSndIso : labelHom hC inlLabel (hU inlLabel) (rfl : _ = (besideNone x).pair) ⋙
      labelHom hC sndLabel (hU sndLabel) (besideNone x).snd_eq ≅
        labelHom hC unitLabel (hU unitLabel) (rfl : _ = (labelMap hC unitLabel).obj x) :=
  labelHomComp hC inlLabel_snd _ _ _ _ _ _

variable (w : TensorObj hC x y m) (ev : m ⟶ q)

/-- 1-morphisms from the unit to a pair, from their two parts. -/
def inclusionHom : (U oneLabel ⟶ x) × ((labelMap hC unitLabel).obj x ⟶ y) ⥤
    (U twoLabel ⟶ w.pair) :=
  (labelHom hC inlLabel (hU inlLabel) (rfl : _ = (besideNone x).pair)).prod (inclusionMap w) ⋙
    Bicategory.compFunctor _ _ _

/-- The first component of an inclusion is the identity. -/
def inclusionMapFst : inclusionMap w ⋙ labelHom hC fstLabel (besideNone x).fst_eq w.fst_eq ≅
    (Functor.const _).obj (𝟙 x) :=
  have : ((labelHom hC fstLabel (besideNone x).fst_eq w.fst_eq).prod'
      (labelHom hC sndLabel (besideNone x).snd_eq w.snd_eq)).IsEquivalence :=
    TensorObj.isEquivalence_pairFun (besideNone x) w
  liftFstIso _ _

/-- The second component of an inclusion is the given one. -/
def inclusionMapSnd : inclusionMap w ⋙ labelHom hC sndLabel (besideNone x).snd_eq w.snd_eq ≅
    𝟭 ((labelMap hC unitLabel).obj x ⟶ y) :=
  have : ((labelHom hC fstLabel (besideNone x).fst_eq w.fst_eq).prod'
      (labelHom hC sndLabel (besideNone x).snd_eq w.snd_eq)).IsEquivalence :=
    TensorObj.isEquivalence_pairFun (besideNone x) w
  liftSndIso _ _

/-- The first component of such a 1-morphism. -/
def inclusionFstIso : inclusionHom hU w ⋙ labelHom hC fstLabel (hU fstLabel) w.fst_eq ≅
    CategoryTheory.Prod.fst _ _ :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _
      (labelHomCompNat hC fstLabel (hU fstLabel) (besideNone x).fst_eq w.fst_eq) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (prodComposeIso (inlFstIso hU) (inclusionMapFst w))
      (Bicategory.compFunctor _ _ _) ≪≫
    compConstIdIso

/-- The second component of such a 1-morphism. -/
def inclusionSndIso (f : U oneLabel ⟶ x) :
    inclusionHom hU w ⋙ labelHom hC sndLabel (hU sndLabel) w.snd_eq ≅
      CategoryTheory.Prod.snd _ _ ⋙
        (Bicategory.precomposing (U oneLabel) _ y).obj (noneImage hU f) :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _
      (labelHomCompNat hC sndLabel (hU sndLabel) (besideNone x).snd_eq w.snd_eq) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (prodComposeIso (inlSndIso hU ≪≫ noneImageConst hU f)
        (inclusionMapSnd w))
      (Bicategory.compFunctor _ _ _) ≪≫
    compConstLeftIso _

/-- **The fold of such a 1-morphism followed by the pairing is the first part followed by the
bending of the second.** -/
def inclusionFoldIso :
    (inclusionHom hU w ⋙ labelHom hC gammaFold (hU gammaFold) w.fold_eq) ⋙
        (Bicategory.postcomposing (U oneLabel) m q).obj ev ≅
      (𝟭 (U oneLabel ⟶ x)).prod (inclusionBend w ev) ⋙ Bicategory.compFunctor _ _ _ :=
  foldPostIso (a := U oneLabel) (b := x) (c := m) (d := q)
    (a₀ := U twoLabel) (b₀ := (besideNone x).pair) (c₀ := w.pair)
    (H := labelHom hC gammaFold (hU gammaFold) w.fold_eq)
    (L := labelHom hC inlLabel (hU inlLabel) (rfl : _ = (besideNone x).pair))
    (H₁ := labelHom hC gammaFold (hU gammaFold) (besideNone x).fold_eq)
    (H₂ := labelHom hC gammaFold (besideNone x).fold_eq w.fold_eq)
    (labelHomCompNat hC gammaFold (hU gammaFold) (besideNone x).fold_eq w.fold_eq)
    (inlFoldIso hU) (inclusionMap w) ev

/-- Exchanging the components exchanges the two presentations. -/
def inclusionSwapIso (f : U oneLabel ⟶ x) (t : (labelMap hC unitLabel).obj x ⟶ y) :
    (((Bicategory.precomposing (U oneLabel) _ x).obj
        (noneImage hU (noneImage hU f ≫ t))).prod' ((Functor.const _).obj t) ⋙
          inclusionHom hU w) ⋙
        labelHom hC TensorObj.swapLabel (hU _) (rfl : _ = w.swap.pair) ≅
      ((Functor.const _).obj (noneImage hU f ≫ t)).prod' (𝟭 _) ⋙ inclusionHom hU w.swap :=
  let L := ((Bicategory.precomposing (U oneLabel) _ x).obj
      (noneImage hU (noneImage hU f ≫ t))).prod'
    ((Functor.const ((labelMap hC unitLabel).obj y ⟶ x)).obj t)
  let R := ((Functor.const ((labelMap hC unitLabel).obj y ⟶ x)).obj
    (noneImage hU f ≫ t)).prod' (𝟭 _)
  let K := labelHom hC TensorObj.swapLabel (hU _) (rfl : _ = w.swap.pair)
  let e₁ : ((L ⋙ inclusionHom hU w) ⋙ K) ⋙
        labelHom hC fstLabel (hU fstLabel) w.swap.fst_eq ≅
      (R ⋙ inclusionHom hU w.swap) ⋙ labelHom hC fstLabel (hU fstLabel) w.swap.fst_eq :=
    Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (labelHomComp hC (SegalGamma.hom_ext (by decide)) (hU _) rfl
        (hU fstLabel) w.swap.fst_eq (hU sndLabel) w.snd_eq) ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft L (inclusionSndIso hU w f) ≪≫
      constSndIso _ t _ _ ≪≫
      (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft R (inclusionFstIso hU w.swap)).symm
  let e₂ : ((L ⋙ inclusionHom hU w) ⋙ K) ⋙
        labelHom hC sndLabel (hU sndLabel) w.swap.snd_eq ≅
      (R ⋙ inclusionHom hU w.swap) ⋙ labelHom hC sndLabel (hU sndLabel) w.swap.snd_eq :=
    Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (labelHomComp hC (SegalGamma.hom_ext (by decide)) (hU _) rfl
        (hU sndLabel) w.swap.snd_eq (hU fstLabel) w.fst_eq) ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft L (inclusionFstIso hU w) ≪≫
      constFstIso _ t _ ≪≫
      (Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft R (inclusionSndIso hU w.swap (noneImage hU f ≫ t))).symm
  have : ((labelHom hC fstLabel (hU fstLabel) w.swap.fst_eq).prod'
      (labelHom hC sndLabel (hU sndLabel) w.swap.snd_eq)).IsEquivalence :=
    TensorObj.isEquivalence_pairFun (unitPair hU) w.swap
  isoOfComponents e₁ e₂

end Units

end FusionFieldTheory.UnderUnits

/-
The values on the rows of a square of triangles as bent values.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.SquareComponents
import Canon.FusionFieldTheory.Proofs.Extension.MemberValue

/-!
# The values on the rows of a square of triangles

A 1-morphism over one label, compared with the composite of the fold of an endomorphism of a pair
and of an elbow beside a strand, has as value the pasting of their values. When the second
component of the pair is joined to an identity along which its value is the unit triangle, this
value is, along an explicit isomorphism, the bent value of the first component. A square between
two such rows, idle in the second component and at the elbow, is by the same isomorphisms the
bending of the square of the first component.

## Main results

* `FusionFieldTheory.Extension.pasting_fold_eq`: the pasting read through the tensor product.
* `FusionFieldTheory.Extension.rowValue_eq_bendValue`: the value on a row as a bent value.
* `FusionFieldTheory.Extension.exists_isos_bendValue`: a square and the values on its rows.
-/

universe u w' v' u'

open CategoryTheory HigherCat CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

/-- The pasting of two values after a comparison, read at isomorphic 1-morphisms. -/
theorem pasting_fold_eq {B : Type u'} [Bicategory.{w', v'} B] {e T o : B} {F₀ F₁ F₂ : e ⟶ T}
    {G : e ⟶ o} {l : T ⟶ o} {f f₁ : T ⟶ T} {g g₁ : T ⟶ o} (π : F₀ ≅ F₁) (ρ : F₁ ≅ F₂)
    (πf : f ≅ f₁) (πg : g ≅ g₁) (β : l ⟶ f₁ ≫ g₁) (M : F₁ ≫ f₁ ⟶ F₁) (A : F₂ ≫ g₁ ⟶ G) :
    (π ≪≫ ρ).hom ▷ l ≫ F₂ ◁ β ≫ (α_ F₂ f₁ g₁).inv ≫ (ρ.inv ▷ f₁ ≫ M ≫ ρ.hom) ▷ g₁ ≫ A =
      F₀ ◁ (β ≫ πf.inv ▷ g₁ ≫ f ◁ πg.inv) ≫ (α_ F₀ f g).inv ≫
        (π.hom ▷ f ≫ F₁ ◁ πf.hom ≫ M ≫ π.inv) ▷ g ≫
          (π ≪≫ ρ).hom ▷ g ≫ F₂ ◁ πg.hom ≫ A := by
  have hρ : ρ.hom ▷ l ≫ F₂ ◁ β ≫ (α_ F₂ f₁ g₁).inv ≫ (ρ.inv ▷ f₁ ≫ M ≫ ρ.hom) ▷ g₁ ≫ A =
      F₁ ◁ β ≫ (α_ F₁ f₁ g₁).inv ≫ (M ≫ ρ.hom) ▷ g₁ ≫ A := by
    rw [← Bicategory.whisker_exchange_assoc, Bicategory.associator_inv_naturality_left_assoc]
    simp
  have hg : (M ≫ π.inv) ▷ g ≫ (π.hom ≫ ρ.hom) ▷ g ≫ F₂ ◁ πg.hom ≫ A =
      (F₁ ≫ f₁) ◁ πg.hom ≫ (M ≫ ρ.hom) ▷ g₁ ≫ A := by
    rw [Bicategory.whisker_exchange_assoc, ← Bicategory.comp_whiskerRight_assoc]
    simp
  have hf : π.hom ▷ f ≫ F₁ ◁ πf.hom = F₀ ◁ πf.hom ≫ π.hom ▷ f₁ :=
    (Bicategory.whisker_exchange _ _).symm
  rw [Iso.trans_hom, Bicategory.comp_whiskerRight, Category.assoc, hρ,
    ← Bicategory.whisker_exchange_assoc, Bicategory.associator_inv_naturality_left_assoc]
  conv_rhs =>
    rw [← Category.assoc (π.hom ▷ f), hf, Category.assoc, Bicategory.comp_whiskerRight,
      Bicategory.comp_whiskerRight, Category.assoc, Category.assoc, hg,
      ← Bicategory.whisker_exchange_assoc, ← Bicategory.whisker_exchange_assoc,
      ← Bicategory.associator_inv_naturality_right_assoc]
  simp

/-- Two rows compared with composites whose short cells are carried by isomorphisms to a bent cell
are conjugate to that cell by the composites of the comparisons. -/
theorem conjugate_rows {B : Type u'} [Bicategory.{w', v'} B] {T o : B} {R g g' l l' : T ⟶ o}
    {f f' u u' x x' : T ⟶ T} (β : l ≅ f ≫ g) (β' : l' ≅ f' ≫ g') (π : u ≅ f) (π' : u' ≅ f')
    (c : u ≅ x) (c' : u' ≅ x') (πg : R ≅ g) (ψ : g ≅ g') {φ : f ⟶ f'} {φu : u ⟶ u'} {φx : x ⟶ x'}
    {K : l ⟶ l'} (hK : K ≫ β'.hom = β.hom ≫ φ ▷ g ≫ f' ◁ ψ.hom)
    (hu : φ ≫ π'.inv = π.inv ≫ φu) (hx : φu = c.hom ≫ φx ≫ c'.inv) :
    K = ((β ≪≫ Bicategory.whiskerRightIso π.symm g ≪≫ Bicategory.whiskerLeftIso u πg.symm) ≪≫
        Bicategory.whiskerRightIso c R).hom ≫ φx ▷ R ≫
      ((β' ≪≫ Bicategory.whiskerRightIso π'.symm g' ≪≫
          Bicategory.whiskerLeftIso u' (πg ≪≫ ψ).symm) ≪≫
        Bicategory.whiskerRightIso c' R).inv := by
  rw [← Iso.eq_comp_inv] at hK
  have hφ : φ = π.inv ≫ c.hom ≫ φx ≫ c'.inv ≫ π'.hom := by
    rw [← cancel_mono π'.inv, hu, hx]
    simp
  subst hK hφ
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Category.assoc,
    Bicategory.whiskerRightIso_hom, Bicategory.whiskerRightIso_inv,
    Bicategory.whiskerLeftIso_hom, Bicategory.whiskerLeftIso_inv, Bicategory.comp_whiskerRight,
    Bicategory.whiskerLeft_comp]
  simp [Bicategory.whisker_exchange_assoc]

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} {hC : IsSymmetricMonoidalComplete C}
  {e P z T o : LabelBicat hC oneLabel} (ue : TensorObj hC e e e) (wP : TensorObj hC P z T)
  (R : T ⟶ o) (F : ue.pair ⟶ wP.pair) {FT : e ⟶ T}
  (ρ : (labelHom hC gammaFold ue.fold_eq wP.fold_eq).obj F ≅ FT) {fo : e ⟶ o}

/-- The value of the second component of a triangle over two labels. -/
def sndValue {θ : wP.pair ⟶ wP.pair} (αp : F ≫ θ ⟶ F) :
    ((TensorObj.pairFun ue wP).obj F).2 ≫
        (labelHom hC sndLabel wP.snd_eq wP.snd_eq).obj θ ⟶
      ((TensorObj.pairFun ue wP).obj F).2 :=
  (labelHomCompNat hC sndLabel ue.snd_eq wP.snd_eq wP.snd_eq).inv.app (F, θ) ≫
    (labelHom hC sndLabel ue.snd_eq wP.snd_eq).map αp

/-- The value of the first component of a triangle over two labels. -/
def fstValue {θ : wP.pair ⟶ wP.pair} (αp : F ≫ θ ⟶ F) :
    ((TensorObj.pairFun ue wP).obj F).1 ≫
        (labelHom hC fstLabel wP.fst_eq wP.fst_eq).obj θ ⟶
      ((TensorObj.pairFun ue wP).obj F).1 :=
  (labelHomCompNat hC fstLabel ue.fst_eq wP.fst_eq wP.fst_eq).inv.app (F, θ) ≫
    (labelHom hC fstLabel ue.fst_eq wP.fst_eq).map αp

/-- The fold of a triangle over two labels, read at the boundary on the tensor product. -/
def foldValue {θ : wP.pair ⟶ wP.pair} (αp : F ≫ θ ⟶ F) :
    FT ≫ (labelHom hC gammaFold wP.fold_eq wP.fold_eq).obj θ ⟶ FT :=
  ρ.inv ▷ _ ≫ ((labelHomCompNat hC gammaFold ue.fold_eq wP.fold_eq wP.fold_eq).inv.app (F, θ) ≫
    (labelHom hC gammaFold ue.fold_eq wP.fold_eq).map αp) ≫ ρ.hom

/-- The boundaries of the two components beside each other on the tensor product. -/
abbrev boundaryIso : (TensorObj.tensor ue wP).obj ((TensorObj.pairFun ue wP).obj F) ≅ FT :=
  (TensorObj.pairIso ue wP).app F ≪≫ ρ

variable {θ : wP.pair ⟶ wP.pair} {g : T ⟶ o} (πg : R ≅ g) (A : FT ≫ g ⟶ fo) {l : T ⟶ o}
  (β : l ≅ (labelHom hC gammaFold wP.fold_eq wP.fold_eq).obj θ ≫ g)

/-- The value of the elbow beside a strand, read at the boundaries of the two components. -/
abbrev elbowValue :
    (sideBend ue wP R ((TensorObj.pairFun ue wP).obj F).2).obj
      ((TensorObj.pairFun ue wP).obj F).1 ⟶ fo :=
  (boundaryIso ue wP F ρ).hom ▷ R ≫ FT ◁ πg.hom ≫ A

/-- A row compared with the bending of the first component. -/
abbrev rowIso (q : (labelHom hC sndLabel wP.snd_eq wP.snd_eq).obj θ ≅ 𝟙 z) :
    l ≅ (TensorObj.bendBefore wP wP R).obj ((labelHom hC fstLabel wP.fst_eq wP.fst_eq).obj θ) :=
  (β ≪≫ Bicategory.whiskerRightIso ((TensorObj.pairIso wP wP).app θ).symm g ≪≫
      Bicategory.whiskerLeftIso ((TensorObj.tensor wP wP).obj ((TensorObj.pairFun wP wP).obj θ))
        πg.symm) ≪≫
    Bicategory.whiskerRightIso (TensorObj.tensorConstCongr (Iso.refl _) q) R

/-- **The value on a row is a bent value**: the pasting of the fold of a triangle over two labels,
whose second component is the unit triangle along `q`, and of the value of the elbow is the bent
value of the first component along the comparison of the row. -/
theorem rowValue_eq_bendValue (αp : F ≫ θ ⟶ F)
    (q : (labelHom hC sndLabel wP.snd_eq wP.snd_eq).obj θ ≅ 𝟙 z)
    (hq : sndValue ue wP F αp = _ ◁ q.hom ≫ (ρ_ _).hom) :
    (boundaryIso ue wP F ρ).hom ▷ l ≫ FT ◁ β.hom ≫ (α_ _ _ _).inv ≫
        foldValue ue wP F ρ αp ▷ g ≫ A =
      _ ◁ (rowIso wP R πg β q).hom ≫ bendValue ue wP R _ (elbowValue ue wP R F ρ πg A)
        (fstValue ue wP F αp) := by
  rw [boundaryIso, foldValue]
  refine (pasting_fold_eq ((TensorObj.pairIso ue wP).app F) ρ ((TensorObj.pairIso wP wP).app θ)
    πg β.hom _ A).trans ?_
  have h := pasting_fold_eq_bendValue ue wP R F (elbowValue ue wP R F ρ πg A) αp q.hom hq
  refine Eq.trans (congrArg (_ ≫ ·) ?_) ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
    (Bicategory.whiskerLeft_comp _ _ _).symm))
  refine Eq.trans (congrArg (fun x ↦ (α_ _ _ R).inv ≫ x ▷ R ≫ _) ?_) h
  simp only [foldComp, Iso.trans_hom, Bicategory.whiskerRightIso_hom, Category.assoc,
    Iso.app_inv]
  exact congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans
    (Category.assoc _ _ _).symm)

/-- **A square and the values on its rows.** Let a square of triangles be compared by `β` and `β'`
with the folds of a square of pairs and of the square of the elbow, invertible in the second
component and at the elbow, the values there agreeing along these cells. Then it is the bending of
the first component, and along the same isomorphisms the values on its rows are bent values. -/
theorem exists_isos_bendValue {θ' : wP.pair ⟶ wP.pair} (φ : θ ⟶ θ') {g' : T ⟶ o} (ψ : g ≅ g')
    {l' : T ⟶ o} (β' : l' ≅ (labelHom hC gammaFold wP.fold_eq wP.fold_eq).obj θ' ≫ g')
    {K : l ⟶ l'} (hK : K ≫ β'.hom = β.hom ≫
      (labelHom hC gammaFold wP.fold_eq wP.fold_eq).map φ ▷ g ≫ _ ◁ ψ.hom)
    [IsIso ((labelHom hC sndLabel wP.snd_eq wP.snd_eq).map φ)]
    (αp : F ≫ θ ⟶ F) (αp' : F ≫ θ' ⟶ F)
    (hsnd : sndValue ue wP F αp =
      _ ◁ (labelHom hC sndLabel wP.snd_eq wP.snd_eq).map φ ≫ sndValue ue wP F αp')
    (q : (labelHom hC sndLabel wP.snd_eq wP.snd_eq).obj θ ≅ 𝟙 z)
    (hq : sndValue ue wP F αp = _ ◁ q.hom ≫ (ρ_ _).hom)
    (A' : FT ≫ g' ⟶ fo) (hA : A = FT ◁ ψ.hom ≫ A') :
    ∃ (i : l ≅ (TensorObj.bendBefore wP wP R).obj
        ((labelHom hC fstLabel wP.fst_eq wP.fst_eq).obj θ))
      (j : l' ≅ (TensorObj.bendBefore wP wP R).obj
        ((labelHom hC fstLabel wP.fst_eq wP.fst_eq).obj θ')),
      K = i.hom ≫ (TensorObj.bendBefore wP wP R).map
          ((labelHom hC fstLabel wP.fst_eq wP.fst_eq).map φ) ≫ j.inv ∧
      (boundaryIso ue wP F ρ).hom ▷ l ≫ FT ◁ β.hom ≫ (α_ _ _ _).inv ≫
          foldValue ue wP F ρ αp ▷ g ≫ A =
        _ ◁ i.hom ≫ bendValue ue wP R _ (elbowValue ue wP R F ρ πg A) (fstValue ue wP F αp) ∧
      (boundaryIso ue wP F ρ).hom ▷ l' ≫ FT ◁ β'.hom ≫ (α_ _ _ _).inv ≫
          foldValue ue wP F ρ αp' ▷ g' ≫ A' =
        _ ◁ j.hom ≫ bendValue ue wP R _ (elbowValue ue wP R F ρ πg A) (fstValue ue wP F αp') := by
  let q' := (asIso ((labelHom hC sndLabel wP.snd_eq wP.snd_eq).map φ)).symm ≪≫ q
  have hq' : sndValue ue wP F αp' = _ ◁ q'.hom ≫ (ρ_ _).hom := by
    rw [Iso.trans_hom, Bicategory.whiskerLeft_comp, Category.assoc, ← hq, hsnd,
      ← Bicategory.whiskerLeft_comp_assoc]
    simp
  have hα : elbowValue ue wP R F ρ (πg ≪≫ ψ) A' = elbowValue ue wP R F ρ πg A := by
    simp [elbowValue, hA]
  refine ⟨rowIso wP R πg β q, rowIso wP R (πg ≪≫ ψ) β' q', ?_,
    rowValue_eq_bendValue ue wP R F ρ πg A β αp q hq,
    (rowValue_eq_bendValue ue wP R F ρ (πg ≪≫ ψ) A' β' αp' q' hq').trans
      (congrArg (fun a ↦ _ ◁ _ ≫ bendValue ue wP R _ a _) hα)⟩
  have hmap := TensorObj.map_eq_of_snd wP q q' ((labelHom hC fstLabel wP.fst_eq wP.fst_eq).map φ)
    ((labelHom hC sndLabel wP.snd_eq wP.snd_eq).map φ) (by simp [q'])
  have hB : (TensorObj.bendBefore wP wP R).map
      ((labelHom hC fstLabel wP.fst_eq wP.fst_eq).map φ) =
      (TensorObj.tensor wP wP).map (((labelHom hC fstLabel wP.fst_eq wP.fst_eq).map φ,
          𝟙 (𝟙 z)) : ((labelHom hC fstLabel wP.fst_eq wP.fst_eq).obj θ, 𝟙 z) ⟶
            ((labelHom hC fstLabel wP.fst_eq wP.fst_eq).obj θ', 𝟙 z)) ▷ R := by
    simp [TensorObj.bendBefore, Bicategory.compose, TensorObj.tensorAt]
  rw [hB]
  exact conjugate_rows β β' ((TensorObj.pairIso wP wP).app θ) ((TensorObj.pairIso wP wP).app θ')
    (TensorObj.tensorConstCongr (Iso.refl _) q) (TensorObj.tensorConstCongr (Iso.refl _) q') πg ψ
    hK ((TensorObj.pairIso wP wP).inv.naturality φ) hmap

end FusionFieldTheory.Extension

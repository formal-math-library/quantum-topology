/-
Conjugate cells over two labels at a pair of regular boundaries.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.BendEquivalence
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.ListValues
import Canon.FusionFieldTheory.Proofs.Boundary.MiddleDegrees
import Mathlib.Tactic.CategoryTheory.BicategoryCoherence
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Conjugate cells over two labels

Cells over two labels whose first images and folds are conjugate to given families of cells move,
by invertible 1-morphisms over two labels, to a pair of regular boundaries. So when the first
family becomes a faithful action on the regular boundary and the second component becomes the
regular boundary, the other family becomes the translations of the regular boundary of the product
with the degrees of this action.

## Main results

* `FusionFieldTheory.Boundary.exists_pair_lift`: invertible 1-morphisms over two labels.
* `FusionFieldTheory.Boundary.exists_conjugateDegrees`: **the degrees of conjugate cells.**
-/

open CategoryTheory TensorCat TensorCat.FinBimodCat TensorCat.VecG
  CobordismLow.DimensionTwo.DualPart HigherCat
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Boundary

open TensorCat.FinTensorCat (vect)

universe w₁ v₁ u₁ w₂ v₂ u₂

section Bicategory

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {a a' b b' p q : B}

/-- Cells are determined by their whiskering on the right with an invertible 1-morphism. -/
theorem whiskerRight_injective {f g : a ⟶ b} {D : b ⟶ b'} (hD : IsInvertible D) {η θ : f ⟶ g}
    (h : η ▷ D = θ ▷ D) : η = θ := by
  obtain ⟨D', ⟨e⟩, -⟩ := hD
  have key : ∀ σ : f ⟶ g,
      σ = (ρ_ f).inv ≫ f ◁ e.hom ≫ (α_ f D D').inv ≫ (σ ▷ D) ▷ D' ≫ (α_ g D D').hom ≫
        g ◁ e.inv ≫ (ρ_ g).hom := fun σ ↦ by
    rw [Bicategory.associator_naturality_left_assoc, Iso.inv_hom_id_assoc,
      Bicategory.whisker_exchange_assoc, ← Bicategory.whiskerLeft_comp_assoc, e.hom_inv_id]
    simp
  rw [key η, key θ, h]

/-- Cells are determined by their whiskering on the left with an invertible 1-morphism. -/
theorem whiskerLeft_injective {f g : a ⟶ b} {D : a' ⟶ a} (hD : IsInvertible D) {η θ : f ⟶ g}
    (h : D ◁ η = D ◁ θ) : η = θ := by
  obtain ⟨D', -, ⟨e⟩⟩ := hD
  have key : ∀ σ : f ⟶ g,
      σ = (λ_ f).inv ≫ e.inv ▷ f ≫ (α_ D' D f).hom ≫ D' ◁ (D ◁ σ) ≫ (α_ D' D g).inv ≫
        e.hom ▷ g ≫ (λ_ g).hom := fun σ ↦ by
    rw [Bicategory.associator_inv_naturality_right_assoc, Iso.hom_inv_id_assoc,
      Bicategory.whisker_exchange_assoc, ← Bicategory.comp_whiskerRight_assoc, e.inv_hom_id]
    simp
  rw [key η, key θ, h]

/-- Conjugate cells are conjugate between further 1-morphisms. -/
theorem exists_conj_whisker {s : a ⟶ b} {t : a' ⟶ b'} {D₀ : a ⟶ a'} {D₁ : b ⟶ b'} {D₁' : b' ⟶ b}
    (e : 𝟙 b ≅ D₁ ≫ D₁') (κ : s ≫ D₁ ≅ D₀ ≫ t) (X₀ : p ⟶ a) (X₁ : b ⟶ q) :
    ∃ L : X₀ ≫ s ≫ X₁ ≅ (X₀ ≫ D₀) ≫ t ≫ D₁' ≫ X₁,
      ∀ (A : s ⟶ s) (C : t ⟶ t), A ▷ D₁ ≫ κ.hom = κ.hom ≫ D₀ ◁ C →
        X₀ ◁ A ▷ X₁ ≫ L.hom = L.hom ≫ (X₀ ≫ D₀) ◁ C ▷ (D₁' ≫ X₁) := by
  let J : s ≅ (D₀ ≫ t) ≫ D₁' := (ρ_ s).symm ≪≫ Bicategory.whiskerLeftIso s e ≪≫
    (α_ s D₁ D₁').symm ≪≫ Bicategory.whiskerRightIso κ D₁'
  refine ⟨Bicategory.whiskerLeftIso X₀ (Bicategory.whiskerRightIso J X₁) ≪≫
    Bicategory.whiskerLeftIso X₀ (α_ _ D₁' X₁) ≪≫
      Bicategory.whiskerLeftIso X₀ (α_ D₀ t _) ≪≫ (α_ X₀ D₀ _).symm, fun A C h ↦ ?_⟩
  have hJ : A ≫ J.hom = J.hom ≫ (D₀ ◁ C) ▷ D₁' := by
    simp only [J, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom,
      Bicategory.whiskerRightIso_hom, Category.assoc, ← Bicategory.comp_whiskerRight, ← h]
    rw [Bicategory.comp_whiskerRight, ← Bicategory.associator_inv_naturality_left_assoc,
      Bicategory.whisker_exchange_assoc]
    simp
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom,
    Bicategory.whiskerRightIso_hom, Category.assoc]
  rw [← Bicategory.whiskerLeft_comp_assoc, ← Bicategory.comp_whiskerRight, hJ,
    Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp_assoc]
  congr 1
  bicategory

/-- Conjugate cells read through isomorphisms of the outer 1-morphisms. -/
theorem whiskerLeft_whiskerRight_comp {U U' : p ⟶ a} {V V' : b ⟶ q} {t : a ⟶ b} (i : U ≅ U')
    (j : V ≅ V') (C : t ⟶ t) :
    U ◁ C ▷ V ≫ (i.hom ▷ (t ≫ V) ≫ U' ◁ t ◁ j.hom) =
      (i.hom ▷ (t ≫ V) ≫ U' ◁ t ◁ j.hom) ≫ U' ◁ C ▷ V' := by
  rw [Bicategory.whisker_exchange_assoc, Category.assoc, ← Bicategory.whiskerLeft_comp,
    ← Bicategory.whiskerLeft_comp, Bicategory.whisker_exchange]

/-- A pseudofunctor carries conjugates to conjugates. -/
theorem exists_map_whisker {B' : Type u₂} [Bicategory.{w₂, v₂} B'] (F : Pseudofunctor B B')
    {P : a ⟶ p}
    {Q : q ⟶ b} (f : p ⟶ q) {X : F.obj a ⟶ F.obj p} {X' : F.obj q ⟶ F.obj b}
    (iP : F.map P ≅ X) (iQ : F.map Q ≅ X') :
    ∃ K : F.map (P ≫ f ≫ Q) ≅ X ≫ F.map f ≫ X',
      ∀ η : f ⟶ f, F.map₂ (P ◁ η ▷ Q) ≫ K.hom = K.hom ≫ X ◁ F.map₂ η ▷ X' := by
  refine ⟨F.mapComp P (f ≫ Q) ≪≫ Bicategory.whiskerLeftIso _ (F.mapComp f Q) ≪≫
    Bicategory.whiskerRightIso iP _ ≪≫
      Bicategory.whiskerLeftIso _ (Bicategory.whiskerLeftIso _ iQ), fun η ↦ ?_⟩
  rw [Pseudofunctor.map₂_whisker_left, Pseudofunctor.map₂_whisker_right]
  simp only [Iso.trans_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom,
    Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Bicategory.whiskerLeft_comp_assoc, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, Bicategory.whiskerLeft_comp_assoc, whiskerLeft_whiskerRight_comp iP iQ,
    Category.assoc]

/-- Functors carry conjugate cells to conjugate cells. -/
theorem map_conj {C : Type*} [Category C] {C' : Type*} [Category C'] (F : C ⥤ C') {X Y : C}
    {Z : C'} {m : X ⟶ X} {m' : Y ⟶ Y} {K : Z ⟶ Z} (i : X ≅ Y) (j : F.obj Y ≅ Z)
    (h : m ≫ i.hom = i.hom ≫ m') (hj : F.map m' ≫ j.hom = j.hom ≫ K) :
    F.map m ≫ (F.mapIso i ≪≫ j).hom = (F.mapIso i ≪≫ j).hom ≫ K := by
  simp only [Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
  rw [← hj, ← F.map_comp_assoc, h, F.map_comp_assoc]

end Bicategory

variable {T : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {hT : IsSymmetricMonoidalComplete T}

/-- Images of conjugates by 1-morphisms with named images. -/
theorem exists_labelHom_whisker {m m' : SegalGamma} (g : m ⟶ m') {x p q y : LabelBicat hT m}
    {a c d b : LabelBicat hT m'} (hx : (labelMap hT g).obj x = a)
    (hp : (labelMap hT g).obj p = c) (hq : (labelMap hT g).obj q = d)
    (hy : (labelMap hT g).obj y = b) {P : x ⟶ p} {Q : q ⟶ y} (f : p ⟶ q) {X : a ⟶ c} {X' : d ⟶ b}
    (iP : (labelHom hT g hx hp).obj P ≅ X) (iQ : (labelHom hT g hq hy).obj Q ≅ X') :
    ∃ K : (labelHom hT g hx hy).obj (P ≫ f ≫ Q) ≅ X ≫ (labelHom hT g hp hq).obj f ≫ X',
      ∀ η : f ⟶ f, (labelHom hT g hx hy).map (P ◁ η ▷ Q) ≫ K.hom =
        K.hom ≫ X ◁ (labelHom hT g hp hq).map η ▷ X' := by
  subst hx hp hq hy
  exact exists_map_whisker (labelMap hT g) (P := P) (Q := Q) f (X := X) (X' := X') iP iQ

/-- **Invertible 1-morphisms over two labels** have any invertible components. -/
theorem exists_pair_lift {a b c a' b' c' : LabelBicat hT oneLabel} (w : TensorObj hT a b c)
    (w' : TensorObj hT a' b' c') {U : a ⟶ a'} {V : b ⟶ b'} (hU : IsInvertible U)
    (hV : IsInvertible V) :
    ∃ Q : w.pair ⟶ w'.pair, IsInvertible Q ∧
      Nonempty ((labelHom hT fstLabel w.fst_eq w'.fst_eq).obj Q ≅ U) ∧
      Nonempty ((labelHom hT sndLabel w.snd_eq w'.snd_eq).obj Q ≅ V) := by
  obtain ⟨U', ⟨i⟩, ⟨j⟩⟩ := hU
  obtain ⟨V', ⟨i'⟩, ⟨j'⟩⟩ := hV
  let Q := (TensorObj.pairFun w w').objPreimage (U, V)
  let Q' := (TensorObj.pairFun w' w).objPreimage (U', V')
  let eQ := (TensorObj.pairFun w w').objObjPreimageIso (U, V)
  let eQ' := (TensorObj.pairFun w' w).objObjPreimageIso (U', V')
  have f₁ := (CategoryTheory.Prod.fst _ _).mapIso eQ
  have f₂ := (CategoryTheory.Prod.snd _ _).mapIso eQ
  have f₁' := (CategoryTheory.Prod.fst _ _).mapIso eQ'
  have f₂' := (CategoryTheory.Prod.snd _ _).mapIso eQ'
  refine ⟨Q, ⟨Q', ⟨(TensorObj.pairFun w w).preimageIso (Iso.prod ?_ ?_)⟩,
    ⟨(TensorObj.pairFun w' w').preimageIso (Iso.prod ?_ ?_)⟩⟩, ⟨f₁⟩, ⟨f₂⟩⟩
  · exact labelHomId hT fstLabel w.fst_eq ≪≫ i ≪≫ Bicategory.whiskerRightIso f₁.symm _ ≪≫
      Bicategory.whiskerLeftIso _ f₁'.symm ≪≫
        ((labelHomCompNat hT fstLabel w.fst_eq w'.fst_eq w.fst_eq).app (Q, Q')).symm
  · exact labelHomId hT sndLabel w.snd_eq ≪≫ i' ≪≫ Bicategory.whiskerRightIso f₂.symm _ ≪≫
      Bicategory.whiskerLeftIso _ f₂'.symm ≪≫
        ((labelHomCompNat hT sndLabel w.snd_eq w'.snd_eq w.snd_eq).app (Q, Q')).symm
  · exact (labelHomCompNat hT fstLabel w'.fst_eq w.fst_eq w'.fst_eq).app (Q', Q) ≪≫
      Bicategory.whiskerLeftIso _ f₁ ≪≫ Bicategory.whiskerRightIso f₁' _ ≪≫ j ≪≫
        (labelHomId hT fstLabel w'.fst_eq).symm
  · exact (labelHomCompNat hT sndLabel w'.snd_eq w.snd_eq w'.snd_eq).app (Q', Q) ≪≫
      Bicategory.whiskerLeftIso _ f₂ ≪≫ Bicategory.whiskerRightIso f₂' _ ≪≫ j' ≪≫
        (labelHomId hT sndLabel w'.snd_eq).symm

section Degrees

variable {k : Type} [Field k] (R : Dualizable.TCReading k (LabelBicat hT oneLabel))
  {G : Type} [Group G] [Finite G] {ω : groupCohomology.mulCocycles₃ G kˣ}
  {E : FinTensorCat.{0, 0, 1} k}
  (P : FinTensorCat.Product (VecG.finTensorCat k ω) (VecG.finTensorCat k ω).mop E)
  (ue : TensorObj hT (R.pt (vect k)) (R.pt (vect k)) (R.pt (vect k)))
  (wm : TensorObj hT (R.pt (VecG.finTensorCat k ω)) (R.pt (VecG.finTensorCat k ω).mop) (R.pt E))

/-- **The degrees of conjugate cells.** Let cells over two labels have first images conjugate to
a family `α` and folds conjugate to a family `β`. When invertible 1-morphisms carry `α` to a
faithful action on the regular boundary and the second component to the regular boundary, some
invertible 1-morphisms carry `β`, along one identification, to translations by external products
of the lines of this action with some lines. -/
theorem exists_conjugateDegrees {a b a' b' c₁ c' c₂ d₁ d' d₂ : LabelBicat hT oneLabel}
    (wp : TensorObj hT c₁ c' c₂) (wq : TensorObj hT d₁ d' d₂) (f : wp.pair ⟶ wq.pair)
    {u : a ⟶ b} {w : a' ⟶ b'} {D₀ : c₁ ⟶ a} {D₁ : d₁ ⟶ b}
    (κ : (labelHom hT fstLabel wp.fst_eq wq.fst_eq).obj f ≫ D₁ ≅ D₀ ≫ u) {E₀ : c₂ ⟶ a'}
    {E₁ : d₂ ⟶ b'} (κ' : (labelHom hT gammaFold wp.fold_eq wq.fold_eq).obj f ≫ E₁ ≅ E₀ ≫ w)
    (hD₀ : IsInvertible D₀) (hD₁ : IsInvertible D₁) (hE₀ : IsInvertible E₀)
    (hE₁ : IsInvertible E₁) {U₀ : R.pt (vect k) ⟶ a} {U₁ : b ⟶ R.pt (VecG.finTensorCat k ω)}
    (hU₀ : IsInvertible U₀) (hU₁ : IsInvertible U₁)
    (iu : U₀ ≫ u ≫ U₁ ≅ R.one (vectRegular (VecG.finTensorCat k ω)))
    {V₀ : R.pt (vect k) ⟶ c'} {V₁ : d' ⟶ R.pt (VecG.finTensorCat k ω).mop}
    (hV₀ : IsInvertible V₀) (hV₁ : IsInvertible V₁)
    (iv : V₀ ≫ (labelHom hT sndLabel wp.snd_eq wq.snd_eq).obj f ≫ V₁ ≅
      R.one (vectRegular (VecG.finTensorCat k ω).mop))
    (ju : (TensorObj.tensor ue wm).obj (R.one (vectRegular (VecG.finTensorCat k ω)),
      R.one (vectRegular (VecG.finTensorCat k ω).mop)) ≅ R.one (vectRegular E))
    (hju : ∀ (h : vectRegular (VecG.finTensorCat k ω) ⟶ vectRegular (VecG.finTensorCat k ω))
      (a : (VecG.finTensorCat k ω).carrier),
      Nonempty (h.toFunctor.obj (MonoidalCategoryStruct.tensorUnit
        (VecG.finTensorCat k ω).carrier) ≅ a) →
        ∃ F : vectRegular E ⟶ vectRegular E,
          (TensorObj.tensor ue wm).map (Prod.mkHom (R.two h) (𝟙 _)) ≫ ju.hom =
              ju.hom ≫ R.two F ∧
            Nonempty (F.toFunctor.obj (MonoidalCategoryStruct.tensorUnit E.carrier) ≅
              P.functor.obj (a, MonoidalCategoryStruct.tensorUnit _)))
    (jv : (TensorObj.tensor ue wm).obj (R.one (vectRegular (VecG.finTensorCat k ω)),
      R.one (vectRegular (VecG.finTensorCat k ω).mop)) ≅ R.one (vectRegular E))
    (hjv : ∀ (h : vectRegular (VecG.finTensorCat k ω).mop ⟶
        vectRegular (VecG.finTensorCat k ω).mop) (b : (VecG.finTensorCat k ω).mop.carrier),
      Nonempty (h.toFunctor.obj (MonoidalCategoryStruct.tensorUnit
        (VecG.finTensorCat k ω).mop.carrier) ≅ b) →
        ∃ F : vectRegular E ⟶ vectRegular E,
          (TensorObj.tensor ue wm).map (Prod.mkHom (𝟙 _) (R.two h)) ≫ jv.hom =
              jv.hom ≫ R.two F ∧
            Nonempty (F.toFunctor.obj (MonoidalCategoryStruct.tensorUnit E.carrier) ≅
              P.functor.obj (MonoidalCategoryStruct.tensorUnit _, b)))
    (α : G → (u ⟶ u)) (hα : ∀ g h, α g ≫ α h = α (g * h)) (hα' : Function.Injective α)
    (β : G → (w ⟶ w)) (η : G → (f ⟶ f)) [∀ g, IsIso (η g)]
    (hηα : ∀ g, (labelHom hT fstLabel wp.fst_eq wq.fst_eq).map (η g) ▷ D₁ ≫ κ.hom =
      κ.hom ≫ D₀ ◁ α g)
    (hηβ : ∀ g, (labelHom hT gammaFold wp.fold_eq wq.fold_eq).map (η g) ▷ E₁ ≫ κ'.hom =
      κ'.hom ≫ E₀ ◁ β g) :
    ∃ (W₀ : R.pt (vect k) ⟶ a') (W₁ : b' ⟶ R.pt E) (j : W₀ ≫ w ≫ W₁ ≅ R.one (vectRegular E))
      (φ : G ≃* G), IsInvertible W₀ ∧ IsInvertible W₁ ∧
        ∀ g, ∃ (F : vectRegular E ⟶ vectRegular E) (y : G),
          W₀ ◁ β g ▷ W₁ = j.hom ≫ R.two F ≫ j.inv ∧
            Nonempty (F.toFunctor.obj (MonoidalCategoryStruct.tensorUnit E.carrier) ≅
              P.functor.obj (single k ω (φ g)⁻¹, MonoidalOpposite.mop (single k ω y))) := by
  obtain ⟨D₀', ⟨eD₀⟩, ⟨eD₀'⟩⟩ := hD₀
  obtain ⟨D₁', ⟨eD₁⟩, ⟨eD₁'⟩⟩ := hD₁
  obtain ⟨E₁', ⟨eE₁⟩, ⟨eE₁'⟩⟩ := hE₁
  -- the 1-morphisms over two labels to the pair of regular boundaries
  obtain ⟨P₀, hP₀, ⟨p₀⟩, ⟨p₀'⟩⟩ := exists_pair_lift ue wp
    (hU₀.comp (show IsInvertible D₀' from ⟨D₀, ⟨eD₀'.symm⟩, ⟨eD₀.symm⟩⟩)) hV₀
  obtain ⟨P₁, hP₁, ⟨p₁⟩, ⟨p₁'⟩⟩ := exists_pair_lift wq wm
    ((show IsInvertible D₁ from ⟨D₁', ⟨eD₁⟩, ⟨eD₁'⟩⟩).comp hU₁) hV₁
  obtain ⟨K₁, hK₁⟩ := exists_labelHom_whisker fstLabel ue.fst_eq wp.fst_eq wq.fst_eq wm.fst_eq
    f p₀ p₁
  obtain ⟨K₂, hK₂⟩ := exists_labelHom_whisker gammaFold ue.fold_eq wp.fold_eq wq.fold_eq
    wm.fold_eq (P := P₀) (Q := P₁) f (Iso.refl _) (Iso.refl _)
  -- the first images
  obtain ⟨L₁, hL₁⟩ := exists_conj_whisker eD₁ κ (U₀ ≫ D₀') (D₁ ≫ U₁)
  let i₀ : (U₀ ≫ D₀') ≫ D₀ ≅ U₀ :=
    α_ _ _ _ ≪≫ Bicategory.whiskerLeftIso U₀ eD₀' ≪≫ ρ_ U₀
  let i₁ : D₁' ≫ D₁ ≫ U₁ ≅ U₁ :=
    (α_ _ _ _).symm ≪≫ Bicategory.whiskerRightIso eD₁' U₁ ≪≫ λ_ U₁
  let M : (labelHom hT fstLabel ue.fst_eq wm.fst_eq).obj (P₀ ≫ f ≫ P₁) ≅ U₀ ≫ u ≫ U₁ :=
    K₁ ≪≫ L₁ ≪≫ Bicategory.whiskerRightIso i₀ _ ≪≫
      Bicategory.whiskerLeftIso U₀ (Bicategory.whiskerLeftIso u i₁)
  have hM : ∀ g, (labelHom hT fstLabel ue.fst_eq wm.fst_eq).map (P₀ ◁ η g ▷ P₁) ≫ M.hom =
      M.hom ≫ U₀ ◁ α g ▷ U₁ := fun g ↦ by
    simp only [M, Iso.trans_hom, Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom,
      reassoc_of% (hK₁ (η g)), reassoc_of% (hL₁ _ _ (hηα g)), Category.assoc]
    rw [whiskerLeft_whiskerRight_comp i₀ i₁, Category.assoc]
  have hA : ∀ g, (labelHom hT fstLabel ue.fst_eq wm.fst_eq).map (P₀ ◁ η g ▷ P₁) =
      M.hom ≫ U₀ ◁ α g ▷ U₁ ≫ M.inv := fun g ↦ by
    rw [← reassoc_of% (hM g), Iso.hom_inv_id, Category.comp_id]
  -- the second component
  let N : (labelHom hT sndLabel ue.snd_eq wm.snd_eq).obj (P₀ ≫ f ≫ P₁) ≅
      R.one (vectRegular (VecG.finTensorCat k ω).mop) :=
    (exists_labelHom_whisker sndLabel ue.snd_eq wp.snd_eq wq.snd_eq wm.snd_eq f p₀' p₁').choose ≪≫
      iv
  let S : (TensorObj.tensor ue wm).obj ((TensorObj.pairFun ue wm).obj (P₀ ≫ f ≫ P₁)) ≅
      (TensorObj.tensor ue wm).obj (R.one (vectRegular (VecG.finTensorCat k ω)),
        R.one (vectRegular (VecG.finTensorCat k ω).mop)) :=
    (TensorObj.tensor ue wm).mapIso (Iso.prod (M ≪≫ iu) N)
  obtain ⟨j, φ, hj⟩ := exists_middleDegrees R P (P₀ ≫ f ≫ P₁) (M ≪≫ iu) N (S ≪≫ ju)
    (fun h a ha ↦ by
      obtain ⟨F, hF, hF'⟩ := hju h a ha
      refine ⟨F, ?_, hF'⟩
      exact map_conj (TensorObj.tensor ue wm) _ ju (Prod.ext (by simp) (by simp)) hF)
    (S ≪≫ jv)
    (fun h b hb ↦ by
      obtain ⟨F, hF, hF'⟩ := hjv h b hb
      refine ⟨F, ?_, hF'⟩
      exact map_conj (TensorObj.tensor ue wm) _ jv (Prod.ext (by simp) (by simp)) hF)
    (fun g ↦ P₀ ◁ η g ▷ P₁)
    (fun g h ↦ by
      rw [hA g, hA h, hA (g * h), ← hα g h]
      simp)
    (fun g h e ↦ hα' (whiskerRight_injective hU₁ (whiskerLeft_injective hU₀ (by
      simpa [hA] using e))))
  -- the folds
  obtain ⟨L₂, hL₂⟩ := exists_conj_whisker eE₁ κ'
    ((labelHom hT gammaFold ue.fold_eq wp.fold_eq).obj P₀)
    ((labelHom hT gammaFold wq.fold_eq wm.fold_eq).obj P₁)
  refine ⟨_, _, (K₂ ≪≫ L₂).symm ≪≫ j, φ,
    (isInvertible_labelHom gammaFold ue.fold_eq wp.fold_eq hP₀).comp hE₀,
    (show IsInvertible E₁' from ⟨E₁, ⟨eE₁'.symm⟩, ⟨eE₁.symm⟩⟩).comp
      (isInvertible_labelHom gammaFold wq.fold_eq wm.fold_eq hP₁), fun g ↦ ?_⟩
  obtain ⟨F, y, hF, hF'⟩ := hj g
  refine ⟨F, y, ?_, hF'⟩
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Category.assoc,
    ← reassoc_of% hF, reassoc_of% (hK₂ (η g)), Iso.inv_hom_id_assoc]
  rw [hL₂ _ _ (hηβ g), Iso.inv_hom_id_assoc]

end Degrees

end FusionFieldTheory.Boundary

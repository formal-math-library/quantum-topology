/-
Components of symmetric monoidal transformations and modifications at dualizable objects.
-/
import Canon.CategoryTheory.Bicategory.Basic
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricModification
import Canon.Lemmas.Bicategory.CuspTransposition
import Canon.Lemmas.Bicategory.HomotopyCategoryMonoidal
import Canon.Lemmas.Bicategory.MapDualPair
import Canon.Lemmas.Bicategory.WhiskerCancel
import Canon.Lemmas.Bicategory.WhiskerEquivalence
import Mathlib.CategoryTheory.Products.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Components at dualizable objects

Let `x` be an object with a dual in a symmetric monoidal bicategory `B`. A symmetric monoidal
transformation of homomorphisms out of `B` has an equivalence as its component at `x`, and a
symmetric monoidal modification has an invertible 2-cell there.

The component `f` at `x` and the component `h` at the dual carry the evaluation and the
coevaluation of the values of the source to those of the target, so in the homotopy category the
transpose `g` of `h` is inverse to `f`. Whiskering with a representative of `g` factors through
tensoring with `h` and applying the evaluation. Under that functor the component of a modification
becomes a split monomorphism, and under the same functor formed from the target a split
epimorphism, so it is invertible.

## Main results

* `SymmetricMonoidalTransformation.isEquivalence_app_left`,
  `SymmetricMonoidalTransformation.isEquivalence_app`: components of transformations.
* `SymmetricMonoidalTransformation.Modification.isIso_app_left`,
  `SymmetricMonoidalTransformation.Modification.isIso_app`: components of modifications.
-/

universe w₁ v₁ u₁ w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace CategoryTheory.MonoidalCategory

variable {C : Type*} [Category C] [MonoidalCategory C] {x y x' y' : C}

/-- Morphisms `f : x ⟶ x'` and `h : y ⟶ y'` which carry one exact pairing of `(y, x)` to one of
`(y', x')` have `f` invertible, with inverse the transpose of `h`. -/
theorem transpose_inverse_of_pairings (ε : x ⊗ y ⟶ 𝟙_ C) (η : 𝟙_ C ⟶ y ⊗ x)
    (ε' : x' ⊗ y' ⟶ 𝟙_ C) (η' : 𝟙_ C ⟶ y' ⊗ x')
    (z : x ◁ η ≫ (α_ x y x).inv ≫ ε ▷ x = (ρ_ x).hom ≫ (λ_ x).inv)
    (z' : x' ◁ η' ≫ (α_ x' y' x').inv ≫ ε' ▷ x' = (ρ_ x').hom ≫ (λ_ x').inv)
    (f : x ⟶ x') (h : y ⟶ y') (hε : (f ⊗ₘ h) ≫ ε' = ε) (hη : η ≫ (h ⊗ₘ f) = η') :
    let g := (ρ_ x').inv ≫ x' ◁ η ≫ (α_ x' y x).inv ≫ (x' ◁ h ≫ ε') ▷ x ≫ (λ_ x).hom
    f ≫ g = 𝟙 x ∧ g ≫ f = 𝟙 x' := by
  constructor
  · calc f ≫ _ = (ρ_ x).inv ≫ (f ▷ 𝟙_ C ≫ x' ◁ η) ≫ (α_ x' y x).inv ≫
          (x' ◁ h ≫ ε') ▷ x ≫ (λ_ x).hom := by monoidal
      _ = (ρ_ x).inv ≫ x ◁ η ≫ (α_ x y x).inv ≫ (f ▷ y ≫ x' ◁ h ≫ ε') ▷ x ≫ (λ_ x).hom := by
          rw [← whisker_exchange]; monoidal
      _ = (ρ_ x).inv ≫ (x ◁ η ≫ (α_ x y x).inv ≫ ε ▷ x) ≫ (λ_ x).hom := by
          rw [← tensorHom_def_assoc, hε]; monoidal
      _ = 𝟙 x := by rw [z]; simp
  · calc _ ≫ f = (ρ_ x').inv ≫ x' ◁ η ≫ (α_ x' y x).inv ≫ (x' ◁ h ≫ ε') ▷ x ≫ 𝟙_ C ◁ f ≫
          (λ_ x').hom := by monoidal
      _ = (ρ_ x').inv ≫ x' ◁ η ≫ (α_ x' y x).inv ≫ (x' ◁ h) ▷ x ≫ ((x' ⊗ y') ◁ f ≫ ε' ▷ x') ≫
          (λ_ x').hom := by
          rw [whisker_exchange]; monoidal
      _ = (ρ_ x').inv ≫ x' ◁ (η ≫ (h ⊗ₘ f)) ≫ (α_ x' y' x').inv ≫ ε' ▷ x' ≫ (λ_ x').hom := by
          rw [tensorHom_def]; monoidal
      _ = 𝟙 x' := by rw [hη, reassoc_of% z']; simp

end CategoryTheory.MonoidalCategory

namespace CategoryTheory.Bicategory

/-- A conjugate of a left whiskering of `x` is invertible after a right whiskering by `k` if `x`
is. -/
theorem isIso_conj_whiskerRight {C : Type u} [Bicategory.{w, v} C] {a b c d : C} (f : a ⟶ b)
    {g g' : b ⟶ c} (x : g ⟶ g') (k : c ⟶ d) (hx : IsIso (x ▷ k)) {p p' : a ⟶ c}
    (i : p ≅ f ≫ g) (i' : p' ≅ f ≫ g') : IsIso ((i.hom ≫ f ◁ x ≫ i'.inv) ▷ k) := by
  simp only [comp_whiskerRight, whisker_assoc]
  infer_instance

namespace SymMonBicat

variable (N : SymMonBicat.{w, v, u})

/-- Tensoring with a fixed 1-cell `k` on the right, as a functor of hom-categories. -/
abbrev tensorWith {A A' : N.carrier} (k : A ⟶ A') (Y Z : N.carrier) :
    (Y ⟶ Z) ⥤ (N.monoidal.tensorObj Y A ⟶ N.monoidal.tensorObj Z A') :=
  CategoryTheory.Prod.sectL (Y ⟶ Z) k ⋙ N.monoidal.tensor.mapFunctor (Y, A) (Z, A')

/-- Tensoring with `k` and composing with `r ⊗ k'` is composing with `r` and tensoring with
`k ≫ k'`. -/
def tensorWithPostcomp {A A' A'' Y Z Z' : N.carrier} (k : A ⟶ A') (r : Z ⟶ Z')
    (k' : A' ⟶ A'') :
    N.tensorWith k Y Z ⋙ (postcomposing _ _ _).obj (N.monoidal.tensorHom r k') ≅
      (postcomposing Y Z Z').obj r ⋙ N.tensorWith (k ≫ k') Y Z' :=
  NatIso.ofComponents (fun f => (N.monoidal.tensor.mapComp (f ×ₘ k) (r ×ₘ k')).symm)
    fun {f f'} x => by
    have h := N.monoidal.tensor.map₂_whisker_right
      (show (f ×ₘ k) ⟶ (f' ×ₘ k) from x ×ₘ 𝟙 k) (r ×ₘ k')
    show N.monoidal.tensor.map₂ (show (f ×ₘ k) ⟶ (f' ×ₘ k) from x ×ₘ 𝟙 k) ▷
          N.monoidal.tensor.map (r ×ₘ k') ≫ (N.monoidal.tensor.mapComp _ _).inv =
      (N.monoidal.tensor.mapComp _ _).inv ≫ N.monoidal.tensor.map₂ ((x ▷ r) ×ₘ 𝟙 (k ≫ k'))
    rw [show ((x ▷ r) ×ₘ 𝟙 (k ≫ k') : ((f ≫ r) ×ₘ (k ≫ k')) ⟶ ((f' ≫ r) ×ₘ (k ≫ k'))) =
      (show (f ×ₘ k) ⟶ (f' ×ₘ k) from x ×ₘ 𝟙 k) ▷ (r ×ₘ k') from
        Prod.ext rfl (id_whiskerRight k k').symm, h]
    simp

/-- Isomorphic 1-cells give isomorphic functors of tensoring with them. -/
def tensorWithCongr {A A' Y Z : N.carrier} {k k' : A ⟶ A'} (i : k ≅ k') :
    N.tensorWith k Y Z ≅ N.tensorWith k' Y Z :=
  Functor.isoWhiskerRight (NatIso.ofComponents (fun f => Iso.prod (Iso.refl f) i)
    fun _ => Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.id_comp _).trans (Category.comp_id _).symm)) _

/-- Tensoring with `h` and applying `e` is tensoring with an identity and applying
`(𝟙 ⊗ h) ≫ e`. -/
def tensorWithSplit {A A' Y Z W : N.carrier} (h : A ⟶ A')
    (e : N.monoidal.tensorObj Z A' ⟶ W) :
    N.tensorWith (𝟙 A) Y Z ⋙
        (postcomposing _ _ _).obj (N.monoidal.tensorHom (𝟙 Z) h ≫ e) ≅
      N.tensorWith h Y Z ⋙ (postcomposing _ _ _).obj e :=
  Functor.isoWhiskerLeft _ (associatorNatIsoLeft _ (N.monoidal.tensorHom (𝟙 Z) h) e).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (N.tensorWithPostcomp (𝟙 A) (𝟙 Z) h ≪≫
      Functor.isoWhiskerRight (rightUnitorNatIso Y Z) _ ≪≫ Functor.leftUnitor _ ≪≫
      N.tensorWithCongr (λ_ h)) _

variable {A B X Z : N.carrier} (c : N.monoidal.tensorUnit.unit ⟶ N.monoidal.tensorObj A B)

/-- A 1-cell `f : X ⟶ Z` slides through `(r⁻¹ ≫ 𝟙 ⊗ c) ≫ a⁻¹`, becoming `(f ⊗ 𝟙) ⊗ 𝟙`. -/
def cupAfterSlide (f : X ⟶ Z) :
    f ≫ (N.rightUnitorInvApp Z ≫ N.monoidal.tensorHom (𝟙 Z) c) ≫
        N.monoidal.assocInvApp Z A B ≅
      ((N.rightUnitorInvApp X ≫ N.monoidal.tensorHom (𝟙 X) c) ≫
          N.monoidal.assocInvApp X A B) ≫
        (N.tensorWith (𝟙 A) X Z ⋙ N.tensorWith (𝟙 B) _ _).obj f :=
  slidePaste
    (slidePaste (N.monoidal.tensorUnit.rightUnitor.inv.naturality f)
      (N.monoidal.tensorNat (idNat f) (N.idTensorSquare c)))
    (N.monoidal.assocInvNat f (𝟙 A) (𝟙 B))

/-- The slide through the cup is natural in the 1-cell. -/
theorem cupAfterSlide_naturality {f f' : X ⟶ Z} (x : f ⟶ f') :
    x ▷ ((N.rightUnitorInvApp Z ≫ N.monoidal.tensorHom (𝟙 Z) c) ≫
          N.monoidal.assocInvApp Z A B) ≫ (N.cupAfterSlide c f').hom =
      (N.cupAfterSlide c f).hom ≫
        ((N.rightUnitorInvApp X ≫ N.monoidal.tensorHom (𝟙 X) c) ≫
            N.monoidal.assocInvApp X A B) ◁
          (N.tensorWith (𝟙 A) X Z ⋙ N.tensorWith (𝟙 B) _ _).map x :=
  slidePaste_naturality
    (slidePaste_naturality (N.rInvNat_naturality x)
      (N.tensorNat_idNat_idTensorSquare_naturality c x))
    (N.assocInvNat_naturality_left x)

/-- Whiskering with the transpose of `r` factors through tensoring with an identity and applying
`r`. -/
noncomputable def cupAfterFactor {W : N.carrier} (r : N.monoidal.tensorObj Z A ⟶ W) :
    Σ K : ((N.monoidal.tensorObj X A ⟶ W) ⥤
        (X ⟶ N.monoidal.tensorObj W B)),
      ((postcomposing X Z _).obj (((N.rightUnitorInvApp Z ≫ N.monoidal.tensorHom (𝟙 Z) c) ≫
          N.monoidal.assocInvApp Z A B) ≫ N.monoidal.tensorHom r (𝟙 B)) ≅
        (N.tensorWith (𝟙 A) X Z ⋙ (postcomposing _ _ _).obj r) ⋙ K) :=
  let P := (N.rightUnitorInvApp X ≫ N.monoidal.tensorHom (𝟙 X) c) ≫
    N.monoidal.assocInvApp X A B
  ⟨N.tensorWith (𝟙 B ≫ 𝟙 B) _ W ⋙ (precomposing _ _ _).obj P,
    (associatorNatIsoLeft _ _ _).symm ≪≫
      Functor.isoWhiskerRight (NatIso.ofComponents (N.cupAfterSlide c)
        (fun x => N.cupAfterSlide_naturality c x) :
        (postcomposing X Z _).obj ((N.rightUnitorInvApp Z ≫ N.monoidal.tensorHom (𝟙 Z) c) ≫
            N.monoidal.assocInvApp Z A B) ≅
          (N.tensorWith (𝟙 A) X Z ⋙ N.tensorWith (𝟙 B) _ _) ⋙ (precomposing _ _ _).obj P) _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (associatorNatIsoMiddle P _) ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ ((Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (N.tensorWithPostcomp (𝟙 B) r (𝟙 B)) _ ≪≫
        Functor.associator _ _ _) ≪≫ (Functor.associator _ _ _).symm⟩

end SymMonBicat

variable {B : SymMonBicat.{w₁, v₁, u₁}} {M : SymMonBicat.{w, v, u}}
  {H K : SymmetricMonoidalHomomorphism B M}

namespace SymmetricMonoidalTransformation

variable (θ : SymmetricMonoidalTransformation H K) (P : B.monoidal.DualPair)

/-- The tensor product of the components at the two halves of a dual pair carries the image of
the evaluation to that of the evaluation. -/
theorem homMk_components_ev :
    Ho.homMk (M.monoidal.tensorHom (θ.app P.left) (θ.app P.right) ≫ (K.mapEv P.ev)) =
      Ho.homMk (H.mapEv P.ev) := by
  have ht : Ho.homMk (M.monoidal.tensorHom (θ.app P.left) (θ.app P.right)) ≫
        Ho.homMk (K.χApp P.left P.right) =
      Ho.homMk (H.χApp P.left P.right) ≫
        Ho.homMk (θ.app (B.monoidal.tensorObj P.left P.right)) :=
    (Ho.homMk_comp _ _).symm.trans
      ((Ho.homMk_congr (θ.tensorMod P.left P.right)).trans (Ho.homMk_comp _ _))
  have hn : Ho.homMk (H.map P.ev) ≫ Ho.homMk (θ.app B.monoidal.tensorUnit.unit) =
      Ho.homMk (θ.app (B.monoidal.tensorObj P.left P.right)) ≫ Ho.homMk (K.map P.ev) :=
    (Ho.homMk_comp _ _).symm.trans
      ((Ho.homMk_congr (θ.naturality P.ev)).trans (Ho.homMk_comp _ _))
  have hu : Ho.homMk H.ι.hom ≫ Ho.homMk (θ.app B.monoidal.tensorUnit.unit) =
      Ho.homMk K.ι.hom :=
    (Ho.homMk_comp _ _).symm.trans (Ho.homMk_congr θ.unitMod)
  have eH : Ho.homMk H.ι.inv ≫ Ho.homMk H.ι.hom = 𝟙 _ :=
    (Ho.homMk_comp _ _).symm.trans (Ho.homMk_congr H.ι.counit)
  have eK : Ho.homMk K.ι.hom ≫ Ho.homMk K.ι.inv = 𝟙 _ :=
    (Ho.homMk_comp _ _).symm.trans (Ho.homMk_congr K.ι.unit.symm)
  have hi : Ho.homMk (θ.app B.monoidal.tensorUnit.unit) ≫ Ho.homMk K.ι.inv =
      Ho.homMk H.ι.inv := by
    rw [← hu] at eK
    simpa [reassoc_of% eH] using congrArg (Ho.homMk H.ι.inv ≫ ·) eK
  simp only [MonoidalHomomorphism.mapEv, Ho.homMk_comp]
  rw [reassoc_of% ht, ← reassoc_of% hn, hi]

/-- The image of the coevaluation followed by the tensor product of the components at the two
halves of a dual pair is the image of the coevaluation. -/
theorem homMk_coev_components :
    Ho.homMk ((H.mapCoev P.coev) ≫ M.monoidal.tensorHom (θ.app P.right) (θ.app P.left)) =
      Ho.homMk (K.mapCoev P.coev) := by
  let cH : M.monoidal.tensorObj (H.obj P.right) (H.obj P.left) ⟶
      H.obj (B.monoidal.tensorObj P.right P.left) := H.χApp P.right P.left
  let cH' : H.obj (B.monoidal.tensorObj P.right P.left) ⟶
      M.monoidal.tensorObj (H.obj P.right) (H.obj P.left) := H.χ.inv.app (P.right, P.left)
  let cK : M.monoidal.tensorObj (K.obj P.right) (K.obj P.left) ⟶
      K.obj (B.monoidal.tensorObj P.right P.left) := K.χApp P.right P.left
  let cK' : K.obj (B.monoidal.tensorObj P.right P.left) ⟶
      M.monoidal.tensorObj (K.obj P.right) (K.obj P.left) := K.χ.inv.app (P.right, P.left)
  let T := M.monoidal.tensorHom (θ.app P.right) (θ.app P.left)
  let t := θ.app (B.monoidal.tensorObj P.right P.left)
  have ht : Ho.homMk T ≫ Ho.homMk cK = Ho.homMk cH ≫ Ho.homMk t :=
    (Ho.homMk_comp _ _).symm.trans
      ((Ho.homMk_congr (θ.tensorMod P.right P.left)).trans (Ho.homMk_comp _ _))
  have hn : Ho.homMk (H.map P.coev) ≫ Ho.homMk t =
      Ho.homMk (θ.app B.monoidal.tensorUnit.unit) ≫ Ho.homMk (K.map P.coev) :=
    (Ho.homMk_comp _ _).symm.trans
      ((Ho.homMk_congr (θ.naturality P.coev)).trans (Ho.homMk_comp _ _))
  have hu : Ho.homMk H.ι.hom ≫ Ho.homMk (θ.app B.monoidal.tensorUnit.unit) =
      Ho.homMk K.ι.hom :=
    (Ho.homMk_comp _ _).symm.trans (Ho.homMk_congr θ.unitMod)
  have eH : Ho.homMk cH' ≫ Ho.homMk cH = 𝟙 _ :=
    (Ho.homMk_comp _ _).symm.trans
      (Ho.homMk_congr (H.χ.appEquivalence (P.right, P.left)).counit)
  have eK : Ho.homMk cK ≫ Ho.homMk cK' = 𝟙 _ :=
    (Ho.homMk_comp _ _).symm.trans
      (Ho.homMk_congr (K.χ.appEquivalence (P.right, P.left)).unit.symm)
  have hi : Ho.homMk cH' ≫ Ho.homMk T = Ho.homMk t ≫ Ho.homMk cK' := by
    simpa only [Category.assoc, eK, Category.comp_id, reassoc_of% eH] using
      congrArg (fun f => (Ho.homMk cH' ≫ f) ≫ Ho.homMk cK') ht
  show Ho.homMk ((H.ι.hom ≫ H.map P.coev ≫ cH') ≫ T) =
    Ho.homMk (K.ι.hom ≫ K.map P.coev ≫ cK')
  simp only [Ho.homMk_comp, Category.assoc]
  rw [hi, reassoc_of% hn, reassoc_of% hu]

/-- The transpose of the component at the dual, formed with the coevaluation of the source and the
evaluation of the target: the candidate inverse of the component. -/
abbrev componentInverse : K.obj P.left ⟶ H.obj P.left :=
  (((M.rightUnitorInvApp (K.obj P.left) ≫ M.monoidal.tensorHom (𝟙 _) (H.mapCoev P.coev)) ≫
      M.monoidal.assocInvApp (K.obj P.left) (H.obj P.right) (H.obj P.left)) ≫
    M.monoidal.tensorHom (M.monoidal.tensorHom (𝟙 _) (θ.app P.right) ≫ (K.mapEv P.ev)) (𝟙 _)) ≫
  M.monoidal.tensorUnit.lApp (H.obj P.left)

/-- In the homotopy category the transpose of the component at the dual is inverse to the
component. -/
theorem homMk_componentInverse :
    Ho.homMk (θ.app P.left) ≫ Ho.homMk (θ.componentInverse P) = 𝟙 _ ∧
      Ho.homMk (θ.componentInverse P) ≫ Ho.homMk (θ.app P.left) = 𝟙 _ := by
  let _ := Ho.monoidalCategory M.monoidal
  have zH := (Ho.exactPairing (H.mapDualPair P)).coevaluation_evaluation'
  have zK := (Ho.exactPairing (K.mapDualPair P)).coevaluation_evaluation'
  have := MonoidalCategory.transpose_inverse_of_pairings (C := Ho M.carrier)
    (x := ⟨H.obj P.left⟩) (y := ⟨H.obj P.right⟩) (x' := ⟨K.obj P.left⟩) (y' := ⟨K.obj P.right⟩)
    (Ho.homMk (H.mapEv P.ev)) (Ho.homMk (H.mapCoev P.coev)) (Ho.homMk (K.mapEv P.ev)) (Ho.homMk (K.mapCoev P.coev)) zH zK
    (Ho.homMk (θ.app P.left)) (Ho.homMk (θ.app P.right))
    ((Ho.homMk_comp _ _).symm.trans (θ.homMk_components_ev P))
    ((Ho.homMk_comp _ _).symm.trans (θ.homMk_coev_components P))
  have key : Ho.homMk (θ.componentInverse P) =
      (MonoidalCategoryStruct.rightUnitor (⟨K.obj P.left⟩ : Ho M.carrier)).inv ≫
        MonoidalCategoryStruct.whiskerLeft (⟨K.obj P.left⟩ : Ho M.carrier)
            (Ho.homMk (H.mapCoev P.coev)) ≫
          (MonoidalCategoryStruct.associator (⟨K.obj P.left⟩ : Ho M.carrier) ⟨H.obj P.right⟩
              ⟨H.obj P.left⟩).inv ≫
            MonoidalCategoryStruct.whiskerRight
                (MonoidalCategoryStruct.whiskerLeft (⟨K.obj P.left⟩ : Ho M.carrier)
                    (Ho.homMk (θ.app P.right)) ≫ Ho.homMk (K.mapEv P.ev))
                (⟨H.obj P.left⟩ : Ho M.carrier) ≫
              (MonoidalCategoryStruct.leftUnitor (⟨H.obj P.left⟩ : Ho M.carrier)).hom := by
    simp only [componentInverse]
    rw [Ho.homMk_comp, Ho.homMk_comp, Ho.homMk_comp, Ho.homMk_comp]
    simp only [Category.assoc]
    rfl
  rw [key]
  exact this

/-- The component of a symmetric monoidal transformation at an object with a dual is an
equivalence. -/
theorem isEquivalence_app_left : Bicategory.IsEquivalence (θ.app P.left) := by
  obtain ⟨h₁, h₂⟩ := θ.homMk_componentInverse P
  obtain ⟨u⟩ := Ho.nonempty_iso_of_homMk_eq ((Ho.homMk_comp _ _).trans h₁)
  obtain ⟨c⟩ := Ho.nonempty_iso_of_homMk_eq ((Ho.homMk_comp _ _).trans h₂)
  exact ⟨_, ⟨u.symm⟩, ⟨c⟩⟩

/-- Postcomposition with the candidate inverse factors through tensoring with the component at
the dual and applying the evaluation of the target. -/
theorem exists_factor (X : M.carrier) :
    ∃ F : (M.monoidal.tensorObj X (H.obj P.right) ⟶ M.monoidal.tensorUnit.unit) ⥤
        (X ⟶ H.obj P.left),
      Nonempty ((postcomposing X _ _).obj (θ.componentInverse P) ≅
        (M.tensorWith (θ.app P.right) X _ ⋙ (postcomposing _ _ _).obj (K.mapEv P.ev)) ⋙ F) :=
  let r := M.monoidal.tensorHom (𝟙 (K.obj P.left)) (θ.app P.right) ≫ (K.mapEv P.ev)
  let φ := M.cupAfterFactor (X := X) (H.mapCoev P.coev) r
  ⟨φ.1 ⋙ (postcomposing _ _ _).obj (M.monoidal.tensorUnit.lApp (H.obj P.left)),
    ⟨(associatorNatIsoLeft _ _ _).symm ≪≫ Functor.isoWhiskerRight φ.2 _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerRight (M.tensorWithSplit (θ.app P.right) (K.mapEv P.ev)) _⟩⟩

end SymmetricMonoidalTransformation

namespace SymmetricMonoidalTransformation.Modification

variable {θ θ' : SymmetricMonoidalTransformation H K} (m : θ.Modification θ')

/-- The component of a symmetric monoidal modification at the unit is invertible. -/
theorem isIso_app_unit : IsIso (m.app B.monoidal.tensorUnit.unit) := by
  let F := precompEquivalenceOfIso H.ι.unit H.ι.counit (K.obj B.monoidal.tensorUnit.unit)
  have : IsIso (F.functor.map (m.app B.monoidal.tensorUnit.unit)) := by
    show IsIso (H.ι.hom ◁ m.app B.monoidal.tensorUnit.unit)
    rw [(Iso.eq_comp_inv _).2 m.unit_comm]
    infer_instance
  exact isIso_of_reflects_iso _ F.functor

/-- The tensor product of the components at the two halves of a dual pair, followed by the image
of the evaluation, is invertible. -/
theorem isIso_tensor_whiskerRight_mapEv (P : B.monoidal.DualPair) :
    IsIso (tensorMap₂ M.monoidal.tensor (m.app P.left) (m.app P.right) ▷ K.mapEv P.ev) := by
  have := m.isIso_app_unit
  let a := B.monoidal.tensorObj P.left P.right
  have h₁ : IsIso (m.app a ▷ K.map P.ev) := by
    rw [show m.app a ▷ K.map P.ev = (θ.naturality P.ev).inv ≫
        H.map P.ev ◁ m.app B.monoidal.tensorUnit.unit ≫ (θ'.naturality P.ev).hom by
      rw [Iso.eq_inv_comp]; exact (m.naturality P.ev).symm]
    infer_instance
  have h₂ : tensorMap₂ M.monoidal.tensor (m.app P.left) (m.app P.right) ▷
        K.χApp P.left P.right =
      (θ.tensorMod P.left P.right).hom ≫ H.χApp P.left P.right ◁ m.app a ≫
        (θ'.tensorMod P.left P.right).inv := by
    exact ((Iso.eq_comp_inv _).2 (m.tensor_comm P.left P.right)).trans (Category.assoc _ _ _)
  have h₃ : IsIso ((tensorMap₂ M.monoidal.tensor (m.app P.left) (m.app P.right) ▷
      K.χApp P.left P.right) ▷ K.map P.ev) := by
    rw [h₂]
    exact isIso_conj_whiskerRight _ _ _ h₁ (θ.tensorMod P.left P.right)
      (θ'.tensorMod P.left P.right)
  show IsIso (_ ▷ (K.χApp P.left P.right ≫ K.map P.ev ≫ K.ι.inv))
  rw [whiskerRight_comp, whiskerRight_comp]
  infer_instance

/-- The component of a symmetric monoidal modification at an object with a dual is invertible. -/
theorem isIso_app_left (P : B.monoidal.DualPair) : IsIso (m.app P.left) := by
  have split : ∀ φ : SymmetricMonoidalTransformation H K, ∃ F, Nonempty
      ((postcomposing (H.obj P.left) _ _).obj (φ.componentInverse P) ≅
        (M.tensorWith (φ.app P.right) _ (K.obj P.left) ⋙
          (postcomposing _ _ _).obj (K.mapEv P.ev)) ⋙ F) := fun φ => φ.exists_factor P _
  have equiv : ∀ φ : SymmetricMonoidalTransformation H K,
      ((postcomposing (H.obj P.left) _ _).obj (φ.componentInverse P)).IsEquivalence := fun φ => by
    obtain ⟨h₁, h₂⟩ := φ.homMk_componentInverse P
    obtain ⟨u⟩ := Ho.nonempty_iso_of_homMk_eq ((Ho.homMk_comp _ _).trans h₁)
    obtain ⟨c⟩ := Ho.nonempty_iso_of_homMk_eq ((Ho.homMk_comp _ _).trans h₂)
    exact (postcompEquivalenceOfIso c.symm u _).isEquivalence_functor
  obtain ⟨r, hr₁, hr₂⟩ := (m.isIso_tensor_whiskerRight_mapEv P).out
  let e := K.mapEv P.ev
  let L := m.app P.left
  let R := m.app P.right
  have comp : ∀ {f g k : H.obj P.left ⟶ K.obj P.left} {f' g' k' : H.obj P.right ⟶ K.obj P.right}
      (p : f ⟶ g) (q : g ⟶ k) (p' : f' ⟶ g') (q' : g' ⟶ k'),
      tensorMap₂ M.monoidal.tensor p p' ▷ e ≫ tensorMap₂ M.monoidal.tensor q q' ▷ e =
        tensorMap₂ M.monoidal.tensor (p ≫ q) (p' ≫ q') ▷ e := fun p q p' q' => by
    rw [← comp_whiskerRight]
    exact congrArg (· ▷ e) (M.monoidal.tensor.map₂_comp _ _).symm
  have e₁ := comp L (𝟙 (θ'.app P.left)) (𝟙 (θ.app P.right)) R
  have e₂ := comp (𝟙 (θ.app P.left)) L R (𝟙 (θ'.app P.right))
  rw [Category.comp_id, Category.id_comp] at e₁ e₂
  have : IsSplitMono L := by
    obtain ⟨F, ⟨i⟩⟩ := split θ
    have := equiv θ
    let G := M.tensorWith (θ.app P.right) (H.obj P.left) (K.obj P.left) ⋙
      (postcomposing _ _ _).obj e
    have hG : IsSplitMono (G.map L) :=
      ⟨⟨⟨tensorMap₂ M.monoidal.tensor (𝟙 (θ'.app P.left)) R ▷ e ≫ r,
        (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ r) e₁).trans hr₁)⟩⟩⟩
    have : IsSplitMono ((G ⋙ F).map L) := inferInstanceAs (IsSplitMono (F.map (G.map L)))
    have : IsSplitMono (((postcomposing (H.obj P.left) _ _).obj (θ.componentInverse P)).map L) :=
      ⟨⟨⟨i.hom.app _ ≫ retraction ((G ⋙ F).map L) ≫ i.inv.app _, by
        rw [← Category.assoc, i.hom.naturality, Category.assoc, IsSplitMono.id_assoc,
          Iso.hom_inv_id_app]⟩⟩⟩
    exact (Functor.isSplitMono_iff _ _).1 this
  have : IsSplitEpi L := by
    obtain ⟨F, ⟨i⟩⟩ := split θ'
    have := equiv θ'
    let G := M.tensorWith (θ'.app P.right) (H.obj P.left) (K.obj P.left) ⋙
      (postcomposing _ _ _).obj e
    have hG : IsSplitEpi (G.map L) :=
      ⟨⟨⟨r ≫ tensorMap₂ M.monoidal.tensor (𝟙 (θ.app P.left)) R ▷ e,
        (Category.assoc _ _ _).trans ((congrArg (r ≫ ·) e₂).trans hr₂)⟩⟩⟩
    have : IsSplitEpi ((G ⋙ F).map L) := inferInstanceAs (IsSplitEpi (F.map (G.map L)))
    have : IsSplitEpi (((postcomposing (H.obj P.left) _ _).obj (θ'.componentInverse P)).map L) :=
      ⟨⟨⟨i.hom.app _ ≫ section_ ((G ⋙ F).map L) ≫ i.inv.app _, by
        rw [Category.assoc, Category.assoc, ← i.inv.naturality, IsSplitEpi.id_assoc,
          Iso.hom_inv_id_app]⟩⟩⟩
    exact (Functor.isSplitEpi_iff _ _).1 this
  exact isIso_of_epi_of_isSplitMono _

end SymmetricMonoidalTransformation.Modification

namespace SymmetricMonoidalTransformation

/-- The component of a symmetric monoidal transformation at a fully dualizable object is an
equivalence. -/
theorem isEquivalence_app (θ : SymmetricMonoidalTransformation H K) {x : B.carrier}
    (hx : B.monoidal.IsFullyDualizableObject x) : Bicategory.IsEquivalence (θ.app x) := by
  obtain ⟨P, rfl, -, -⟩ := hx
  exact θ.isEquivalence_app_left P

/-- The component of a symmetric monoidal modification at a fully dualizable object is
invertible. -/
theorem Modification.isIso_app {θ θ' : SymmetricMonoidalTransformation H K}
    (m : θ.Modification θ') {x : B.carrier} (hx : B.monoidal.IsFullyDualizableObject x) :
    IsIso (m.app x) := by
  obtain ⟨P, rfl, -, -⟩ := hx
  exact m.isIso_app_left P

end SymmetricMonoidalTransformation

end CategoryTheory.Bicategory

/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/CategoryTheory/Monoidal/Bimod.lean
  Copyright (c) 2022 Kim Morrison. Authors: Kim Morrison, Oleksandr Manzyuk
-/
/-
A criterion for two bimodules over an algebra to be dual to each other.
-/
import Canon.Lemmas.Bimod.MonoidalLinear
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# The pairing criterion for bimodules

Let `A` be an algebra of a monoidal category `C` with coequalizers preserved by the tensor
product, and let `M`, `N` be `A`-`A`-bimodules. An exact pairing of `M` and `N` in the monoidal
category `BimodCatB A` consists of bimodule maps `A ⟶ M ⊗_A N` and `N ⊗_A M ⟶ A`. This file
produces one from morphisms of `C`: an element `c : 𝟙 ⟶ M ⊗ N` that commutes with `A` and a
morphism `e : N ⊗ M ⟶ A` that is balanced over `A` and linear on both sides, subject to the two
zigzag identities.

* `Bimod.π_π_associator_hom`, `Bimod.π_π_associator_inv`: the associator of bimodules on the
  images of `(P ⊗ Q) ⊗ L` and `P ⊗ (Q ⊗ L)`.
* `Bimod.π_eq_actRight`, `Bimod.π_eq_actLeft`: in `P ⊗_S S` one has `x ⊗ a = x a ⊗ 1`, and in
  `R ⊗_R P` one has `a ⊗ x = 1 ⊗ a x`.
* `TensorCat.BimodCatB.nonempty_exactPairing_of_pairing`: the criterion.
-/

universe v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj

namespace Bimod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Element

variable {A : Mon C} (M N : Bimod A A) (c : 𝟙_ C ⟶ M.X ⊗ N.X)

/-- The morphism `a ↦ a c' ⊗ c''` from an algebra `A` to `M ⊗ N`, for an element
`c = c' ⊗ c''` of the tensor product of two bimodules. -/
def actCoev : A.X ⟶ M.X ⊗ N.X :=
  (ρ_ A.X).inv ≫ A.X ◁ c ≫ (α_ A.X M.X N.X).inv ≫ M.actLeft ▷ N.X

/-- The morphism `a ↦ a c' ⊗ c''` is linear on the left: `(a b) c' ⊗ c'' = a (b c') ⊗ c''`. -/
theorem mul_actCoev :
    μ[A.X] ≫ actCoev M N c = A.X ◁ actCoev M N c ≫ (α_ A.X M.X N.X).inv ≫ M.actLeft ▷ N.X := by
  have h1 : μ[A.X] ≫ (ρ_ A.X).inv ≫ A.X ◁ c =
      (ρ_ (A.X ⊗ A.X)).inv ≫ (A.X ⊗ A.X) ◁ c ≫ μ[A.X] ▷ (M.X ⊗ N.X) := by
    rw [whisker_exchange]
    monoidal
  have h2 : μ[A.X] ▷ (M.X ⊗ N.X) ≫ (α_ A.X M.X N.X).inv ≫ M.actLeft ▷ N.X =
      (α_ (A.X ⊗ A.X) M.X N.X).inv ≫ (μ[A.X] ▷ M.X ≫ M.actLeft) ▷ N.X := by
    monoidal
  have h3 : A.X ◁ M.actLeft ▷ N.X ≫ (α_ A.X M.X N.X).inv ≫ M.actLeft ▷ N.X =
      (α_ A.X (A.X ⊗ M.X) N.X).inv ≫ (A.X ◁ M.actLeft ≫ M.actLeft) ▷ N.X := by
    monoidal
  unfold actCoev
  simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
  rw [reassoc_of% h1, h2, h3, M.left_assoc]
  monoidal

/-- If `c` commutes with `A`, the morphism `a ↦ a c' ⊗ c''` is linear on the right:
`(a b) c' ⊗ c'' = a c' ⊗ c'' b`. -/
theorem mul_actCoev_of_central (hc : actCoev M N c =
      (λ_ A.X).inv ≫ c ▷ A.X ≫ (α_ M.X N.X A.X).hom ≫ M.X ◁ N.actRight) :
    μ[A.X] ≫ actCoev M N c =
      actCoev M N c ▷ A.X ≫ (α_ M.X N.X A.X).hom ≫ M.X ◁ N.actRight := by
  have h1 : A.X ◁ M.X ◁ N.actRight ≫ (α_ A.X M.X N.X).inv ≫ M.actLeft ▷ N.X =
      (α_ A.X M.X (N.X ⊗ A.X)).inv ≫ M.actLeft ▷ (N.X ⊗ A.X) ≫ M.X ◁ N.actRight := by
    rw [← whisker_exchange]
    monoidal
  have h2 : A.X ◁ ((λ_ A.X).inv ≫ c ▷ A.X ≫ (α_ M.X N.X A.X).hom ≫ M.X ◁ N.actRight) ≫
      (α_ A.X M.X N.X).inv ≫ M.actLeft ▷ N.X =
      actCoev M N c ▷ A.X ≫ (α_ M.X N.X A.X).hom ≫ M.X ◁ N.actRight := by
    unfold actCoev
    simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
    rw [h1]
    monoidal
  rw [mul_actCoev, ← h2, ← hc]

/-- For a balanced morphism `e : N ⊗ M ⟶ A` with `e (n ⊗ c') c'' = n`, one has
`e (n ⊗ a c') c'' = n a`. -/
theorem whiskerLeft_actCoev_eval (e : N.X ⊗ M.X ⟶ A.X)
    (he : N.actRight ▷ M.X ≫ e = (α_ N.X A.X M.X).hom ≫ N.X ◁ M.actLeft ≫ e)
    (h2 : (ρ_ N.X).inv ≫ N.X ◁ c ≫ (α_ N.X M.X N.X).inv ≫ e ▷ N.X ≫ N.actLeft = 𝟙 N.X) :
    N.X ◁ actCoev M N c ≫ (α_ N.X M.X N.X).inv ≫ e ▷ N.X ≫ N.actLeft = N.actRight := by
  have h3 : N.X ◁ M.actLeft ▷ N.X ≫ (α_ N.X M.X N.X).inv ≫ e ▷ N.X =
      (α_ N.X (A.X ⊗ M.X) N.X).inv ≫ (α_ N.X A.X M.X).inv ▷ N.X ≫
        ((α_ N.X A.X M.X).hom ≫ N.X ◁ M.actLeft ≫ e) ▷ N.X := by
    monoidal
  have h4 : N.actRight ≫ (ρ_ N.X).inv ≫ N.X ◁ c =
      (ρ_ (N.X ⊗ A.X)).inv ≫ (N.X ⊗ A.X) ◁ c ≫ N.actRight ▷ (M.X ⊗ N.X) := by
    rw [whisker_exchange]
    monoidal
  have h5 : N.X ◁ actCoev M N c ≫ (α_ N.X M.X N.X).inv ≫ e ▷ N.X ≫ N.actLeft =
      N.actRight ≫ (ρ_ N.X).inv ≫ N.X ◁ c ≫ (α_ N.X M.X N.X).inv ≫ e ▷ N.X ≫ N.actLeft := by
    unfold actCoev
    simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
    rw [reassoc_of% h3, ← he, reassoc_of% h4]
    monoidal
  rw [h5, h2, Category.comp_id]

/-- For a morphism `e : N ⊗ M ⟶ A` with `c' e (c'' ⊗ m) = m`, one has
`(a c') e (c'' ⊗ m) = a m`. -/
theorem actCoev_whiskerRight_eval (e : N.X ⊗ M.X ⟶ A.X)
    (h1 : (λ_ M.X).inv ≫ c ▷ M.X ≫ (α_ M.X N.X M.X).hom ≫ M.X ◁ e ≫ M.actRight = 𝟙 M.X) :
    actCoev M N c ▷ M.X ≫ (α_ M.X N.X M.X).hom ≫ M.X ◁ e ≫ M.actRight = M.actLeft := by
  have h3 : M.actLeft ▷ (N.X ⊗ M.X) ≫ M.X ◁ e = (A.X ⊗ M.X) ◁ e ≫ M.actLeft ▷ A.X :=
    (whisker_exchange _ _).symm
  have h4 : M.actLeft ▷ N.X ▷ M.X ≫ (α_ M.X N.X M.X).hom ≫ M.X ◁ e ≫ M.actRight =
      (α_ (A.X ⊗ M.X) N.X M.X).hom ≫ (A.X ⊗ M.X) ◁ e ≫ M.actLeft ▷ A.X ≫ M.actRight := by
    rw [← reassoc_of% h3]
    monoidal
  have h5 : actCoev M N c ▷ M.X ≫ (α_ M.X N.X M.X).hom ≫ M.X ◁ e ≫ M.actRight =
      A.X ◁ ((λ_ M.X).inv ≫ c ▷ M.X ≫ (α_ M.X N.X M.X).hom ≫ M.X ◁ e ≫ M.actRight) ≫
        M.actLeft := by
    unfold actCoev
    simp only [Category.assoc, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]
    rw [h4, M.middle_assoc]
    monoidal
  rw [h5, h1, MonoidalCategory.whiskerLeft_id, Category.id_comp]

end Element

variable [HasCoequalizers C]

section Unitors

variable {R S : Mon C} (P : Bimod R S)

set_option backward.isDefEq.respectTransparency false in
/-- In `P ⊗_S S` one has `x ⊗ a = x a ⊗ 1`. -/
theorem π_eq_actRight :
    coequalizer.π (P.actRight ▷ S.X) ((α_ P.X S.X S.X).hom ≫ P.X ◁ μ[S.X]) =
      P.actRight ≫ (ρ_ P.X).inv ≫ P.X ◁ η[S.X] ≫
        coequalizer.π (P.actRight ▷ S.X) ((α_ P.X S.X S.X).hom ≫ P.X ◁ μ[S.X]) := by
  have h : coequalizer.π (P.actRight ▷ S.X) ((α_ P.X S.X S.X).hom ≫ P.X ◁ μ[S.X]) ≫
      RightUnitorBimod.hom P ≫ RightUnitorBimod.inv P =
      coequalizer.π (P.actRight ▷ S.X) ((α_ P.X S.X S.X).hom ≫ P.X ◁ μ[S.X]) := by
    rw [RightUnitorBimod.hom_inv_id]
    exact Category.comp_id _
  unfold RightUnitorBimod.hom RightUnitorBimod.inv at h
  rw [coequalizer.π_desc_assoc] at h
  exact h.symm

set_option backward.isDefEq.respectTransparency false in
/-- In `R ⊗_R P` one has `a ⊗ x = 1 ⊗ a x`. -/
theorem π_eq_actLeft :
    coequalizer.π (μ[R.X] ▷ P.X) ((α_ R.X R.X P.X).hom ≫ R.X ◁ P.actLeft) =
      P.actLeft ≫ (λ_ P.X).inv ≫ η[R.X] ▷ P.X ≫
        coequalizer.π (μ[R.X] ▷ P.X) ((α_ R.X R.X P.X).hom ≫ R.X ◁ P.actLeft) := by
  have h : coequalizer.π (μ[R.X] ▷ P.X) ((α_ R.X R.X P.X).hom ≫ R.X ◁ P.actLeft) ≫
      LeftUnitorBimod.hom P ≫ LeftUnitorBimod.inv P =
      coequalizer.π (μ[R.X] ▷ P.X) ((α_ R.X R.X P.X).hom ≫ R.X ◁ P.actLeft) := by
    rw [LeftUnitorBimod.hom_inv_id]
    exact Category.comp_id _
  unfold LeftUnitorBimod.hom LeftUnitorBimod.inv at h
  rw [coequalizer.π_desc_assoc] at h
  exact h.symm

end Unitors

variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

section Associator

variable {R S T U : Mon C} (P : Bimod R S) (Q : Bimod S T) (L : Bimod T U)

set_option backward.isDefEq.respectTransparency false in
/-- The associator of bimodules sends the image of `(x ⊗ y) ⊗ z` to that of `x ⊗ (y ⊗ z)`. -/
@[reassoc]
theorem π_π_associator_hom :
    coequalizer.π (P.actRight ▷ Q.X) ((α_ P.X S.X Q.X).hom ≫ P.X ◁ Q.actLeft) ▷ L.X ≫
      coequalizer.π ((P.tensorBimod Q).actRight ▷ L.X)
        ((α_ (P.tensorBimod Q).X T.X L.X).hom ≫ (P.tensorBimod Q).X ◁ L.actLeft) ≫
        (associatorBimod P Q L).hom.hom =
      (α_ P.X Q.X L.X).hom ≫
        P.X ◁ coequalizer.π (Q.actRight ▷ L.X) ((α_ Q.X T.X L.X).hom ≫ Q.X ◁ L.actLeft) ≫
        coequalizer.π (P.actRight ▷ (Q.tensorBimod L).X)
          ((α_ P.X S.X (Q.tensorBimod L).X).hom ≫ P.X ◁ (Q.tensorBimod L).actLeft) := by
  change _ ≫ _ ≫ AssociatorBimod.hom P Q L = _
  unfold AssociatorBimod.hom
  rw [coequalizer.π_desc]
  exact π_tensor_id_preserves_coequalizer_inv_desc _ _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- The inverse of the associator of bimodules sends the image of `x ⊗ (y ⊗ z)` to that of
`(x ⊗ y) ⊗ z`. -/
@[reassoc]
theorem π_π_associator_inv :
    P.X ◁ coequalizer.π (Q.actRight ▷ L.X) ((α_ Q.X T.X L.X).hom ≫ Q.X ◁ L.actLeft) ≫
      coequalizer.π (P.actRight ▷ (Q.tensorBimod L).X)
        ((α_ P.X S.X (Q.tensorBimod L).X).hom ≫ P.X ◁ (Q.tensorBimod L).actLeft) ≫
        (associatorBimod P Q L).inv.hom =
      (α_ P.X Q.X L.X).inv ≫
        coequalizer.π (P.actRight ▷ Q.X) ((α_ P.X S.X Q.X).hom ≫ P.X ◁ Q.actLeft) ▷ L.X ≫
        coequalizer.π ((P.tensorBimod Q).actRight ▷ L.X)
          ((α_ (P.tensorBimod Q).X T.X L.X).hom ≫ (P.tensorBimod Q).X ◁ L.actLeft) := by
  change _ ≫ _ ≫ AssociatorBimod.inv P Q L = _
  unfold AssociatorBimod.inv
  rw [coequalizer.π_desc]
  exact id_tensor_π_preserves_coequalizer_inv_desc _ _ _ _

end Associator

section Pairing

variable {A : Mon C} (M N : Bimod A A) (c : 𝟙_ C ⟶ M.X ⊗ N.X) (e : N.X ⊗ M.X ⟶ A.X)

set_option backward.isDefEq.respectTransparency false in
/-- The coevaluation `A ⟶ M ⊗_A N`, `a ↦ a c' ⊗ c''`, of an element `c` of `M ⊗ N` that
commutes with `A`, as a morphism of bimodules. -/
noncomputable def coevOfCentral (hc : (ρ_ A.X).inv ≫ A.X ◁ c ≫ (α_ A.X M.X N.X).inv ≫
      M.actLeft ▷ N.X = (λ_ A.X).inv ≫ c ▷ A.X ≫ (α_ M.X N.X A.X).hom ≫ M.X ◁ N.actRight) :
    regular A ⟶ M.tensorBimod N where
  hom := actCoev M N c ≫
    coequalizer.π (M.actRight ▷ N.X) ((α_ M.X A.X N.X).hom ≫ M.X ◁ N.actLeft)
  left_act_hom := by
    change μ[A.X] ≫ actCoev M N c ≫ coequalizer.π _ _ =
      A.X ◁ (actCoev M N c ≫ coequalizer.π _ _) ≫ TensorBimod.actLeft M N
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, TensorBimod.whiskerLeft_π_actLeft,
      ← Category.assoc, mul_actCoev]
    simp only [Category.assoc]
  right_act_hom := by
    change μ[A.X] ≫ actCoev M N c ≫ coequalizer.π _ _ =
      (actCoev M N c ≫ coequalizer.π _ _) ▷ A.X ≫ TensorBimod.actRight M N
    rw [comp_whiskerRight, Category.assoc, TensorBimod.π_tensor_id_actRight, ← Category.assoc,
      mul_actCoev_of_central M N c hc]
    simp only [Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The evaluation `N ⊗_A M ⟶ A` induced by a morphism `e : N ⊗ M ⟶ A` that is balanced over
`A` and linear on both sides, as a morphism of bimodules. -/
noncomputable def evOfBalanced
    (he : N.actRight ▷ M.X ≫ e = (α_ N.X A.X M.X).hom ≫ N.X ◁ M.actLeft ≫ e)
    (hel : (α_ A.X N.X M.X).inv ≫ N.actLeft ▷ M.X ≫ e = A.X ◁ e ≫ μ[A.X])
    (her : (α_ N.X M.X A.X).hom ≫ N.X ◁ M.actRight ≫ e = e ▷ A.X ≫ μ[A.X]) :
    N.tensorBimod M ⟶ regular A where
  hom := coequalizer.desc e (he.trans (Category.assoc _ _ _).symm)
  left_act_hom := by
    refine (cancel_epi ((tensorLeft _).map (coequalizer.π _ _))).1 ?_
    change A.X ◁ coequalizer.π _ _ ≫ TensorBimod.actLeft N M ≫ coequalizer.desc e _ =
      A.X ◁ coequalizer.π _ _ ≫ A.X ◁ coequalizer.desc e _ ≫ μ[A.X]
    rw [← Category.assoc, TensorBimod.whiskerLeft_π_actLeft, ← whiskerLeft_comp_assoc,
      coequalizer.π_desc, Category.assoc, Category.assoc, coequalizer.π_desc, hel]
  right_act_hom := by
    refine (cancel_epi ((tensorRight _).map (coequalizer.π _ _))).1 ?_
    change coequalizer.π _ _ ▷ A.X ≫ TensorBimod.actRight N M ≫ coequalizer.desc e _ =
      coequalizer.π _ _ ▷ A.X ≫ coequalizer.desc e _ ▷ A.X ≫ μ[A.X]
    rw [← Category.assoc, TensorBimod.π_tensor_id_actRight, ← comp_whiskerRight_assoc,
      coequalizer.π_desc, Category.assoc, Category.assoc, coequalizer.π_desc, her]

variable (hc : (ρ_ A.X).inv ≫ A.X ◁ c ≫ (α_ A.X M.X N.X).inv ≫ M.actLeft ▷ N.X =
    (λ_ A.X).inv ≫ c ▷ A.X ≫ (α_ M.X N.X A.X).hom ≫ M.X ◁ N.actRight)
  (he : N.actRight ▷ M.X ≫ e = (α_ N.X A.X M.X).hom ≫ N.X ◁ M.actLeft ≫ e)
  (hel : (α_ A.X N.X M.X).inv ≫ N.actLeft ▷ M.X ≫ e = A.X ◁ e ≫ μ[A.X])
  (her : (α_ N.X M.X A.X).hom ≫ N.X ◁ M.actRight ≫ e = e ▷ A.X ≫ μ[A.X])

set_option backward.isDefEq.respectTransparency false in
/-- The first zigzag identity of the coevaluation and the evaluation, on underlying
morphisms. -/
theorem coevOfCentral_zigzag
    (h1 : (λ_ M.X).inv ≫ c ▷ M.X ≫ (α_ M.X N.X M.X).hom ≫ M.X ◁ e ≫ M.actRight = 𝟙 M.X) :
    (whiskerRight (coevOfCentral M N c hc) M).hom ≫ (associatorBimod M N M).hom.hom ≫
        (whiskerLeft M (evOfBalanced M N e he hel her)).hom =
      (leftUnitorBimod M).hom.hom ≫ (rightUnitorBimod M).inv.hom := by
  refine coequalizer.hom_ext ?_
  have hl : coequalizer.π (μ[A.X] ▷ M.X) ((α_ A.X A.X M.X).hom ≫ A.X ◁ M.actLeft) ≫
      (whiskerRight (coevOfCentral M N c hc) M).hom ≫ (associatorBimod M N M).hom.hom ≫
        (whiskerLeft M (evOfBalanced M N e he hel her)).hom =
      actCoev M N c ▷ M.X ≫ (α_ M.X N.X M.X).hom ≫ M.X ◁ e ≫
        coequalizer.π (M.actRight ▷ A.X) ((α_ M.X A.X A.X).hom ≫ M.X ◁ μ[A.X]) := by
    have e1 : coequalizer.π (μ[A.X] ▷ M.X) ((α_ A.X A.X M.X).hom ≫ A.X ◁ M.actLeft) ≫
        (whiskerRight (coevOfCentral M N c hc) M).hom =
        (actCoev M N c ≫ coequalizer.π (M.actRight ▷ N.X)
          ((α_ M.X A.X N.X).hom ≫ M.X ◁ N.actLeft)) ▷ M.X ≫
          coequalizer.π ((M.tensorBimod N).actRight ▷ M.X)
            ((α_ (M.tensorBimod N).X A.X M.X).hom ≫ (M.tensorBimod N).X ◁ M.actLeft) :=
      π_whiskerRight_hom (coevOfCentral M N c hc) M
    have e2 : coequalizer.π (M.actRight ▷ (N.tensorBimod M).X)
        ((α_ M.X A.X (N.tensorBimod M).X).hom ≫ M.X ◁ (N.tensorBimod M).actLeft) ≫
        (whiskerLeft M (evOfBalanced M N e he hel her)).hom =
        M.X ◁ coequalizer.desc e (he.trans (Category.assoc _ _ _).symm) ≫
          coequalizer.π (M.actRight ▷ A.X) ((α_ M.X A.X A.X).hom ≫ M.X ◁ μ[A.X]) :=
      π_whiskerLeft_hom M (evOfBalanced M N e he hel her)
    rw [← Category.assoc, e1, comp_whiskerRight, Category.assoc, Category.assoc,
      π_π_associator_hom_assoc, e2, ← whiskerLeft_comp_assoc, coequalizer.π_desc]
  have hr : coequalizer.π (μ[A.X] ▷ M.X) ((α_ A.X A.X M.X).hom ≫ A.X ◁ M.actLeft) ≫
      (leftUnitorBimod M).hom.hom ≫ (rightUnitorBimod M).inv.hom =
      M.actLeft ≫ (ρ_ M.X).inv ≫ M.X ◁ η[A.X] ≫
        coequalizer.π (M.actRight ▷ A.X) ((α_ M.X A.X A.X).hom ≫ M.X ◁ μ[A.X]) := by
    change _ ≫ LeftUnitorBimod.hom M ≫ RightUnitorBimod.inv M = _
    unfold LeftUnitorBimod.hom RightUnitorBimod.inv
    rw [coequalizer.π_desc_assoc]
    rfl
  refine hl.trans (Eq.trans ?_ hr.symm)
  rw [← actCoev_whiskerRight_eval M N c e h1]
  simp only [Category.assoc]
  rw [← π_eq_actRight M]

set_option backward.isDefEq.respectTransparency false in
/-- The second zigzag identity of the coevaluation and the evaluation, on underlying
morphisms. -/
theorem evOfBalanced_zigzag
    (h2 : (ρ_ N.X).inv ≫ N.X ◁ c ≫ (α_ N.X M.X N.X).inv ≫ e ▷ N.X ≫ N.actLeft = 𝟙 N.X) :
    (whiskerLeft N (coevOfCentral M N c hc)).hom ≫ (associatorBimod N M N).inv.hom ≫
        (whiskerRight (evOfBalanced M N e he hel her) N).hom =
      (rightUnitorBimod N).hom.hom ≫ (leftUnitorBimod N).inv.hom := by
  refine coequalizer.hom_ext ?_
  have hl : coequalizer.π (N.actRight ▷ A.X) ((α_ N.X A.X A.X).hom ≫ N.X ◁ μ[A.X]) ≫
      (whiskerLeft N (coevOfCentral M N c hc)).hom ≫ (associatorBimod N M N).inv.hom ≫
        (whiskerRight (evOfBalanced M N e he hel her) N).hom =
      N.X ◁ actCoev M N c ≫ (α_ N.X M.X N.X).inv ≫ e ▷ N.X ≫
        coequalizer.π (μ[A.X] ▷ N.X) ((α_ A.X A.X N.X).hom ≫ A.X ◁ N.actLeft) := by
    have e1 : coequalizer.π (N.actRight ▷ A.X) ((α_ N.X A.X A.X).hom ≫ N.X ◁ μ[A.X]) ≫
        (whiskerLeft N (coevOfCentral M N c hc)).hom =
        N.X ◁ (actCoev M N c ≫ coequalizer.π (M.actRight ▷ N.X)
          ((α_ M.X A.X N.X).hom ≫ M.X ◁ N.actLeft)) ≫
          coequalizer.π (N.actRight ▷ (M.tensorBimod N).X)
            ((α_ N.X A.X (M.tensorBimod N).X).hom ≫ N.X ◁ (M.tensorBimod N).actLeft) :=
      π_whiskerLeft_hom N (coevOfCentral M N c hc)
    have e2 : coequalizer.π ((N.tensorBimod M).actRight ▷ N.X)
        ((α_ (N.tensorBimod M).X A.X N.X).hom ≫ (N.tensorBimod M).X ◁ N.actLeft) ≫
        (whiskerRight (evOfBalanced M N e he hel her) N).hom =
        coequalizer.desc e (he.trans (Category.assoc _ _ _).symm) ▷ N.X ≫
          coequalizer.π (μ[A.X] ▷ N.X) ((α_ A.X A.X N.X).hom ≫ A.X ◁ N.actLeft) :=
      π_whiskerRight_hom (evOfBalanced M N e he hel her) N
    rw [← Category.assoc, e1, MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc,
      π_π_associator_inv_assoc, e2, ← comp_whiskerRight_assoc, coequalizer.π_desc]
  have hr : coequalizer.π (N.actRight ▷ A.X) ((α_ N.X A.X A.X).hom ≫ N.X ◁ μ[A.X]) ≫
      (rightUnitorBimod N).hom.hom ≫ (leftUnitorBimod N).inv.hom =
      N.actRight ≫ (λ_ N.X).inv ≫ η[A.X] ▷ N.X ≫
        coequalizer.π (μ[A.X] ▷ N.X) ((α_ A.X A.X N.X).hom ≫ A.X ◁ N.actLeft) := by
    change _ ≫ RightUnitorBimod.hom N ≫ LeftUnitorBimod.inv N = _
    unfold RightUnitorBimod.hom LeftUnitorBimod.inv
    rw [coequalizer.π_desc_assoc]
    rfl
  refine hl.trans (Eq.trans ?_ hr.symm)
  rw [← whiskerLeft_actCoev_eval M N c e he h2]
  simp only [Category.assoc]
  rw [← π_eq_actLeft N]

end Pairing

end Bimod

namespace TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- **The pairing criterion.**  Let `M`, `N` be `A`-`A`-bimodules.  A coevaluation
element `c : 𝟙 ⟶ M ⊗ N` that is central (`a c = c a`) and an evaluation `e : N ⊗ M ⟶ A` that
is balanced over `A` in the middle and `A`-linear on both sides, satisfying the two zigzag
identities `c' · e (c'' ⊗ m) = m` and `e (n ⊗ c') · c'' = n`, give an exact pairing of `M` and
`N` in the monoidal category of bimodules: `N` is a right dual of `M`. -/
theorem BimodCatB.nonempty_exactPairing_of_pairing {A : Mon C} (M N : BimodCatB A)
    (c : 𝟙_ C ⟶ M.X ⊗ N.X) (e : N.X ⊗ M.X ⟶ A.X)
    (hc : (ρ_ A.X).inv ≫ A.X ◁ c ≫ (α_ A.X M.X N.X).inv ≫ M.actLeft ▷ N.X =
      (λ_ A.X).inv ≫ c ▷ A.X ≫ (α_ M.X N.X A.X).hom ≫ M.X ◁ N.actRight)
    (he : N.actRight ▷ M.X ≫ e = (α_ N.X A.X M.X).hom ≫ N.X ◁ M.actLeft ≫ e)
    (hel : (α_ A.X N.X M.X).inv ≫ N.actLeft ▷ M.X ≫ e = A.X ◁ e ≫ μ[A.X])
    (her : (α_ N.X M.X A.X).hom ≫ N.X ◁ M.actRight ≫ e = e ▷ A.X ≫ μ[A.X])
    (h1 : (λ_ M.X).inv ≫ c ▷ M.X ≫ (α_ M.X N.X M.X).hom ≫ M.X ◁ e ≫ M.actRight = 𝟙 M.X)
    (h2 : (ρ_ N.X).inv ≫ N.X ◁ c ≫ (α_ N.X M.X N.X).inv ≫ e ▷ N.X ≫ N.actLeft = 𝟙 N.X) :
    Nonempty (ExactPairing M N) :=
  ⟨{ coevaluation' := Bimod.coevOfCentral M N c hc
     evaluation' := Bimod.evOfBalanced M N e he hel her
     coevaluation_evaluation' :=
       Bimod.hom_ext _ _ (Bimod.evOfBalanced_zigzag M N c e hc he hel her h2)
     evaluation_coevaluation' :=
       Bimod.hom_ext _ _ (Bimod.coevOfCentral_zigzag M N c e hc he hel her h1) }⟩

end TensorCat

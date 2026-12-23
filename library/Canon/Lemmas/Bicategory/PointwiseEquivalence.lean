/-
Pseudonatural transformations whose components are equivalences.
-/
import Canon.CategoryTheory.Bicategory.Basic
import Canon.Lemmas.Bicategory.QuasiInverse
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo

/-!
# Pseudonatural transformations with invertible components

A strong transformation whose components are equivalences is an equivalence in the bicategory of
homomorphisms: the inverse 1-cells are natural in a unique way that makes the counits a
modification, and then the units are one too.

* `CategoryTheory.Pseudofunctor.StrongTrans.isEquivalence_of_app`: the criterion.
* `CategoryTheory.Pseudofunctor.StrongTrans.equivalent_of_app`: two homomorphisms joined by such
  a transformation are equivalent.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace CategoryTheory

namespace Bicategory.Equivalence

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {a b : B} (e : a ≌ b) {x : B}

/-- Whiskering on the right with an equivalence is injective on 2-cells. -/
theorem whiskerRight_cancel {f g : x ⟶ a} {η θ : f ⟶ g} (h : η ▷ e.hom = θ ▷ e.hom) : η = θ :=
  (e.postcompEquivalence x).functor.map_injective h

/-- An isomorphism of 1-cells into the source of an equivalence from one of their composites with
it. -/
noncomputable def cancelRightIso {f g : x ⟶ a} (i : f ≫ e.hom ≅ g ≫ e.hom) : f ≅ g :=
  (e.postcompEquivalence x).fullyFaithfulFunctor.preimageIso i

/-- The isomorphism obtained by cancelling an equivalence composes with it to the given one. -/
@[simp]
theorem cancelRightIso_hom_whiskerRight {f g : x ⟶ a} (i : f ≫ e.hom ≅ g ≫ e.hom) :
    (e.cancelRightIso i).hom ▷ e.hom = i.hom :=
  (e.postcompEquivalence x).fullyFaithfulFunctor.map_preimage i.hom

end Bicategory.Equivalence

namespace Pseudofunctor.StrongTrans

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]
  {F G : B ⥤ᵖ C}

/-- A transformation with components `app` that are the first halves of adjoint equivalences `e`
is an equivalence. -/
theorem isEquivalence_mk (e : ∀ a, F.obj a ≌ G.obj a)
    (nat : ∀ {a b : B} (f : a ⟶ b), F.map f ≫ (e b).hom ≅ (e a).hom ≫ G.map f)
    (nn : ∀ {a b : B} {f g : a ⟶ b} (η : f ⟶ g),
      F.map₂ η ▷ (e b).hom ≫ (nat g).hom = (nat f).hom ≫ (e a).hom ◁ G.map₂ η)
    (nid : ∀ a, (nat (𝟙 a)).hom ≫ (e a).hom ◁ (G.mapId a).hom =
      (F.mapId a).hom ▷ (e a).hom ≫ (λ_ (e a).hom).hom ≫ (ρ_ (e a).hom).inv)
    (ncomp : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c),
      (nat (f ≫ g)).hom ≫ (e a).hom ◁ (G.mapComp f g).hom =
        (F.mapComp f g).hom ▷ (e c).hom ≫ (α_ _ _ _).hom ≫ F.map f ◁ (nat g).hom ≫
        (α_ _ _ _).inv ≫ (nat f).hom ▷ G.map g ≫ (α_ _ _ _).hom) :
    Bicategory.IsEquivalence
      (show F ⟶ G from ⟨fun a => (e a).hom, nat, nn, nid, ncomp⟩) := by
  let inat : ∀ {a b : B} (f : a ⟶ b), G.map f ≫ (e b).inv ≅ (e a).inv ≫ F.map f := fun {a b} f =>
    (e b).cancelRightIso (α_ _ _ _ ≪≫ whiskerLeftIso _ (e b).counit ≪≫ ρ_ _ ≪≫ (λ_ _).symm ≪≫
      whiskerRightIso (e a).counit.symm _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ (nat f).symm ≪≫
      (α_ _ _ _).symm)
  have spec : ∀ {a b : B} (f : a ⟶ b), (inat f).hom ▷ (e b).hom =
      (α_ _ _ _).hom ≫ G.map f ◁ (e b).counit.hom ≫ (ρ_ _).hom ≫ (λ_ _).inv ≫
      (e a).counit.inv ▷ G.map f ≫ (α_ _ _ _).hom ≫ (e a).inv ◁ (nat f).inv ≫
      (α_ _ _ _).inv := fun {a b} f => by simp [inat]
  let ψ : G ⟶ F :=
    { app := fun a => (e a).inv
      naturality := inat
      naturality_naturality := fun {a b f g} η => by
        apply (e b).whiskerRight_cancel
        have h := nn η
        have h' : (nat f).inv ≫ F.map₂ η ▷ (e b).hom =
            (e a).hom ◁ G.map₂ η ≫ (nat g).inv := by
          rw [Iso.inv_comp_eq, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id,
            Category.comp_id]
        simp only [comp_whiskerRight, spec, whisker_assoc, Category.assoc]
        simp only [Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc, h']
        simp only [whiskerLeft_comp, Category.assoc]
        rw [associator_naturality_left_assoc, ← whisker_exchange_assoc]
        simp only [whiskerRight_id, Category.assoc, Iso.inv_hom_id_assoc]
        rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
          associator_naturality_right_assoc]
      naturality_id := fun a => by
        apply (e a).whiskerRight_cancel
        have h : (nat (𝟙 a)).inv ≫ (F.mapId a).hom ▷ (e a).hom =
            (e a).hom ◁ (G.mapId a).hom ≫ (ρ_ _).hom ≫ (λ_ _).inv := by
          rw [Iso.inv_comp_eq, reassoc_of% (nid a)]
          simp
        simp only [comp_whiskerRight, spec, whisker_assoc, Category.assoc, Iso.inv_hom_id_assoc,
          ← whiskerLeft_comp_assoc, h]
        simp only [whiskerLeft_comp, Category.assoc]
        rw [← associator_naturality_right_assoc, ← whisker_exchange_assoc,
          ← leftUnitor_inv_naturality_assoc, ← rightUnitor_naturality_assoc,
          whisker_exchange_assoc, ← associator_naturality_left_assoc]
        simp [unitors_inv_equal]
      naturality_comp := fun {a b c} f g => by
        apply (e c).whiskerRight_cancel
        have h : (nat (f ≫ g)).inv ≫ (F.mapComp f g).hom ▷ (e c).hom =
            (e a).hom ◁ (G.mapComp f g).hom ≫ (α_ _ _ _).inv ≫ (nat f).inv ▷ G.map g ≫
              (α_ _ _ _).hom ≫ F.map f ◁ (nat g).inv ≫ (α_ _ _ _).inv := by
          rw [Iso.inv_comp_eq, reassoc_of% (ncomp f g)]
          simp
        simp only [comp_whiskerRight, whisker_assoc, spec, Category.assoc, Iso.inv_hom_id_assoc,
          ← whiskerLeft_comp_assoc, h]
        calc
          _ = 𝟙 _ ⊗≫ G.map (f ≫ g) ◁ (e c).counit.hom ⊗≫
              ((e a).counit.inv ▷ G.map (f ≫ g) ≫
                ((e a).inv ≫ (e a).hom) ◁ (G.mapComp f g).hom) ⊗≫
              (e a).inv ◁ (nat f).inv ▷ G.map g ⊗≫ (e a).inv ◁ F.map f ◁ (nat g).inv ⊗≫ 𝟙 _ := by
            bicategory
          _ = 𝟙 _ ⊗≫ (G.map (f ≫ g) ◁ (e c).counit.hom ≫ (G.mapComp f g).hom ▷ 𝟙 _) ⊗≫
              (e a).counit.inv ▷ (G.map f ≫ G.map g) ⊗≫
              (e a).inv ◁ (nat f).inv ▷ G.map g ⊗≫ (e a).inv ◁ F.map f ◁ (nat g).inv ⊗≫ 𝟙 _ := by
            rw [← whisker_exchange]
            bicategory
          _ = 𝟙 _ ⊗≫ ((G.mapComp f g).hom ▷ ((e c).inv ≫ (e c).hom) ≫
                (G.map f ≫ G.map g) ◁ (e c).counit.hom) ⊗≫
              G.map f ◁ ((e b).counit.inv ≫ (e b).counit.hom) ▷ G.map g ⊗≫
              (e a).counit.inv ▷ (G.map f ≫ G.map g) ⊗≫
              (e a).inv ◁ (nat f).inv ▷ G.map g ⊗≫ (e a).inv ◁ F.map f ◁ (nat g).inv ⊗≫ 𝟙 _ := by
            rw [whisker_exchange, Iso.inv_hom_id]
            bicategory
          _ = 𝟙 _ ⊗≫ ((G.mapComp f g).hom ▷ ((e c).inv ≫ (e c).hom) ≫
                (G.map f ≫ G.map g) ◁ (e c).counit.hom) ⊗≫
              G.map f ◁ (e b).counit.inv ▷ G.map g ⊗≫
              ((inat f).hom ▷ (e b).hom) ▷ G.map g ⊗≫
              (e a).inv ◁ F.map f ◁ (nat g).inv ⊗≫ 𝟙 _ := by
            rw [spec]
            bicategory
          _ = 𝟙 _ ⊗≫ (G.mapComp f g).hom ▷ ((e c).inv ≫ (e c).hom) ⊗≫
              (G.map f ≫ G.map g) ◁ (e c).counit.hom ⊗≫
              G.map f ◁ (e b).counit.inv ▷ G.map g ⊗≫
              ((inat f).hom ▷ ((e b).hom ≫ G.map g) ≫
                ((e a).inv ≫ F.map f) ◁ (nat g).inv) ⊗≫ 𝟙 _ := by
            bicategory
          _ = _ := by
            rw [← whisker_exchange]
            bicategory }
  have t : ∀ x, (e x).unit.hom ▷ (e x).hom =
      (λ_ _).hom ≫ (ρ_ _).inv ≫ (e x).hom ◁ (e x).counit.inv ≫ (α_ _ _ _).inv := fun x => by
    have h := congrArg (fun z => z ≫ (e x).hom ◁ (e x).counit.inv ≫ (α_ _ _ _).inv)
      (e x).left_triangle_hom
    simpa [leftZigzag, bicategoricalComp] using h
  have key₁ : ∀ {a b : B} (f : a ⟶ b),
      F.map f ◁ (e b).unit.hom ≫ (α_ _ _ _).inv ≫ (nat f).hom ▷ (e b).inv ≫ (α_ _ _ _).hom ≫
          (e a).hom ◁ (inat f).hom ≫ (α_ _ _ _).inv =
        (ρ_ _).hom ≫ (λ_ _).inv ≫ (e a).unit.hom ▷ F.map f := fun {a b} f => by
    apply (e b).whiskerRight_cancel
    simp only [comp_whiskerRight, whisker_assoc, spec, t, Category.assoc, whiskerLeft_comp]
    symm
    calc
      _ = 𝟙 _ ⊗≫ ((e a).unit.hom ▷ (F.map f ≫ (e b).hom) ≫
            ((e a).hom ≫ (e a).inv) ◁ ((nat f).hom ≫ (nat f).inv)) ⊗≫ 𝟙 _ := by
        simp only [Iso.hom_inv_id, whiskerLeft_id, Category.comp_id]
        bicategory
      _ = 𝟙 _ ⊗≫ ((e a).unit.hom ▷ (F.map f ≫ (e b).hom) ≫
            ((e a).hom ≫ (e a).inv) ◁ (nat f).hom) ⊗≫
            (e a).hom ◁ (e a).inv ◁ (nat f).inv ⊗≫ 𝟙 _ := by
        bicategory
      _ = 𝟙 _ ⊗≫ (nat f).hom ⊗≫ (e a).unit.hom ▷ (e a).hom ▷ G.map f ⊗≫
            (e a).hom ◁ (e a).inv ◁ (nat f).inv ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
        bicategory
      _ = 𝟙 _ ⊗≫ ((nat f).hom ▷ 𝟙 (G.obj b) ≫
            ((e a).hom ≫ G.map f) ◁ ((e b).counit.inv ≫ (e b).counit.hom)) ⊗≫
            (e a).hom ◁ (e a).counit.inv ▷ G.map f ⊗≫
            (e a).hom ◁ (e a).inv ◁ (nat f).inv ⊗≫ 𝟙 _ := by
        rw [t a, Iso.inv_hom_id, whiskerLeft_id, Category.comp_id]
        bicategory
      _ = 𝟙 _ ⊗≫ ((nat f).hom ▷ 𝟙 (G.obj b) ≫
            ((e a).hom ≫ G.map f) ◁ (e b).counit.inv) ⊗≫
            (e a).hom ◁ G.map f ◁ (e b).counit.hom ⊗≫
            (e a).hom ◁ (e a).counit.inv ▷ G.map f ⊗≫
            (e a).hom ◁ (e a).inv ◁ (nat f).inv ⊗≫ 𝟙 _ := by
        bicategory
      _ = _ := by
        rw [← whisker_exchange]
        bicategory
  have key₂ : ∀ {a b : B} (f : a ⟶ b),
      G.map f ◁ (e b).counit.hom ≫ (ρ_ _).hom ≫ (λ_ _).inv =
        ((α_ _ _ _).inv ≫ (inat f).hom ▷ (e b).hom ≫ (α_ _ _ _).hom ≫
          (e a).inv ◁ (nat f).hom ≫ (α_ _ _ _).inv) ≫ (e a).counit.hom ▷ G.map f :=
    fun {a b} f => by simp [spec]
  refine ⟨ψ, ⟨isoMk (fun a => (e a).unit) fun {a b} f => ?_⟩,
    ⟨isoMk (fun a => (e a).counit) fun {a b} f => ?_⟩⟩
  · simp [ψ]
    exact (key₁ f).trans (Category.assoc _ _ _).symm
  · simp [ψ]
    exact key₂ f

/-- A strong transformation whose components are equivalences is an equivalence of
homomorphisms. -/
theorem isEquivalence_of_app (θ : F ⟶ G) (h : ∀ a, Bicategory.IsEquivalence (θ.app a)) :
    Bicategory.IsEquivalence θ := by
  choose g hu hc using h
  let e : ∀ a, F.obj a ≌ G.obj a := fun a =>
    Bicategory.Equivalence.mkOfAdjointifyCounit (hu a).some (hc a).some
  exact isEquivalence_mk e θ.naturality θ.naturality_naturality θ.naturality_id θ.naturality_comp

/-- Homomorphisms joined by a strong transformation with equivalences as components are
equivalent. -/
theorem equivalent_of_app (θ : F ⟶ G) (h : ∀ a, Bicategory.IsEquivalence (θ.app a)) :
    Bicategory.Equivalent (B ⥤ᵖ C) F G :=
  ⟨θ, isEquivalence_of_app θ h⟩

end Pseudofunctor.StrongTrans

end CategoryTheory

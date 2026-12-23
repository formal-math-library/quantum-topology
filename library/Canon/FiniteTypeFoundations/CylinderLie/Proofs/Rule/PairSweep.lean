/-
Conjugates by the double braiding with a pair of arcs.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.LeafRows
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.Slides
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.LegsGather

/-!
# A ring round a pair slides over it

The first legs of a row of arcs carry a morphism, conjugated by the double braiding of the first
leg with those of the next two arcs.  If these two arcs leave through a morphism to the unit, the
conjugation does nothing: the double braiding with both legs of both arcs is natural, and what it
adds on their second legs commutes with morphisms of the other first legs.

## Main results

* `FiniteTypeFoundations.LinkedRings.innerTwist_comm`: the part on the second legs commutes.
* `FiniteTypeFoundations.LinkedRings.clasped_conj_dropPair`: the conjugation does nothing.
* `FiniteTypeFoundations.LinkedRings.braidMap_doubleAt_pureA_zero_one`: it is the braid of the
  twist of the first strand with a doubled second one.
-/

open CategoryTheory MonoidalCategory Braid Braid.BraidGroup

universe v u

noncomputable section

namespace FiniteTypeFoundations.LinkedRings

open PureBraid CylinderLie

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

omit [BraidedCategory C] in
/-- Two cups and further ones, the first two regrouped. -/
private theorem cups_regroup {P Q A U W : C} (p : 𝟙_ C ⟶ P) (q : 𝟙_ C ⟶ Q) (a : 𝟙_ C ⟶ A)
    (σ : P ⊗ Q ⟶ U) (G : A ⟶ W) :
    ((λ_ (𝟙_ C)).inv ≫ (p ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ (q ⊗ₘ a)))) ≫ (α_ P Q A).inv ≫ (σ ⊗ₘ G) =
      (λ_ (𝟙_ C)).inv ≫ (((λ_ (𝟙_ C)).inv ≫ (p ⊗ₘ q) ≫ σ) ⊗ₘ (a ≫ G)) := by
  calc _ = (λ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ (λ_ (𝟙_ C)).inv ≫
        ((p ⊗ₘ (q ⊗ₘ a)) ≫ (α_ P Q A).inv) ≫ (σ ⊗ₘ G) := by
        simp only [MonoidalCategory.tensorHom_def, Category.assoc]; monoidal
    _ = (λ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ (λ_ (𝟙_ C)).inv ≫ (α_ _ _ _).inv) ≫
        (((p ⊗ₘ q) ≫ σ) ⊗ₘ (a ≫ G)) := by
        rw [Category.assoc (p ⊗ₘ (q ⊗ₘ a)), associator_inv_naturality_assoc,
          tensorHom_comp_tensorHom, Category.assoc]
    _ = _ := by
        rw [show 𝟙_ C ◁ (λ_ (𝟙_ C)).inv ≫ (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).inv =
          (λ_ (𝟙_ C)).inv ▷ 𝟙_ C by monoidal, ← tensorHom_id, tensorHom_comp_tensorHom]
        simp

omit [BraidedCategory C] in
/-- Two clasped arcs into the unit beside further ones. -/
private theorem clasps_regroup {P Q A A' U W : C} (σ : U ⟶ P ⊗ Q) (G : W ⟶ A) (k : P ⟶ P)
    (k' : Q ⟶ Q) (K : A ⟶ A') (c : P ⊗ Q ⟶ 𝟙_ C) :
    ((σ ⊗ₘ G) ≫ (α_ P Q A).hom) ≫ (k ⊗ₘ (k' ⊗ₘ K)) ≫ (α_ P Q A').inv ≫ c ▷ A' ≫ (λ_ A').hom =
      ((σ ≫ (k ⊗ₘ k') ≫ c) ▷ W ≫ (λ_ W).hom) ≫ G ≫ K := by
  rw [associator_inv_naturality_assoc, Category.assoc, Iso.hom_inv_id_assoc, ← tensorHom_id c,
    tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, Category.comp_id,
    MonoidalCategory.tensorHom_def, Category.assoc, leftUnitor_naturality]
  simp

/-- Two objects exchanged in the middle of four. -/
def midSwap (U V S T : C) : (U ⊗ V) ⊗ (S ⊗ T) ≅ (U ⊗ S) ⊗ (V ⊗ T) :=
  α_ U V (S ⊗ T) ≪≫ whiskerLeftIso U ((α_ V S T).symm ≪≫ whiskerRightIso (β_ V S) T ≪≫
    α_ S V T) ≪≫ (α_ U S (V ⊗ T)).symm

/-- A morphism of `Y` and the outer objects of four. -/
def onOuter {Y U S : C} (V T : C) (h : Y ⊗ (U ⊗ S) ⟶ Y ⊗ (U ⊗ S)) :
    Y ⊗ ((U ⊗ V) ⊗ (S ⊗ T)) ⟶ Y ⊗ ((U ⊗ V) ⊗ (S ⊗ T)) :=
  Y ◁ (midSwap U V S T).hom ≫ (α_ _ _ _).inv ≫ h ▷ (V ⊗ T) ≫ (α_ _ _ _).hom ≫
    Y ◁ (midSwap U V S T).inv

theorem onOuter_comp {Y U S : C} (V T : C) (h h' : Y ⊗ (U ⊗ S) ⟶ Y ⊗ (U ⊗ S)) :
    onOuter V T (h ≫ h') = onOuter V T h ≫ onOuter V T h' := by
  simp [onOuter]

theorem onOuter_id (Y U V S T : C) : onOuter V T (𝟙 (Y ⊗ (U ⊗ S))) = 𝟙 _ := by
  simp [onOuter]

/-- The double braiding of `Y` with the first of further objects. -/
def firstTwist (Y U S : C) : Y ⊗ (U ⊗ S) ⟶ Y ⊗ (U ⊗ S) :=
  (α_ Y U S).inv ≫ Pivotal.monodromy Y U ▷ S ≫ (α_ Y U S).hom

/-- The double braiding of `Y` with the inner objects, past the outer ones. -/
def innerTwist (Y U V S T : C) : Y ⊗ ((U ⊗ V) ⊗ (S ⊗ T)) ⟶ Y ⊗ ((U ⊗ V) ⊗ (S ⊗ T)) :=
  (α_ _ _ _).inv ≫ ((α_ Y U V).inv ≫ (β_ Y U).hom ▷ V ≫ (α_ U Y V).hom ≫
    U ◁ Pivotal.monodromy Y V ≫ (α_ U Y V).inv ≫ (β_ Y U).inv ▷ V ≫
      (α_ Y U V).hom) ▷ (S ⊗ T) ≫ (α_ _ _ _).hom

/-- The double braiding of `Y` with four objects, with the inner ones first. -/
theorem innerTwist_onOuter_firstTwist (Y U V S T : C) :
    innerTwist Y U V S T ≫ onOuter V T (firstTwist Y U S) = firstTwist Y (U ⊗ V) (S ⊗ T) := by
  obtain ⟨μ, hμ⟩ : ∃ μ : V ⊗ (S ⊗ T) ≅ S ⊗ (V ⊗ T),
      μ = (α_ V S T).symm ≪≫ whiskerRightIso (β_ V S) T ≪≫ α_ S V T := ⟨_, rfl⟩
  have h₁ : onOuter V T (firstTwist Y U S) =
      𝟙 _ ⊗≫ Pivotal.monodromy Y U ▷ (V ⊗ (S ⊗ T)) ⊗≫ 𝟙 _ := by
    calc _ = 𝟙 _ ⊗≫ ((Y ⊗ U) ◁ μ.hom ≫ Pivotal.monodromy Y U ▷ (S ⊗ (V ⊗ T))) ⊗≫
          Y ◁ (U ◁ μ.inv) ⊗≫ 𝟙 _ := by
          simp only [onOuter, firstTwist, midSwap, ← hμ, Iso.trans_hom, Iso.trans_inv,
            whiskerLeftIso_hom, whiskerLeftIso_inv, Iso.symm_hom, Iso.symm_inv]
          monoidal
      _ = 𝟙 _ ⊗≫ Pivotal.monodromy Y U ▷ (V ⊗ (S ⊗ T)) ⊗≫
          Y ◁ (U ◁ (μ.hom ≫ μ.inv)) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]; monoidal
      _ = _ := by rw [Iso.hom_inv_id]; monoidal
  have h₂ : Pivotal.monodromy Y (U ⊗ V) = (α_ Y U V).inv ≫ (β_ Y U).hom ▷ V ≫ (α_ U Y V).hom ≫
      U ◁ Pivotal.monodromy Y V ≫ (α_ U Y V).inv ≫ (β_ U Y).hom ▷ V ≫ (α_ Y U V).hom := by
    simp [Pivotal.monodromy, BraidedCategory.braiding_tensor_left_hom,
      BraidedCategory.braiding_tensor_right_hom]
  rw [h₁, firstTwist, h₂]
  simp only [innerTwist]
  calc _ = 𝟙 _ ⊗≫ (β_ Y U).hom ▷ (V ⊗ (S ⊗ T)) ⊗≫ U ◁ Pivotal.monodromy Y V ▷ (S ⊗ T) ⊗≫
        ((β_ Y U).inv ≫ (β_ Y U).hom) ▷ (V ⊗ (S ⊗ T)) ⊗≫
          (β_ U Y).hom ▷ (V ⊗ (S ⊗ T)) ⊗≫ 𝟙 _ := by
        simp only [Pivotal.monodromy]; monoidal
    _ = _ := by rw [Iso.inv_hom_id]; monoidal

/-- The inner twist is seen through the braiding of `Y` with both outer objects. -/
theorem innerTwist_eq (Y U V S T : C) :
    innerTwist Y U V S T = Y ◁ (midSwap U V S T).hom ≫ (α_ _ _ _).inv ≫
      ((β_ Y (U ⊗ S)).hom ▷ (V ⊗ T) ≫ (α_ _ _ _).hom ≫
        (U ⊗ S) ◁ ((α_ Y V T).inv ≫ Pivotal.monodromy Y V ▷ T ≫ (α_ Y V T).hom) ≫
        (α_ _ _ _).inv ≫ (β_ Y (U ⊗ S)).inv ▷ (V ⊗ T)) ≫ (α_ _ _ _).hom ≫
      Y ◁ (midSwap U V S T).inv := by
  have e : Pivotal.monodromy Y V ▷ S ≫ (β_ (Y ⊗ V) S).hom =
      (β_ (Y ⊗ V) S).hom ≫ S ◁ Pivotal.monodromy Y V :=
    BraidedCategory.braiding_naturality_left _ S
  symm
  calc _ = 𝟙 _ ⊗≫ (Y ◁ U ◁ (β_ V S).hom ▷ T ≫ Y ◁ U ◁ 𝟙 _) ⊗≫
        ((β_ Y U).hom ▷ (S ⊗ (V ⊗ T))) ⊗≫ U ◁ (β_ Y S).hom ▷ (V ⊗ T) ⊗≫
        U ◁ (S ◁ Pivotal.monodromy Y V) ▷ T ⊗≫
        U ◁ (β_ Y S).inv ▷ (V ⊗ T) ⊗≫ (β_ Y U).inv ▷ (S ⊗ (V ⊗ T)) ⊗≫
        Y ◁ U ◁ (β_ V S).inv ▷ T ⊗≫ 𝟙 _ := by
        simp only [midSwap, BraidedCategory.braiding_tensor_right_hom,
          BraidedCategory.braiding_tensor_right_inv, Iso.trans_hom, Iso.trans_inv,
          whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv,
          Iso.symm_hom, Iso.symm_inv]
        monoidal
    _ = 𝟙 _ ⊗≫ ((Y ⊗ U) ◁ ((β_ V S).hom ▷ T) ≫ (β_ Y U).hom ▷ ((S ⊗ V) ⊗ T)) ⊗≫
        U ◁ (β_ Y S).hom ▷ (V ⊗ T) ⊗≫
        U ◁ (S ◁ Pivotal.monodromy Y V) ▷ T ⊗≫ U ◁ (β_ Y S).inv ▷ (V ⊗ T) ⊗≫
        ((β_ Y U).inv ▷ ((S ⊗ V) ⊗ T) ≫ (Y ⊗ U) ◁ ((β_ V S).inv ▷ T)) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (β_ Y U).hom ▷ ((V ⊗ S) ⊗ T) ⊗≫
        U ◁ ((β_ (Y ⊗ V) S).hom ≫ S ◁ Pivotal.monodromy Y V ≫ (β_ (Y ⊗ V) S).inv) ▷ T ⊗≫
        (β_ Y U).inv ▷ ((V ⊗ S) ⊗ T) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange, ← whisker_exchange (β_ Y U).inv,
          BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_left_inv]
        monoidal
    _ = _ := by
        rw [← Category.assoc (β_ (Y ⊗ V) S).hom, ← e, Category.assoc, Iso.hom_inv_id,
          Category.comp_id]
        simp only [innerTwist]
        monoidal

/-- The inner twist commutes with morphisms of the outer objects. -/
theorem innerTwist_comm (Y U V S T : C) (g : U ⊗ S ⟶ U ⊗ S) :
    onOuter V T (Y ◁ g) ≫ innerTwist Y U V S T = innerTwist Y U V S T ≫ onOuter V T (Y ◁ g) := by
  obtain ⟨n, hn⟩ : ∃ n : Y ⊗ (V ⊗ T) ⟶ Y ⊗ (V ⊗ T),
      n = (α_ Y V T).inv ≫ Pivotal.monodromy Y V ▷ T ≫ (α_ Y V T).hom := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : (Y ⊗ (U ⊗ S)) ⊗ (V ⊗ T) ⟶ (Y ⊗ (U ⊗ S)) ⊗ (V ⊗ T),
      c = (β_ Y (U ⊗ S)).hom ▷ (V ⊗ T) ≫ (α_ _ _ _).hom ≫ (U ⊗ S) ◁ n ≫
        (α_ _ _ _).inv ≫ (β_ Y (U ⊗ S)).inv ▷ (V ⊗ T) := ⟨_, rfl⟩
  have key : (Y ◁ g) ▷ (V ⊗ T) ≫ c = c ≫ (Y ◁ g) ▷ (V ⊗ T) := by
    rw [hc, ← comp_whiskerRight_assoc, BraidedCategory.braiding_naturality_right,
      comp_whiskerRight_assoc, associator_naturality_left_assoc, ← whisker_exchange_assoc,
      associator_inv_naturality_left_assoc, ← comp_whiskerRight,
      BraidedCategory.braiding_inv_naturality_left, comp_whiskerRight]
    simp only [Category.assoc]
  rw [innerTwist_eq, ← hn, ← hc]
  simp only [onOuter, Category.assoc]
  simp only [← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id,
    MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.hom_inv_id_assoc]
  rw [reassoc_of% key]

/-- A block born from the unit absorbs a double braiding. -/
theorem unit_firstTwist {Y U Z W : C} (q : 𝟙_ C ⟶ U) (r : W ⟶ Z) :
    Y ◁ ((λ_ W).inv ≫ (q ⊗ₘ r)) ≫ firstTwist Y U Z = Y ◁ ((λ_ W).inv ≫ (q ⊗ₘ r)) := by
  have e : Y ◁ q ≫ Pivotal.monodromy Y U = Y ◁ q := by
    rw [Pivotal.monodromy_naturality_right]
    simp [Pivotal.monodromy]
  calc _ = 𝟙 _ ⊗≫ ((Y ⊗ 𝟙_ C) ◁ r ≫ (Y ◁ q ≫ Pivotal.monodromy Y U) ▷ Z) ⊗≫ 𝟙 _ := by
        simp only [firstTwist, MonoidalCategory.tensorHom_def']; monoidal
    _ = _ := by rw [e]; simp only [MonoidalCategory.tensorHom_def']; monoidal

/-- A block which goes into the unit absorbs a double braiding. -/
theorem firstTwist_unit {Y U Z : C} (c : U ⟶ 𝟙_ C) :
    firstTwist Y U Z ≫ Y ◁ (c ▷ Z ≫ (λ_ Z).hom) = Y ◁ (c ▷ Z ≫ (λ_ Z).hom) := by
  have e : Pivotal.monodromy Y U ≫ Y ◁ c = Y ◁ c := by
    rw [← Pivotal.monodromy_naturality_right]
    simp [Pivotal.monodromy]
  calc _ = 𝟙 _ ⊗≫ (Pivotal.monodromy Y U ≫ Y ◁ c) ▷ Z ⊗≫ 𝟙 _ := by
        simp only [firstTwist]; monoidal
    _ = _ := by rw [e]; monoidal

/-- The double braiding is natural in the leg. -/
theorem firstTwist_naturality {Y Y' : C} (e : Y ⟶ Y') (U S : C) :
    e ▷ (U ⊗ S) ≫ firstTwist Y' U S = firstTwist Y U S ≫ e ▷ (U ⊗ S) := by
  have h : e ▷ U ≫ Pivotal.monodromy Y' U = Pivotal.monodromy Y U ≫ e ▷ U :=
    Pivotal.monodromy_naturality_left e U
  calc _ = 𝟙 _ ⊗≫ (e ▷ U ≫ Pivotal.monodromy Y' U) ▷ S ⊗≫ 𝟙 _ := by
        simp only [firstTwist]; monoidal
    _ = _ := by rw [h]; simp only [firstTwist]; monoidal

variable {s s' : C} (η : 𝟙_ C ⟶ s ⊗ s') (ev : s ⊗ s' ⟶ 𝟙_ C)

/-- Two arcs before a row, with the legs gathered. -/
def pairRowIso (s s' : C) (r : ℕ) : arcsObj s s' (r + 2) ≅
    ((s ⊗ s) ⊗ (s' ⊗ s')) ⊗
      (prodList (List.replicate r s) ⊗ prodList (List.replicate r s')) :=
  show (s ⊗ s') ⊗ ((s ⊗ s') ⊗ arcsObj s s' r) ≅ _ from
  (α_ _ _ _).symm ≪≫ tensorIso (α_ s s' (s ⊗ s') ≪≫ whiskerLeftIso s ((α_ s' s s').symm ≪≫
    whiskerRightIso (β_ s' s) s' ≪≫ α_ s s' s') ≪≫ (α_ s s (s' ⊗ s')).symm) (gatherIso s s' r)

/-- The legs of two arcs and a row, gathered in one step. -/
theorem gatherIso_pair (r : ℕ) : (gatherIso s s' (r + 2)) = pairRowIso s s' r ≪≫
    midSwap (s ⊗ s) (s' ⊗ s') _ _ ≪≫ tensorIso (α_ s s _) (α_ s' s' _) := by
  refine Iso.ext ?_
  let S := prodList (List.replicate r s)
  let T := prodList (List.replicate r s')
  show ((s ⊗ s') ◁ ((s ⊗ s') ◁ (gatherIso s s' r).hom ≫ (α_ s s' _).hom ≫
      s ◁ ((α_ s' S T).inv ≫ (β_ s' S).hom ▷ T ≫ (α_ S s' T).hom) ≫ (α_ s S _).inv) ≫
    (α_ s s' _).hom ≫ s ◁ ((α_ s' (s ⊗ S) (s' ⊗ T)).inv ≫ (β_ s' (s ⊗ S)).hom ▷ (s' ⊗ T) ≫
      (α_ (s ⊗ S) s' (s' ⊗ T)).hom) ≫ (α_ s (s ⊗ S) _).inv) =
    ((α_ _ _ _).inv ≫ (((α_ s s' (s ⊗ s')).hom ≫ s ◁ ((α_ s' s s').inv ≫
      (β_ s' s).hom ▷ s' ≫ (α_ s s' s').hom) ≫ (α_ s s (s' ⊗ s')).inv) ⊗ₘ
        (gatherIso s s' r).hom)) ≫
      ((α_ (s ⊗ s) (s' ⊗ s') (S ⊗ T)).hom ≫ (s ⊗ s) ◁ ((α_ (s' ⊗ s') S T).inv ≫
        (β_ (s' ⊗ s') S).hom ▷ T ≫ (α_ S (s' ⊗ s') T).hom) ≫
          (α_ (s ⊗ s) S ((s' ⊗ s') ⊗ T)).inv) ≫ ((α_ s s S).hom ⊗ₘ (α_ s' s' T).hom)
  obtain ⟨G, hG⟩ : ∃ G : arcsObj s s' r ⟶ S ⊗ T, G = (gatherIso s s' r).hom := ⟨_, rfl⟩
  rw [← hG]
  simp only [MonoidalCategory.tensorHom_def', BraidedCategory.braiding_tensor_left_hom,
    BraidedCategory.braiding_tensor_right_hom]
  calc _ = 𝟙 _ ⊗≫ (s ⊗ s' ⊗ s ⊗ s') ◁ G ⊗≫
        s ◁ s' ◁ s ◁ (β_ s' S).hom ▷ T ⊗≫ s ◁ (β_ s' s).hom ▷ (S ⊗ s' ⊗ T) ⊗≫
        s ◁ s ◁ (β_ s' S).hom ▷ (s' ⊗ T) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (s ⊗ s' ⊗ s ⊗ s') ◁ G ⊗≫
        s ◁ ((s' ⊗ s) ◁ (β_ s' S).hom ≫ (β_ s' s).hom ▷ (S ⊗ s')) ▷ T ⊗≫
        s ◁ s ◁ (β_ s' S).hom ▷ (s' ⊗ T) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

/-- Two arcs beside a row leave through a morphism to the unit. -/
abbrev dropTwo (r : ℕ) (κ : (s ⊗ s') ⊗ (s ⊗ s') ⟶ 𝟙_ C) :
    arcsObj s s' (r + 2) ⟶ arcsObj s s' r :=
  show (s ⊗ s') ⊗ ((s ⊗ s') ⊗ arcsObj s s' r) ⟶ arcsObj s s' r from
  (α_ _ _ _).inv ≫ κ ▷ arcsObj s s' r ≫ (λ_ _).hom

/-- **The conjugation on the rows after the first arc.** -/
theorem rowMap_conj_dropTwo (r : ℕ) (κ : (s ⊗ s') ⊗ (s ⊗ s') ⟶ 𝟙_ C) {Y : C}
    {x x' : Y ⊗ prodList (List.replicate (r + 2) s) ⟶ Y ⊗ prodList (List.replicate (r + 2) s)}
    (hx : x = Y ◁ (α_ s s (prodList (List.replicate r s))).inv ≫
      firstTwist Y (s ⊗ s) (prodList (List.replicate r s)) ≫
        Y ◁ (α_ s s (prodList (List.replicate r s))).hom)
    (hxx : x ≫ x' = 𝟙 _)
    (g : prodList (List.replicate (r + 2) s) ⟶ prodList (List.replicate (r + 2) s)) :
    rowMap η ev Y (r + 2) (x' ≫ Y ◁ g ≫ x) ≫ Y ◁ dropTwo r κ =
      rowMap η ev Y (r + 2) (Y ◁ g) ≫ Y ◁ dropTwo r κ := by
  let S := prodList (List.replicate r s)
  let T := prodList (List.replicate r s')
  obtain ⟨J, hJ⟩ : ∃ J, J = pairRowIso s s' r := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : prodList (List.replicate (r + 2) s) ≅ (s ⊗ s) ⊗ S,
      a = (α_ s s S).symm := ⟨_, rfl⟩
  -- a morphism of the gathered legs, seen past the second legs
  have hlift : ∀ h : Y ⊗ prodList (List.replicate (r + 2) s) ⟶
      Y ⊗ prodList (List.replicate (r + 2) s), legsMap s s' (r + 2) h =
      Y ◁ J.hom ≫ onOuter (s' ⊗ s') T (Y ◁ a.inv ≫ h ≫ Y ◁ a.hom) ≫ Y ◁ J.inv := by
    intro h
    rw [legsMap_eq, gatherIso_pair, ← hJ, ha]
    simp only [onOuter, Iso.symm_hom, Iso.symm_inv]
    obtain ⟨h', hh⟩ : ∃ h' : Y ⊗ (s ⊗ (s ⊗ S)) ⟶ Y ⊗ (s ⊗ (s ⊗ S)), h' = h := ⟨_, rfl⟩
    subst hh
    show Y ◁ (J.hom ≫ (midSwap (s ⊗ s) (s' ⊗ s') S T).hom ≫
        ((α_ s s S).hom ⊗ₘ (α_ s' s' T).hom)) ≫ (α_ Y (s ⊗ (s ⊗ S)) (s' ⊗ (s' ⊗ T))).inv ≫
      h' ▷ (s' ⊗ (s' ⊗ T)) ≫ (α_ Y (s ⊗ (s ⊗ S)) (s' ⊗ (s' ⊗ T))).hom ≫
      Y ◁ ((((α_ s s S).inv ⊗ₘ (α_ s' s' T).inv) ≫
        (midSwap (s ⊗ s) (s' ⊗ s') S T).inv) ≫ J.inv) = _
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    congr 2
    simp only [← Category.assoc]
    congr 2
    monoidal
  have hxo : onOuter (s' ⊗ s') T (Y ◁ a.inv ≫ x ≫ Y ◁ a.hom) =
      onOuter (s' ⊗ s') T (firstTwist Y (s ⊗ s) S) := by
    rw [hx, ha]
    congr 1
    show Y ◁ (α_ s s S).hom ≫ (Y ◁ (α_ s s S).inv ≫ firstTwist Y (s ⊗ s) S ≫
      Y ◁ (α_ s s S).hom) ≫ Y ◁ (α_ s s S).inv = _
    simp
  have hcomp : ∀ h h' : Y ⊗ prodList (List.replicate (r + 2) s) ⟶
      Y ⊗ prodList (List.replicate (r + 2) s),
      onOuter (s' ⊗ s') T (Y ◁ a.inv ≫ (h ≫ h') ≫ Y ◁ a.hom) =
        onOuter (s' ⊗ s') T (Y ◁ a.inv ≫ h ≫ Y ◁ a.hom) ≫
          onOuter (s' ⊗ s') T (Y ◁ a.inv ≫ h' ≫ Y ◁ a.hom) := fun h h' => by
    rw [← onOuter_comp]
    simp
  obtain ⟨g', hg'⟩ : ∃ g' : (s ⊗ s) ⊗ S ⟶ (s ⊗ s) ⊗ S, g' = a.inv ≫ g ≫ a.hom := ⟨_, rfl⟩
  have hgo : Y ◁ a.inv ≫ Y ◁ g ≫ Y ◁ a.hom = Y ◁ g' := by simp [hg']
  -- the twist of all four legs dies at both ends
  have hbot : Y ◁ (cupsMany η (r + 2) ≫ J.hom) ≫
      firstTwist Y ((s ⊗ s) ⊗ (s' ⊗ s')) (S ⊗ T) = Y ◁ (cupsMany η (r + 2) ≫ J.hom) := by
    obtain ⟨q, hq⟩ : ∃ q : 𝟙_ C ⟶ (s ⊗ s) ⊗ (s' ⊗ s'),
        cupsMany η (r + 2) ≫ J.hom = (λ_ (𝟙_ C)).inv ≫
          (q ⊗ₘ cupsMany η r ≫ (gatherIso s s' r).hom) := by
      refine ⟨(λ_ (𝟙_ C)).inv ≫ (η ⊗ₘ η) ≫ ((α_ s s' (s ⊗ s')).hom ≫
        s ◁ ((α_ s' s s').inv ≫ (β_ s' s).hom ▷ s' ≫ (α_ s s' s').hom) ≫
          (α_ s s (s' ⊗ s')).inv), ?_⟩
      rw [hJ]
      show ((λ_ (𝟙_ C)).inv ≫ (η ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ (η ⊗ₘ cupsMany η r)))) ≫
        ((α_ _ _ _).inv ≫ (((α_ s s' (s ⊗ s')).hom ≫
          s ◁ ((α_ s' s s').inv ≫ (β_ s' s).hom ▷ s' ≫ (α_ s s' s').hom) ≫
            (α_ s s (s' ⊗ s')).inv) ⊗ₘ (gatherIso s s' r).hom)) = _
      exact cups_regroup _ _ _ _ _
    rw [hq, unit_firstTwist]
  have htop : firstTwist Y ((s ⊗ s) ⊗ (s' ⊗ s')) (S ⊗ T) ≫
      Y ◁ (J.inv ≫ claspMany η ev (r + 2) ≫ dropTwo r κ) =
        Y ◁ (J.inv ≫ claspMany η ev (r + 2) ≫ dropTwo r κ) := by
    obtain ⟨c, hc⟩ : ∃ c : (s ⊗ s) ⊗ (s' ⊗ s') ⟶ 𝟙_ C,
        J.inv ≫ claspMany η ev (r + 2) ≫ dropTwo r κ =
          (c ▷ (S ⊗ T) ≫ (λ_ _).hom) ≫ (gatherIso s s' r).inv ≫ claspMany η ev r := by
      refine ⟨(((α_ s s (s' ⊗ s')).hom ≫ s ◁ (((α_ s s' s').inv ≫ (β_ s' s).inv ▷ s') ≫
        (α_ s' s s').hom)) ≫ (α_ s s' (s ⊗ s')).inv) ≫
          (claspArcs η ev ⊗ₘ claspArcs η ev) ≫ κ, ?_⟩
      rw [hJ]
      show (((((α_ s s (s' ⊗ s')).hom ≫ s ◁ (((α_ s s' s').inv ≫ (β_ s' s).inv ▷ s') ≫
        (α_ s' s s').hom)) ≫ (α_ s s' (s ⊗ s')).inv) ⊗ₘ (gatherIso s s' r).inv) ≫
          (α_ _ _ _).hom) ≫
        (claspArcs η ev ⊗ₘ (claspArcs η ev ⊗ₘ claspMany η ev r)) ≫
          ((α_ _ _ _).inv ≫ κ ▷ arcsObj s s' r ≫ (λ_ _).hom) = _
      exact clasps_regroup (C := C) _ _ _ _ _ _
    rw [hc, MonoidalCategory.whiskerLeft_comp, ← Category.assoc, firstTwist_unit]
  have hM := innerTwist_onOuter_firstTwist Y (s ⊗ s) (s' ⊗ s') S T
  have hx' : onOuter (s' ⊗ s') T (firstTwist Y (s ⊗ s) S) ≫
      onOuter (s' ⊗ s') T (Y ◁ a.inv ≫ x' ≫ Y ◁ a.hom) = 𝟙 _ := by
    rw [← hxo, ← hcomp, hxx]
    simp [onOuter_id]
  simp only [rowMap, Category.assoc]
  congr 1
  rw [hlift, hlift, hcomp, hcomp, hgo, hxo]
  simp only [Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp]
  simp only [← MonoidalCategory.whiskerLeft_comp_assoc]
  conv_lhs => rw [← reassoc_of% hbot, ← hM]
  simp only [Category.assoc, reassoc_of% hx']
  rw [← reassoc_of% innerTwist_comm Y (s ⊗ s) (s' ⊗ s') S T g', reassoc_of% hM, htop]

/-- **A ring round the first two further arcs slides over their pair.**  The first legs of the
arcs after the first carry a morphism, conjugated by the double braiding of the first leg with the
next two; when the arcs of these two leave through a morphism to the unit, the conjugation does
nothing. -/
theorem clasped_conj_dropPair (r : ℕ) (κ : (s ⊗ s') ⊗ (s ⊗ s') ⟶ 𝟙_ C)
    {x x' : s ⊗ prodList (List.replicate (r + 2) s) ⟶ s ⊗ prodList (List.replicate (r + 2) s)}
    (hx : x = s ◁ (α_ s s (prodList (List.replicate r s))).inv ≫
      firstTwist s (s ⊗ s) (prodList (List.replicate r s)) ≫
        s ◁ (α_ s s (prodList (List.replicate r s))).hom)
    (hxx : x ≫ x' = 𝟙 _)
    (g : prodList (List.replicate (r + 2) s) ⟶ prodList (List.replicate (r + 2) s)) :
    clasped η ev (r + 3) (x' ≫ s ◁ g ≫ x) ≫ (s ⊗ s') ◁ dropTwo r κ =
      clasped η ev (r + 3) (s ◁ g) ≫ (s ⊗ s') ◁ dropTwo r κ := by
  let P := prodList (List.replicate (r + 2) s)
  let Y := 𝟙_ C ⊗ s
  obtain ⟨l, hl⟩ : ∃ l : Y ≅ s, l = λ_ s := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : arcsObj s s' (r + 2) ⟶ arcsObj s s' r, D = dropTwo r κ := ⟨_, rfl⟩
  have hsucc : ∀ h : s ⊗ P ⟶ s ⊗ P,
      clasped η ev (r + 3) h ≫ (s ⊗ s') ◁ D =
        ((ρ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ η) ⊗≫
          (rowMap η ev Y (r + 2) (l.hom ▷ P ≫ h ≫ l.inv ▷ P) ≫ Y ◁ D) ▷ s' ⊗≫
          s ◁ (β_ s' (arcsObj s s' r)).inv ⊗≫ claspArcs η ev ▷ arcsObj s s' r ⊗≫
            𝟙 ((s ⊗ s') ⊗ arcsObj s s' r) := by
    intro h
    have e : (β_ s' (arcsObj s s' (r + 2))).inv ≫ s' ◁ D =
        D ▷ s' ≫ (β_ s' (arcsObj s s' r)).inv :=
      (BraidedCategory.braiding_inv_naturality_left D s').symm
    have hf : (α_ (𝟙_ C) s P).hom ≫ 𝟙_ C ◁ h ≫ (α_ (𝟙_ C) s P).inv =
        l.hom ▷ P ≫ h ≫ l.inv ▷ P := by
      rw [hl]; monoidal
    erw [clasped_eq_rowMap, rowMap_succ]
    obtain ⟨R, hR⟩ : ∃ R, R = rowMap η ev Y (r + 2) (l.hom ▷ P ≫ h ≫ l.inv ▷ P) := ⟨_, rfl⟩
    rw [← hR]
    simp only [Y, P] at hf hR ⊢
    erw [hf, ← hR]
    change (_ ≫ (λ_ ((s ⊗ s') ⊗ arcsObj s s' (r + 2))).hom) ≫ (s ⊗ s') ◁ D = _
    calc _ = ((ρ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ η) ⊗≫ R ▷ s' ⊗≫
          s ◁ (β_ s' (arcsObj s s' (r + 2))).inv ⊗≫
          (claspArcs η ev ▷ arcsObj s s' (r + 2) ≫ (s ⊗ s') ◁ D) := by monoidal
      _ = ((ρ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ η) ⊗≫ R ▷ s' ⊗≫
          s ◁ ((β_ s' (arcsObj s s' (r + 2))).inv ≫ s' ◁ D) ⊗≫
          claspArcs η ev ▷ arcsObj s s' r ⊗≫ 𝟙 ((s ⊗ s') ⊗ arcsObj s s' r) := by
        rw [← whisker_exchange]; monoidal
      _ = _ := by rw [e]; monoidal
  have hg : l.hom ▷ P ≫ s ◁ g ≫ l.inv ▷ P = Y ◁ g := by
    rw [← whisker_exchange_assoc, ← comp_whiskerRight]
    simp [P]
  have hc : l.hom ▷ P ≫ (x' ≫ s ◁ g ≫ x) ≫ l.inv ▷ P =
      (l.hom ▷ P ≫ x' ≫ l.inv ▷ P) ≫ Y ◁ g ≫ (l.hom ▷ P ≫ x ≫ l.inv ▷ P) := by
    rw [← hg]
    simp [P]
  rw [← hD]
  refine (hsucc _).trans (Eq.trans ?_ (hsucc _).symm)
  erw [hc, hg]
  rw [hD]
  congr 2
  refine congrArg (fun u => u ▷ s') (rowMap_conj_dropTwo η ev r κ ?_ ?_ g)
  · rw [hx]
    let S := prodList (List.replicate r s)
    have n := firstTwist_naturality l.hom (s ⊗ s) S
    show l.hom ▷ (s ⊗ (s ⊗ S)) ≫ (s ◁ (α_ s s S).inv ≫ firstTwist s (s ⊗ s) S ≫
      s ◁ (α_ s s S).hom) ≫ l.inv ▷ (s ⊗ (s ⊗ S)) =
      Y ◁ (α_ s s S).inv ≫ firstTwist Y (s ⊗ s) S ≫ Y ◁ (α_ s s S).hom
    simp only [Category.assoc]
    rw [← whisker_exchange_assoc, reassoc_of% n, whisker_exchange l.inv,
      ← comp_whiskerRight_assoc, Iso.hom_inv_id]
    simp
  · simp only [Category.assoc]
    simp [P, reassoc_of% hxx]

/-- The twist of the first strand with a doubled second one, on equal bands. -/
theorem braidMap_doubleAt_pureA_zero_one (s : C) (r : ℕ) :
    braidMap (List.replicate (r + 3) s) List.length_replicate
        (doubleAt (1 : Fin (r + 2)) (pureA (0 : Fin (r + 2)) 1)) =
      s ◁ (α_ s s (prodList (List.replicate r s))).inv ≫
        firstTwist s (s ⊗ s) (prodList (List.replicate r s)) ≫
          s ◁ (α_ s s (prodList (List.replicate r s))).hom := by
  obtain ⟨R, hR⟩ : ∃ R, R = List.replicate r s := ⟨_, rfl⟩
  have hlen : (s :: (s ⊗ s) :: R).length = r + 2 := by simp [hR]
  have hlen' : ([s] ++ ([s, s] ++ R)).length = r + 3 := by simp [hR]
  have h := braidMap_intoPair (A := [s]) (B := R) (a := s ⊗ s) (u := s) (v := s)
    (s ◁ (ρ_ s).inv) (n := r + 2) hlen hlen' (M := (1 : Fin (r + 2))) rfl
    (pureA (0 : Fin (r + 2)) 1)
  have hp : (pureA (0 : Fin (r + 2)) 1) =
      ⟨σ (⟨0, by omega⟩ : Fin (r + 2 - 1)) ^ 2, PureBraidGroup.σ_sq_mem _⟩ :=
    Subtype.ext (PureBraidGroup.A_adjacent (n := r + 2) ⟨0, by omega⟩)
  have hi : intoBlock [s] [s, s] R (s ◁ (ρ_ s).inv) =
      s ◁ (α_ s s (prodList R)).hom := by
    show (s ◁ (λ_ ((s ⊗ s) ⊗ prodList R)).inv ≫ (α_ s (𝟙_ C) _).inv) ≫
      (s ⊗ 𝟙_ C) ◁ ((s ◁ (ρ_ s).inv) ▷ prodList R ≫
        ((α_ s (s ⊗ 𝟙_ C) (prodList R)).hom ≫ s ◁ ((α_ s (𝟙_ C) (prodList R)).hom ≫
          s ◁ (λ_ (prodList R)).hom))) ≫
      ((α_ s (𝟙_ C) _).hom ≫ s ◁ (λ_ (s ⊗ (s ⊗ prodList R))).hom) =
        s ◁ (α_ s s (prodList R)).hom
    monoidal
  rw [hp, hi] at h
  have hb : braidMap ([s] ++ (s ⊗ s) :: R) hlen
      ⟨σ (⟨0, by omega⟩ : Fin (r + 2 - 1)) ^ 2, PureBraidGroup.σ_sq_mem _⟩ =
      firstTwist s (s ⊗ s) (prodList R) :=
    braidMap_σ_sq s (s ⊗ s) R hlen _ rfl
  rw [hb, ← hp] at h
  subst hR
  change _ = s ◁ (α_ s s (prodList (List.replicate r s))).hom ≫
    braidMap (List.replicate (r + 3) s) List.length_replicate
      (doubleAt (1 : Fin (r + 2)) (pureA (0 : Fin (r + 2)) 1)) at h
  exact ((whiskerLeftIso s (α_ s s (prodList (List.replicate r s)))).inv_comp_eq.2 h).symm

end FiniteTypeFoundations.LinkedRings

end

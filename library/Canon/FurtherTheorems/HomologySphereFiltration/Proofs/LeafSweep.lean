/-
Conjugates by the double braiding with one arc.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Rule.PairSweep

/-!
# A strand slides over a leaf which stands alone

The first legs of a row of arcs carry a morphism, conjugated by the double braiding of the first
leg with that of the next arc.  If this arc leaves through a morphism to the unit, the conjugation
does nothing: the double braiding with both legs of the arc is natural, and what it adds on the
second leg commutes with morphisms of the other first legs.

## Main results

* `FurtherTheorems.HomologySphereFiltration.clasped_conj_dropOne`: the conjugation does nothing.
-/

open CategoryTheory MonoidalCategory Braid Braid.BraidGroup
open FiniteTypeFoundations FiniteTypeFoundations.LinkedRings

universe v u

noncomputable section

namespace FurtherTheorems.HomologySphereFiltration

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {s s' : C} (η : 𝟙_ C ⟶ s ⊗ s') (ev : s ⊗ s' ⟶ 𝟙_ C)

/-- Between the two ends of an arc, a conjugation by the double braiding with its first leg does
nothing to a morphism which `Y` does not meet. -/
theorem onOuter_conj {Y S T W Z : C} (q : 𝟙_ C ⟶ s ⊗ s') (a : W ⟶ S ⊗ T) (κ : s ⊗ s' ⟶ 𝟙_ C)
    (b : S ⊗ T ⟶ Z) {x' : Y ⊗ (s ⊗ S) ⟶ Y ⊗ (s ⊗ S)} (hxx : firstTwist Y s S ≫ x' = 𝟙 _)
    (g : s ⊗ S ⟶ s ⊗ S) :
    Y ◁ ((λ_ W).inv ≫ (q ⊗ₘ a)) ≫ onOuter s' T (x' ≫ Y ◁ g ≫ firstTwist Y s S) ≫
        Y ◁ (κ ▷ (S ⊗ T) ≫ (λ_ _).hom) ≫ Y ◁ b =
      Y ◁ ((λ_ W).inv ≫ (q ⊗ₘ a)) ≫ onOuter s' T (Y ◁ g) ≫
        Y ◁ (κ ▷ (S ⊗ T) ≫ (λ_ _).hom) ≫ Y ◁ b := by
  have hM := innerTwist_onOuter_firstTwist Y s s' S T
  have hx' : onOuter s' T (firstTwist Y s S) ≫ onOuter s' T x' = 𝟙 _ := by
    rw [← onOuter_comp, hxx, onOuter_id]
  conv_lhs => rw [← unit_firstTwist q a, ← hM]
  simp only [onOuter_comp, Category.assoc, reassoc_of% hx']
  rw [← reassoc_of% innerTwist_comm Y s s' S T g, reassoc_of% hM,
    ← Category.assoc (firstTwist _ _ _), firstTwist_unit]

/-- The first arc of a row leaves through a morphism to the unit. -/
abbrev dropOne (r : ℕ) (κ : s ⊗ s' ⟶ 𝟙_ C) : arcsObj s s' (r + 1) ⟶ arcsObj s s' r :=
  show (s ⊗ s') ⊗ arcsObj s s' r ⟶ arcsObj s s' r from κ ▷ arcsObj s s' r ≫ (λ_ _).hom

/-- A row whose first arc leaves by itself. -/
theorem rowMap_dropOne (r : ℕ) (κ : s ⊗ s' ⟶ 𝟙_ C) (Y : C)
    (h : Y ⊗ (s ⊗ prodList (List.replicate r s)) ⟶ Y ⊗ (s ⊗ prodList (List.replicate r s))) :
    rowMap η ev Y (r + 1) h ≫ Y ◁ dropOne r κ =
      (ρ_ Y).inv ≫ Y ◁ ((λ_ (𝟙_ C)).inv ≫ (η ⊗ₘ cupsMany η r ≫ (gatherIso s s' r).hom)) ≫
        onOuter s' (prodList (List.replicate r s')) h ≫
        Y ◁ ((claspArcs η ev ≫ κ) ▷ _ ≫ (λ_ _).hom) ≫
        Y ◁ ((gatherIso s s' r).inv ≫ claspMany η ev r) := by
  obtain ⟨G, hG⟩ : ∃ G, G = gatherIso s s' r := ⟨_, rfl⟩
  have hlift : legsMap s s' (r + 1) h = Y ◁ ((s ⊗ s') ◁ G.hom) ≫
      onOuter s' (prodList (List.replicate r s')) h ≫ Y ◁ ((s ⊗ s') ◁ G.inv) := by
    refine (legsMap_eq s s' (r + 1) h).trans ?_
    rw [hG]
    show Y ◁ ((s ⊗ s') ◁ (gatherIso s s' r).hom ≫ (midSwap s s' _ _).hom) ≫ _ ≫ _ ≫ _ ≫
      Y ◁ ((midSwap s s' _ _).inv ≫ (s ⊗ s') ◁ (gatherIso s s' r).inv) = _
    simp only [onOuter, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rfl
  refine (congrArg (fun u => ((ρ_ Y).inv ≫ Y ◁ cupsMany η (r + 1) ≫ u ≫
    Y ◁ claspMany η ev (r + 1)) ≫ Y ◁ dropOne r κ) hlift).trans ?_
  rw [← hG]
  show ((ρ_ Y).inv ≫ Y ◁ ((λ_ (𝟙_ C)).inv ≫ (η ⊗ₘ cupsMany η r)) ≫ (Y ◁ ((s ⊗ s') ◁ G.hom) ≫
      onOuter s' (prodList (List.replicate r s')) h ≫ Y ◁ ((s ⊗ s') ◁ G.inv)) ≫
      Y ◁ (claspArcs η ev ⊗ₘ claspMany η ev r)) ≫
        Y ◁ (κ ▷ arcsObj s s' r ≫ (λ_ _).hom) = _
  have e₁ : ((λ_ (𝟙_ C)).inv ≫ (η ⊗ₘ cupsMany η r)) ≫ (s ⊗ s') ◁ G.hom =
      (λ_ (𝟙_ C)).inv ≫ (η ⊗ₘ cupsMany η r ≫ G.hom) := by
    rw [Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
  have e₂ : (s ⊗ s') ◁ G.inv ≫ (claspArcs η ev ⊗ₘ claspMany η ev r) ≫
      κ ▷ arcsObj s s' r ≫ (λ_ _).hom =
      ((claspArcs η ev ≫ κ) ▷ _ ≫ (λ_ _).hom) ≫ G.inv ≫ claspMany η ev r := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp, ← tensorHom_id κ,
      tensorHom_comp_tensorHom_assoc, Category.comp_id, MonoidalCategory.tensorHom_def,
      Category.assoc, leftUnitor_naturality, Category.assoc]
  rw [← e₁]
  simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, e₂]
  simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]

/-- The first arc of a clasped row by itself, with a morphism of the further ones. -/
theorem clasped_succ_comp {m : ℕ} {E : C} (D : arcsObj s s' m ⟶ E)
    (h : s ⊗ prodList (List.replicate m s) ⟶ s ⊗ prodList (List.replicate m s)) :
    clasped η ev (m + 1) h ≫ (s ⊗ s') ◁ D =
      ((ρ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ η) ⊗≫
        (rowMap η ev (𝟙_ C ⊗ s) m ((λ_ s).hom ▷ _ ≫ h ≫ (λ_ s).inv ▷ _) ≫
          (𝟙_ C ⊗ s) ◁ D) ▷ s' ⊗≫
        s ◁ (β_ s' E).inv ⊗≫ claspArcs η ev ▷ E ⊗≫ 𝟙 ((s ⊗ s') ⊗ E) := by
  have e : (β_ s' (arcsObj s s' m)).inv ≫ s' ◁ D = D ▷ s' ≫ (β_ s' E).inv :=
    (BraidedCategory.braiding_inv_naturality_left D s').symm
  have hf : (α_ (𝟙_ C) s (prodList (List.replicate m s))).hom ≫ 𝟙_ C ◁ h ≫
      (α_ (𝟙_ C) s (prodList (List.replicate m s))).inv =
      (λ_ s).hom ▷ _ ≫ h ≫ (λ_ s).inv ▷ _ := by
    monoidal
  obtain ⟨R, hR⟩ : ∃ R, R = rowMap η ev (𝟙_ C ⊗ s) m ((λ_ s).hom ▷ _ ≫ h ≫ (λ_ s).inv ▷ _) :=
    ⟨_, rfl⟩
  have h₁ := rowMap_succ η ev (𝟙_ C) m (𝟙_ C ◁ h)
  erw [hf, ← hR] at h₁
  refine (congrArg (fun u => u ≫ (s ⊗ s') ◁ D) ((clasped_eq_rowMap η ev (m + 1) h).trans
    (congrArg (fun u => u ≫ (λ_ ((s ⊗ s') ⊗ arcsObj s s' m)).hom) h₁))).trans ?_
  rw [← hR]
  calc _ = ((ρ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ η) ⊗≫ R ▷ s' ⊗≫ s ◁ (β_ s' (arcsObj s s' m)).inv ⊗≫
        (claspArcs η ev ▷ arcsObj s s' m ≫ (s ⊗ s') ◁ D) := by monoidal
    _ = ((ρ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ η) ⊗≫ R ▷ s' ⊗≫
        s ◁ ((β_ s' (arcsObj s s' m)).inv ≫ s' ◁ D) ⊗≫ claspArcs η ev ▷ E ⊗≫
          𝟙 ((s ⊗ s') ⊗ E) := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [e]; monoidal

/-- **A ring round the next arc slides over it.**  The first legs of the arcs after the first
carry a morphism, conjugated by the double braiding of the first leg with the next one; when the
arc of this one leaves through a morphism to the unit, the conjugation does nothing. -/
theorem clasped_conj_dropOne (r : ℕ) (κ : s ⊗ s' ⟶ 𝟙_ C)
    {x' : s ⊗ (s ⊗ prodList (List.replicate r s)) ⟶ s ⊗ (s ⊗ prodList (List.replicate r s))}
    (hxx : firstTwist s s (prodList (List.replicate r s)) ≫ x' = 𝟙 _)
    (g : s ⊗ prodList (List.replicate r s) ⟶ s ⊗ prodList (List.replicate r s)) :
    clasped η ev (r + 2) (x' ≫ s ◁ g ≫ firstTwist s s (prodList (List.replicate r s))) ≫
        (s ⊗ s') ◁ dropOne r κ =
      clasped η ev (r + 2) (s ◁ g) ≫ (s ⊗ s') ◁ dropOne r κ := by
  refine (clasped_succ_comp η ev (m := r + 1) _ _).trans
    (Eq.trans ?_ (clasped_succ_comp η ev (m := r + 1) _ _).symm)
  refine congrArg (fun u => ((ρ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ η) ⊗≫ u ▷ s' ⊗≫
    s ◁ (β_ s' (arcsObj s s' r)).inv ⊗≫ claspArcs η ev ▷ arcsObj s s' r ⊗≫
      𝟙 ((s ⊗ s') ⊗ arcsObj s s' r)) ?_
  refine (rowMap_dropOne η ev r κ _ _).trans (Eq.trans ?_ (rowMap_dropOne η ev r κ _ _).symm)
  refine congrArg (fun u => (ρ_ (𝟙_ C ⊗ s)).inv ≫ u) ?_
  obtain ⟨l, hl⟩ : ∃ l : 𝟙_ C ⊗ s ≅ s, l = λ_ s := ⟨_, rfl⟩
  let S := prodList (List.replicate r s)
  have hn : l.hom ▷ (s ⊗ S) ≫ firstTwist s s S = firstTwist (𝟙_ C ⊗ s) s S ≫ l.hom ▷ (s ⊗ S) :=
    firstTwist_naturality l.hom s S
  have hll : l.inv ▷ (s ⊗ S) ≫ l.hom ▷ (s ⊗ S) = 𝟙 _ := by rw [← comp_whiskerRight]; simp
  have hll' : l.hom ▷ (s ⊗ S) ≫ l.inv ▷ (s ⊗ S) = 𝟙 _ := by rw [← comp_whiskerRight]; simp
  have hg : l.hom ▷ (s ⊗ S) ≫ s ◁ g ≫ l.inv ▷ (s ⊗ S) = (𝟙_ C ⊗ s) ◁ g := by
    rw [← whisker_exchange_assoc, hll', Category.comp_id]
  have hc : l.hom ▷ (s ⊗ S) ≫ (x' ≫ s ◁ g ≫ firstTwist s s S) ≫ l.inv ▷ (s ⊗ S) =
      (l.hom ▷ (s ⊗ S) ≫ x' ≫ l.inv ▷ (s ⊗ S)) ≫ (𝟙_ C ⊗ s) ◁ g ≫
        firstTwist (𝟙_ C ⊗ s) s S := by
    rw [← hg]
    simp only [Category.assoc, reassoc_of% hll]
    rw [← cancel_mono (l.hom ▷ (s ⊗ S))]
    simp only [Category.assoc, hll, ← hn, reassoc_of% hll, Category.comp_id]
  refine (congrArg (fun u => (𝟙_ C ⊗ s) ◁ ((λ_ (𝟙_ C)).inv ≫
    (η ⊗ₘ cupsMany η r ≫ (gatherIso s s' r).hom)) ≫ onOuter s' (prodList (List.replicate r s')) u ≫
      (𝟙_ C ⊗ s) ◁ ((claspArcs η ev ≫ κ) ▷ _ ≫ (λ_ _).hom) ≫
        (𝟙_ C ⊗ s) ◁ ((gatherIso s s' r).inv ≫ claspMany η ev r)) (hl ▸ hc)).trans
    (Eq.trans ?_ (congrArg (fun u => (𝟙_ C ⊗ s) ◁ ((λ_ (𝟙_ C)).inv ≫
      (η ⊗ₘ cupsMany η r ≫ (gatherIso s s' r).hom)) ≫
        onOuter s' (prodList (List.replicate r s')) u ≫
          (𝟙_ C ⊗ s) ◁ ((claspArcs η ev ≫ κ) ▷ _ ≫ (λ_ _).hom) ≫
            (𝟙_ C ⊗ s) ◁ ((gatherIso s s' r).inv ≫ claspMany η ev r)) (hl ▸ hg)).symm)
  have hfin : firstTwist (𝟙_ C ⊗ s) s S ≫ l.hom ▷ (s ⊗ S) ≫ x' ≫ l.inv ▷ (s ⊗ S) = 𝟙 _ := by
    rw [← reassoc_of% hn, reassoc_of% hxx, hll']
  exact onOuter_conj η _ _ _ (hl ▸ hfin) g

end FurtherTheorems.HomologySphereFiltration

end

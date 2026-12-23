/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.Chains
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.MoveSlides

/-!
# The values of the drawings of the patterns `{0, 1}` and `{3, 4}`

The drawings of three cells turn strands down and up beside the others.  Sliding the crossings
past the turns gives the shapes of the identities of slabs, and thereby an identity of the
composites of coupons, pairings and braidings passes to the values of the drawings, in both signs.

## Main results

* `DefectTQFT.SurgeryHQFT.zeroOne_presentedVal`,
  `DefectTQFT.SurgeryHQFT.zeroOne_presentedVal_opposite`,
  `DefectTQFT.SurgeryHQFT.threeFour_presentedVal`,
  `DefectTQFT.SurgeryHQFT.threeFour_presentedVal_opposite`: the relation of the values.
-/

open CategoryTheory MonoidalCategory Set Autonomous RibbonGraphB TensorCat
open CategoryTheory.PivotalCategoryB (leftDualPairing pivotalIso pivotalIso_naturality)
open TangleB.RibbonCat (signedObj)

universe w v u

noncomputable section

namespace DefectTQFT.SurgeryHQFT

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [BraidedCategory C]
  [PivotalCategoryB C] (hθ : TensorCat.IsRibbon (pivotalTwist C pivotalIso pivotalIso_naturality))
  {X Y : Boundary C} (hX : X.IsCentred) (hY : Y.IsCentred) {D D' : Diagram X Y}
  {W W' : Finset (ℝ × ℝ)} {L L' : Set ℝ} {A B E F G Q S T V Z : C} {d : k}

/-- **The values of the drawings of `{0, 1}`**: three cells and two. -/
theorem zeroOne_presentedVal (hD : D.IsLevelled W L) (hD' : D'.IsLevelled W' L')
    {R : Fin 11 → D.Row} (hR : D.IsRowChain L R) {R' : Fin 5 → D'.Row} (hR' : D'.IsRowChain L' R')
    {t₁ : B ⊗ Z ⟶ F ⊗ Q} {t₂ : A ⊗ F ⟶ G ⊗ S} {t₃ : G ⊗ T ⟶ E ⊗ Z}
    {u₁ : A ⊗ B ⟶ E ⊗ V} {u₂ : T ⊗ V ⟶ S ⊗ Q}
    (e₀ : (R 0).word = [(A, true), (B, true), (Q, false)])
    (e₁ : (R 1).word = [(A, true), (B, true), (Z, true), (Z, false), (Q, false)])
    (e₂ : (R 2).word = [(A, true), (F, true), (Q, true), (Z, false), (Q, false)])
    (e₃ : (R 3).word = [(A, true), (F, true), (Z, false), (Q, true), (Q, false)])
    (e₄ : (R 4).word = [(A, true), (F, true), (Z, false)])
    (e₅ : (R 5).word = [(G, true), (S, true), (Z, false)])
    (e₆ : (R 6).word = [(G, true), (Z, false), (S, true)])
    (e₇ : (R 7).word = [(G, true), (T, true), (T, false), (Z, false), (S, true)])
    (e₈ : (R 8).word = [(G, true), (T, true), (Z, false), (T, false), (S, true)])
    (e₉ : (R 9).word = [(E, true), (Z, true), (Z, false), (T, false), (S, true)])
    (e₁₀ : (R 10).word = [(E, true), (T, false), (S, true)])
    (h₁ : Diagram.HasSlabValue hθ D W L (R 0) (R 1) ((castIso signedObj e₀).hom ≫
      cupSlab (pivotalTwist C pivotalIso pivotalIso_naturality) [(A, true), (B, true)] Z true
        [(Q, false)] ≫
        (castIso signedObj e₁).inv))
    (h₂ : Diagram.HasSlabValue hθ D W L (R 1) (R 2) ((castIso signedObj e₁).hom ≫
      couponSlab [(A, true)] [(B, true), (Z, true)] [(F, true), (Q, true)] [(Z, false),
        (Q, false)] t₁ ≫
        (castIso signedObj e₂).inv))
    (h₃ : Diagram.HasSlabValue hθ D W L (R 2) (R 3) ((castIso signedObj e₂).hom ≫
      crossSlab [(A, true), (F, true)] false (Q, true) (Z, false) [(Q, false)] ≫
        (castIso signedObj e₃).inv))
    (h₄ : Diagram.HasSlabValue hθ D W L (R 3) (R 4) ((castIso signedObj e₃).hom ≫
      capSlab (pivotalTwist C pivotalIso pivotalIso_naturality) [(A, true), (F, true),
        (Z, false)] Q false [] ≫
        (castIso signedObj e₄).inv))
    (h₅ : Diagram.HasSlabValue hθ D W L (R 4) (R 5) ((castIso signedObj e₄).hom ≫
      couponSlab [] [(A, true), (F, true)] [(G, true), (S, true)] [(Z, false)] t₂ ≫
        (castIso signedObj e₅).inv))
    (h₆ : Diagram.HasSlabValue hθ D W L (R 5) (R 6) ((castIso signedObj e₅).hom ≫
      crossSlab [(G, true)] false (S, true) (Z, false) [] ≫
        (castIso signedObj e₆).inv))
    (h₇ : Diagram.HasSlabValue hθ D W L (R 6) (R 7) ((castIso signedObj e₆).hom ≫
      cupSlab (pivotalTwist C pivotalIso pivotalIso_naturality) [(G, true)] T true [(Z, false),
        (S, true)] ≫
        (castIso signedObj e₇).inv))
    (h₈ : Diagram.HasSlabValue hθ D W L (R 7) (R 8) ((castIso signedObj e₇).hom ≫
      crossSlab [(G, true), (T, true)] false (T, false) (Z, false) [(S, true)] ≫
        (castIso signedObj e₈).inv))
    (h₉ : Diagram.HasSlabValue hθ D W L (R 8) (R 9) ((castIso signedObj e₈).hom ≫
      couponSlab [] [(G, true), (T, true)] [(E, true), (Z, true)] [(Z, false), (T, false),
        (S, true)] t₃ ≫
        (castIso signedObj e₉).inv))
    (h₁₀ : Diagram.HasSlabValue hθ D W L (R 9) (R 10) ((castIso signedObj e₉).hom ≫
      capSlab (pivotalTwist C pivotalIso pivotalIso_naturality) [(E, true)] Z false [(T, false),
        (S, true)] ≫
        (castIso signedObj e₁₀).inv))
    (e₀' : (R' 0).word = [(A, true), (B, true), (Q, false)])
    (e₁' : (R' 1).word = [(E, true), (V, true), (Q, false)])
    (e₂' : (R' 2).word = [(E, true), (T, false), (T, true), (V, true), (Q, false)])
    (e₃' : (R' 3).word = [(E, true), (T, false), (S, true), (Q, true), (Q, false)])
    (e₄' : (R' 4).word = [(E, true), (T, false), (S, true)])
    (k₁ : Diagram.HasSlabValue hθ D' W' L' (R' 0) (R' 1) ((castIso signedObj e₀').hom ≫
      couponSlab [] [(A, true), (B, true)] [(E, true), (V, true)] [(Q, false)] u₁ ≫
        (castIso signedObj e₁').inv))
    (k₂ : Diagram.HasSlabValue hθ D' W' L' (R' 1) (R' 2) ((castIso signedObj e₁').hom ≫
      cupSlab (pivotalTwist C pivotalIso pivotalIso_naturality) [(E, true)] T false [(V, true),
        (Q, false)] ≫
        (castIso signedObj e₂').inv))
    (k₃ : Diagram.HasSlabValue hθ D' W' L' (R' 2) (R' 3) ((castIso signedObj e₂').hom ≫
      couponSlab [(E, true), (T, false)] [(T, true), (V, true)] [(S, true), (Q, true)]
        [(Q, false)] u₂ ≫
        (castIso signedObj e₃').inv))
    (k₄ : Diagram.HasSlabValue hθ D' W' L' (R' 3) (R' 4) ((castIso signedObj e₃').hom ≫
      capSlab (pivotalTwist C pivotalIso pivotalIso_naturality) [(E, true), (T, false),
        (S, true)] Q false [] ≫
        (castIso signedObj e₄').inv))
    (h : (𝟙 (A ⊗ (B ⊗ (Qᘁ : C))) ⊗≫
        (A ⊗ B) ◁ η_ Z (Zᘁ : C) ▷ (Qᘁ : C) ⊗≫
        A ◁ t₁ ▷ ((Zᘁ : C) ⊗ (Qᘁ : C)) ⊗≫
        (A ⊗ F) ◁ (β_ (Zᘁ : C) Q).inv ▷ (Qᘁ : C) ⊗≫
        ((A ⊗ F) ⊗ (Zᘁ : C)) ◁ @ExactPairing.evaluation C _ _ (Qᘁ : C) Q
            (leftDualPairing Q) ⊗≫
        t₂ ▷ (Zᘁ : C) ⊗≫
        G ◁ (β_ (Zᘁ : C) S).inv ⊗≫
        G ◁ η_ T (Tᘁ : C) ▷ ((Zᘁ : C) ⊗ S) ⊗≫
        t₃ ▷ ((Tᘁ : C) ⊗ ((Zᘁ : C) ⊗ S)) ⊗≫
        E ◁ (β_ Z (Tᘁ : C)).hom ▷ ((Zᘁ : C) ⊗ S) ⊗≫
        (E ⊗ (Tᘁ : C)) ◁ @ExactPairing.evaluation C _ _ (Zᘁ : C) Z
            (leftDualPairing Z) ▷ S ⊗≫
        𝟙 (E ⊗ ((Tᘁ : C) ⊗ S))) =
      d • (𝟙 (A ⊗ (B ⊗ (Qᘁ : C))) ⊗≫
        u₁ ▷ (Qᘁ : C) ⊗≫
        E ◁ @ExactPairing.coevaluation C _ _ (Tᘁ : C) T
            (leftDualPairing T) ▷ (V ⊗ (Qᘁ : C)) ⊗≫
        (E ⊗ (Tᘁ : C)) ◁ u₂ ▷ (Qᘁ : C) ⊗≫
        ((E ⊗ (Tᘁ : C)) ⊗ S) ◁ @ExactPairing.evaluation C _ _ (Qᘁ : C) Q
            (leftDualPairing Q) ⊗≫
        𝟙 (E ⊗ ((Tᘁ : C) ⊗ S)))) :
    D.presentedVal hθ hX hY = d • D'.presentedVal hθ hX hY := by
  have h1₂ := hR.trans h₁ h₂ (by decide) (by decide)
  have h1₃ := hR.trans h1₂ h₃ (by decide) (by decide)
  have h1₄ := hR.trans h1₃ h₄ (by decide) (by decide)
  have h1₅ := hR.trans h1₄ h₅ (by decide) (by decide)
  have h1₆ := hR.trans h1₅ h₆ (by decide) (by decide)
  have h1₇ := hR.trans h1₆ h₇ (by decide) (by decide)
  have h1₈ := hR.trans h1₇ h₈ (by decide) (by decide)
  have h1₉ := hR.trans h1₈ h₉ (by decide) (by decide)
  have h1₁₀ := hR.trans h1₉ h₁₀ (by decide) (by decide)
  have k1₂ := hR'.trans k₁ k₂ (by decide) (by decide)
  have k1₃ := hR'.trans k1₂ k₃ (by decide) (by decide)
  have k1₄ := hR'.trans k1₃ k₄ (by decide) (by decide)
  have hrel := zeroOne_slabs h
  refine Diagram.presentedVal_smul_of_slabValues hθ hX hY hD' hD hR'.bottom hR'.top hR.bottom hR.top
    e₀' e₄' e₀ e₁₀ k1₄ h1₁₀ ?_
  simp only [Category.assoc]
  exact (congrArg (fun z => _ ≫ _ ≫ _ ≫ _ ≫ _ ≫ _ ≫ _ ≫ z)
    (crossSlab_couponSlab_capSlab (pivotalTwist C pivotalIso pivotalIso_naturality) [] false false
      Z (T, false) (E, true) [(S, true)] [(G, true), (T, true)] t₃)).trans hrel

/-- **The values of the drawings of `{0, 1}`** with the signs changed. -/
theorem zeroOne_presentedVal_opposite (hD : D.IsLevelled W L) (hD' : D'.IsLevelled W' L')
    {R : Fin 11 → D.Row} (hR : D.IsRowChain L R) {R' : Fin 5 → D'.Row} (hR' : D'.IsRowChain L' R')
    {t₁ : E ⊗ Z ⟶ G ⊗ T} {t₂ : G ⊗ S ⟶ A ⊗ F} {t₃ : F ⊗ Q ⟶ B ⊗ Z}
    {u₁ : S ⊗ Q ⟶ T ⊗ V} {u₂ : E ⊗ V ⟶ A ⊗ B}
    (e₀ : (R 0).word = [(E, true), (T, false), (S, true)])
    (e₁ : (R 1).word = [(E, true), (Z, true), (Z, false), (T, false), (S, true)])
    (e₂ : (R 2).word = [(G, true), (T, true), (Z, false), (T, false), (S, true)])
    (e₃ : (R 3).word = [(G, true), (T, true), (T, false), (Z, false), (S, true)])
    (e₄ : (R 4).word = [(G, true), (Z, false), (S, true)])
    (e₅ : (R 5).word = [(G, true), (S, true), (Z, false)])
    (e₆ : (R 6).word = [(A, true), (F, true), (Z, false)])
    (e₇ : (R 7).word = [(A, true), (F, true), (Z, false), (Q, true), (Q, false)])
    (e₈ : (R 8).word = [(A, true), (F, true), (Q, true), (Z, false), (Q, false)])
    (e₉ : (R 9).word = [(A, true), (B, true), (Z, true), (Z, false), (Q, false)])
    (e₁₀ : (R 10).word = [(A, true), (B, true), (Q, false)])
    (h₁ : Diagram.HasSlabValue hθ D W L (R 0) (R 1) ((castIso signedObj e₀).hom ≫
      cupSlab (pivotalTwist C pivotalIso pivotalIso_naturality) [(E, true)] Z true [(T, false),
        (S, true)] ≫
        (castIso signedObj e₁).inv))
    (h₂ : Diagram.HasSlabValue hθ D W L (R 1) (R 2) ((castIso signedObj e₁).hom ≫
      couponSlab [] [(E, true), (Z, true)] [(G, true), (T, true)] [(Z, false), (T, false),
        (S, true)] t₁ ≫
        (castIso signedObj e₂).inv))
    (h₃ : Diagram.HasSlabValue hθ D W L (R 2) (R 3) ((castIso signedObj e₂).hom ≫
      crossSlab [(G, true), (T, true)] true (Z, false) (T, false) [(S, true)] ≫
        (castIso signedObj e₃).inv))
    (h₄ : Diagram.HasSlabValue hθ D W L (R 3) (R 4) ((castIso signedObj e₃).hom ≫
      capSlab (pivotalTwist C pivotalIso pivotalIso_naturality) [(G, true)] T false [(Z, false),
        (S, true)] ≫
        (castIso signedObj e₄).inv))
    (h₅ : Diagram.HasSlabValue hθ D W L (R 4) (R 5) ((castIso signedObj e₄).hom ≫
      crossSlab [(G, true)] true (Z, false) (S, true) [] ≫
        (castIso signedObj e₅).inv))
    (h₆ : Diagram.HasSlabValue hθ D W L (R 5) (R 6) ((castIso signedObj e₅).hom ≫
      couponSlab [] [(G, true), (S, true)] [(A, true), (F, true)] [(Z, false)] t₂ ≫
        (castIso signedObj e₆).inv))
    (h₇ : Diagram.HasSlabValue hθ D W L (R 6) (R 7) ((castIso signedObj e₆).hom ≫
      cupSlab (pivotalTwist C pivotalIso pivotalIso_naturality) [(A, true), (F, true),
        (Z, false)] Q true [] ≫
        (castIso signedObj e₇).inv))
    (h₈ : Diagram.HasSlabValue hθ D W L (R 7) (R 8) ((castIso signedObj e₇).hom ≫
      crossSlab [(A, true), (F, true)] true (Z, false) (Q, true) [(Q, false)] ≫
        (castIso signedObj e₈).inv))
    (h₉ : Diagram.HasSlabValue hθ D W L (R 8) (R 9) ((castIso signedObj e₈).hom ≫
      couponSlab [(A, true)] [(F, true), (Q, true)] [(B, true), (Z, true)] [(Z, false),
        (Q, false)] t₃ ≫
        (castIso signedObj e₉).inv))
    (h₁₀ : Diagram.HasSlabValue hθ D W L (R 9) (R 10) ((castIso signedObj e₉).hom ≫
      capSlab (pivotalTwist C pivotalIso pivotalIso_naturality) [(A, true), (B, true)] Z false
        [(Q, false)] ≫
        (castIso signedObj e₁₀).inv))
    (e₀' : (R' 0).word = [(E, true), (T, false), (S, true)])
    (e₁' : (R' 1).word = [(E, true), (T, false), (S, true), (Q, true), (Q, false)])
    (e₂' : (R' 2).word = [(E, true), (T, false), (T, true), (V, true), (Q, false)])
    (e₃' : (R' 3).word = [(E, true), (V, true), (Q, false)])
    (e₄' : (R' 4).word = [(A, true), (B, true), (Q, false)])
    (k₁ : Diagram.HasSlabValue hθ D' W' L' (R' 0) (R' 1) ((castIso signedObj e₀').hom ≫
      cupSlab (pivotalTwist C pivotalIso pivotalIso_naturality) [(E, true), (T, false),
        (S, true)] Q true [] ≫
        (castIso signedObj e₁').inv))
    (k₂ : Diagram.HasSlabValue hθ D' W' L' (R' 1) (R' 2) ((castIso signedObj e₁').hom ≫
      couponSlab [(E, true), (T, false)] [(S, true), (Q, true)] [(T, true), (V, true)]
        [(Q, false)] u₁ ≫
        (castIso signedObj e₂').inv))
    (k₃ : Diagram.HasSlabValue hθ D' W' L' (R' 2) (R' 3) ((castIso signedObj e₂').hom ≫
      capSlab (pivotalTwist C pivotalIso pivotalIso_naturality) [(E, true)] T true [(V, true),
        (Q, false)] ≫
        (castIso signedObj e₃').inv))
    (k₄ : Diagram.HasSlabValue hθ D' W' L' (R' 3) (R' 4) ((castIso signedObj e₃').hom ≫
      couponSlab [] [(E, true), (V, true)] [(A, true), (B, true)] [(Q, false)] u₂ ≫
        (castIso signedObj e₄').inv))
    (h : (𝟙 (E ⊗ ((Tᘁ : C) ⊗ S)) ⊗≫
        (E ⊗ (Tᘁ : C)) ◁ η_ Z (Zᘁ : C) ▷ S ⊗≫
        E ◁ (β_ Z (Tᘁ : C)).inv ▷ ((Zᘁ : C) ⊗ S) ⊗≫
        t₁ ▷ ((Tᘁ : C) ⊗ ((Zᘁ : C) ⊗ S)) ⊗≫
        G ◁ @ExactPairing.evaluation C _ _ (Tᘁ : C) T
            (leftDualPairing T) ▷ ((Zᘁ : C) ⊗ S) ⊗≫
        G ◁ (β_ (Zᘁ : C) S).hom ⊗≫
        t₂ ▷ (Zᘁ : C) ⊗≫
        ((A ⊗ F) ⊗ (Zᘁ : C)) ◁ η_ Q (Qᘁ : C) ⊗≫
        (A ⊗ F) ◁ (β_ (Zᘁ : C) Q).hom ▷ (Qᘁ : C) ⊗≫
        A ◁ t₃ ▷ ((Zᘁ : C) ⊗ (Qᘁ : C)) ⊗≫
        (A ⊗ B) ◁ @ExactPairing.evaluation C _ _ (Zᘁ : C) Z
            (leftDualPairing Z) ▷ (Qᘁ : C) ⊗≫
        𝟙 (A ⊗ (B ⊗ (Qᘁ : C)))) =
      d • (𝟙 (E ⊗ ((Tᘁ : C) ⊗ S)) ⊗≫
        (E ⊗ ((Tᘁ : C) ⊗ S)) ◁ η_ Q (Qᘁ : C) ⊗≫
        (E ⊗ (Tᘁ : C)) ◁ u₁ ▷ (Qᘁ : C) ⊗≫
        E ◁ ε_ T (Tᘁ : C) ▷ (V ⊗ (Qᘁ : C)) ⊗≫
        u₂ ▷ (Qᘁ : C) ⊗≫
        𝟙 (A ⊗ (B ⊗ (Qᘁ : C))))) :
    D.presentedVal hθ hX hY = d • D'.presentedVal hθ hX hY := by
  have h1₂ := hR.trans h₁ h₂ (by decide) (by decide)
  have h1₃ := hR.trans h1₂ h₃ (by decide) (by decide)
  have h1₄ := hR.trans h1₃ h₄ (by decide) (by decide)
  have h1₅ := hR.trans h1₄ h₅ (by decide) (by decide)
  have h1₆ := hR.trans h1₅ h₆ (by decide) (by decide)
  have h1₇ := hR.trans h1₆ h₇ (by decide) (by decide)
  have h1₈ := hR.trans h1₇ h₈ (by decide) (by decide)
  have h1₉ := hR.trans h1₈ h₉ (by decide) (by decide)
  have h1₁₀ := hR.trans h1₉ h₁₀ (by decide) (by decide)
  have k1₂ := hR'.trans k₁ k₂ (by decide) (by decide)
  have k1₃ := hR'.trans k1₂ k₃ (by decide) (by decide)
  have k1₄ := hR'.trans k1₃ k₄ (by decide) (by decide)
  have hrel := zeroOne_slabs_opposite h
  refine Diagram.presentedVal_smul_of_slabValues hθ hX hY hD' hD hR'.bottom hR'.top hR.bottom hR.top
    e₀' e₄' e₀ e₁₀ k1₄ h1₁₀ ?_
  simp only [Category.assoc]
  exact (cupSlab_couponSlab_crossSlab_assoc (pivotalTwist C pivotalIso pivotalIso_naturality)
    [] true true Z (T, false) (E, true) [(S, true)] [(G, true), (T, true)] t₁ _).trans hrel

/-- **The values of the drawings of `{3, 4}`**: three cells and two. -/
theorem threeFour_presentedVal (hD : D.IsLevelled W L) (hD' : D'.IsLevelled W' L')
    {R : Fin 11 → D.Row} (hR : D.IsRowChain L R) {R' : Fin 5 → D'.Row} (hR' : D'.IsRowChain L' R')
    {t₁ : E ⊗ V ⟶ A ⊗ B} {t₂ : A ⊗ F ⟶ G ⊗ S} {t₃ : S ⊗ Q ⟶ T ⊗ V}
    {u₁ : F ⊗ Q ⟶ B ⊗ Z} {u₂ : E ⊗ Z ⟶ G ⊗ T}
    (e₀ : (R 0).word = [(E, true), (B, false), (F, true)])
    (e₁ : (R 1).word = [(E, true), (V, true), (V, false), (B, false), (F, true)])
    (e₂ : (R 2).word = [(A, true), (B, true), (V, false), (B, false), (F, true)])
    (e₃ : (R 3).word = [(A, true), (B, true), (B, false), (V, false), (F, true)])
    (e₄ : (R 4).word = [(A, true), (V, false), (F, true)])
    (e₅ : (R 5).word = [(A, true), (F, true), (V, false)])
    (e₆ : (R 6).word = [(G, true), (S, true), (V, false)])
    (e₇ : (R 7).word = [(G, true), (S, true), (V, false), (Q, true), (Q, false)])
    (e₈ : (R 8).word = [(G, true), (S, true), (Q, true), (V, false), (Q, false)])
    (e₉ : (R 9).word = [(G, true), (T, true), (V, true), (V, false), (Q, false)])
    (e₁₀ : (R 10).word = [(G, true), (T, true), (Q, false)])
    (h₁ : Diagram.HasSlabValue hθ D W L (R 0) (R 1) ((castIso signedObj e₀).hom ≫
      cupSlab (pivotalTwist C pivotalIso pivotalIso_naturality) [(E, true)] V true [(B, false),
        (F, true)] ≫
        (castIso signedObj e₁).inv))
    (h₂ : Diagram.HasSlabValue hθ D W L (R 1) (R 2) ((castIso signedObj e₁).hom ≫
      couponSlab [] [(E, true), (V, true)] [(A, true), (B, true)] [(V, false), (B, false),
        (F, true)] t₁ ≫
        (castIso signedObj e₂).inv))
    (h₃ : Diagram.HasSlabValue hθ D W L (R 2) (R 3) ((castIso signedObj e₂).hom ≫
      crossSlab [(A, true), (B, true)] false (V, false) (B, false) [(F, true)] ≫
        (castIso signedObj e₃).inv))
    (h₄ : Diagram.HasSlabValue hθ D W L (R 3) (R 4) ((castIso signedObj e₃).hom ≫
      capSlab (pivotalTwist C pivotalIso pivotalIso_naturality) [(A, true)] B false [(V, false),
        (F, true)] ≫
        (castIso signedObj e₄).inv))
    (h₅ : Diagram.HasSlabValue hθ D W L (R 4) (R 5) ((castIso signedObj e₄).hom ≫
      crossSlab [(A, true)] false (V, false) (F, true) [] ≫
        (castIso signedObj e₅).inv))
    (h₆ : Diagram.HasSlabValue hθ D W L (R 5) (R 6) ((castIso signedObj e₅).hom ≫
      couponSlab [] [(A, true), (F, true)] [(G, true), (S, true)] [(V, false)] t₂ ≫
        (castIso signedObj e₆).inv))
    (h₇ : Diagram.HasSlabValue hθ D W L (R 6) (R 7) ((castIso signedObj e₆).hom ≫
      cupSlab (pivotalTwist C pivotalIso pivotalIso_naturality) [(G, true), (S, true),
        (V, false)] Q true [] ≫
        (castIso signedObj e₇).inv))
    (h₈ : Diagram.HasSlabValue hθ D W L (R 7) (R 8) ((castIso signedObj e₇).hom ≫
      crossSlab [(G, true), (S, true)] false (V, false) (Q, true) [(Q, false)] ≫
        (castIso signedObj e₈).inv))
    (h₉ : Diagram.HasSlabValue hθ D W L (R 8) (R 9) ((castIso signedObj e₈).hom ≫
      couponSlab [(G, true)] [(S, true), (Q, true)] [(T, true), (V, true)] [(V, false),
        (Q, false)] t₃ ≫
        (castIso signedObj e₉).inv))
    (h₁₀ : Diagram.HasSlabValue hθ D W L (R 9) (R 10) ((castIso signedObj e₉).hom ≫
      capSlab (pivotalTwist C pivotalIso pivotalIso_naturality) [(G, true), (T, true)] V false
        [(Q, false)] ≫
        (castIso signedObj e₁₀).inv))
    (e₀' : (R' 0).word = [(E, true), (B, false), (F, true)])
    (e₁' : (R' 1).word = [(E, true), (B, false), (F, true), (Q, true), (Q, false)])
    (e₂' : (R' 2).word = [(E, true), (B, false), (B, true), (Z, true), (Q, false)])
    (e₃' : (R' 3).word = [(E, true), (Z, true), (Q, false)])
    (e₄' : (R' 4).word = [(G, true), (T, true), (Q, false)])
    (k₁ : Diagram.HasSlabValue hθ D' W' L' (R' 0) (R' 1) ((castIso signedObj e₀').hom ≫
      cupSlab (pivotalTwist C pivotalIso pivotalIso_naturality) [(E, true), (B, false),
        (F, true)] Q true [] ≫
        (castIso signedObj e₁').inv))
    (k₂ : Diagram.HasSlabValue hθ D' W' L' (R' 1) (R' 2) ((castIso signedObj e₁').hom ≫
      couponSlab [(E, true), (B, false)] [(F, true), (Q, true)] [(B, true), (Z, true)]
        [(Q, false)] u₁ ≫
        (castIso signedObj e₂').inv))
    (k₃ : Diagram.HasSlabValue hθ D' W' L' (R' 2) (R' 3) ((castIso signedObj e₂').hom ≫
      capSlab (pivotalTwist C pivotalIso pivotalIso_naturality) [(E, true)] B true [(Z, true),
        (Q, false)] ≫
        (castIso signedObj e₃').inv))
    (k₄ : Diagram.HasSlabValue hθ D' W' L' (R' 3) (R' 4) ((castIso signedObj e₃').hom ≫
      couponSlab [] [(E, true), (Z, true)] [(G, true), (T, true)] [(Q, false)] u₂ ≫
        (castIso signedObj e₄').inv))
    (h : (𝟙 (E ⊗ ((Bᘁ : C) ⊗ F)) ⊗≫
        E ◁ η_ V (Vᘁ : C) ▷ ((Bᘁ : C) ⊗ F) ⊗≫
        t₁ ▷ ((Vᘁ : C) ⊗ ((Bᘁ : C) ⊗ F)) ⊗≫
        A ◁ (β_ B (Vᘁ : C)).hom ▷ ((Bᘁ : C) ⊗ F) ⊗≫
        (A ⊗ (Vᘁ : C)) ◁ @ExactPairing.evaluation C _ _ (Bᘁ : C) B
            (leftDualPairing B) ▷ F ⊗≫
        A ◁ (β_ F (Vᘁ : C)).inv ⊗≫
        t₂ ▷ (Vᘁ : C) ⊗≫
        (G ⊗ S) ◁ η_ Q (Qᘁ : C) ▷ (Vᘁ : C) ⊗≫
        G ◁ t₃ ▷ ((Qᘁ : C) ⊗ (Vᘁ : C)) ⊗≫
        (G ⊗ T) ◁ (β_ (Qᘁ : C) V).inv ▷ (Vᘁ : C) ⊗≫
        ((G ⊗ T) ⊗ (Qᘁ : C)) ◁ @ExactPairing.evaluation C _ _ (Vᘁ : C) V
            (leftDualPairing V) ⊗≫
        𝟙 (G ⊗ (T ⊗ (Qᘁ : C)))) =
      d • (𝟙 (E ⊗ ((Bᘁ : C) ⊗ F)) ⊗≫
        (E ⊗ ((Bᘁ : C) ⊗ F)) ◁ η_ Q (Qᘁ : C) ⊗≫
        (E ⊗ (Bᘁ : C)) ◁ u₁ ▷ (Qᘁ : C) ⊗≫
        E ◁ ε_ B (Bᘁ : C) ▷ (Z ⊗ (Qᘁ : C)) ⊗≫
        u₂ ▷ (Qᘁ : C) ⊗≫
        𝟙 (G ⊗ (T ⊗ (Qᘁ : C))))) :
    D.presentedVal hθ hX hY = d • D'.presentedVal hθ hX hY := by
  have h1₂ := hR.trans h₁ h₂ (by decide) (by decide)
  have h1₃ := hR.trans h1₂ h₃ (by decide) (by decide)
  have h1₄ := hR.trans h1₃ h₄ (by decide) (by decide)
  have h1₅ := hR.trans h1₄ h₅ (by decide) (by decide)
  have h1₆ := hR.trans h1₅ h₆ (by decide) (by decide)
  have h1₇ := hR.trans h1₆ h₇ (by decide) (by decide)
  have h1₈ := hR.trans h1₇ h₈ (by decide) (by decide)
  have h1₉ := hR.trans h1₈ h₉ (by decide) (by decide)
  have h1₁₀ := hR.trans h1₉ h₁₀ (by decide) (by decide)
  have k1₂ := hR'.trans k₁ k₂ (by decide) (by decide)
  have k1₃ := hR'.trans k1₂ k₃ (by decide) (by decide)
  have k1₄ := hR'.trans k1₃ k₄ (by decide) (by decide)
  have hrel := threeFour_slabs h
  refine Diagram.presentedVal_smul_of_slabValues hθ hX hY hD' hD hR'.bottom hR'.top hR.bottom hR.top
    e₀' e₄' e₀ e₁₀ k1₄ h1₁₀ ?_
  simp only [Category.assoc]
  exact ((congrArg (fun z => _ ≫ _ ≫ z)
    (crossSlab_capSlab_assoc (pivotalTwist C pivotalIso pivotalIso_naturality) [(A, true)] false
      false B (V, false) [(F, true)] _)).trans
    (congrArg (fun z => _ ≫ _ ≫ _ ≫ _ ≫ _ ≫ _ ≫ z)
      ((cupSlab_crossSlab_assoc (pivotalTwist C pivotalIso pivotalIso_naturality)
        [(G, true), (S, true)] true true Q (V, false) [] _).symm.trans
        (congrArg (fun z => _ ≫ z)
          (crossSlab_couponSlab_capSlab (pivotalTwist C pivotalIso pivotalIso_naturality)
            [(G, true)] true false V (Q, false) (T, true) [] [(S, true), (Q, true)] t₃))))).trans
    hrel

/-- **The values of the drawings of `{3, 4}`** with the signs changed. -/
theorem threeFour_presentedVal_opposite (hD : D.IsLevelled W L) (hD' : D'.IsLevelled W' L')
    {R : Fin 11 → D.Row} (hR : D.IsRowChain L R) {R' : Fin 5 → D'.Row} (hR' : D'.IsRowChain L' R')
    {t₁ : T ⊗ V ⟶ S ⊗ Q} {t₂ : G ⊗ S ⟶ A ⊗ F} {t₃ : A ⊗ B ⟶ E ⊗ V}
    {u₁ : G ⊗ T ⟶ E ⊗ Z} {u₂ : B ⊗ Z ⟶ F ⊗ Q}
    (e₀ : (R 0).word = [(G, true), (T, true), (Q, false)])
    (e₁ : (R 1).word = [(G, true), (T, true), (V, true), (V, false), (Q, false)])
    (e₂ : (R 2).word = [(G, true), (S, true), (Q, true), (V, false), (Q, false)])
    (e₃ : (R 3).word = [(G, true), (S, true), (V, false), (Q, true), (Q, false)])
    (e₄ : (R 4).word = [(G, true), (S, true), (V, false)])
    (e₅ : (R 5).word = [(A, true), (F, true), (V, false)])
    (e₆ : (R 6).word = [(A, true), (V, false), (F, true)])
    (e₇ : (R 7).word = [(A, true), (B, true), (B, false), (V, false), (F, true)])
    (e₈ : (R 8).word = [(A, true), (B, true), (V, false), (B, false), (F, true)])
    (e₉ : (R 9).word = [(E, true), (V, true), (V, false), (B, false), (F, true)])
    (e₁₀ : (R 10).word = [(E, true), (B, false), (F, true)])
    (h₁ : Diagram.HasSlabValue hθ D W L (R 0) (R 1) ((castIso signedObj e₀).hom ≫
      cupSlab (pivotalTwist C pivotalIso pivotalIso_naturality) [(G, true), (T, true)] V true
        [(Q, false)] ≫
        (castIso signedObj e₁).inv))
    (h₂ : Diagram.HasSlabValue hθ D W L (R 1) (R 2) ((castIso signedObj e₁).hom ≫
      couponSlab [(G, true)] [(T, true), (V, true)] [(S, true), (Q, true)] [(V, false),
        (Q, false)] t₁ ≫
        (castIso signedObj e₂).inv))
    (h₃ : Diagram.HasSlabValue hθ D W L (R 2) (R 3) ((castIso signedObj e₂).hom ≫
      crossSlab [(G, true), (S, true)] true (Q, true) (V, false) [(Q, false)] ≫
        (castIso signedObj e₃).inv))
    (h₄ : Diagram.HasSlabValue hθ D W L (R 3) (R 4) ((castIso signedObj e₃).hom ≫
      capSlab (pivotalTwist C pivotalIso pivotalIso_naturality) [(G, true), (S, true),
        (V, false)] Q false [] ≫
        (castIso signedObj e₄).inv))
    (h₅ : Diagram.HasSlabValue hθ D W L (R 4) (R 5) ((castIso signedObj e₄).hom ≫
      couponSlab [] [(G, true), (S, true)] [(A, true), (F, true)] [(V, false)] t₂ ≫
        (castIso signedObj e₅).inv))
    (h₆ : Diagram.HasSlabValue hθ D W L (R 5) (R 6) ((castIso signedObj e₅).hom ≫
      crossSlab [(A, true)] true (F, true) (V, false) [] ≫
        (castIso signedObj e₆).inv))
    (h₇ : Diagram.HasSlabValue hθ D W L (R 6) (R 7) ((castIso signedObj e₆).hom ≫
      cupSlab (pivotalTwist C pivotalIso pivotalIso_naturality) [(A, true)] B true [(V, false),
        (F, true)] ≫
        (castIso signedObj e₇).inv))
    (h₈ : Diagram.HasSlabValue hθ D W L (R 7) (R 8) ((castIso signedObj e₇).hom ≫
      crossSlab [(A, true), (B, true)] true (B, false) (V, false) [(F, true)] ≫
        (castIso signedObj e₈).inv))
    (h₉ : Diagram.HasSlabValue hθ D W L (R 8) (R 9) ((castIso signedObj e₈).hom ≫
      couponSlab [] [(A, true), (B, true)] [(E, true), (V, true)] [(V, false), (B, false),
        (F, true)] t₃ ≫
        (castIso signedObj e₉).inv))
    (h₁₀ : Diagram.HasSlabValue hθ D W L (R 9) (R 10) ((castIso signedObj e₉).hom ≫
      capSlab (pivotalTwist C pivotalIso pivotalIso_naturality) [(E, true)] V false [(B, false),
        (F, true)] ≫
        (castIso signedObj e₁₀).inv))
    (e₀' : (R' 0).word = [(G, true), (T, true), (Q, false)])
    (e₁' : (R' 1).word = [(E, true), (Z, true), (Q, false)])
    (e₂' : (R' 2).word = [(E, true), (B, false), (B, true), (Z, true), (Q, false)])
    (e₃' : (R' 3).word = [(E, true), (B, false), (F, true), (Q, true), (Q, false)])
    (e₄' : (R' 4).word = [(E, true), (B, false), (F, true)])
    (k₁ : Diagram.HasSlabValue hθ D' W' L' (R' 0) (R' 1) ((castIso signedObj e₀').hom ≫
      couponSlab [] [(G, true), (T, true)] [(E, true), (Z, true)] [(Q, false)] u₁ ≫
        (castIso signedObj e₁').inv))
    (k₂ : Diagram.HasSlabValue hθ D' W' L' (R' 1) (R' 2) ((castIso signedObj e₁').hom ≫
      cupSlab (pivotalTwist C pivotalIso pivotalIso_naturality) [(E, true)] B false [(Z, true),
        (Q, false)] ≫
        (castIso signedObj e₂').inv))
    (k₃ : Diagram.HasSlabValue hθ D' W' L' (R' 2) (R' 3) ((castIso signedObj e₂').hom ≫
      couponSlab [(E, true), (B, false)] [(B, true), (Z, true)] [(F, true), (Q, true)]
        [(Q, false)] u₂ ≫
        (castIso signedObj e₃').inv))
    (k₄ : Diagram.HasSlabValue hθ D' W' L' (R' 3) (R' 4) ((castIso signedObj e₃').hom ≫
      capSlab (pivotalTwist C pivotalIso pivotalIso_naturality) [(E, true), (B, false),
        (F, true)] Q false [] ≫
        (castIso signedObj e₄').inv))
    (h : (𝟙 (G ⊗ (T ⊗ (Qᘁ : C))) ⊗≫
        ((G ⊗ T) ⊗ (Qᘁ : C)) ◁ η_ V (Vᘁ : C) ⊗≫
        (G ⊗ T) ◁ (β_ (Qᘁ : C) V).hom ▷ (Vᘁ : C) ⊗≫
        G ◁ t₁ ▷ ((Qᘁ : C) ⊗ (Vᘁ : C)) ⊗≫
        (G ⊗ S) ◁ @ExactPairing.evaluation C _ _ (Qᘁ : C) Q
            (leftDualPairing Q) ▷ (Vᘁ : C) ⊗≫
        t₂ ▷ (Vᘁ : C) ⊗≫
        A ◁ (β_ F (Vᘁ : C)).hom ⊗≫
        (A ⊗ (Vᘁ : C)) ◁ η_ B (Bᘁ : C) ▷ F ⊗≫
        A ◁ (β_ B (Vᘁ : C)).inv ▷ ((Bᘁ : C) ⊗ F) ⊗≫
        t₃ ▷ ((Vᘁ : C) ⊗ ((Bᘁ : C) ⊗ F)) ⊗≫
        E ◁ @ExactPairing.evaluation C _ _ (Vᘁ : C) V
            (leftDualPairing V) ▷ ((Bᘁ : C) ⊗ F) ⊗≫
        𝟙 (E ⊗ ((Bᘁ : C) ⊗ F))) =
      d • (𝟙 (G ⊗ (T ⊗ (Qᘁ : C))) ⊗≫
        u₁ ▷ (Qᘁ : C) ⊗≫
        E ◁ @ExactPairing.coevaluation C _ _ (Bᘁ : C) B
            (leftDualPairing B) ▷ (Z ⊗ (Qᘁ : C)) ⊗≫
        (E ⊗ (Bᘁ : C)) ◁ u₂ ▷ (Qᘁ : C) ⊗≫
        (E ⊗ ((Bᘁ : C) ⊗ F)) ◁ @ExactPairing.evaluation C _ _ (Qᘁ : C) Q
            (leftDualPairing Q) ⊗≫
        𝟙 (E ⊗ ((Bᘁ : C) ⊗ F)))) :
    D.presentedVal hθ hX hY = d • D'.presentedVal hθ hX hY := by
  have h1₂ := hR.trans h₁ h₂ (by decide) (by decide)
  have h1₃ := hR.trans h1₂ h₃ (by decide) (by decide)
  have h1₄ := hR.trans h1₃ h₄ (by decide) (by decide)
  have h1₅ := hR.trans h1₄ h₅ (by decide) (by decide)
  have h1₆ := hR.trans h1₅ h₆ (by decide) (by decide)
  have h1₇ := hR.trans h1₆ h₇ (by decide) (by decide)
  have h1₈ := hR.trans h1₇ h₈ (by decide) (by decide)
  have h1₉ := hR.trans h1₈ h₉ (by decide) (by decide)
  have h1₁₀ := hR.trans h1₉ h₁₀ (by decide) (by decide)
  have k1₂ := hR'.trans k₁ k₂ (by decide) (by decide)
  have k1₃ := hR'.trans k1₂ k₃ (by decide) (by decide)
  have k1₄ := hR'.trans k1₃ k₄ (by decide) (by decide)
  have hrel := threeFour_slabs_opposite h
  refine Diagram.presentedVal_smul_of_slabValues hθ hX hY hD' hD hR'.bottom hR'.top hR.bottom hR.top
    e₀' e₄' e₀ e₁₀ k1₄ h1₁₀ ?_
  simp only [Category.assoc]
  refine (congrArg (fun z => _ ≫ _ ≫ z)
    (crossSlab_capSlab_assoc (pivotalTwist C pivotalIso pivotalIso_naturality)
      [(G, true), (S, true)] false false Q (V, false) [] _).symm).trans ?_
  refine (cupSlab_couponSlab_crossSlab_assoc (pivotalTwist C pivotalIso pivotalIso_naturality)
    [(G, true)] false true V (Q, false) (T, true) [] [(S, true), (Q, true)] t₁ _).trans ?_
  exact (congrArg (fun z => _ ≫ _ ≫ _ ≫ _ ≫ _ ≫ _ ≫ z)
    (cupSlab_crossSlab_assoc (pivotalTwist C pivotalIso pivotalIso_naturality) [(A, true)] true
      true B (V, false) [(F, true)] _)).trans hrel

end DefectTQFT.SurgeryHQFT

end

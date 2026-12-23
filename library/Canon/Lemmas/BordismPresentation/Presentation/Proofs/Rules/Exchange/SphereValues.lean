/-
The values of a new sphere taken before or after a standard cell.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.SphereMotions
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.UnitEndomorphisms

/-!
# A sphere added before or after a standard cell

A birth moved behind the components on which a standard cell acts commutes with that cell, and so
does a death, in every model.  For cells on one component the exchange moves one component, for
joins and splits two.

## Main results

* `BordismPresentation.StandardPiece.birth_past_one`, `death_past_one`: cells on one component.
* `birth_past_join`, `death_past_join`, `birth_past_split`, `death_past_split`: two components.
* `exists_front_two`: a diffeomorphism which moves two components to the front.
* `birth_past_birth`, `death_past_birth`, `death_past_death`: spheres.
-/

open CategoryTheory Bicategory BordismB

noncomputable section

universe w v u₁

namespace BordismPresentation.StandardPiece

open Generation Componentwise

variable {N : SymMonBicat.{w, v, u₁}} (φ : anomalyFreeModularPresentation.{0}.Model N)

attribute [local instance] Canon.Bridge.symMon unitEndSymmetric

/-- The exchange of the first two components, between the values of standard sentences. -/
abbrev swapValue (a b : ℕ) (hs : List ℕ) :
    φ.sentence (closedStandard (a :: b :: hs)) ⟶ φ.sentence (closedStandard (b :: a :: hs)) :=
  swapHead (StandardAction.componentValue φ a) (StandardAction.componentValue φ b)
    (φ.sentence (closedStandard hs))

/-- A birth past two components. -/
theorem paragraph_birth_swap_swap (a b : ℕ) (hs : List ℕ) :
    φ.paragraph (birthPara (a :: b :: hs)) ≫ swapValue φ 0 a (b :: hs) ≫
        φ.sentence (closedComponentSentence a) ◁ swapValue φ 0 b hs =
      φ.sentence (closedComponentSentence a) ◁
        (φ.sentence (closedComponentSentence b) ◁ φ.paragraph (birthPara hs)) :=
  ((Category.assoc _ _ _).symm.trans
    (congrArg (CategoryStruct.comp · _) (paragraph_birth_swap φ a (b :: hs)))).trans
      ((Bicategory.whiskerLeft_comp _ _ _).symm.trans
        (congrArg (φ.sentence (closedComponentSentence a) ◁ ·) (paragraph_birth_swap φ b hs)))

/-- A death past two components. -/
theorem swap_swap_paragraph_death (a b : ℕ) (hs : List ℕ) :
    φ.sentence (closedComponentSentence a) ◁ swapValue φ b 0 hs ≫ swapValue φ a 0 (b :: hs) ≫
        φ.paragraph (deathPara (a :: b :: hs)) =
      φ.sentence (closedComponentSentence a) ◁
        (φ.sentence (closedComponentSentence b) ◁ φ.paragraph (deathPara hs)) :=
  (congrArg (CategoryStruct.comp _) (swap_paragraph_death φ a (b :: hs))).trans
    ((Bicategory.whiskerLeft_comp _ _ _).symm.trans
      (congrArg (φ.sentence (closedComponentSentence a) ◁ ·) (swap_paragraph_death φ b hs)))

/-- **A birth before or after a birth.** -/
theorem birth_past_birth (hs : List ℕ) :
    φ.paragraph (birthPara hs) ≫ φ.paragraph (birthPara (0 :: hs)) =
      φ.paragraph (birthPara hs) ≫ φ.paragraph (birthPara (0 :: hs)) ≫ swapValue φ 0 0 hs :=
  (paragraph_birthPara_natural φ _).symm.trans
    (congrArg (CategoryStruct.comp _) (paragraph_birth_swap φ 0 hs).symm)

/-- **A death before or after a birth.** -/
theorem death_past_birth (hs : List ℕ) :
    φ.paragraph (birthPara (0 :: hs)) ≫ swapValue φ 0 0 hs ≫ φ.paragraph (deathPara (0 :: hs)) =
      φ.paragraph (deathPara hs) ≫ φ.paragraph (birthPara hs) :=
  (congrArg (CategoryStruct.comp _) (swap_paragraph_death φ 0 hs)).trans
    (paragraph_birthPara_natural φ _)

/-- **A death before or after a death.** -/
theorem death_past_death (hs : List ℕ) :
    φ.paragraph (deathPara (0 :: hs)) ≫ φ.paragraph (deathPara hs) =
      swapValue φ 0 0 hs ≫ φ.paragraph (deathPara (0 :: hs)) ≫ φ.paragraph (deathPara hs) :=
  ((paragraph_deathPara_natural φ _).trans
    (congrArg (CategoryStruct.comp · _) (swap_paragraph_death φ 0 hs).symm)).trans
      (Category.assoc _ _ _)

variable {a c : ℕ}
  {P : ∀ hs, φ.sentence (closedStandard (a :: hs)) ⟶ φ.sentence (closedStandard (c :: hs))}
  (hP : ∀ {hs hs' : List ℕ}
    (m : φ.sentence (closedStandard hs) ⟶ φ.sentence (closedStandard hs')),
    P hs ≫ φ.sentence (closedComponentSentence c) ◁ m =
      φ.sentence (closedComponentSentence a) ◁ m ≫ P hs')

include hP in
/-- **A birth before or after a cell on one component.** -/
theorem birth_past_one (hs : List ℕ) :
    φ.paragraph (birthPara (a :: hs)) ≫ swapValue φ 0 a hs ≫ P (0 :: hs) =
      P hs ≫ φ.paragraph (birthPara (c :: hs)) ≫ swapValue φ 0 c hs :=
  ((Category.assoc _ _ _).symm.trans
    (congrArg (CategoryStruct.comp · _) (paragraph_birth_swap φ a hs))).trans
      ((hP _).symm.trans (congrArg (CategoryStruct.comp _) (paragraph_birth_swap φ c hs).symm))

include hP in
/-- **A death before or after a cell on one component.** -/
theorem death_past_one (hs : List ℕ) :
    P (0 :: hs) ≫ swapValue φ c 0 hs ≫ φ.paragraph (deathPara (c :: hs)) =
      swapValue φ a 0 hs ≫ φ.paragraph (deathPara (a :: hs)) ≫ P hs :=
  ((congrArg (CategoryStruct.comp _) (swap_paragraph_death φ c hs)).trans (hP _)).trans
    ((congrArg (CategoryStruct.comp · _) (swap_paragraph_death φ a hs).symm).trans
      (Category.assoc _ _ _))

/-- **A birth before or after a join.** -/
theorem birth_past_join (a b : ℕ) (hs : List ℕ) :
    φ.paragraph (birthPara (a :: b :: hs)) ≫ (swapValue φ 0 a (b :: hs) ≫
        φ.sentence (closedComponentSentence a) ◁ swapValue φ 0 b hs) ≫
          φ.paragraph (joinPara a b (0 :: hs)) =
      φ.paragraph (joinPara a b hs) ≫ φ.paragraph (birthPara ((b + a) :: hs)) ≫
        swapValue φ 0 (b + a) hs :=
  ((Category.assoc _ _ _).symm.trans
    (congrArg (CategoryStruct.comp · _) (paragraph_birth_swap_swap φ a b hs))).trans
      ((paragraph_joinPara_natural φ a b _).symm.trans
        (congrArg (CategoryStruct.comp _) (paragraph_birth_swap φ (b + a) hs).symm))

/-- **A death before or after a join.** -/
theorem death_past_join (a b : ℕ) (hs : List ℕ) :
    φ.paragraph (joinPara a b (0 :: hs)) ≫ swapValue φ (b + a) 0 hs ≫
        φ.paragraph (deathPara ((b + a) :: hs)) =
      (φ.sentence (closedComponentSentence a) ◁ swapValue φ b 0 hs ≫
          swapValue φ a 0 (b :: hs)) ≫
        φ.paragraph (deathPara (a :: b :: hs)) ≫ φ.paragraph (joinPara a b hs) :=
  ((congrArg (CategoryStruct.comp _) (swap_paragraph_death φ (b + a) hs)).trans
    (paragraph_joinPara_natural φ a b _)).trans
      ((congrArg (CategoryStruct.comp · _)
        (((swap_swap_paragraph_death φ a b hs).symm).trans (Category.assoc _ _ _).symm)).trans
          (Category.assoc _ _ _))

/-- **A birth before or after a split.** -/
theorem birth_past_split (a b : ℕ) (hs : List ℕ) :
    φ.paragraph (birthPara ((b + a) :: hs)) ≫ swapValue φ 0 (b + a) hs ≫
        φ.paragraph (splitPara a b (0 :: hs)) =
      φ.paragraph (splitPara a b hs) ≫ φ.paragraph (birthPara (a :: b :: hs)) ≫
        swapValue φ 0 a (b :: hs) ≫
          φ.sentence (closedComponentSentence a) ◁ swapValue φ 0 b hs :=
  ((Category.assoc _ _ _).symm.trans
    (congrArg (CategoryStruct.comp · _) (paragraph_birth_swap φ (b + a) hs))).trans
      ((paragraph_splitPara_natural φ a b _).symm.trans
        (congrArg (CategoryStruct.comp _) (paragraph_birth_swap_swap φ a b hs).symm))

/-- **A death before or after a split.** -/
theorem death_past_split (a b : ℕ) (hs : List ℕ) :
    φ.paragraph (splitPara a b (0 :: hs)) ≫
        (φ.sentence (closedComponentSentence a) ◁ swapValue φ b 0 hs ≫
          swapValue φ a 0 (b :: hs)) ≫ φ.paragraph (deathPara (a :: b :: hs)) =
      swapValue φ (b + a) 0 hs ≫ φ.paragraph (deathPara ((b + a) :: hs)) ≫
        φ.paragraph (splitPara a b hs) :=
  ((congrArg (CategoryStruct.comp _)
    ((Category.assoc _ _ _).trans (swap_swap_paragraph_death φ a b hs))).trans
      (paragraph_splitPara_natural φ a b _)).trans
        ((congrArg (CategoryStruct.comp · _) (swap_paragraph_death φ (b + a) hs).symm).trans
          (Category.assoc _ _ _))

open StandardAction (IsComponentAction componentMod) in
open scoped Manifold ContDiff in
/-- **Two components moved to the front**, with the values in both directions. -/
theorem exists_front_two {φ₀ : anomalyFreeModularPresentation.{0}.Model (BordismBicat 1)}
    {ρ : ∀ h, componentMod φ₀ h →* Aut (φ.sentence (closedComponentSentence h))}
    (H : IsComponentAction φ₀ φ ρ) (a b : ℕ) (hs : List ℕ) :
    ∃ (σ : (standardSurface φ₀ (0 :: a :: b :: hs)).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
        (standardSurface φ₀ (a :: b :: 0 :: hs)).carrier)
      (hσ : (standardSurface φ₀ (0 :: a :: b :: hs)).orientation.Preserves
        (standardSurface φ₀ (a :: b :: 0 :: hs)).orientation σ),
      mapValue H σ hσ = swapValue φ 0 a (b :: hs) ≫
        (φ.sentence (closedComponentSentence a) ◁ swapValue φ 0 b hs) ∧
      mapValue H σ.symm (preserves_symm σ hσ) =
        (φ.sentence (closedComponentSentence a) ◁ swapValue φ b 0 hs) ≫
          swapValue φ a 0 (b :: hs) := by
  obtain ⟨σ₁, hσ₁, e₁, e₁', -⟩ := exists_front H a 0 (b :: hs)
  obtain ⟨σ₂, hσ₂, e₂, -, -⟩ := exists_front H b 0 hs
  obtain ⟨g, hg, eg⟩ := exists_behind H a σ₂ hσ₂
  have eg' : mapValue H g hg = φ.sentence (closedComponentSentence a) ◁ swapValue φ 0 b hs :=
    eg.trans (congrArg (φ.sentence (closedComponentSentence a) ◁ ·) e₂)
  have eg'' : mapValue H g.symm (preserves_symm g hg) =
      φ.sentence (closedComponentSentence a) ◁ swapValue φ b 0 hs :=
    mapValue_symm H g hg (((congrArg (CategoryStruct.comp _) eg').trans
      (Bicategory.whiskerLeft_comp _ _ _).symm).trans
      ((congrArg (φ.sentence (closedComponentSentence a) ◁ ·)
        (swapHead_swapHead (StandardAction.componentValue φ b) (StandardAction.componentValue φ 0)
          (φ.sentence (closedStandard hs)))).trans (Bicategory.whiskerLeft_id _ _)))
  have t := mapValue_trans H σ₁ hσ₁ g hg
  have t' := mapValue_trans H g.symm (preserves_symm g hg) σ₁.symm (preserves_symm σ₁ hσ₁)
  rw [e₁, eg'] at t
  rw [eg'', e₁'] at t'
  exact ⟨σ₁.trans g, preserves_trans hσ₁ hg, t.symm, t'.symm⟩

end BordismPresentation.StandardPiece

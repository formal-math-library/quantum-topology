import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Mates do not depend on the choice of adjoints

In a bicategory two left adjoints of a morphism are related by an invertible comparison that
carries the one unit and counit to the other, and the mates of a square with respect to two
choices of left adjoints differ by these comparisons; likewise for right adjoints.  In particular
whether a mate is invertible does not depend on the choice.

## Main results

* `CategoryTheory.Bicategory.isIso_mate_of_isIso`,
  `CategoryTheory.Bicategory.isIso_mateRight_of_isIso`
-/

universe w v u

namespace CategoryTheory.Bicategory

open Bicategory

section Independence

variable {B : Type u} [Bicategory.{w, v} B] {a b a' b' : B}
variable {l l₂ : a ⟶ b} {r : b ⟶ a}

/-- The comparison between two left adjoints of the same morphism. -/
def comparison (adj : l ⊣ r) (adj₂ : l₂ ⊣ r) : l₂ ⟶ l :=
  𝟙 _ ⊗≫ adj.unit ▷ l₂ ⊗≫ l ◁ adj₂.counit ⊗≫ 𝟙 _

/-- The comparison carries one unit to the other. -/
theorem unit_comparison (adj : l ⊣ r) (adj₂ : l₂ ⊣ r) :
    adj₂.unit ≫ comparison adj adj₂ ▷ r = adj.unit := by
  calc
    _ = 𝟙 _ ⊗≫ ((𝟙 a) ◁ adj₂.unit ≫ adj.unit ▷ (l₂ ≫ r)) ⊗≫ l ◁ adj₂.counit ▷ r ⊗≫ 𝟙 _ := by
      unfold comparison
      bicategory
    _ = 𝟙 _ ⊗≫ adj.unit ⊗≫ l ◁ rightZigzag adj₂.unit adj₂.counit ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      bicategory
    _ = _ := by
      rw [adj₂.right_triangle]
      bicategory

/-- The comparison carries one counit to the other. -/
theorem comparison_counit (adj : l ⊣ r) (adj₂ : l₂ ⊣ r) :
    r ◁ comparison adj adj₂ ≫ adj.counit = adj₂.counit := by
  calc
    _ = 𝟙 _ ⊗≫ r ◁ adj.unit ▷ l₂ ⊗≫ ((r ≫ l) ◁ adj₂.counit ≫ adj.counit ▷ (𝟙 b)) ⊗≫ 𝟙 _ := by
      unfold comparison
      bicategory
    _ = 𝟙 _ ⊗≫ rightZigzag adj.unit adj.counit ▷ l₂ ⊗≫ adj₂.counit ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      bicategory
    _ = _ := by
      rw [adj.right_triangle]
      bicategory

/-- The two comparisons are inverse to each other. -/
theorem comparison_comparison (adj : l ⊣ r) (adj₂ : l₂ ⊣ r) :
    comparison adj adj₂ ≫ comparison adj₂ adj = 𝟙 l₂ := by
  calc
    _ = 𝟙 _ ⊗≫ adj.unit ▷ l₂ ⊗≫ (l ◁ adj₂.counit ≫ comparison adj₂ adj ▷ (𝟙 b)) ⊗≫ 𝟙 _ := by
      unfold comparison
      bicategory
    _ = 𝟙 _ ⊗≫ (adj.unit ≫ comparison adj₂ adj ▷ r) ▷ l₂ ⊗≫ l₂ ◁ adj₂.counit ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      bicategory
    _ = 𝟙 _ ⊗≫ leftZigzag adj₂.unit adj₂.counit ⊗≫ 𝟙 _ := by
      rw [unit_comparison]
      bicategory
    _ = _ := by
      rw [adj₂.left_triangle]
      bicategory

instance isIso_comparison (adj : l ⊣ r) (adj₂ : l₂ ⊣ r) : IsIso (comparison adj adj₂) :=
  ⟨comparison adj₂ adj, comparison_comparison adj adj₂, comparison_comparison adj₂ adj⟩

variable {l' l₂' : a' ⟶ b'} {r' : b' ⟶ a'} {g : a ⟶ a'} {h : b ⟶ b'}

/-- Mates for two choices of left adjoints differ by the comparisons. -/
theorem mate_comparison (adj : l ⊣ r) (adj₂ : l₂ ⊣ r) (adj' : l' ⊣ r') (adj₂' : l₂' ⊣ r')
    (α : r ≫ g ⟶ h ≫ r') :
    (mateEquiv adj₂ adj₂').symm α ≫ comparison adj adj₂ ▷ h =
      g ◁ comparison adj' adj₂' ≫ (mateEquiv adj adj').symm α := by
  rw [mateEquiv_symm_apply', mateEquiv_symm_apply']
  calc
    _ = 𝟙 _ ⊗≫ adj₂.unit ▷ g ▷ l₂' ⊗≫
        (l₂ ◁ (α ▷ l₂' ⊗≫ h ◁ adj₂'.counit ⊗≫ 𝟙 h) ≫ comparison adj adj₂ ▷ h) := by
      bicategory
    _ = 𝟙 _ ⊗≫ (adj₂.unit ≫ comparison adj adj₂ ▷ r) ▷ g ▷ l₂' ⊗≫
        l ◁ (α ▷ l₂' ⊗≫ h ◁ adj₂'.counit ⊗≫ 𝟙 h) := by
      rw [whisker_exchange]
      bicategory
    _ = 𝟙 _ ⊗≫ adj.unit ▷ g ▷ l₂' ⊗≫ l ◁ α ▷ l₂' ⊗≫
        l ◁ h ◁ (r' ◁ comparison adj' adj₂' ≫ adj'.counit) ⊗≫ 𝟙 _ := by
      rw [unit_comparison, comparison_counit]
      bicategory
    _ = 𝟙 _ ⊗≫ ((adj.unit ▷ g ⊗≫ l ◁ α) ▷ l₂' ≫ (l ≫ h ≫ r') ◁ comparison adj' adj₂') ⊗≫
        l ◁ h ◁ adj'.counit ⊗≫ 𝟙 _ := by
      bicategory
    _ = _ := by
      rw [← whisker_exchange]
      bicategory

/-- Whether a mate is invertible does not depend on the adjunctions. -/
theorem isIso_mate_of_isIso (adj : l ⊣ r) (adj₂ : l₂ ⊣ r) (adj' : l' ⊣ r') (adj₂' : l₂' ⊣ r')
    (α : r ≫ g ⟶ h ≫ r') [IsIso ((mateEquiv adj adj').symm α)] :
    IsIso ((mateEquiv adj₂ adj₂').symm α) :=
  IsIso.of_isIso_fac_right (mate_comparison adj adj₂ adj' adj₂' α)

end Independence

section RightIndependence

variable {B : Type u} [Bicategory.{w, v} B] {a b a' b' : B}
variable {l : a ⟶ b} {r r₂ : b ⟶ a}

/-- The comparison between two right adjoints of the same morphism. -/
def comparisonRight (adj : l ⊣ r) (adj₂ : l ⊣ r₂) : r₂ ⟶ r :=
  𝟙 _ ⊗≫ r₂ ◁ adj.unit ⊗≫ adj₂.counit ▷ r ⊗≫ 𝟙 _

/-- The comparison carries one unit to the other. -/
theorem unit_comparisonRight (adj : l ⊣ r) (adj₂ : l ⊣ r₂) :
    adj₂.unit ≫ l ◁ comparisonRight adj adj₂ = adj.unit := by
  calc
    _ = 𝟙 _ ⊗≫ (adj₂.unit ▷ (𝟙 a) ≫ (l ≫ r₂) ◁ adj.unit) ⊗≫ l ◁ adj₂.counit ▷ r ⊗≫ 𝟙 _ := by
      unfold comparisonRight
      bicategory
    _ = 𝟙 _ ⊗≫ adj.unit ⊗≫ leftZigzag adj₂.unit adj₂.counit ▷ r ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      bicategory
    _ = _ := by
      rw [adj₂.left_triangle]
      bicategory

/-- The comparison carries one counit to the other. -/
theorem comparisonRight_counit (adj : l ⊣ r) (adj₂ : l ⊣ r₂) :
    comparisonRight adj adj₂ ▷ l ≫ adj.counit = adj₂.counit := by
  calc
    _ = 𝟙 _ ⊗≫ r₂ ◁ adj.unit ▷ l ⊗≫ (adj₂.counit ▷ (r ≫ l) ≫ (𝟙 b) ◁ adj.counit) ⊗≫ 𝟙 _ := by
      unfold comparisonRight
      bicategory
    _ = 𝟙 _ ⊗≫ r₂ ◁ leftZigzag adj.unit adj.counit ⊗≫ adj₂.counit ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      bicategory
    _ = _ := by
      rw [adj.left_triangle]
      bicategory

/-- The two comparisons are inverse to each other. -/
theorem comparisonRight_comparisonRight (adj : l ⊣ r) (adj₂ : l ⊣ r₂) :
    comparisonRight adj adj₂ ≫ comparisonRight adj₂ adj = 𝟙 r₂ := by
  calc
    _ = 𝟙 _ ⊗≫ (comparisonRight adj adj₂ ▷ (𝟙 a) ≫ r ◁ adj₂.unit) ⊗≫
        adj.counit ▷ r₂ ⊗≫ 𝟙 _ := by
      conv_lhs => arg 2; unfold comparisonRight
      bicategory
    _ = 𝟙 _ ⊗≫ r₂ ◁ adj₂.unit ⊗≫
        (comparisonRight adj adj₂ ▷ l ≫ adj.counit) ▷ r₂ ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      bicategory
    _ = 𝟙 _ ⊗≫ rightZigzag adj₂.unit adj₂.counit ⊗≫ 𝟙 _ := by
      rw [comparisonRight_counit]
      bicategory
    _ = _ := by
      rw [adj₂.right_triangle]
      bicategory

instance isIso_comparisonRight (adj : l ⊣ r) (adj₂ : l ⊣ r₂) :
    IsIso (comparisonRight adj adj₂) :=
  ⟨comparisonRight adj₂ adj, comparisonRight_comparisonRight adj adj₂,
    comparisonRight_comparisonRight adj₂ adj⟩

variable {l' : a' ⟶ b'} {r' r₂' : b' ⟶ a'} {g : a ⟶ a'} {h : b ⟶ b'}

/-- Mates for two choices of right adjoints differ by the comparisons. -/
theorem mate_comparisonRight (adj : l ⊣ r) (adj₂ : l ⊣ r₂) (adj' : l' ⊣ r') (adj₂' : l' ⊣ r₂')
    (α : g ≫ l' ⟶ l ≫ h) :
    mateEquiv adj₂ adj₂' α ≫ h ◁ comparisonRight adj' adj₂' =
      comparisonRight adj adj₂ ▷ g ≫ mateEquiv adj adj' α := by
  rw [mateEquiv_apply', mateEquiv_apply']
  calc
    _ = 𝟙 _ ⊗≫ r₂ ◁ g ◁ adj₂'.unit ⊗≫
        ((r₂ ◁ α ⊗≫ adj₂.counit ▷ h ⊗≫ 𝟙 h) ▷ r₂' ≫ h ◁ comparisonRight adj' adj₂') := by
      bicategory
    _ = 𝟙 _ ⊗≫ r₂ ◁ g ◁ (adj₂'.unit ≫ l' ◁ comparisonRight adj' adj₂') ⊗≫
        (r₂ ◁ α ⊗≫ adj₂.counit ▷ h ⊗≫ 𝟙 h) ▷ r' := by
      rw [← whisker_exchange]
      bicategory
    _ = 𝟙 _ ⊗≫ r₂ ◁ g ◁ adj'.unit ⊗≫ r₂ ◁ α ▷ r' ⊗≫
        (comparisonRight adj adj₂ ▷ l ≫ adj.counit) ▷ h ▷ r' ⊗≫ 𝟙 _ := by
      rw [unit_comparisonRight, comparisonRight_counit]
      bicategory
    _ = 𝟙 _ ⊗≫ ((r₂ ◁ (g ◁ adj'.unit ⊗≫ α ▷ r')) ≫
        comparisonRight adj adj₂ ▷ ((l ≫ h) ≫ r')) ⊗≫ adj.counit ▷ h ▷ r' ⊗≫ 𝟙 _ := by
      bicategory
    _ = _ := by
      rw [whisker_exchange]
      bicategory

/-- Whether a mate of this kind is invertible does not depend on the adjunctions. -/
theorem isIso_mateRight_of_isIso (adj : l ⊣ r) (adj₂ : l ⊣ r₂) (adj' : l' ⊣ r')
    (adj₂' : l' ⊣ r₂') (α : g ≫ l' ⟶ l ≫ h) [IsIso (mateEquiv adj adj' α)] :
    IsIso (mateEquiv adj₂ adj₂' α) :=
  IsIso.of_isIso_fac_right (mate_comparisonRight adj adj₂ adj' adj₂' α)

end RightIndependence

end CategoryTheory.Bicategory

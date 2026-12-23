/-
Naturality of the actions on one of two factors.
-/
import Canon.DefectTQFT.Orbifold.SpecialDatum

/-!
# Actions on one of two factors

The actions of `A` on the first or the second factor of `M ⊗ N` are natural in both factors.

## Main results

* `DefectTQFT.actFirstLeft_natural_fst`, `actFirstLeft_natural_snd`.
* `DefectTQFT.actSecondRight_natural_fst`, `actSecondRight_natural_snd`.
* `DefectTQFT.actFirstRight_natural_fst`, `actFirstRight_natural_snd`.
-/

universe v u

namespace DefectTQFT

open CategoryTheory MonoidalCategory BraidedCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A M M' N N' : C}

/-- A left action on the first factor is natural in that factor. -/
@[reassoc]
theorem actFirstLeft_natural_fst {l : A ⊗ M ⟶ M} {l' : A ⊗ M' ⟶ M'} {f : M ⟶ M'}
    (hf : A ◁ f ≫ l' = l ≫ f) (N : C) :
    A ◁ (f ▷ N) ≫ actFirstLeft l' N = actFirstLeft l N ≫ f ▷ N := by
  simp only [actFirstLeft, Category.assoc]
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight, hf, comp_whiskerRight]

/-- A left action on the first factor is natural in the other. -/
@[reassoc]
theorem actFirstLeft_natural_snd (l : A ⊗ M ⟶ M) (g : N ⟶ N') :
    A ◁ (M ◁ g) ≫ actFirstLeft l N' = actFirstLeft l N ≫ M ◁ g := by
  simp only [actFirstLeft, Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange]

/-- A right action on the second factor is natural in the other. -/
@[reassoc]
theorem actSecondRight_natural_fst (r : N ⊗ A ⟶ N) (f : M ⟶ M') :
    (f ▷ N) ▷ A ≫ actSecondRight r M' = actSecondRight r M ≫ f ▷ N := by
  simp only [actSecondRight, Category.assoc]
  rw [associator_naturality_left_assoc, ← whisker_exchange]

/-- A right action on the second factor is natural in that factor. -/
@[reassoc]
theorem actSecondRight_natural_snd {r : N ⊗ A ⟶ N} {r' : N' ⊗ A ⟶ N'} {g : N ⟶ N'}
    (hg : g ▷ A ≫ r' = r ≫ g) (M : C) :
    (M ◁ g) ▷ A ≫ actSecondRight r' M = actSecondRight r M ≫ M ◁ g := by
  simp only [actSecondRight, Category.assoc]
  rw [associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp, hg,
    MonoidalCategory.whiskerLeft_comp]

variable [BraidedCategory C] (ov : Bool)

/-- A right action on the first factor is natural in that factor. -/
@[reassoc]
theorem actFirstRight_natural_fst {r : M ⊗ A ⟶ M} {r' : M' ⊗ A ⟶ M'} {f : M ⟶ M'}
    (hf : f ▷ A ≫ r' = r ≫ f) (N : C) :
    (f ▷ N) ▷ A ≫ actFirstRight ov r' N = actFirstRight ov r N ≫ f ▷ N := by
  simp only [actFirstRight, Category.assoc]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left_assoc, ← comp_whiskerRight, hf, comp_whiskerRight]

/-- A right action on the first factor is natural in the other. -/
@[reassoc]
theorem actFirstRight_natural_snd (r : M ⊗ A ⟶ M) (g : N ⟶ N') :
    (M ◁ g) ▷ A ≫ actFirstRight ov r N' = actFirstRight ov r N ≫ M ◁ g := by
  have h : g ▷ A ≫ (crossLeftwards ov A N').hom = (crossLeftwards ov A N).hom ≫ A ◁ g := by
    cases ov <;> simp [crossLeftwards]
  simp only [actFirstRight, Category.assoc]
  rw [associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, h,
    whiskerLeft_comp_assoc, associator_inv_naturality_right_assoc, whisker_exchange]

end DefectTQFT

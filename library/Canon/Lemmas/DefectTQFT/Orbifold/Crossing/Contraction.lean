/-
The idempotent of a contracted action and the elements that act through it.
-/
import Canon.DefectTQFT.Orbifold.SpecialDatum
import Canon.Lemmas.DefectTQFT.BimodulesOverPair.Averaging
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Contracted actions and elements acting on them

A morphism out of `M ⊗ N` is balanced over a Δ-separable Frobenius algebra `A` when it absorbs
the contraction of the two actions.  An element of `A` may then be moved from one factor to the
other, and a central element acts by a module map.

* `DefectTQFT.contraction_balanced`, `contraction_comp`: the contraction is the projection onto
  the quotient by the balancing relation.
* `DefectTQFT.whiskerRight_contraction`, `whiskerLeft_contraction`: it is natural in module maps.
* `DefectTQFT.actRightBy_whiskerRight_comp`: an element moves across a balanced morphism.
* `DefectTQFT.actLeftBy_comp`, `actRightBy_comp`: central elements multiply by composition.
-/

universe v u

namespace DefectTQFT

open CategoryTheory MonoidalCategory MonObj ComonObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A M N M' N' L : C}

section Elements

variable [MonObj A]

/-- The action of an element is natural in maps linear for a left action. -/
theorem actLeftBy_naturality {l : A ⊗ M ⟶ M} {l' : A ⊗ M' ⟶ M'} {f : M ⟶ M'}
    (hf : A ◁ f ≫ l' = l ≫ f) (g : A ⟶ A) :
    actLeftBy l g ≫ f = f ≫ actLeftBy l' g := by
  simp only [actLeftBy, Category.assoc]
  rw [← hf, ← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc]

/-- The action of an element is natural in maps linear for a right action. -/
theorem actRightBy_naturality {r : M ⊗ A ⟶ M} {r' : M' ⊗ A ⟶ M'} {f : M ⟶ M'}
    (hf : f ▷ A ≫ r' = r ≫ f) (g : A ⟶ A) :
    actRightBy r g ≫ f = f ≫ actRightBy r' g := by
  simp only [actRightBy, Category.assoc]
  rw [← hf, whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc]

/-- An element acting on the first of two factors. -/
theorem actLeftBy_actFirstLeft (l : A ⊗ M ⟶ M) (g : A ⟶ A) (L : C) :
    actLeftBy (actFirstLeft l L) g = actLeftBy l g ▷ L := by
  simp only [actLeftBy, actFirstLeft]
  monoidal

/-- An element acting on the second of two factors. -/
theorem actRightBy_actSecondRight (r : M ⊗ A ⟶ M) (g : A ⟶ A) (L : C) :
    actRightBy (actSecondRight r L) g = L ◁ actRightBy r g := by
  simp only [actRightBy, actSecondRight]
  monoidal

omit [MonObj A] in
/-- A crossing does not act on the unit object. -/
theorem crossLeftwards_unit [BraidedCategory C] (ov : Bool) {e : 𝟙_ C ⟶ A} (L : C) :
    L ◁ e ≫ (BraidedCategory.crossLeftwards ov A L).hom = (ρ_ L).hom ≫ (λ_ L).inv ≫ e ▷ L := by
  cases ov <;> simp only [BraidedCategory.crossLeftwards]
  all_goals
    first
      | rw [BraidedCategory.braiding_naturality_right, braiding_tensorUnit_right]
        simp
      | rw [Iso.symm_hom, BraidedCategory.braiding_inv_naturality_right,
          braiding_inv_tensorUnit_left]
        simp

/-- An element acting on the first of two factors from the right, past the second. -/
theorem actRightBy_actFirstRight [BraidedCategory C] (ov : Bool) (r : M ⊗ A ⟶ M) (g : A ⟶ A)
    (L : C) : actRightBy (actFirstRight ov r L) g = actRightBy r g ▷ L := by
  simp only [actRightBy, actFirstRight]
  calc
    _ = (ρ_ _).inv ≫ (α_ M L (𝟙_ C)).hom ≫
        M ◁ (L ◁ (η[A] ≫ g) ≫ (BraidedCategory.crossLeftwards ov A L).hom) ≫
          (α_ M A L).inv ≫ r ▷ L := by monoidal
    _ = _ := by rw [crossLeftwards_unit]; monoidal

variable {l : A ⊗ M ⟶ M} {r : M ⊗ A ⟶ M}
  (one_l : η[A] ▷ M ≫ l = (λ_ M).hom) (mul_l : μ[A] ▷ M ≫ l = (α_ A A M).hom ≫ A ◁ l ≫ l)
  (one_r : M ◁ η[A] ≫ r = (ρ_ M).hom) (mul_r : M ◁ μ[A] ≫ r = (α_ M A A).inv ≫ r ▷ A ≫ r)

include one_l in
/-- The unit acts as the identity from the left. -/
theorem actLeftBy_id : actLeftBy l (𝟙 A) = 𝟙 M := by
  simp [actLeftBy, one_l]

include one_r in
/-- The unit acts as the identity from the right. -/
theorem actRightBy_id : actRightBy r (𝟙 A) = 𝟙 M := by
  simp [actRightBy, one_r]

include mul_l in
/-- Central elements multiply by composition, acting from the left. -/
theorem actLeftBy_comp (f : A ⟶ A) {g : A ⟶ A} (hg : μ[A] ≫ g = g ▷ A ≫ μ[A]) :
    actLeftBy l f ≫ actLeftBy l g = actLeftBy l (f ≫ g) := by
  simp only [actLeftBy]
  calc
    _ = (λ_ M).inv ≫ (η[A] ≫ f) ▷ M ≫ (λ_ (A ⊗ M)).inv ≫
        (η[A] ≫ g) ▷ (A ⊗ M) ≫ A ◁ l ≫ l := by
      simp only [Category.assoc]
      rw [leftUnitor_inv_naturality_assoc l, whisker_exchange_assoc]
    _ = (λ_ M).inv ≫ ((η[A] ≫ f) ≫ (λ_ A).inv ≫ η[A] ▷ A ≫ g ▷ A ≫ μ[A]) ▷ M ≫ l := by
      simp only [comp_whiskerRight, Category.assoc]
      rw [mul_l]
      monoidal
    _ = _ := by rw [← hg, MonObj.one_mul_assoc, Iso.inv_hom_id_assoc, Category.assoc]

include mul_r in
/-- Central elements multiply by composition, acting from the right. -/
theorem actRightBy_comp (f : A ⟶ A) {g : A ⟶ A} (hg : μ[A] ≫ g = A ◁ g ≫ μ[A]) :
    actRightBy r f ≫ actRightBy r g = actRightBy r (f ≫ g) := by
  simp only [actRightBy]
  calc
    _ = (ρ_ M).inv ≫ M ◁ (η[A] ≫ f) ≫ (ρ_ (M ⊗ A)).inv ≫
        (M ⊗ A) ◁ (η[A] ≫ g) ≫ r ▷ A ≫ r := by
      simp only [Category.assoc]
      rw [rightUnitor_inv_naturality_assoc r, ← whisker_exchange_assoc]
    _ = (ρ_ M).inv ≫ M ◁ ((η[A] ≫ f) ≫ (ρ_ A).inv ≫ A ◁ η[A] ≫ A ◁ g ≫ μ[A]) ≫ r := by
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
      rw [mul_r]
      monoidal
    _ = _ := by rw [← hg, MonObj.mul_one_assoc, Iso.inv_hom_id_assoc, Category.assoc]

include mul_l in
/-- A central element acting from the left commutes with the left action. -/
theorem whiskerLeft_actLeftBy {g : A ⟶ A} (hl : μ[A] ≫ g = A ◁ g ≫ μ[A])
    (hr : μ[A] ≫ g = g ▷ A ≫ μ[A]) : A ◁ actLeftBy l g ≫ l = l ≫ actLeftBy l g := by
  have h1 : A ◁ actLeftBy l g ≫ l = g ▷ M ≫ l := by
    calc
      _ = 𝟙 (A ⊗ M) ⊗≫ (A ◁ η[A] ≫ A ◁ g) ▷ M ⊗≫ ((α_ A A M).hom ≫ A ◁ l ≫ l) := by
        unfold actLeftBy; monoidal
      _ = 𝟙 (A ⊗ M) ⊗≫ ((A ◁ η[A] ≫ A ◁ g ≫ μ[A]) ▷ M ≫ l) := by
        rw [← mul_l]; monoidal
      _ = _ := by rw [← hl, MonObj.mul_one_assoc]; monoidal
  have h2 : l ≫ actLeftBy l g = g ▷ M ≫ l := by
    calc
      _ = 𝟙 (A ⊗ M) ⊗≫ (𝟙_ C ◁ l ≫ (η[A] ≫ g) ▷ M) ≫ l := by
        unfold actLeftBy; monoidal
      _ = 𝟙 (A ⊗ M) ⊗≫ (η[A] ▷ A ≫ g ▷ A) ▷ M ⊗≫ ((α_ A A M).hom ≫ A ◁ l ≫ l) := by
        rw [whisker_exchange]; monoidal
      _ = 𝟙 (A ⊗ M) ⊗≫ ((η[A] ▷ A ≫ g ▷ A ≫ μ[A]) ▷ M ≫ l) := by
        rw [← mul_l]; monoidal
      _ = _ := by rw [← hr, MonObj.one_mul_assoc]; monoidal
  rw [h1, h2]

include mul_r in
/-- A central element acting from the right commutes with the right action. -/
theorem whiskerRight_actRightBy {g : A ⟶ A} (hl : μ[A] ≫ g = A ◁ g ≫ μ[A])
    (hr : μ[A] ≫ g = g ▷ A ≫ μ[A]) : actRightBy r g ▷ A ≫ r = r ≫ actRightBy r g := by
  have h1 : actRightBy r g ▷ A ≫ r = M ◁ g ≫ r := by
    calc
      _ = 𝟙 (M ⊗ A) ⊗≫ M ◁ (η[A] ▷ A ≫ g ▷ A) ⊗≫ ((α_ M A A).inv ≫ r ▷ A ≫ r) := by
        unfold actRightBy; monoidal
      _ = 𝟙 (M ⊗ A) ⊗≫ (M ◁ (η[A] ▷ A ≫ g ▷ A ≫ μ[A]) ≫ r) := by
        rw [← mul_r]; monoidal
      _ = _ := by rw [← hr, MonObj.one_mul_assoc]; monoidal
  have h2 : r ≫ actRightBy r g = M ◁ g ≫ r := by
    calc
      _ = 𝟙 (M ⊗ A) ⊗≫ (r ▷ 𝟙_ C ≫ M ◁ (η[A] ≫ g)) ≫ r := by
        unfold actRightBy; monoidal
      _ = 𝟙 (M ⊗ A) ⊗≫ M ◁ (A ◁ η[A] ≫ A ◁ g) ⊗≫ ((α_ M A A).inv ≫ r ▷ A ≫ r) := by
        rw [← whisker_exchange]; monoidal
      _ = 𝟙 (M ⊗ A) ⊗≫ (M ◁ (A ◁ η[A] ≫ A ◁ g ≫ μ[A]) ≫ r) := by
        rw [← mul_r]; monoidal
      _ = _ := by rw [← hl, MonObj.mul_one_assoc]; monoidal
  rw [h1, h2]

/-- An element moves across a balanced morphism. -/
theorem actRightBy_whiskerRight_comp {l : A ⊗ N ⟶ N} {Z : C} {h : M ⊗ N ⟶ Z}
    (hh : r ▷ N ≫ h = (α_ M A N).hom ≫ M ◁ l ≫ h) (g : A ⟶ A) :
    actRightBy r g ▷ N ≫ h = M ◁ actLeftBy l g ≫ h := by
  simp only [actRightBy, actLeftBy, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
    Category.assoc]
  rw [hh]
  monoidal

end Elements

section Contraction

variable [FrobeniusObj A] {r : M ⊗ A ⟶ M} {l : A ⊗ N ⟶ N}

/-- After the contraction the two actions agree. -/
theorem contraction_balanced (mul_r : M ◁ μ[A] ≫ r = (α_ M A A).inv ≫ r ▷ A ≫ r)
    (mul_l : μ[A] ▷ N ≫ l = (α_ A A N).hom ≫ A ◁ l ≫ l) :
    r ▷ N ≫ contraction r l = (α_ M A N).hom ≫ M ◁ l ≫ contraction r l := by
  simp only [contraction, MonoidalCategory.tensorHom_def]
  calc
    _ = 𝟙 ((M ⊗ A) ⊗ N) ⊗≫ (r ▷ (𝟙_ C ⊗ N) ≫ M ◁ ((η[A] ≫ Δ[A]) ▷ N)) ⊗≫
        r ▷ (A ⊗ N) ≫ M ◁ l := by monoidal
    _ = 𝟙 ((M ⊗ A) ⊗ N) ⊗≫ M ◁ (A ◁ (η[A] ≫ Δ[A])) ▷ N ⊗≫
        ((α_ M A A).inv ≫ r ▷ A ≫ r) ▷ (A ⊗ N) ≫ M ◁ l := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 ((M ⊗ A) ⊗ N) ⊗≫
        M ◁ ((ρ_ A).inv ≫ A ◁ (η[A] ≫ Δ[A]) ≫ (α_ A A A).inv ≫ μ[A] ▷ A) ▷ N ⊗≫
        r ▷ (A ⊗ N) ≫ M ◁ l := by
      rw [← mul_r]; monoidal
    _ = 𝟙 ((M ⊗ A) ⊗ N) ⊗≫
        M ◁ ((λ_ A).inv ≫ (η[A] ≫ Δ[A]) ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A]) ▷ N ⊗≫
        r ▷ (A ⊗ N) ≫ M ◁ l := by
      rw [copairing_mul_left, copairing_mul_right]
    _ = 𝟙 ((M ⊗ A) ⊗ N) ⊗≫ M ◁ ((λ_ A).inv ≫ (η[A] ≫ Δ[A]) ▷ A) ▷ N ⊗≫
        ((M ⊗ A) ◁ (μ[A] ▷ N) ≫ r ▷ (A ⊗ N)) ⊗≫ M ◁ l := by monoidal
    _ = 𝟙 ((M ⊗ A) ⊗ N) ⊗≫ M ◁ ((λ_ A).inv ≫ (η[A] ≫ Δ[A]) ▷ A) ▷ N ⊗≫
        r ▷ ((A ⊗ A) ⊗ N) ⊗≫ M ◁ ((α_ A A N).hom ≫ A ◁ l ≫ l) := by
      rw [whisker_exchange, ← mul_l]; monoidal
    _ = 𝟙 ((M ⊗ A) ⊗ N) ⊗≫ M ◁ ((η[A] ≫ Δ[A]) ▷ (A ⊗ N)) ⊗≫
        (r ▷ (A ⊗ (A ⊗ N)) ≫ M ◁ (A ◁ l)) ⊗≫ M ◁ l := by monoidal
    _ = 𝟙 ((M ⊗ A) ⊗ N) ⊗≫ M ◁ ((η[A] ≫ Δ[A]) ▷ (A ⊗ N) ≫ (A ⊗ A) ◁ l) ⊗≫
        r ▷ (A ⊗ N) ≫ M ◁ l := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by
      rw [← whisker_exchange]; monoidal

/-- A balanced morphism absorbs the contraction. -/
theorem contraction_comp (hA : Δ[A] ≫ μ[A] = 𝟙 A) (one_r : M ◁ η[A] ≫ r = (ρ_ M).hom)
    (mul_r : M ◁ μ[A] ≫ r = (α_ M A A).inv ≫ r ▷ A ≫ r) {Z : C} {h : M ⊗ N ⟶ Z}
    (hh : r ▷ N ≫ h = (α_ M A N).hom ≫ M ◁ l ≫ h) : contraction r l ≫ h = h := by
  simp only [contraction, MonoidalCategory.tensorHom_def, Category.assoc]
  calc
    _ = 𝟙 (M ⊗ N) ⊗≫ M ◁ ((η[A] ≫ Δ[A]) ▷ N) ⊗≫ r ▷ (A ⊗ N) ⊗≫
        ((α_ M A N).inv ≫ r ▷ N ≫ h) := by
      rw [hh]; monoidal
    _ = 𝟙 (M ⊗ N) ⊗≫ M ◁ ((η[A] ≫ Δ[A]) ▷ N) ⊗≫
        ((α_ M A A).inv ≫ r ▷ A ≫ r) ▷ N ≫ h := by monoidal
    _ = 𝟙 (M ⊗ N) ⊗≫ (M ◁ ((η[A] ≫ Δ[A]) ≫ μ[A]) ≫ r) ▷ N ≫ h := by
      rw [← mul_r]; monoidal
    _ = _ := by rw [copairing_mul hA, one_r]; monoidal

/-- The contraction is natural in the first factor, also beside a third object. -/
theorem whiskerRight_contraction {r' : M' ⊗ A ⟶ M'} {f : L ⊗ M ⟶ M'}
    (hf : L ◁ r ≫ f = (α_ L M A).inv ≫ f ▷ A ≫ r') (l : A ⊗ N ⟶ N) :
    L ◁ contraction r l ≫ (α_ L M N).inv ≫ f ▷ N =
      (α_ L M N).inv ≫ f ▷ N ≫ contraction r' l := by
  simp only [contraction, MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_comp,
    Category.assoc]
  calc
    _ = 𝟙 (L ⊗ (M ⊗ N)) ⊗≫ L ◁ M ◁ ((η[A] ≫ Δ[A]) ▷ N) ⊗≫ (L ◁ r) ▷ (A ⊗ N) ⊗≫
        ((L ⊗ M) ◁ l ≫ f ▷ N) := by monoidal
    _ = 𝟙 (L ⊗ (M ⊗ N)) ⊗≫ L ◁ M ◁ ((η[A] ≫ Δ[A]) ▷ N) ⊗≫ (L ◁ r ≫ f) ▷ (A ⊗ N) ⊗≫
        M' ◁ l := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 (L ⊗ (M ⊗ N)) ⊗≫ ((L ⊗ M) ◁ ((η[A] ≫ Δ[A]) ▷ N) ≫ f ▷ ((A ⊗ A) ⊗ N)) ⊗≫
        r' ▷ (A ⊗ N) ⊗≫ M' ◁ l := by
      rw [hf]; monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

/-- The contraction is natural in the second factor, also beside a third object. -/
theorem whiskerLeft_contraction (r : M ⊗ A ⟶ M) {l' : A ⊗ N' ⟶ N'} {f : N ⊗ L ⟶ N'}
    (hf : l ▷ L ≫ f = (α_ A N L).hom ≫ A ◁ f ≫ l') :
    contraction r l ▷ L ≫ (α_ M N L).hom ≫ M ◁ f =
      (α_ M N L).hom ≫ M ◁ f ≫ contraction r l' := by
  simp only [contraction, MonoidalCategory.tensorHom_def, comp_whiskerRight, Category.assoc]
  calc
    _ = 𝟙 ((M ⊗ N) ⊗ L) ⊗≫ M ◁ ((η[A] ≫ Δ[A]) ▷ N) ▷ L ⊗≫ r ▷ ((A ⊗ N) ⊗ L) ⊗≫
        M ◁ (l ▷ L ≫ f) := by monoidal
    _ = 𝟙 ((M ⊗ N) ⊗ L) ⊗≫ M ◁ ((η[A] ≫ Δ[A]) ▷ N) ▷ L ⊗≫
        (r ▷ (A ⊗ (N ⊗ L)) ≫ M ◁ A ◁ f) ⊗≫ M ◁ l' := by
      rw [hf]; monoidal
    _ = 𝟙 ((M ⊗ N) ⊗ L) ⊗≫ M ◁ ((η[A] ≫ Δ[A]) ▷ (N ⊗ L) ≫ (A ⊗ A) ◁ f) ⊗≫
        r ▷ (A ⊗ N') ⊗≫ M ◁ l' := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

end Contraction

end DefectTQFT

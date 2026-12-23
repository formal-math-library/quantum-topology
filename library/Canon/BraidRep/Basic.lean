import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
import Canon.Lemmas.Braid.Basic

/-!
# Braid group representations on tensor powers

For an object `X` of a braided monoidal category, the braiding `c_{X,X}` applied to two adjacent
tensor factors of `X^{⊗n}` gives automorphisms satisfying the Artin relations, hence a homomorphism
from the braid group `B_n` to `Aut (X^{⊗n})`.
-/

namespace BraidRep

open CategoryTheory MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The `n`-th tensor power `X^{⊗n}` of an object `X` of a monoidal category: `X^{⊗0}` is the
unit object and `X^{⊗(n+1)} = X ⊗ X^{⊗n}`.

See more: standard textbooks
Convention: the power is bracketed to the right and ends in the unit, `X ⊗ (X ⊗ (⋯ ⊗ (X ⊗ 𝟙)))`; other bracketings are canonically isomorphic to it. -/
def tensorPow (X : C) : ℕ → C
  | 0 => 𝟙_ C
  | n + 1 => X ⊗ tensorPow X n

variable [BraidedCategory C]

/-- The braiding of the first two tensor factors of `X ⊗ (X ⊗ Y)`, as an automorphism. -/
def braidFirst (X Y : C) : Aut (X ⊗ (X ⊗ Y)) :=
  (α_ X X Y).symm ≪≫ whiskerRightIso (β_ X X) Y ≪≫ α_ X X Y

theorem braidFirst_hom (X Y : C) :
    (braidFirst X Y).hom = (α_ X X Y).inv ≫ (β_ X X).hom ▷ Y ≫ (α_ X X Y).hom := rfl

/-- The automorphism of `X^{⊗(n+1)}` that braids the tensor factors in positions `i` and `i + 1`
(counted from `0`) by `c_{X,X}` and is the identity on the other factors. -/
def gen (X : C) : (n : ℕ) → Fin n → Aut (tensorPow X (n + 1))
  | 0, i => i.elim0
  | n + 1, i =>
    Fin.cases (braidFirst X (tensorPow X n)) (fun j => whiskerLeftIso X (gen X n j)) i

theorem braidFirst_comm (X : C) {Y : C} (g : Y ⟶ Y) :
    (braidFirst X Y).hom ≫ X ◁ X ◁ g = X ◁ X ◁ g ≫ (braidFirst X Y).hom := by
  simp only [braidFirst_hom, Category.assoc]
  rw [← associator_naturality_right, ← whisker_exchange_assoc,
    associator_inv_naturality_right_assoc]

/-- The reassociation `(X ⊗ (X ⊗ X)) ⊗ Y ≅ X ⊗ (X ⊗ (X ⊗ Y))`. -/
def reassoc (X Y : C) : (X ⊗ (X ⊗ X)) ⊗ Y ≅ X ⊗ (X ⊗ (X ⊗ Y)) :=
  α_ X (X ⊗ X) Y ≪≫ whiskerLeftIso X (α_ X X Y)

theorem braidFirst_tensor_hom (X Y : C) : (braidFirst X (X ⊗ Y)).hom =
    (reassoc X Y).inv ≫
      ((α_ X X X).inv ≫ (β_ X X).hom ▷ X ≫ (α_ X X X).hom) ▷ Y ≫ (reassoc X Y).hom := by
  simp only [braidFirst_hom, reassoc, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv]
  monoidal

theorem whiskerLeft_braidFirst_hom (X Y : C) : X ◁ (braidFirst X Y).hom =
    (reassoc X Y).inv ≫ (X ◁ (β_ X X).hom) ▷ Y ≫ (reassoc X Y).hom := by
  simp only [braidFirst_hom, reassoc, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv]
  monoidal

omit [MonoidalCategory C] [BraidedCategory C] in
theorem conj_braid_rel {A B : C} (φ : A ≅ B) (s t : A ⟶ A) (h : s ≫ t ≫ s = t ≫ s ≫ t) :
    (φ.inv ≫ s ≫ φ.hom) ≫ (φ.inv ≫ t ≫ φ.hom) ≫ (φ.inv ≫ s ≫ φ.hom) =
      (φ.inv ≫ t ≫ φ.hom) ≫ (φ.inv ≫ s ≫ φ.hom) ≫ (φ.inv ≫ t ≫ φ.hom) := by
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [reassoc_of% h]

/-- The Yang–Baxter equation for the first three tensor factors of `X ⊗ (X ⊗ (X ⊗ Y))`. -/
theorem braidFirst_yang_baxter (X Y : C) :
    (braidFirst X (X ⊗ Y)).hom ≫ X ◁ (braidFirst X Y).hom ≫ (braidFirst X (X ⊗ Y)).hom =
      X ◁ (braidFirst X Y).hom ≫ (braidFirst X (X ⊗ Y)).hom ≫ X ◁ (braidFirst X Y).hom := by
  rw [braidFirst_tensor_hom, whiskerLeft_braidFirst_hom]
  apply conj_braid_rel
  have h := congrArg (fun f => f ▷ Y) (BraidedCategory.yang_baxter X X X)
  simpa only [comp_whiskerRight, Category.assoc] using h

/-- Generators braiding disjoint pairs of tensor factors commute (on morphisms). -/
theorem gen_hom_comm (X : C) : ∀ (n : ℕ) (i j : Fin n), (i : ℕ) + 2 ≤ (j : ℕ) →
    (gen X n i).hom ≫ (gen X n j).hom = (gen X n j).hom ≫ (gen X n i).hom
  | 0, i, _, _ => i.elim0
  | n + 1, i, j, h => by
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => simp at h
      | succ j =>
        induction n with
        | zero => exact j.elim0
        | succ n _ =>
          induction j using Fin.cases with
          | zero => simp at h
          | succ j => exact braidFirst_comm X _
    | succ i =>
      induction j using Fin.cases with
      | zero => simp at h
      | succ j =>
        have h' : (i : ℕ) + 2 ≤ (j : ℕ) := by
          simp only [Fin.val_succ] at h
          omega
        have ih := gen_hom_comm X n i j h'
        change X ◁ (gen X n i).hom ≫ X ◁ (gen X n j).hom =
          X ◁ (gen X n j).hom ≫ X ◁ (gen X n i).hom
        rw [← MonoidalCategory.whiskerLeft_comp, ih, MonoidalCategory.whiskerLeft_comp]

/-- Adjacent generators satisfy the braid relation (on morphisms). -/
theorem gen_hom_braid (X : C) : ∀ (n : ℕ) (i j : Fin n), (i : ℕ) + 1 = (j : ℕ) →
    (gen X n i).hom ≫ (gen X n j).hom ≫ (gen X n i).hom =
      (gen X n j).hom ≫ (gen X n i).hom ≫ (gen X n j).hom
  | 0, i, _, _ => i.elim0
  | n + 1, i, j, h => by
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => simp at h
      | succ j =>
        induction n with
        | zero => exact j.elim0
        | succ n _ =>
          induction j using Fin.cases with
          | zero => exact braidFirst_yang_baxter X _
          | succ j => simp at h
    | succ i =>
      induction j using Fin.cases with
      | zero => simp at h
      | succ j =>
        have h' : (i : ℕ) + 1 = (j : ℕ) := by
          simp only [Fin.val_succ] at h
          omega
        have ih := gen_hom_braid X n i j h'
        change X ◁ (gen X n i).hom ≫ X ◁ (gen X n j).hom ≫ X ◁ (gen X n i).hom =
          X ◁ (gen X n j).hom ≫ X ◁ (gen X n i).hom ≫ X ◁ (gen X n j).hom
        simp only [← MonoidalCategory.whiskerLeft_comp, ih]

/-- Generators braiding disjoint pairs of tensor factors commute. -/
theorem gen_comm (X : C) (n : ℕ) (i j : Fin n) (h : (i : ℕ) + 2 ≤ (j : ℕ)) :
    gen X n i * gen X n j = gen X n j * gen X n i :=
  Iso.ext (gen_hom_comm X n i j h).symm

/-- Adjacent generators satisfy the braid relation. -/
theorem gen_braid (X : C) (n : ℕ) (i j : Fin n) (h : (i : ℕ) + 1 = (j : ℕ)) :
    gen X n i * gen X n j * gen X n i = gen X n j * gen X n i * gen X n j :=
  Iso.ext (by
    change (gen X n i).hom ≫ (gen X n j).hom ≫ (gen X n i).hom =
      (gen X n j).hom ≫ (gen X n i).hom ≫ (gen X n j).hom
    exact gen_hom_braid X n i j h)

/-- The braid group representation attached to an object `X` of a braided monoidal category:
the homomorphism from the braid group `B_n` to the automorphism group of `X^{⊗n}` that sends the
Artin generator `σ_i` to `1^{⊗(i-1)} ⊗ c_{X,X} ⊗ 1^{⊗(n-i-1)}`, the braiding `c_{X,X}` applied to
the `i`-th and `(i+1)`-st tensor factors.

See more: naidu-rowell-finiteness-property p.1
Convention: with factors and generators numbered from 0, `σ i` braids the factors `i`, `i + 1` of the right-bracketed power by `c_{X,X}` (not its inverse); a product of braids acts as the composite, the right factor first. -/
def rep (X : C) : (n : ℕ) → Braid.BraidGroup n →* Aut (tensorPow X n)
  | 0 => 1
  | n + 1 => Braid.BraidGroup.lift (gen X n) (gen_comm X n) (gen_braid X n)

end BraidRep

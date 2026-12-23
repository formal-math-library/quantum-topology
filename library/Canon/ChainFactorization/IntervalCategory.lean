/-
Composition on the subintervals of an interval, modules, and their tensor product.
-/
import Canon.ChainFactorization.HomotopyColimit
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Homology.Monoidal
import Mathlib.Data.Real.Basic

/-!
# Decompositions of the interval

The interval is `J = [0, 1]`.  A decomposition of `J` whose two ends are marked is given by a
nonempty finite set of cut points.

## Main definitions

* `ChainFactorization.Decomposition`: the decompositions, ordered by refinement.
-/

open CategoryTheory Limits MonoidalCategory

universe w

noncomputable section

namespace ChainFactorization

/-- The points at which the interval `[0, 1]` may be cut. -/
abbrev Cut : Type := ↥(Set.Ioo (0 : ℝ) 1)

/-- A **decomposition** of the interval `[0, 1]` with both end points marked: two marked
intervals, one at each end, and any number of plain intervals between them, given by the
nonempty finite set of cut points.  A decomposition `x` refines `y`, written `x ≤ y`, if every
piece of `y` is a union of pieces of `x`.

See more: morrison-walker-blob-complex p.81
Convention: the interval is the closed unit interval; a decomposition is named by its interior cut points, of which there is at least one, as a marked interval meets one end only. -/
@[ext]
structure Decomposition where
  /-- The cut points. -/
  cuts : Finset Cut
  nonempty : cuts.Nonempty

namespace Decomposition

/-- Every piece of `y` is a union of pieces of `x`: the cuts of `y` are cuts of `x`. -/
def Refines (x y : Decomposition) : Prop := y.cuts ⊆ x.cuts

instance : PartialOrder Decomposition where
  le := Refines
  le_refl _ := Finset.Subset.refl _
  le_trans _ _ _ h h' := h'.trans h
  le_antisymm _ _ h h' := Decomposition.ext (h'.antisymm h)

end Decomposition

section Whisker

variable {A : Type*} [Category A] [MonoidalCategory A]

/-- An associativity law tensored on the right with `S`. -/
theorem assoc_tensorRight {X Y Z XY YZ XYZ S : A} (c : X ⊗ Y ⟶ XY) (c' : XY ⊗ Z ⟶ XYZ)
    (d : Y ⊗ Z ⟶ YZ) (d' : X ⊗ YZ ⟶ XYZ) (h : c ▷ Z ≫ c' = (α_ X Y Z).hom ≫ X ◁ d ≫ d') :
    (α_ X Y (Z ⊗ S)).hom ≫ X ◁ ((α_ Y Z S).inv ≫ d ▷ S) ≫ (α_ X YZ S).inv ≫ d' ▷ S =
      c ▷ (Z ⊗ S) ≫ (α_ XY Z S).inv ≫ c' ▷ S := by
  rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, h]
  monoidal

/-- A map on the last factor commutes with a map on the first two. -/
theorem whiskerLeft_after_assoc {X Y Z S S' : A} (c : X ⊗ Y ⟶ Z) (f : S ⟶ S') :
    ((α_ X Y S).inv ≫ c ▷ S) ≫ Z ◁ f = X ◁ Y ◁ f ≫ (α_ X Y S').inv ≫ c ▷ S' := by
  rw [associator_inv_naturality_right_assoc, Category.assoc, whisker_exchange]

/-- An action, then a map on the untouched last factor. -/
theorem act_keep {X Y Z S S' T : A} (a : X ⊗ Y ⟶ Z) (f : T ⟶ Y ⊗ S) (g : S ⟶ S') :
    (X ◁ f ≫ (α_ X Y S).inv ≫ a ▷ S) ≫ Z ◁ g =
      X ◁ (f ≫ Y ◁ g) ≫ (α_ X Y S').inv ≫ a ▷ S' := by
  rw [Category.assoc, whiskerLeft_after_assoc, MonoidalCategory.whiskerLeft_comp_assoc]

/-- Gluing the first two factors, then the result to the rest. -/
theorem glue_twice {X Y Z S S' V W : A} (c : X ⊗ Y ⟶ Z) (f : S ⟶ S') (e : Z ⊗ S' ⟶ W)
    (d : Y ⊗ S' ⟶ V) (d' : X ⊗ V ⟶ W) (h : (α_ X Y S').hom ≫ X ◁ d ≫ d' = c ▷ S' ≫ e) :
    ((α_ X Y S).inv ≫ c ▷ S) ≫ Z ◁ f ≫ e = X ◁ (Y ◁ f ≫ d) ≫ d' := by
  rw [← Category.assoc, whiskerLeft_after_assoc, Category.assoc, Category.assoc, ← h,
    Iso.inv_hom_id_assoc, MonoidalCategory.whiskerLeft_comp_assoc]

/-- Two actions in succession are one action along the composite. -/
theorem act_twice {X Y Z X' XY YZ S S' T : A} (a : X ⊗ Y ⟶ XY) (a' : XY ⊗ Z ⟶ X')
    (c : Y ⊗ Z ⟶ YZ) (a'' : X ⊗ YZ ⟶ X') (h : a ▷ Z ≫ a' = (α_ X Y Z).hom ≫ X ◁ c ≫ a'')
    (f : T ⟶ Y ⊗ S) (g : S ⟶ Z ⊗ S') :
    (X ◁ f ≫ (α_ X Y S).inv ≫ a ▷ S) ≫ XY ◁ g ≫ (α_ XY Z S').inv ≫ a' ▷ S' =
      X ◁ (f ≫ Y ◁ g ≫ (α_ Y Z S').inv ≫ c ▷ S') ≫ (α_ X YZ S').inv ≫ a'' ▷ S' := by
  have h' : a ▷ S ≫ XY ◁ g = (X ⊗ Y) ◁ g ≫ a ▷ (Z ⊗ S') := (whisker_exchange a g).symm
  simp only [Category.assoc]
  rw [reassoc_of% h', associator_inv_naturality_left_assoc, ← comp_whiskerRight, h]
  monoidal

end Whisker

/-- `χ` is made of `φ` below the common end point and of `ψ` above it. -/
def Joins {a b c a' b' c' : ℝ} (φ : Set.Icc a b ≃o Set.Icc a' b')
    (ψ : Set.Icc b c ≃o Set.Icc b' c') (χ : Set.Icc a c ≃o Set.Icc a' c') : Prop :=
  (∀ (p : Set.Icc a b) (q : Set.Icc a c), (p : ℝ) = q → (φ p : ℝ) = χ q) ∧
    ∀ (p : Set.Icc b c) (q : Set.Icc a c), (p : ℝ) = q → (ψ p : ℝ) = χ q

end ChainFactorization

end

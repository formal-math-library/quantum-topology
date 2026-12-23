/-
The local identities of the network of a special Frobenius algebra.
-/
import Canon.CategoryTheory.Monoidal.Frobenius
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# The network of a Frobenius object

A Frobenius object `A` gives a pairing `p = μ ≫ ε`, a copairing `b = η ≫ Δ` and trivalent
vertices `η ≫ Δ ≫ (id ⊗ Δ)`.  These are the local pieces of the ribbon graph that a trivalent cell
decomposition of a surface carries.  This file proves the identities behind the moves of such
graphs, which need no braiding.

## Main definitions

* `DefectTQFT.FrobeniusNetwork.pairing`, `DefectTQFT.FrobeniusNetwork.copairing`.
* `DefectTQFT.FrobeniusNetwork.tripod`, `DefectTQFT.FrobeniusNetwork.tripodLeft`: the vertex with
  three outgoing legs, in the two bracketings.
* `DefectTQFT.FrobeniusNetwork.splice`: contraction of the last leg of an element with the first
  leg of another by the pairing.

## Main results

* `DefectTQFT.FrobeniusNetwork.copairing_whiskerRight_pairing`,
  `DefectTQFT.FrobeniusNetwork.whiskerLeft_copairing_pairing`: the zigzags.
* `DefectTQFT.FrobeniusNetwork.comul_whiskerRight_pairing`,
  `DefectTQFT.FrobeniusNetwork.whiskerLeft_comul_pairing`: a comultiplication next to a pairing.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj ComonObj

namespace DefectTQFT.FrobeniusNetwork

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (A : C) [FrobeniusObj A]

/-- The pairing `μ ≫ ε` of a Frobenius object, the fragment on an edge. -/
def pairing : A ⊗ A ⟶ 𝟙_ C := μ[A] ≫ ε[A]

/-- The copairing `η ≫ Δ` of a Frobenius object. -/
def copairing : 𝟙_ C ⟶ A ⊗ A := η[A] ≫ Δ[A]

/-- The vertex with three outgoing legs, bracketed to the right. -/
def tripod : 𝟙_ C ⟶ A ⊗ (A ⊗ A) := copairing A ≫ A ◁ Δ[A]

/-- The vertex with three outgoing legs, bracketed to the left. -/
def tripodLeft : 𝟙_ C ⟶ (A ⊗ A) ⊗ A := copairing A ≫ Δ[A] ▷ A

/-- The contraction of the last leg of `f` with the first leg of `g` by the pairing. -/
def splice {X Y : C} (f : 𝟙_ C ⟶ X ⊗ A) (g : 𝟙_ C ⟶ A ⊗ Y) : 𝟙_ C ⟶ X ⊗ Y :=
  (λ_ (𝟙_ C)).inv ≫ (f ⊗ₘ g) ⊗≫ X ◁ (pairing A ▷ Y) ⊗≫ 𝟙 (X ⊗ Y)

/-- The two bracketings of the vertex agree. -/
theorem tripodLeft_comp_associator : tripodLeft A ≫ (α_ A A A).hom = tripod A := by
  simp only [tripod, tripodLeft, copairing, Category.assoc]
  rw [ComonObj.comul_assoc]

/-- Multiplying the second leg of the copairing with the argument is the comultiplication. -/
theorem copairing_whiskerRight_mul :
    copairing A ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] = (λ_ A).hom ≫ Δ[A] := by
  rw [copairing, comp_whiskerRight, Category.assoc, ← FrobeniusObj.mul_comul,
    MonObj.one_mul_assoc]

/-- Multiplying the argument with the first leg of the copairing is the comultiplication. -/
theorem whiskerLeft_copairing_mul :
    A ◁ copairing A ≫ (α_ A A A).inv ≫ μ[A] ▷ A = (ρ_ A).hom ≫ Δ[A] := by
  rw [copairing, MonoidalCategory.whiskerLeft_comp, Category.assoc, ← FrobeniusObj.mul_comul',
    MonObj.mul_one_assoc]

/-- A comultiplication followed by the pairing on the right is the multiplication. -/
theorem comul_whiskerRight_pairing :
    Δ[A] ▷ A ≫ (α_ A A A).hom ≫ A ◁ pairing A = μ[A] ≫ (ρ_ A).inv := by
  rw [pairing, MonoidalCategory.whiskerLeft_comp, ← reassoc_of% (FrobeniusObj.mul_comul A),
    ComonObj.comul_counit]

/-- A comultiplication followed by the pairing on the left is the multiplication. -/
theorem whiskerLeft_comul_pairing :
    A ◁ Δ[A] ≫ (α_ A A A).inv ≫ pairing A ▷ A = μ[A] ≫ (λ_ A).inv := by
  rw [pairing, comp_whiskerRight, ← reassoc_of% (FrobeniusObj.mul_comul' A), ComonObj.counit_comul]

/-- The first zigzag of the copairing and the pairing. -/
theorem copairing_whiskerRight_pairing :
    copairing A ▷ A ≫ (α_ A A A).hom ≫ A ◁ pairing A = (λ_ A).hom ≫ (ρ_ A).inv := by
  rw [pairing, MonoidalCategory.whiskerLeft_comp, ← Category.assoc (α_ A A A).hom,
    ← Category.assoc, copairing_whiskerRight_mul, Category.assoc, ComonObj.comul_counit]

/-- The second zigzag of the copairing and the pairing. -/
theorem whiskerLeft_copairing_pairing :
    A ◁ copairing A ≫ (α_ A A A).inv ≫ pairing A ▷ A = (ρ_ A).hom ≫ (λ_ A).inv := by
  rw [pairing, comp_whiskerRight, ← Category.assoc (α_ A A A).inv, ← Category.assoc,
    whiskerLeft_copairing_mul, Category.assoc, ComonObj.counit_comul]

end DefectTQFT.FrobeniusNetwork

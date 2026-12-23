/-
Hopf algebras of Bobtcheva and Piergallini in braided monoidal categories.
-/
import Mathlib.CategoryTheory.Monoidal.Hopf_

/-!
# Bobtcheva–Piergallini Hopf algebras

A BP Hopf algebra in a braided monoidal category is a Hopf algebra object with invertible antipode
together with an integral form, an integral element, an invertible ribbon morphism and a copairing,
subject to the axioms `(i1)`–`(i5)` and `(r3)`–`(r9)` of Bobtcheva and Piergallini.

## Main definitions

* `CategoryTheory.BPHopfObj X`: a BP Hopf algebra structure on the object `X`.
-/

universe v u

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

namespace BPHopfObj

/-- A copairing `w : 𝟙 ⟶ X ⊗ X` put between the two factors of `X ⊗ X`. -/
def insertCopairing {X : C} (w : 𝟙_ C ⟶ X ⊗ X) : X ⊗ X ⟶ (X ⊗ X) ⊗ (X ⊗ X) :=
  ((ρ_ X).inv ≫ X ◁ w ≫ (α_ X X X).inv) ▷ X ≫ (α_ (X ⊗ X) X X).hom

/-- The monodromy of a copairing: `(μ ⊗ μ) ∘ (id ⊗ w ⊗ id)`. -/
def monodromy {X : C} [MonObj X] (w : 𝟙_ C ⟶ X ⊗ X) : X ⊗ X ⟶ X ⊗ X :=
  insertCopairing w ≫ (μ[X] ⊗ₘ μ[X])

/-- The left coaction of a copairing: `(id ⊗ μ) ∘ (w ⊗ id)`. -/
def leftCoaction {X : C} [MonObj X] (w : 𝟙_ C ⟶ X ⊗ X) : X ⟶ X ⊗ X :=
  (λ_ X).inv ≫ w ▷ X ≫ (α_ X X X).hom ≫ X ◁ μ[X]

/-- The right coaction of a copairing: `(μ ⊗ id) ∘ (id ⊗ w)`. -/
def rightCoaction {X : C} [MonObj X] (w : 𝟙_ C ⟶ X ⊗ X) : X ⟶ X ⊗ X :=
  (ρ_ X).inv ≫ X ◁ w ≫ (α_ X X X).inv ≫ μ[X] ▷ X

/-- The composite `(μ ⊗ μ) ∘ (S ⊗ (M ∘ c⁻¹ ∘ M) ⊗ S) ∘ (ρ_L ⊗ ρ_R)` of the last axiom, where `M`
is the monodromy and `c` the braiding. -/
def braidingComposite [BraidedCategory C] {X : C} [MonObj X] (S : X ⟶ X)
    (w : 𝟙_ C ⟶ X ⊗ X) : X ⊗ X ⟶ X ⊗ X :=
  (leftCoaction w ⊗ₘ rightCoaction w) ≫ (α_ X X (X ⊗ X)).hom ≫ X ◁ (α_ X X X).inv ≫
    (S ⊗ₘ ((monodromy w ≫ (β_ X X).inv ≫ monodromy w) ⊗ₘ S)) ≫
      X ◁ (α_ X X X).hom ≫ (α_ X X (X ⊗ X)).inv ≫ (μ[X] ⊗ₘ μ[X])

end BPHopfObj

open BPHopfObj in
/-- A BP Hopf algebra structure on an object of a braided monoidal category: a Hopf algebra with
invertible antipode, an integral form `X ⟶ 𝟙`, an integral element `𝟙 ⟶ X`, an invertible ribbon
morphism and a copairing `𝟙 ⟶ X ⊗ X`, subject to the axioms `(i1)`–`(i5)` and `(r3)`–`(r9)`.

See more: bbrp-algebraic-presentation-4 p.19 -/
structure BPHopfObj [BraidedCategory C] (X : C) where
  /-- The Hopf algebra. -/
  [hopf : HopfObj X]
  /-- The inverse of the antipode. -/
  antipodeInv : X ⟶ X
  antipode_antipodeInv : HopfObj.antipode ≫ antipodeInv = 𝟙 X
  antipodeInv_antipode : antipodeInv ≫ HopfObj.antipode = 𝟙 X
  /-- The integral form. -/
  integral : X ⟶ 𝟙_ C
  /-- The integral element. -/
  cointegral : 𝟙_ C ⟶ X
  /-- The ribbon morphism and its inverse. -/
  ribbon : X ≅ X
  /-- The copairing. -/
  copairing : 𝟙_ C ⟶ X ⊗ X
  /-- Axiom (i1). -/
  comul_integral : Δ[X] ≫ X ◁ integral ≫ (ρ_ X).hom = integral ≫ η[X]
  /-- Axiom (i2). -/
  cointegral_mul : (λ_ X).inv ≫ cointegral ▷ X ≫ μ[X] = ε[X] ≫ cointegral
  /-- Axiom (i3). -/
  cointegral_integral : cointegral ≫ integral = 𝟙 (𝟙_ C)
  /-- Axiom (i4). -/
  cointegral_antipode : cointegral ≫ HopfObj.antipode = cointegral
  /-- Axiom (i5). -/
  antipode_integral : HopfObj.antipode ≫ integral = integral
  /-- Axiom (r3). -/
  ribbon_antipode : ribbon.hom ≫ HopfObj.antipode = HopfObj.antipode ≫ ribbon.hom
  /-- Axiom (r4). -/
  ribbon_counit : ribbon.hom ≫ ε[X] = ε[X]
  /-- Axiom (r5). -/
  ribbon_mul : ribbon.hom ▷ X ≫ μ[X] = μ[X] ≫ ribbon.hom
  /-- Axiom (r6). -/
  copairing_eq : copairing = η[X] ≫ ribbon.inv ≫ Δ[X] ≫ (ribbon.hom ⊗ₘ ribbon.hom)
  /-- Axiom (r7). -/
  copairing_comul : copairing ≫ X ◁ Δ[X] =
    copairing ≫ insertCopairing copairing ≫ μ[X] ▷ (X ⊗ X)
  /-- Axiom (r8). -/
  ribbonInv_comul : ribbon.inv ≫ Δ[X] =
    Δ[X] ≫ (β_ X X).inv ≫ monodromy copairing ≫ (ribbon.inv ⊗ₘ ribbon.inv)
  /-- Axiom (r9). -/
  braiding_eq : braidingComposite HopfObj.antipode copairing = (β_ X X).hom

end CategoryTheory

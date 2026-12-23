import Mathlib.CategoryTheory.Monoidal.Hopf_

/-!
# Copairings and ribbon elements of Hopf algebras in braided categories

For Hopf algebra objects `X` and `Y` of a braided monoidal category a copairing `𝟙 ⟶ X ⊗ Y`
that turns the coproduct in either factor into the product in the other is a Hopf copairing. A
ribbon element of `X` is a central invertible element, fixed by the antipode and of counit one,
whose coproduct is, up to the inverse element on both sides, a copairing of `X` with itself that
is multiplicative in its second factor; such a copairing is then a Hopf copairing.

## Main definitions

* `CategoryTheory.IsHopfCopairing w`: `w` is a Hopf copairing.
* `CategoryTheory.IsRibbonElement w v v'`: `v` is a ribbon element for `w`, with inverse `v'`.
-/

universe v u

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {X Y : C}
  [HopfObj X] [HopfObj Y]

/-- A morphism `w : 𝟙 ⟶ X ⊗ Y` is a Hopf copairing when `(id ⊗ Δ) ∘ w` is two copies of `w`, one
inserted in the other, with their first legs multiplied, `(Δ ⊗ id) ∘ w` is the same with the
second legs multiplied, and the counit on either leg of `w` gives the unit of the other factor.

See more: piergallini-bobtcheva-four-dimensional-2 p.126
See more: bbrp-algebraic-presentation-4 p.26
See more: bbrp-algebraic-presentation-4 p.19
Convention: for `X = Y` the source (bbrp) takes the first identity as an axiom and derives the other one and the two counit identities; all four are asked here, as in the definition for two Hopf algebras. -/
def IsHopfCopairing (w : 𝟙_ C ⟶ X ⊗ Y) : Prop :=
  w ≫ X ◁ Δ[Y] =
      w ≫ ((ρ_ X).inv ≫ X ◁ w ≫ (α_ X X Y).inv) ▷ Y ≫ (α_ (X ⊗ X) Y Y).hom ≫
        μ[X] ▷ (Y ⊗ Y) ∧
    w ≫ Δ[X] ▷ Y ≫ (α_ X X Y).hom =
      w ≫ ((ρ_ X).inv ≫ X ◁ w ≫ (α_ X X Y).inv) ▷ Y ≫ (α_ (X ⊗ X) Y Y).hom ≫
        (α_ X X (Y ⊗ Y)).hom ≫ X ◁ X ◁ μ[Y] ∧
    w ≫ ε[X] ▷ Y ≫ (λ_ Y).hom = η[Y] ∧
    w ≫ X ◁ ε[Y] ≫ (ρ_ X).hom = η[X]

/-- A morphism `v : 𝟙 ⟶ X` is a ribbon element of `X`, with inverse `v'` and copairing `w`, when it
is central, `v'` is inverse to it for the product, its counit is one, the antipode fixes it, `w`
is the coproduct of `v` multiplied by `v'` on the left of the first and on the right of the second
factor, and `(id ⊗ Δ) ∘ w` is two copies of `w`, one inserted in the other, with their first legs
multiplied.

See more: bbrp-algebraic-presentation-4 p.30
See more: bbrp-algebraic-presentation-4 p.26
See more: piergallini-bobtcheva-four-dimensional-2 p.125
Convention: these are (h1)-(h6); the sources' further conditions on integrals, pairings and adjoint action, (h7)-(h9) and (n), belong to the Hopf algebra and are not asked; `v'` is inverse on both sides (one identity, as `v` is central); the monograph's `V` (p. 125) is `v'`, with the same copairing. -/
def IsRibbonElement (w : 𝟙_ C ⟶ X ⊗ X) (v v' : 𝟙_ C ⟶ X) : Prop :=
  (λ_ X).inv ≫ v ▷ X ≫ μ[X] = (ρ_ X).inv ≫ X ◁ v ≫ μ[X] ∧
    (λ_ (𝟙_ C)).inv ≫ (v ⊗ₘ v') ≫ μ[X] = η[X] ∧
    (λ_ (𝟙_ C)).inv ≫ (v' ⊗ₘ v) ≫ μ[X] = η[X] ∧
    v ≫ ε[X] = 𝟙 (𝟙_ C) ∧
    v ≫ HopfObj.antipode (X := X) = v ∧
    w = v ≫ Δ[X] ≫ (((λ_ X).inv ≫ v' ▷ X ≫ μ[X]) ⊗ₘ ((ρ_ X).inv ≫ X ◁ v' ≫ μ[X])) ∧
    w ≫ X ◁ Δ[X] =
      w ≫ ((ρ_ X).inv ≫ X ◁ w ≫ (α_ X X X).inv) ▷ X ≫ (α_ (X ⊗ X) X X).hom ≫
        μ[X] ▷ (X ⊗ X)

end CategoryTheory

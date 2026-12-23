import Mathlib.CategoryTheory.Monoidal.CommMon_
import Mathlib.CategoryTheory.Quotient

/-!
# Homotopical Hopf algebras

Let `A` be a commutative algebra over a commutative ring spectrum.  The modules over `A` form a
symmetric monoidal category under the smash product over `A`, with unit `A`, and commutative
`A`-algebras are its commutative monoids.  A homotopical Hopf `A`-algebra is a commutative
monoid with a coproduct and a counit that are morphisms of monoids and satisfy the laws of a
comonoid up to homotopy.  This file makes the definition in any symmetric monoidal category in
which homotopy of morphisms is given as a congruence on morphisms.

## Main definition

* `CategoryTheory.HomotopicalHopfObj r H`: the homotopical Hopf structures on the commutative
  monoid `H`, for the homotopy relation `r`.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A homotopical Hopf structure on a commutative monoid `H` of a symmetric monoidal category
whose unit plays the role of the ground algebra `A`: morphisms of monoids `ψ : H ⟶ H ⊗ H` and
`ε : H ⟶ 𝟙_ C` for which `(ψ ⊗ 𝟙) ∘ ψ` and `(𝟙 ⊗ ψ) ∘ ψ` are homotopic, and `(ε ⊗ 𝟙) ∘ ψ`
and `(𝟙 ⊗ ε) ∘ ψ` are homotopic to the identity, after the unitors and the associator.  No
law is required to hold strictly, and no antipode is part of the structure.

Convention: modules over `A` under the smash product over `A` are replaced by any symmetric monoidal category, so `A` is its unit and commutative `A`-algebras are its commutative monoids; homotopy is a given congruence `r` on the morphisms of that category.

Original citation: Elmendorf, Kriz, Mandell, May (1997), Rings, modules, and algebras in stable homotopy theory, p.189.
See more: Angeltveit–Rognes, Hopf algebra structure on topological Hochschild homology,
arXiv:math/0502195, §1 and Theorem 3.9 -/
structure HomotopicalHopfObj [SymmetricCategory C] (r : HomRel C) [Congruence r] (H : C)
    [MonObj H] [IsCommMonObj H] where
  /-- The coproduct `ψ`. -/
  comul : H ⟶ H ⊗ H
  /-- The counit `ε`. -/
  counit : H ⟶ 𝟙_ C
  /-- The coproduct is a morphism of monoids. -/
  comul_isMonHom : IsMonHom comul
  /-- The counit is a morphism of monoids. -/
  counit_isMonHom : IsMonHom counit
  /-- The coproduct is coassociative up to homotopy. -/
  coassoc : r (comul ≫ comul ▷ H ≫ (α_ H H H).hom) (comul ≫ H ◁ comul)
  /-- The counit is a left counit up to homotopy. -/
  counit_left : r (comul ≫ counit ▷ H ≫ (λ_ H).hom) (𝟙 H)
  /-- The counit is a right counit up to homotopy. -/
  counit_right : r (comul ≫ H ◁ counit ≫ (ρ_ H).hom) (𝟙 H)

end CategoryTheory

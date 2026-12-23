import Mathlib.CategoryTheory.Monoidal.Braided.Basic

universe v u

open CategoryTheory MonoidalCategory

namespace CategoryTheory

/-- An *`R`-ring spectrum*: an `R`-module `A` (an object of `C = 𝒟_R`) with a unit `η : R → A`
and a product `φ : A ∧_R A → A` in `𝒟_R` satisfying the unit conditions:
`φ ∘ (η ∧ 1) : R ∧_R A → A` and `φ ∘ (1 ∧ η) : A ∧_R R → A` are the unit isomorphisms.
No associativity or commutativity is required; a unital magma object of `C`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition V.2.1.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, Definition
10.1.
Catalogue: ht-def-r-ring-spectrum-monoid-object-in-the-derived-category-of-r-m. -/
structure RingSpectrum (C : Type u) [Category.{v} C] [MonoidalCategory C] where
  /-- The underlying `R`-module `A`. -/
  carrier : C
  /-- The unit `η : R → A`. -/
  unit : 𝟙_ C ⟶ carrier
  /-- The product `φ : A ∧_R A → A`. -/
  mul : carrier ⊗ carrier ⟶ carrier
  /-- The left unit diagram: `φ ∘ (η ∧ 1) = λ : R ∧_R A → A`. -/
  unit_mul : unit ▷ carrier ≫ mul = (λ_ carrier).hom
  /-- The right unit diagram: `φ ∘ (1 ∧ η) = ρ : A ∧_R R → A`. -/
  mul_unit : carrier ◁ unit ≫ mul = (ρ_ carrier).hom

namespace RingSpectrum

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- An `R`-ring spectrum `A` is *associative* when its product is homotopy associative, i.e.
`φ ∘ (φ ∧ 1) = φ ∘ (1 ∧ φ) ∘ α : (A ∧_R A) ∧_R A → A` in `𝒟_R` (`α` the associativity
isomorphism). With this, `(A, η, φ)` is a monoid object of `𝒟_R`, in Mathlib's form
`MonObj.mul_assoc`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, p. 3.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, Definition
10.1, last sentence.
Catalogue: ht-def-associative-r-ring-spectrum-homotopical-notion. -/
def IsAssociative (A : RingSpectrum C) : Prop :=
  A.mul ▷ A.carrier ≫ A.mul =
    (α_ A.carrier A.carrier A.carrier).hom ≫ A.carrier ◁ A.mul ≫ A.mul

/-- An `R`-ring spectrum `A` is *commutative* when it is associative and its product is homotopy
commutative: `φ ∘ τ = φ : A ∧_R A → A` in `𝒟_R`, `τ` the symmetry (here the braiding of `C`).
As in EKMM, only an associative `R`-ring spectrum is called commutative.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, p. 3.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, Definition
10.1, last sentence; Lurie, Higher Algebra, Remark 7.1.0.2.
Catalogue: ht-def-commutative-r-ring-spectrum-homotopical-notion. -/
def IsCommutative [BraidedCategory C] (A : RingSpectrum C) : Prop :=
  A.IsAssociative ∧ (β_ A.carrier A.carrier).hom ≫ A.mul = A.mul

/-- A *module spectrum* over an `R`-ring spectrum `A` (an `A`-module in `𝒟_R`): an `R`-module `M`
with an action `μ : A ∧_R M → M` in `𝒟_R` satisfying the unit condition `μ ∘ (η ∧ 1) = λ`, and,
when `A` is associative, the associativity condition `μ ∘ (φ ∧ 1) = μ ∘ (1 ∧ μ) ∘ α`. For a
non-associative `A` only the unit condition is imposed.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §V.2.
See more: Baker, Calculating with topological André-Quillen theory, I, arXiv:1208.1868, §2, before
Definition 2.1; Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory,
Definition 6.3; Beaudry, Campbell, A guide for computing stable homotopy groups, arXiv:1801.07530.
Catalogue: ht-def-module-spectrum-over-a-ring-spectrum-homotopical-derived-cat. -/
structure Mod (A : RingSpectrum C) where
  /-- The underlying `R`-module `M`. -/
  carrier : C
  /-- The action `μ : A ∧_R M → M`. -/
  act : A.carrier ⊗ carrier ⟶ carrier
  /-- The unit condition `μ ∘ (η ∧ 1) = λ : R ∧_R M → M`. -/
  unit_act : A.unit ▷ carrier ≫ act = (λ_ carrier).hom
  /-- When `A` is associative: `μ ∘ (φ ∧ 1) = μ ∘ (1 ∧ μ) ∘ α : (A ∧_R A) ∧_R M → M`. -/
  mul_act : A.IsAssociative →
    A.mul ▷ carrier ≫ act = (α_ A.carrier A.carrier carrier).hom ≫ A.carrier ◁ act ≫ act

end RingSpectrum

end CategoryTheory

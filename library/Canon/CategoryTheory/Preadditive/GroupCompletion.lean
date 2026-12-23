import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
import Mathlib.CategoryTheory.Preadditive.OfBiproducts

universe v u

open CategoryTheory Limits

namespace CategoryTheory

/-- A category `C` with zero morphisms and finite products is *pre-additive* in Schwede's sense (here
named *semiadditive*): it has a zero object, and for all objects `A, B, X` the map
`C(A × B, X) → C(A, X) × C(B, X)`, `f ↦ (f ∘ i₁, f ∘ i₂)` with `i₁ = (𝟙 A, 0)` and
`i₂ = (0, 𝟙 B)`, is bijective; that is, every binary product is also a coproduct via `i₁, i₂`.
See more: Schwede, Global homotopy theory, Construction 2.5.1.
Catalogue: ht-def-pre-additive-category. -/
structure IsSemiadditive (C : Type u) [Category.{v} C] [HasZeroMorphisms C] [HasFiniteProducts C] :
    Prop where
  /-- `C` has a zero object (so the zero morphisms are the maps through it). -/
  hasZeroObject : HasZeroObject C
  /-- The product `A × B` is a coproduct of `A` and `B` via `(𝟙 A, 0)` and `(0, 𝟙 B)`. -/
  bijective_precomp_inl_inr : ∀ A B X : C, Function.Bijective
    fun f : A ⨯ B ⟶ X ↦ (prod.lift (𝟙 A) 0 ≫ f, prod.lift 0 (𝟙 B) ≫ f)

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasBinaryBiproducts C]

attribute [local instance] SemiadditiveOfBinaryBiproducts.addCommMonoidHomOfHasBinaryBiproducts

/-- An object `A` is *group-like* if its identity morphism `𝟙 A` has an additive inverse in the
commutative monoid `C(A, A)`, whose addition is `a + b = (a ⊥ b) ∘ Δ`.
See more: Schwede, Global homotopy theory, Proposition 2.5.3, p. 189, prose (definition embedded in
the statement).
Catalogue: ht-def-group-like. -/
def IsGroupLike (A : C) : Prop :=
  IsAddUnit (𝟙 A)

/-- A morphism `i : R ⟶ R⋆` is a *group completion* if, for every object `T`, precomposition
with `i`, as a map `C(R⋆, T) → C(R, T)`, is injective, and its image is the set of invertible
elements of the commutative monoid `C(R, T)`.
See more: Schwede, Global homotopy theory, Definition 2.5.4.
Catalogue: ht-def-group-completion-3. -/
structure IsGroupCompletion {R Rstar : C} (i : R ⟶ Rstar) : Prop where
  /-- Precomposition with `i` is injective. -/
  injective : ∀ T : C, Function.Injective fun f : Rstar ⟶ T ↦ i ≫ f
  /-- The image of precomposition with `i` is the set of invertible elements of `C(R, T)`. -/
  range_eq : ∀ T : C, Set.range (fun f : Rstar ⟶ T ↦ i ≫ f) = {a | IsAddUnit a}

/-- A morphism `u : R× ⟶ R` is a *unit morphism* if, for every object `T`, postcomposition
with `u`, as a map `C(T, R×) → C(T, R)`, is injective, and its image is the set of invertible
elements of the commutative monoid `C(T, R)`.
See more: Schwede, Global homotopy theory, Definition 2.5.4.
Catalogue: ht-def-units-of-a-monoid-like-object. -/
structure IsUnitMorphism {Runits R : C} (u : Runits ⟶ R) : Prop where
  /-- Postcomposition with `u` is injective. -/
  injective : ∀ T : C, Function.Injective fun f : T ⟶ Runits ↦ f ≫ u
  /-- The image of postcomposition with `u` is the set of invertible elements of `C(T, R)`. -/
  range_eq : ∀ T : C, Set.range (fun f : T ⟶ Runits ↦ f ≫ u) = {a | IsAddUnit a}

end CategoryTheory

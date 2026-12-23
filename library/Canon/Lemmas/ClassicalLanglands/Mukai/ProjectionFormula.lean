import Canon.ClassicalLanglands.QuasiCoherentDerived.SchemeFibre
import Canon.InfinityCat.SymmetricMonoidal
import Canon.Lemmas.InfinityCat.HomotopyIndex
import Mathlib.CategoryTheory.FiberedCategory.Cartesian
import Mathlib.CategoryTheory.FiberedCategory.Cocartesian

/-!
# The projection formula, read in the homotopy category of a family

For `f : Z ⟶ Y` the projection formula says `m ⊗ Rf_* n ≅ Rf_* (Lf^* m ⊗ n)`.  In the homotopy
category of a family `q` of derived categories, pullback is a coCartesian arrow and pushforward a
cartesian one, so the formula says that, on pairs of objects joined by a coCartesian arrow in
the first entry and by a cartesian arrow in the second one, the induced arrow of tensor products
is cartesian.

## Main definitions

* `AlgebraicGeometry.Scheme.SatisfiesProjectionFormula q f`: the condition.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat
open SSet.Truncated (HomotopyCategory)

namespace AlgebraicGeometry.Scheme

variable {S : Scheme.{u}} {P : ObjectProperty (Over S)}

/-- The arrow below the base edge given by a morphism of schemes and a map of pointed sets. -/
abbrev operatorBase.hom {X Y : P.FullSubcategory} (f : Y ⟶ X) {m n : ℕ}
    (α : FinPtd.of.{u + 1} m ⟶ FinPtd.of n) :
    ((op X, FinPtd.of m) : P.FullSubcategoryᵒᵖ × FinPtd.{u + 1}) ⟶ (op Y, FinPtd.of n) :=
  (f.op, α)

variable {E : SSet.{u + 1}} (q : E ⟶ operatorBase P)

/-- The family `q` satisfies the *projection formula* along `f : Z ⟶ Y`: for an arrow
`φ : A ⟶ B` over `f` between pairs, with coCartesian first component and cartesian second one,
the arrow `δ` of tensor products under `φ` is cartesian. -/
def SatisfiesProjectionFormula {Y Z : P.FullSubcategory} (f : Z ⟶ Y) : Prop :=
  ∀ {A A₀ A₁ A' B B₀ B₁ B' : ((truncation 2).obj E).HomotopyCategory}
    (π₀ : A ⟶ A₀) (π₁ : A ⟶ A₁) (c : A ⟶ A') (π₀' : B ⟶ B₀) (π₁' : B ⟶ B₁) (c' : B ⟶ B')
    (φ : A ⟶ B) (φ₀ : A₀ ⟶ B₀) (φ₁ : A₁ ⟶ B₁) (δ : A' ⟶ B'),
    (indexFunctor q).IsStronglyCocartesian (operatorBase.hom (𝟙 Y) (FinPtd.rho 2 0)) π₀ →
    (indexFunctor q).IsStronglyCocartesian (operatorBase.hom (𝟙 Y) (FinPtd.rho 2 1)) π₁ →
    (indexFunctor q).IsStronglyCocartesian (operatorBase.hom (𝟙 Y) (FinPtd.fold 2)) c →
    (indexFunctor q).IsStronglyCocartesian (operatorBase.hom (𝟙 Z) (FinPtd.rho 2 0)) π₀' →
    (indexFunctor q).IsStronglyCocartesian (operatorBase.hom (𝟙 Z) (FinPtd.rho 2 1)) π₁' →
    (indexFunctor q).IsStronglyCocartesian (operatorBase.hom (𝟙 Z) (FinPtd.fold 2)) c' →
    (indexFunctor q).IsHomLift (operatorBase.hom f (𝟙 (FinPtd.of 2))) φ →
    φ ≫ π₀' = π₀ ≫ φ₀ → φ ≫ π₁' = π₁ ≫ φ₁ →
    (indexFunctor q).IsStronglyCocartesian (operatorBase.hom f (𝟙 (FinPtd.of 1))) φ₀ →
    (indexFunctor q).IsCartesian (operatorBase.hom f (𝟙 (FinPtd.of 1))) φ₁ →
    (indexFunctor q).IsHomLift (operatorBase.hom f (𝟙 (FinPtd.of 1))) δ →
    c ≫ δ = φ ≫ c' →
    (indexFunctor q).IsCartesian (operatorBase.hom f (𝟙 (FinPtd.of 1))) δ

end AlgebraicGeometry.Scheme

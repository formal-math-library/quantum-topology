import Canon.HigherFusion.Condensation.Completeness
import Canon.Lemmas.HigherCat.Suspension

/-!
# Maps inverted by condensation complete targets

A higher category is condensation complete when restriction along the walking condensation monad,
suspended any number of times, is an equivalence into it. This file fixes the two predicates in
which that statement and its converse are formulated.

## Main definitions

* `HigherFusion.Condensation.IsSuspendedMonadInclusion f`: `f` is an iterated suspension of the
  inclusion of a walking condensation monad.
* `HigherFusion.Condensation.IsInvertedByComplete f`: restriction along `f`, after multiplying by
  any higher category, is an equivalence into every condensation complete one.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherFusion.Condensation

variable {n : ℕ}

/-- The iterated suspensions of the inclusions of walking condensation monads. -/
inductive IsSuspendedMonadInclusion :
    {n : ℕ} → {A B : NUpleSimplicialSpace.{u} n} → (A ⟶ B) → Prop
  | monad {n : ℕ} {R : NUpleSimplicialSpace.{u} (n + 1)}
      {i : condensationPresentation.{u} (n + 1) ⟶ R} (hi : IsFreeOn i) :
      IsSuspendedMonadInclusion (modelMonadι i)
  | suspend {n : ℕ} {A B : NUpleSimplicialSpace.{u} n} {f : A ⟶ B}
      (hf : IsSuspendedMonadInclusion f) : IsSuspendedMonadInclusion (suspension.map f)

/-- Restriction along `f`, multiplied by a complete n-fold Segal space, is a weak equivalence of
coherent maps into every condensation complete complete n-fold Segal space. -/
def IsInvertedByComplete {A B : NUpleSimplicialSpace.{u} n} (f : A ⟶ B) : Prop :=
  ∀ (P G : NUpleSimplicialSpace.{u} n), IsCompleteNFoldSegal P → IsCompleteNFoldSegal G →
    IsCondensationComplete G → IsWeakEquivalence (coherentNat.precomp (P ◁ f) G)

end HigherFusion.Condensation

import Canon.AlgebraicTopology.KTheory.StableCategory.Spectral
import Canon.AlgebraicTopology.Quasicategory.Stable.VerdierQuotient.StableSubcategory
import Canon.AlgebraicTopology.KTheory.StableCategory.Exact.Sequence

universe w u

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial

namespace SSet

structure SpectralRep (B A : SSet.{u}) where
  isStable : IsStableCategory B ∧ IsStableCategory A
  isIdempotentComplete : IsIdempotentComplete B ∧ IsIdempotentComplete A
  enrichment : MappingSpectrumFunctor (exactFunctors B A : SSet.{u})

structure IdempotentCompletionRepresentatives (κ : Cardinal.{u}) where
  ι : Type u
  obj : ι → SSet.{u + 1}
  isCatExCompact (i : ι) : IsCatExCompact.{u, u + 1} κ (obj i)
  completion (i : ι) : IdempotentCompletion (obj i)
  exists_equiv (A : SSet.{u + 1}) : IsCatExCompact.{u, u + 1} κ A →
    ∃ (i : ι) (e : A ⟶ obj i), IsWeakCategoricalEquivalence e

structure StrictExactRepresentatives (κ : Cardinal.{u}) where
  ι : Type u
  obj : ι → SSet.{u + 1}
  sub (i : ι) : obj i _⦋0⦌ → Prop
  quotient : ι → SSet.{u + 1}
  proj (i : ι) : obj i ⟶ quotient i
  isStrictExact (i : ι) : IsStrictExact.{u} Cardinal.aleph0 (sub i) (proj i)
  isCatExCompact (i : ι) : IsCatExCompact.{u, u + 1} κ (obj i)
  exists_equiv {B C : SSet.{u + 1}} (S : B _⦋0⦌ → Prop) (g : B ⟶ C) :
    IsStrictExact.{u} Cardinal.aleph0 S g → IsCatExCompact.{u, u + 1} κ B →
      ∃ (i : ι) (e : B ⟶ obj i), IsWeakCategoricalEquivalence e ∧ ∀ b, S b ↔ sub i (e.app _ b)

end SSet

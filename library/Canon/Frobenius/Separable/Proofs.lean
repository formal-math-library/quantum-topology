/-
Separable symmetric Frobenius algebras and fully dualizable algebras with a trace: proof.
-/
import Canon.Frobenius.Separable.Statements
import Canon.Lemmas.Frobenius.Copairing

/-!
# Proof of the comparison between separable symmetric Frobenius algebras and fully dualizable
algebras with a trace
-/

open scoped TensorProduct

namespace Frobenius

/-- Route: the source derives the comparison from its Propositions 3.64 and 3.66 and Definition
3.70. Proposition 3.64, (1) ⇒ (3) (the copairing of a Frobenius algebra is inverse to its form)
is `IsFrobeniusTriple.isInverseCopairing`, whose snake relations are
`IsFrobeniusTriple.snakeRelations`; (3) ⇒ (4) (then `A` is finitely generated projective and the
form is non-degenerate) is `SnakeRelations.finite`, `SnakeRelations.projective` and
`SnakeRelations.bijective`; (4) ⇒ (3) is `exists_snakeRelations`; (3) ⇒ (1) is
`isFrobeniusTriple_of_snakeRelations`. Proposition 3.66, (1) ⇒ (3) (the copairing of a
symmetric Frobenius algebra is bicentral) is `IsFrobeniusTriple.symmetric_iff_isBicentralElement`.
The third part is the conjunction of the first two. Departures: for (4) ⇒ (3) the source picks
generators with a dual family, whereas here the copairing comes from the bijectivity of Mathlib's
`dualTensorHom` on finitely generated projective modules; the centrality of the copairing, left
to the reader in the source, is deduced from the fact that a tensor is determined by its
contraction (`eq_of_rightContraction_eq`); uniqueness of the copairing, implicit in the source,
is `IsFrobeniusTriple.unique`, from `SnakeRelations.unique`. -/
theorem separable_symmetric_frobenius_iff_fullyDualizable_trace_proved
    {k A : Type*} [CommRing k] [Ring A] [Algebra k A] (ε : A →ₗ[k] k) :
    (∀ e : A ⊗[k] A, IsSymmetricFrobeniusTriple ε e → IsSeparableAlgebra k A →
      IsFullyDualizable k A ∧ (∀ x y : A, ε (x * y) = ε (y * x)) ∧
        Function.Bijective ((LinearMap.mul k A).compr₂ ε)) ∧
    (IsFullyDualizable k A → (∀ x y : A, ε (x * y) = ε (y * x)) →
      Function.Bijective ((LinearMap.mul k A).compr₂ ε) →
      ∃ e : A ⊗[k] A, IsBicentralElement e ∧ IsSymmetricFrobeniusTriple ε e ∧
        IsInverseCopairing ((LinearMap.mul k A).compr₂ ε) e ∧ IsSeparableAlgebra k A ∧
        ∀ e' : A ⊗[k] A, IsSymmetricFrobeniusTriple ε e' → e' = e) ∧
    (((∃ e : A ⊗[k] A, IsSymmetricFrobeniusTriple ε e) ∧ IsSeparableAlgebra k A) ↔
      IsFullyDualizable k A ∧ (∀ x y : A, ε (x * y) = ε (y * x)) ∧
        Function.Bijective ((LinearMap.mul k A).compr₂ ε)) := by
  have part1 : ∀ e : A ⊗[k] A, IsSymmetricFrobeniusTriple ε e → IsSeparableAlgebra k A →
      IsFullyDualizable k A ∧ (∀ x y : A, ε (x * y) = ε (y * x)) ∧
        Function.Bijective ((LinearMap.mul k A).compr₂ ε) := fun e he hsep =>
    have hc := he.frobenius.snakeRelations
    ⟨⟨hsep, hc.projective, hc.finite⟩, he.symmetric, hc.bijective⟩
  have part2 : IsFullyDualizable k A → (∀ x y : A, ε (x * y) = ε (y * x)) →
      Function.Bijective ((LinearMap.mul k A).compr₂ ε) →
      ∃ e : A ⊗[k] A, IsBicentralElement e ∧ IsSymmetricFrobeniusTriple ε e ∧
        IsInverseCopairing ((LinearMap.mul k A).compr₂ ε) e ∧ IsSeparableAlgebra k A ∧
        ∀ e' : A ⊗[k] A, IsSymmetricFrobeniusTriple ε e' → e' = e := fun hA hε hb => by
    have := hA.finite
    have := hA.projective
    obtain ⟨e, he⟩ := exists_snakeRelations hb
    have hF := isFrobeniusTriple_of_snakeRelations he
    exact ⟨e, hF.symmetric_iff_isBicentralElement.1 hε, ⟨hF, hε⟩, hF.isInverseCopairing,
      hA.separable, fun e' he' => he'.frobenius.unique hF⟩
  refine ⟨part1, part2, fun ⟨⟨e, he⟩, hsep⟩ => part1 e he hsep, fun ⟨hA, hε, hb⟩ => ?_⟩
  obtain ⟨e, -, he, -, hsep, -⟩ := part2 hA hε hb
  exact ⟨⟨e, he⟩, hsep⟩

end Frobenius

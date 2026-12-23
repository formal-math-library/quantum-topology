import Canon.Bridge.Proofs.HigherCat.Completion.Transfer
import Canon.CobordismLow.Structured.Proofs.Continuous.Comparison
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.StructuredSymmetricMonoidal

/-!
# The category of bordisms with an `(X, ζ)`-structure

The tuples of bordisms with an `(X, ζ)`-structure, for a vector bundle `ζ` with inner product,
map by levelwise weak equivalences to a symmetric monoidal `n`-fold Segal space of continuous
bordisms. So a completion of a replacement of them exists, and every one is a symmetric monoidal
complete `n`-fold Segal space.

## Main results

* `HigherBord.exists_isCompletion_pBordStrGamma`
* `HigherBord.isSymmetricMonoidalComplete_of_isCompletion_pBordStrGamma`
-/

open CategoryTheory HigherCat HigherCat.Bridge Bundle

namespace HigherBord

variable {n : ℕ} {X : Type} [TopologicalSpace X] (E : X → Type)
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]

/-- A completion of a replacement of the bordisms with an `(X, ζ)`-structure exists. -/
theorem exists_isCompletion_pBordStrGamma :
    ∃ (P B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)
      (j : PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n ⟶ P) (i : P ⟶ B),
      (∀ m K, IsWeakEquivalence ((j.app m).app K)) ∧ ∀ m, IsCompletion (i.app m) :=
  exists_isCompletion_of_comparison (CobordismLow.strComparison E)
    (fun m K => (isWeakEquivalence_iff _).1 (CobordismLow.isWeakEquivalence_strRestrict m K))
    (Canon.isSymmetricMonoidalNFoldSegalSpace_fieldStructure _)

/-- Every completion of a replacement of the bordisms with an `(X, ζ)`-structure is a symmetric
monoidal complete `n`-fold Segal space. -/
theorem isSymmetricMonoidalComplete_of_isCompletion_pBordStrGamma
    {P B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    (j : PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n ⟶ P) (i : P ⟶ B)
    (hj : ∀ m K, IsWeakEquivalence ((j.app m).app K)) (hi : ∀ m, IsCompletion (i.app m)) :
    IsSymmetricMonoidalComplete B :=
  isSymmetricMonoidalComplete_of_isCompletion (CobordismLow.strComparison E)
    (fun m K => (isWeakEquivalence_iff _).1 (CobordismLow.isWeakEquivalence_strRestrict m K))
    (Canon.isSymmetricMonoidalNFoldSegalSpace_fieldStructure _) j i hj hi

end HigherBord

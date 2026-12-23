import Canon.Bordism.Higher.Completion.Proofs
import Canon.CobordismLow.Structured.Proofs.Continuous.Comparison
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.StructuredSymmetricMonoidal

/-!
# Completions of framed and of structured bordisms

Restriction to topological simplices compares the `Γ`-objects of smooth families of bordisms
with symmetric monoidal fold Segal spaces of continuous families by a weak equivalence at every
level. So a replacement with a completion at every value exists, and every such completion is a
symmetric monoidal complete fold Segal space. For bordisms with a structure the bundle carries
a continuous inner product here.

## Main results

* `CobordismLurie.Completion.exists_isCompletion_pBordFrGamma`
* `CobordismLurie.Completion.isSymmetricMonoidalComplete_of_isCompletion_pBordFrGamma`
* `CobordismLurie.Completion.exists_isCompletion_pBordStrGamma`
* `CobordismLurie.Completion.isSymmetricMonoidalComplete_of_isCompletion_pBordStrGamma`
-/

open CategoryTheory HigherCat HigherBord

namespace CobordismLurie.Completion

variable {n : ℕ}

/-- The framed bordisms have a levelwise weakly equivalent `Γ`-object with a completion at every
value. -/
theorem exists_isCompletion_pBordFrGamma :
    ∃ (P B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)
      (j : PBordFrGamma n n ⟶ P) (i : P ⟶ B),
      (∀ m K, IsWeakEquivalence ((j.app m).app K)) ∧ ∀ m, IsCompletion (i.app m) :=
  Bridge.exists_isCompletion_of_comparison (framedComparison n)
    (isWeakEquivalence_framedComparison_app n) (Canon.isSymmetricMonoidalNFoldSegalSpace_pBordFr n)

/-- A completion, value by value, of a replacement of the framed bordisms is a symmetric monoidal
complete `n`-fold Segal space. -/
theorem isSymmetricMonoidalComplete_of_isCompletion_pBordFrGamma
    {P B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    (j : PBordFrGamma n n ⟶ P) (i : P ⟶ B)
    (hj : ∀ m K, IsWeakEquivalence ((j.app m).app K)) (hi : ∀ m, IsCompletion (i.app m)) :
    IsSymmetricMonoidalComplete B :=
  Bridge.isSymmetricMonoidalComplete_of_isCompletion (framedComparison n)
    (isWeakEquivalence_framedComparison_app n) (Canon.isSymmetricMonoidalNFoldSegalSpace_pBordFr n)
    j i hj hi

variable {X : Type} [TopologicalSpace X]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]

/-- Bordisms with a structure in a bundle with inner product have a levelwise weakly equivalent
`Γ`-object with a completion at every value. -/
theorem exists_isCompletion_pBordStrGamma :
    ∃ (P B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)
      (j : PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n ⟶ P) (i : P ⟶ B),
      (∀ m K, IsWeakEquivalence ((j.app m).app K)) ∧ ∀ m, IsCompletion (i.app m) :=
  Bridge.exists_isCompletion_of_comparison (CobordismLow.strComparison E)
    (fun m K => CobordismLow.isWeakEquivalence_strToFieldBord (m, K))
    (Canon.isSymmetricMonoidalNFoldSegalSpace_fieldStructure _)

/-- A completion, value by value, of a replacement of bordisms with a structure in a bundle with
inner product is a symmetric monoidal complete `n`-fold Segal space. -/
theorem isSymmetricMonoidalComplete_of_isCompletion_pBordStrGamma
    {P B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    (j : PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n ⟶ P) (i : P ⟶ B)
    (hj : ∀ m K, IsWeakEquivalence ((j.app m).app K)) (hi : ∀ m, IsCompletion (i.app m)) :
    IsSymmetricMonoidalComplete B :=
  Bridge.isSymmetricMonoidalComplete_of_isCompletion (CobordismLow.strComparison E)
    (fun m K => CobordismLow.isWeakEquivalence_strToFieldBord (m, K))
    (Canon.isSymmetricMonoidalNFoldSegalSpace_fieldStructure _) j i hj hi

end CobordismLurie.Completion

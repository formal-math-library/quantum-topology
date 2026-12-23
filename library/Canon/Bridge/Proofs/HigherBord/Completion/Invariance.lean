import Canon.Bordism.Higher.BoundaryTheory
import Canon.Bordism.Higher.Completion.Proofs
import Canon.Bridge.Proofs.HigherBord.Completion.Structured
import Canon.Bridge.Proofs.HigherCat.Completion.FunctorCategory

/-!
# Completing the bordisms does not change the functor category

A completion of a replacement of the framed bordisms, or of the bordisms with an
`(X, ζ)`-structure, exists, is a symmetric monoidal complete n-fold Segal space, and restriction
along the map to it is a weak equivalence of functor categories at every multi-index.

## Main results

* `HigherBord.exists_completion_pBordFrGamma`, `HigherBord.completion_invariance_pBordFrGamma`
* `HigherBord.completion_invariance_pBordStrGamma`
-/

open CategoryTheory HigherCat Bundle

namespace HigherBord

variable {n : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}

/-- Restriction along a levelwise weak equivalence followed by completions is a weak equivalence
of functor categories at every multi-index. -/
theorem isWeakEquivalence_symmMonoidalFun_precomp
    {A P B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n} (j : A ⟶ P) (i : P ⟶ B)
    (hj : ∀ m K, IsWeakEquivalence ((j.app m).app K)) (hi : ∀ m, IsCompletion (i.app m))
    (hC : IsSymmetricMonoidalComplete C) (k : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((symmMonoidalFun.precomp (j ≫ i) C).app k) :=
  HigherCat.Bridge.isWeakEquivalence_precomp_whiskerRight_cell j i hj hi hC k.unop

/-- A completion of a replacement of the framed bordisms exists. -/
theorem exists_completion_pBordFrGamma (n : ℕ) :
    ∃ (P B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (j : PBordFrGamma n n ⟶ P) (i : P ⟶ B),
      (∀ m K, IsWeakEquivalence ((j.app m).app K)) ∧ ∀ m, IsCompletion (i.app m) :=
  let ⟨B, _, P, j, i, _, hj, hi⟩ :=
    (isSymmetricMonoidal_of_isCompletion_pBordGamma_proved n).2.2.2.2.1
  ⟨P, B, j, i, hj, hi⟩

/-- Every completion of a replacement of the framed bordisms is symmetric monoidal and complete
and gives the same functor categories into complete targets. -/
theorem completion_invariance_pBordFrGamma (hC : IsSymmetricMonoidalComplete C)
    {P B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n} (j : PBordFrGamma n n ⟶ P) (i : P ⟶ B)
    (hj : ∀ m K, IsWeakEquivalence ((j.app m).app K)) (hi : ∀ m, IsCompletion (i.app m)) :
    IsSymmetricMonoidalComplete B ∧
      ∀ k, IsWeakEquivalence ((symmMonoidalFun.precomp (j ≫ i) C).app k) :=
  ⟨(isSymmetricMonoidal_of_isCompletion_pBordGamma_proved n).2.2.2.2.2 B (j ≫ i)
      ⟨P, j, i, rfl, hj, hi⟩,
    isWeakEquivalence_symmMonoidalFun_precomp j i hj hi hC⟩

/-- Every completion of a replacement of the bordisms with an `(X, ζ)`-structure is symmetric
monoidal and complete and gives the same functor categories into complete targets. -/
theorem completion_invariance_pBordStrGamma (hC : IsSymmetricMonoidalComplete C)
    {X : Type} [TopologicalSpace X] (E : X → Type) [∀ x, NormedAddCommGroup (E x)]
    [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]
    {P B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    (j : PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n ⟶ P) (i : P ⟶ B)
    (hj : ∀ m K, IsWeakEquivalence ((j.app m).app K)) (hi : ∀ m, IsCompletion (i.app m)) :
    IsSymmetricMonoidalComplete B ∧
      ∀ k, IsWeakEquivalence ((symmMonoidalFun.precomp (j ≫ i) C).app k) :=
  ⟨isSymmetricMonoidalComplete_of_isCompletion_pBordStrGamma E j i hj hi,
    isWeakEquivalence_symmMonoidalFun_precomp j i hj hi hC⟩

end HigherBord

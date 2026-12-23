import Canon.CobordismLurie.Completion.Statements
import Canon.CobordismLurie.Completion.Proofs.Existence
import Canon.CobordismLurie.Completion.Proofs.Metric
import Canon.CobordismLurie.Completion.Proofs.Precomp
import Canon.CobordismLurie.Completion.Proofs.Transport

/-!
# Proofs: completing the bordisms does not change the functor category

Completions of the bordisms exist and are symmetric monoidal because the bordisms have a
comparison with continuous families, which form a symmetric monoidal fold Segal space; and
completions are stably local, so functors into complete targets do not see them.

## Main results

* `CobordismLurie.completion_functor_category_proved`
-/

namespace CobordismLurie

open CategoryTheory Bundle HigherCat HigherBord

-- The instance that the statement elaborates to; other imports would pick an equal one.
attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

namespace Completion

variable {n : ℕ}

/-- For a `Γ`-object `A` of which completions exist and are all symmetric monoidal and complete,
the completions exist in the sense of `IsCompletionOfGamma`, and restriction along each is a weak
equivalence at every level. -/
theorem clauses_of_completions {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    (hex : ∃ (P B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (j : A ⟶ P) (i : P ⟶ B),
      (∀ m K, IsWeakEquivalence ((j.app m).app K)) ∧ ∀ m, IsCompletion (i.app m))
    (hsm : ∀ (P B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (j : A ⟶ P) (i : P ⟶ B),
      (∀ m K, IsWeakEquivalence ((j.app m).app K)) → (∀ m, IsCompletion (i.app m)) →
        IsSymmetricMonoidalComplete B) :
    (∃ (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (k : A ⟶ B), IsCompletionOfGamma k) ∧
      ∀ (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (k : A ⟶ B), IsCompletionOfGamma k →
        IsSymmetricMonoidalComplete B ∧
          ∀ C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n, IsSymmetricMonoidalComplete C →
            ∀ K, IsWeakEquivalence ((funPrecomp k C).app K) := by
  obtain ⟨P₀, B₀, j₀, i₀, hj₀, hi₀⟩ := hex
  refine ⟨⟨B₀, j₀ ≫ i₀, P₀, j₀, i₀, rfl, hj₀, hi₀⟩, ?_⟩
  rintro B k ⟨P, j, i, hk, hj, hi⟩
  exact ⟨hsm P B j i hj hi, fun C hC K =>
    isWeakEquivalence_symmMonoidalFun_precomp_app j i hk hj hi hC K⟩

end Completion

/-- **Completing the bordisms does not change the functor category.**

Route: Lurie, Definition 2.2.10 and Remark 2.1.40: completions exist and have the universal
property (`Completion.exists_isCompletion_pBordFrGamma`,
`Completion.exists_isCompletion_pBordStrGamma`,
`Completion.isWeakEquivalence_symmMonoidalFun_precomp_app`).  Calaque and Scheimbauer,
Propositions 5.19, 7.2 and section 9: the symmetric monoidal structure
(`Completion.isSymmetricMonoidalComplete_of_isCompletion_pBordFrGamma`,
`Completion.isSymmetricMonoidalComplete_of_isCompletion_pBordStrGamma`).  Departures: the Segal
conditions are proved for continuous families, which the smooth ones model, and for structures
with an inner product; a bundle over a CW complex has one
(`Completion.nonempty_continuousRiemannianMetric_of_cwComplex`), which changes nothing in the
bordisms (`Completion.pBordStrGamma_of_riemannian`). -/
theorem completion_functor_category_proved (n : ℕ) (_hn : 1 ≤ n) :
    ((∃ (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (k : PBordFrGamma n n ⟶ B),
        IsCompletionOfGamma k) ∧
      ∀ (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (k : PBordFrGamma n n ⟶ B),
        IsCompletionOfGamma k →
          IsSymmetricMonoidalComplete B ∧
            ∀ C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n, IsSymmetricMonoidalComplete C →
              ∀ K, IsWeakEquivalence ((funPrecomp k C).app K)) ∧
    ∀ (X : Type) [TopologicalSpace X] [T2Space X] [Topology.CWComplex (Set.univ : Set X)]
      (E : X → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
      [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
      [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E],
      (∃ (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)
          (k : PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n ⟶ B), IsCompletionOfGamma k) ∧
        ∀ (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)
          (k : PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n ⟶ B), IsCompletionOfGamma k →
            IsSymmetricMonoidalComplete B ∧
              ∀ C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n, IsSymmetricMonoidalComplete C →
                ∀ K, IsWeakEquivalence ((funPrecomp k C).app K) := by
  refine ⟨Completion.clauses_of_completions Completion.exists_isCompletion_pBordFrGamma
    fun _ _ j i hj hi =>
      Completion.isSymmetricMonoidalComplete_of_isCompletion_pBordFrGamma j i hj hi,
    fun X _ _ _ E _ _ _ _ _ _ => ?_⟩
  obtain ⟨G⟩ := Completion.nonempty_continuousRiemannianMetric_of_cwComplex (n := n) (E := E)
  refine Completion.pBordStrGamma_of_riemannian n
    (Q := fun A => (∃ (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (k : A ⟶ B),
        IsCompletionOfGamma k) ∧
      ∀ (B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (k : A ⟶ B), IsCompletionOfGamma k →
        IsSymmetricMonoidalComplete B ∧
          ∀ C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n, IsSymmetricMonoidalComplete C →
            ∀ K, IsWeakEquivalence ((funPrecomp k C).app K)) (fun E' _ _ _ _ _ _ => ?_) G
  exact Completion.clauses_of_completions Completion.exists_isCompletion_pBordStrGamma
    fun _ _ j i hj hi =>
      Completion.isSymmetricMonoidalComplete_of_isCompletion_pBordStrGamma j i hj hi

end CobordismLurie

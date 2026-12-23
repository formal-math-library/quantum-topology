import Canon.CobordismLow.Structured.Proofs.Continuous.Comparison
import Canon.CobordismLurie.Completion.Proofs.Universe
import Canon.CobordismLurie.FibrewiseBounded.Proofs
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.StructuredSymmetricMonoidal

/-!
# Replacements of the fibrewise bounded bordisms with a structure

The fibrewise bounded `(X, E)`-bordisms receive a levelwise weak equivalence from the bounded
ones, whose levelwise Kan replacements are symmetric monoidal.  So they have a symmetric monoidal
replacement with Kan levels, to which completion applies, in every universe.

## Main results

* `CobordismLurie.LiftedTangential.exists_replacement_pBordStrFibGamma`
* `CobordismLurie.LiftedTangential.exists_completion_pBordStrFibGamma`
-/

universe w

open CategoryTheory Simplicial Opposite HigherCat HigherBord

namespace CobordismLurie.LiftedTangential

variable {n : ℕ} {X : Type} [TopologicalSpace X]
  (E : X → Type) [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]

/-- The fibrewise bounded `(X, E)`-bordisms have a levelwise weakly equivalent `Γ`-object which
is symmetric monoidal and has Kan complexes as levels. -/
theorem exists_replacement_pBordStrFibGamma :
    ∃ (P : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)
      (j : PBordStrFibGamma (EuclideanSpace ℝ (Fin n)) E n n ⟶ P),
      IsSymmetricMonoidal P ∧ (∀ m K, SSet.KanComplex ((P.obj m).obj K)) ∧
        ∀ m K, IsWeakEquivalence ((j.app m).app K) := by
  let P : SegalGamma ⥤ NUpleSimplicialSpace.{0} n :=
    PBordStrFibGamma (EuclideanSpace ℝ (Fin n)) E n n ⋙
      (Functor.whiskeringRight _ _ _).obj kanReplacement
  let j : PBordStrFibGamma (EuclideanSpace ℝ (Fin n)) E n n ⟶ P :=
    Functor.whiskerLeft (PBordStrFibGamma (EuclideanSpace ℝ (Fin n)) E n n)
      ((Functor.whiskeringRight (Fin n → SimplexCategory)ᵒᵖ _ _).map kanReplacementUnit.{0})
  have hj : ∀ m K, IsWeakEquivalence ((j.app m).app K) := fun _ _ =>
    isWeakEquivalence_kanReplacementUnit_app _
  have kP : ∀ m K, SSet.KanComplex ((P.obj m).obj K) := fun _ _ =>
    kanComplex_kanReplacement_obj _
  exact ⟨P, j, Bridge.isSymmetricMonoidal_of_comparison (CobordismLow.strComparison E)
    (fun m K => CobordismLow.isWeakEquivalence_strToFieldBord (m, K))
    (Canon.isSymmetricMonoidalNFoldSegalSpace_fieldStructure _)
    (fun p => Canon.kanComplex_fieldStructure _ p)
    (PBordStrGamma.toFib (EuclideanSpace ℝ (Fin n)) E n n ≫ j)
    (fun m K => ((isWeakEquivalence_toFib_proved n).1 X E m K).2.2.comp (hj m K)) kP, kP, hj⟩

/-- The lifted fibrewise bounded `(X, E)`-bordisms have a completion, which is a symmetric
monoidal complete `n`-fold Segal space, in every universe. -/
theorem exists_completion_pBordStrFibGamma :
    ∃ (B : SegalGamma ⥤ NUpleSimplicialSpace.{w} n)
      (k : liftGamma.{w} (PBordStrFibGamma (EuclideanSpace ℝ (Fin n)) E n n) ⟶ B),
      IsCompletionOfGamma k ∧ IsSymmetricMonoidalComplete B := by
  obtain ⟨P, j, hP, kP, hj⟩ := exists_replacement_pBordStrFibGamma (n := n) E
  obtain ⟨B, k, hk⟩ := Completion.exists_isCompletionOfGamma_liftGamma j hj hP kP
  exact ⟨B, k, hk,
    Completion.isSymmetricMonoidalComplete_of_isCompletionOfGamma_liftGamma j hj hP kP hk⟩

end CobordismLurie.LiftedTangential

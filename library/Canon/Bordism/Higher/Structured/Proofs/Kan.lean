import Canon.Bridge.Proofs.HigherCat.Completion.Replacement
import Canon.CobordismLurie.Completion.Proofs.Metric
import Canon.CobordismLurie.LiftedTangential.Proofs.Bordisms

/-!
# Kan complexes in place of the spaces of structured bordisms

The order of the intervals is a closed condition on smooth families, and so a level of the
`Γ`-object of structured bordisms with at least two intervals in some direction is no Kan complex.
With weakly equivalent Kan complexes in place of its levels the `Γ`-object is a symmetric monoidal
`n`-fold Segal space, whichever are taken.

## Main results

* `HigherBord.PBordStrGamma.isSymmetricMonoidal_of_isWeakEquivalence`
* `HigherBord.PBordStrGamma.isSymmetricMonoidal_of_cwComplex`
-/

open CategoryTheory Bundle HigherCat

namespace HigherBord.PBordStrGamma

variable {n : ℕ} {X : Type} [TopologicalSpace X]

/-- A `Γ`-object whose levels are Kan complexes and that receives a levelwise weak equivalence from
the bordisms with the structure of a bundle with an inner product is symmetric monoidal. -/
theorem isSymmetricMonoidal_of_isWeakEquivalence {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
    [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]
    {P : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    (j : PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n ⟶ P)
    (hj : ∀ m K, IsWeakEquivalence ((j.app m).app K))
    (hP : ∀ m K, SSet.KanComplex ((P.obj m).obj K)) : IsSymmetricMonoidal P := by
  obtain ⟨R, i, hR, kR, hi⟩ :=
    CobordismLurie.LiftedTangential.exists_replacement_pBordStrFibGamma (n := n) E
  exact (isSymmetricMonoidal_iff_of_common_source j
    (CobordismLurie.PBordStrGamma.toFib (EuclideanSpace ℝ (Fin n)) E n n ≫ i) hj
    (fun m K => ((CobordismLurie.isWeakEquivalence_toFib_proved n).1 X E m K).2.2.comp (hi m K))
    hP kR).2 hR

/-- The same for a bundle on a CW complex, which need not be given with an inner product. -/
theorem isSymmetricMonoidal_of_cwComplex [T2Space X] [Topology.CWComplex (Set.univ : Set X)]
    {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
    {P : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    (j : PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n ⟶ P)
    (hj : ∀ m K, IsWeakEquivalence ((j.app m).app K))
    (hP : ∀ m K, SSet.KanComplex ((P.obj m).obj K)) : IsSymmetricMonoidal P := by
  obtain ⟨G⟩ := CobordismLurie.Completion.nonempty_continuousRiemannianMetric_of_cwComplex
    (n := n) (E := E)
  exact CobordismLurie.Completion.pBordStrGamma_of_riemannian n
    (Q := fun A => ∀ j : A ⟶ P, (∀ m K, IsWeakEquivalence ((j.app m).app K)) →
      IsSymmetricMonoidal P)
    (fun E' _ _ _ _ _ _ j hj => isSymmetricMonoidal_of_isWeakEquivalence j hj hP) G j hj

end HigherBord.PBordStrGamma

import Canon.Bordism.Higher.CobordismHypothesis.Proofs
import Canon.CobordismLow.Structured.Proofs
import Canon.CobordismLurie.Completion.Proofs.Metric
import Canon.CobordismLurie.Completion.Proofs.Transport
import Canon.CobordismLurie.FunctorCategory.Statements
import Canon.Lemmas.CobordismLurie.FunctorCategory.EssentiallyConstant
import Canon.Lemmas.HigherCat.CoherentFibration

/-!
# The functor category out of the bordisms is a complete Segal space: proof

Both functor categories are essentially constant by the cobordism hypothesis, and their levels are
Kan complexes because those of the target are.  So they are complete n-fold Segal spaces in which
every morphism is connected to an identity by a path.

## Main results

* `CobordismLurie.symmMonoidalFun_bordism_isCompleteNFoldSegal_proved`: the theorem.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord

namespace CobordismLurie

-- The instance that the statement elaborates to; other imports would pick an equal one.
attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

/-- An essentially constant functor category into a symmetric monoidal complete n-fold Segal space
is a complete n-fold Segal space all of whose morphisms are invertible. -/
theorem isCompleteNFoldSegal_symmMonoidalFun_of_isEssentiallyConstant {n : ℕ}
    {A C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n} (hC : IsSymmetricMonoidalComplete C)
    (h : IsEssentiallyConstant (symmMonoidalFun A C)) :
    IsCompleteNFoldSegal (symmMonoidalFun A C) ∧ IsEssentiallyConstant (symmMonoidalFun A C) ∧
      HasInvertibleMorphisms (symmMonoidalFun A C) :=
  have hK : ∀ k, SSet.KanComplex ((symmMonoidalFun A C).obj k) := fun _ =>
    coherentNat.kanComplex_of_kanComplex fun d => (hC.2 d.1).2.1 d.2.unop
  ⟨isCompleteNFoldSegal_of_isEssentiallyConstant h hK, h,
    fun j _ _ f => isInvertible_cellLine_of_isEssentiallyConstant h hK j f⟩

/-- **The functor category out of the bordisms is a complete Segal space.**

Route: for framed bordisms that the functors form an ∞-groupoid, assertion (a) of Remark 2.4.7, is
the first clause of `HigherBord.cobordism_hypothesis_framed_proved`, a departure from the proof
sketched in the remark by duals of bordisms; for `(X, ζ)`-bordisms it is
`CobordismLow.framed_implies_structured_cobordism_hypothesis_proved`, after choosing an inner
product on `ζ` by `Completion.nonempty_continuousRiemannianMetric_of_cwComplex`
(`Completion.pBordStrGamma_of_riemannian`).  The levels are Kan complexes by
`HigherCat.coherentNat.kanComplex_of_kanComplex`; with essential constancy this gives completeness
(`isCompleteNFoldSegal_of_isEssentiallyConstant`) and inverses
(`isInvertible_cellLine_of_isEssentiallyConstant`). -/
theorem symmMonoidalFun_bordism_isCompleteNFoldSegal_proved (n : ℕ) (hn : 1 ≤ n) :
    (∀ C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n, IsSymmetricMonoidalComplete C →
      IsCompleteNFoldSegal (symmMonoidalFun (PBordFrGamma n n) C) ∧
        IsEssentiallyConstant (symmMonoidalFun (PBordFrGamma n n) C) ∧
        HasInvertibleMorphisms (symmMonoidalFun (PBordFrGamma n n) C)) ∧
    ∀ C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n, IsSymmetricMonoidalComplete C → HasDuals C →
      ∀ {X : Type} [TopologicalSpace X] [T2Space X] [Topology.CWComplex (Set.univ : Set X)]
        (E : X → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
        [∀ x, TopologicalSpace (E x)]
        [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
        [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E],
        IsCompleteNFoldSegal
            (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) C) ∧
          IsEssentiallyConstant
            (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) C) ∧
          HasInvertibleMorphisms
            (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) C) := by
  refine ⟨fun C hC => isCompleteNFoldSegal_symmMonoidalFun_of_isEssentiallyConstant hC
    ((cobordism_hypothesis_framed_proved n C hC).1 hn).1, fun C hC hd {X} => ?_⟩
  intro _ _ _ E _ _ _ _ _ _
  obtain ⟨G⟩ := Completion.nonempty_continuousRiemannianMetric_of_cwComplex (n := n) (E := E)
  refine isCompleteNFoldSegal_symmMonoidalFun_of_isEssentiallyConstant hC
    (Completion.pBordStrGamma_of_riemannian n
      (Q := fun A => IsEssentiallyConstant (symmMonoidalFun A C)) ?_ G)
  intro E' _ _ _ _ _ _
  exact (CobordismLow.framed_implies_structured_cobordism_hypothesis_proved n
    (fun D hD hd => (cobordism_hypothesis_framed_proved n D hD).2 hd) C hC hd E').1

end CobordismLurie

import Canon.CobordismLurie.Completion.Proofs.Functors
import Canon.CobordismLurie.LiftedTangential
import Canon.CobordismLurie.LiftedTangential.Proofs.ToFib

/-!
# Restriction along a completion and along the frames

With duals, restriction of the functors out of a completion of the lifted fibrewise bounded
`(X, E)`-bordisms along the frames is a weak equivalence onto the equivariant maps from the
frames to the theories on lifted fibrewise bounded framed bordisms.

## Main results

* `CobordismLurie.LiftedTangential.isWeakEquivalence_liftedEvalFramesAlong`
-/

universe w

open CategoryTheory Simplicial Opposite HigherCat HigherBord

noncomputable section

namespace CobordismLurie.LiftedTangential

variable {n : ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [Topology.CWComplex (Set.univ : Set X)] (E : X → Type) [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]
  {B C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n}
  {k : liftGamma.{w} (PBordStrFibGamma (EuclideanSpace ℝ (Fin n)) E n n) ⟶ B}

/-- With duals, restriction along a completion and along the frames is a weak equivalence. -/
theorem isWeakEquivalence_liftedEvalFramesAlong (hk : IsCompletionOfGamma k)
    (hC : IsSymmetricMonoidalComplete C) (hd : HasDuals C) :
    IsWeakEquivalence (liftedEvalFramesAlong n E k (Or.inl hk) C) :=
  (Completion.isWeakEquivalence_funPrecomp_app hk hC _).comp
    (isWeakEquivalence_curry_pair_fibFrame E hC hd (fun _ _ => rfl) _)

end CobordismLurie.LiftedTangential

end

import Canon.Bordism.Higher.CobordismHypothesis.Proofs
import Canon.CobordismLow.Structured.Proofs
import Canon.CobordismLurie.Tangential.Statements
import Canon.Lemmas.CobordismLurie.Tangential.FrameValue

/-!
# The cobordism hypothesis for manifolds over a space with a vector bundle: proof

The framed theorem gives the equivalence by restriction along frames; its value at a frame and
the point is computed directly.

## Main results

* `CobordismLurie.tangential_cobordism_hypothesis_proved`: the theorem.
-/

open CategoryTheory Simplicial HigherCat HigherBord

namespace CobordismLurie

-- The instances that the statements elaborate to; other imports would pick equal ones.
attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver RCLike.instContinuousStar

/-- **The cobordism hypothesis for `(X, ζ)`-manifolds, with its map.**

Route: Lurie derives 2.4.18 from 2.4.6 by taking homotopy colimits in the base to limits; this is
`CobordismLow.framed_implies_structured_cobordism_hypothesis_proved`, with the framed theorem
`HigherBord.cobordism_hypothesis_framed_proved`.  Departure: the colimit property of bordisms is
not taken from his Theorem 3.1.8 but proved by excision inside that lemma.  The value at a frame
and the framed point, his Remark 2.4.19, is `CobordismLurie.evalPoint_evalFrames_const`. -/
theorem tangential_cobordism_hypothesis_proved (n : ℕ) (hn : 1 ≤ n)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (hC : IsSymmetricMonoidalComplete C)
    (hd : HasDuals C)
    {X : Type} [TopologicalSpace X] [T2Space X] [Topology.CWComplex (Set.univ : Set X)]
    (E : X → Type) [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E] :
    IsEssentiallyConstant (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) C) ∧
      IsWeakEquivalence (PBordStrGamma.evalFrames n E C) ∧
      ∀ (x : X) (b : OrthonormalBasis (Fin n) ℝ (E x)) (k : SimplexCategoryᵒᵖ)
        (T : (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) C).core.obj k),
        (PBordFrGamma.evalPoint n C).app k
            (((PBordStrGamma.evalFrames n E C).app k T).1.app k (𝟙 k)
              (ContinuousMap.const _ (Bundle.TotalSpace.mk x b :
                (Bundle.orthonormalFrameBundle n E).TotalSpace))) =
          (PBordStrGamma.evalPoint x b C).app k T :=
  have h := CobordismLow.framed_implies_structured_cobordism_hypothesis_proved n
    (fun D hD hd => (cobordism_hypothesis_framed_proved n D hD).2 hd) C hC hd E
  ⟨h.1, h.2, fun x b k T => evalPoint_evalFrames_const C (Bundle.TotalSpace.mk x b) k T⟩

end CobordismLurie

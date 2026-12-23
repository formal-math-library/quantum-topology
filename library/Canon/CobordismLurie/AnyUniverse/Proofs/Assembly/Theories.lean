import Canon.Bordism.Higher.StructureGroup.Proofs
import Canon.CobordismLow.Structured.Proofs
import Canon.CobordismLurie.AnyUniverse.Proofs.Assembly.FramedTheories
import Canon.CobordismLurie.AnyUniverse.Proofs.FixedPoints
import Canon.CobordismLurie.AnyUniverse.Proofs.Lift

/-!
# Lifted structured theories with values in a target of any size

What the cobordism hypothesis says of structured theories with values in small targets holds for
the lifted bordisms and targets of any universe, as for framed theories: it is decided on small
pieces of the target, which are lifts of small targets.

## Main results

* `CobordismLurie.AnyUniverse.isEssentiallyConstant_liftedStructuredTheories`
* `CobordismLurie.AnyUniverse.isWeakEquivalence_liftedEvalFrames`
-/

universe w

open CategoryTheory Simplicial HigherCat HigherBord

noncomputable section

namespace CobordismLurie.AnyUniverse

variable {n : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n}
  {X : Type} [TopologicalSpace X] [T2Space X] [Topology.CWComplex (Set.univ : Set X)]
  (E : X → Type) [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]

/-- With duals, the lifted theories with an `(X, E)`-structure form an `∞`-groupoid. -/
theorem isEssentiallyConstant_liftedStructuredTheories (hC : IsSymmetricMonoidalComplete C)
    (hd : HasDuals C) :
    IsEssentiallyConstant (symmMonoidalFun
      (liftGamma.{w} (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n)) C) := by
  refine isEssentiallyConstant_of_subDiagrams (isSmallDiagram_liftGamma _)
    (hasKanLevels_of_complete hC) fun T hT => ?_
  obtain ⟨Y, Z, e, hle, hKY, hZ, hdZ⟩ := exists_small_piece hC T hT
  exact ⟨Y, hle, hKY, isEssentiallyConstant_of_iso e.hom (isEssentiallyConstant_liftGamma
    (CobordismLow.framed_implies_structured_cobordism_hypothesis_proved n
      (fun D hD hdD => (cobordism_hypothesis_framed_proved n D hD).2 hdD) Z hZ (hdZ hd) E).1)⟩

/-- With duals, restriction of lifted structured theories along the frames is a weak
equivalence. -/
theorem isWeakEquivalence_liftedEvalFrames (hC : IsSymmetricMonoidalComplete C)
    (hd : HasDuals C) : IsWeakEquivalence (liftedEvalFrames n E C) := by
  refine isWeakEquivalence_curry_pair_of_subDiagrams (isSmallDiagram_liftGamma _)
    (isSmallDiagram_liftGamma _) ?_ ?_ (hasKanLevels_of_complete hC) (liftedFrame n E)
    (liftedFrame_map n E) (liftedFrame_app n E) _ fun T hT => ?_
  · exact fun m => inferInstanceAs (Small.{0} (ULift.{w} _))
  · exact fun c p => smulApp_liftSSet_injective
      (Bundle.orthonormalFrameBundle n E).isPrincipalBundle c p
  obtain ⟨Y, Z, e, hle, hKY, hZ, hdZ⟩ := exists_small_piece hC T hT
  exact ⟨Y, hle, hKY, isWeakEquivalence_curry_pair_of_iso e.hom (liftedFrame n E)
    (liftedFrame_map n E) (liftedFrame_app n E) _ (isWeakEquivalence_liftedEvalFrames_liftGamma E
      (CobordismLow.framed_implies_structured_cobordism_hypothesis_proved n
        (fun D hD hdD => (cobordism_hypothesis_framed_proved n D hD).2 hdD) Z hZ (hdZ hd) E).2)⟩

end CobordismLurie.AnyUniverse

end

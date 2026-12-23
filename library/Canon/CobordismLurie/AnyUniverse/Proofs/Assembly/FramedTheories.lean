import Canon.Bordism.Higher.CobordismHypothesis.Proofs
import Canon.CobordismLurie.AnyUniverse.Proofs.Assembly.FdPieces
import Canon.CobordismLurie.AnyUniverse.Proofs.Assembly.Transport

/-!
# Lifted framed theories with values in a target of any size

What the cobordism hypothesis says of framed theories with values in small targets holds for the
lifted framed bordisms and targets of any universe: it is decided on small pieces of the target,
which are lifts of small targets.

## Main results

* `CobordismLurie.AnyUniverse.isEssentiallyConstant_liftedFramedTheories`
* `CobordismLurie.AnyUniverse.exists_equivalence_liftedEvalPoint`
* `CobordismLurie.AnyUniverse.isWeakEquivalence_liftedEvalPoint`
-/

universe w

open CategoryTheory Simplicial HigherCat HigherBord

noncomputable section

namespace CobordismLurie.AnyUniverse

variable {n : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n}

/-- The lifted framed theories form an `∞`-groupoid. -/
theorem isEssentiallyConstant_liftedFramedTheories (hn : 1 ≤ n)
    (hC : IsSymmetricMonoidalComplete C) :
    IsEssentiallyConstant (symmMonoidalFun (liftGamma.{w} (PBordFrGamma n n)) C) := by
  refine isEssentiallyConstant_of_subDiagrams (isSmallDiagram_liftGamma _)
    (hasKanLevels_of_complete hC) fun T hT => ?_
  obtain ⟨Y, Z, e, hle, hKY, hZ, -⟩ := exists_small_piece hC T hT
  exact ⟨Y, hle, hKY, isEssentiallyConstant_of_iso e.hom
    (isEssentiallyConstant_liftGamma ((cobordism_hypothesis_framed_proved n Z hZ).1 hn).1)⟩

/-- Evaluation of lifted framed theories at the point is a weak equivalence onto the fully
dualizable objects. -/
theorem exists_equivalence_liftedEvalPoint (hn : 1 ≤ n) (hC : IsSymmetricMonoidalComplete C) :
    ∃ φ : (symmMonoidalFun (liftGamma.{w} (PBordFrGamma n n)) C).core ⟶
        (fullyDualizableCore C hC : SSet.{w}),
      φ ≫ (fullyDualizableCore C hC).ι = liftedEvalPoint n C ∧ IsWeakEquivalence φ := by
  refine exists_equivalence_fullyDualizableCore_of_small (PBordFrGamma.point n) hC
    (fun Z hZ => ((cobordism_hypothesis_framed_proved n Z hZ).1 hn).2) (fun T hT => ?_)
    (fun x hx => exists_fullyDualizable_piece hn hC hx)
  obtain ⟨Y, hle, hs, hr⟩ := exists_small_retractsCountable_gamma T hT
  exact ⟨Y, hle, hs, hr, hr.isSymmetricMonoidalComplete_curried hC⟩

/-- With duals, evaluation of lifted framed theories at the point is a weak equivalence. -/
theorem isWeakEquivalence_liftedEvalPoint (hC : IsSymmetricMonoidalComplete C) (hd : HasDuals C) :
    IsWeakEquivalence (liftedEvalPoint n C) := by
  refine isWeakEquivalence_evalObj_of_subDiagrams (isSmallDiagram_liftGamma _)
    (hasKanLevels_of_complete hC) _ fun T hT => ?_
  obtain ⟨Y, Z, e, hle, hKY, hZ, hdZ⟩ := exists_small_piece hC T hT
  exact ⟨Y, hle, hKY, isWeakEquivalence_evalObj_of_iso e.hom _
    (isWeakEquivalence_liftedEvalPoint_liftGamma
      ((cobordism_hypothesis_framed_proved n Z hZ).2 (hdZ hd)).2)⟩

end CobordismLurie.AnyUniverse

end

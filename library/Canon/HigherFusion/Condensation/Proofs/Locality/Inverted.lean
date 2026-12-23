import Canon.HigherFusion.Condensation.Proofs.Completion
import Canon.HigherFusion.Condensation.Proofs.Interface
import Canon.HigherFusion.Condensation.Proofs.Locality.ConstantAboveTests
import Canon.HigherFusion.Condensation.Proofs.Locality.MonadStep
import Canon.HigherFusion.Condensation.Proofs.Locality.SourceConstant
import Canon.HigherFusion.Condensation.Proofs.Locality.SuspensionStep

/-!
# Suspended monad inclusions are inverted by complete targets

Given the restriction equivalence at every level, restriction along an iterated suspension of the
inclusion of a walking condensation monad, multiplied by a higher category, is an equivalence into
every condensation complete target.

## Main results

* `HigherFusion.Condensation.isInvertedByComplete_of_isSuspendedMonadInclusion`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace

universe u

namespace HigherFusion.Condensation

variable {n : ℕ}

/-- The exponentials constant over the vertices of an injectively fibrant complete space are
families of uple Segal spaces over the first index. -/
theorem isFirstSegalFamily_vertexConstant {Z : NUpleSimplicialSpace.{u} (n + 1)}
    (hZ : Canon.IsInjectivelyFibrant Z)
    (hZc : Canon.MultiSimplicialSpace.IsCompleteNFoldSegalSpace Z)
    (A : NUpleSimplicialSpace.{u} n) : IsFirstSegalFamily (vertexConstant A (split Z)) where
  fibrant := isInjectivelyFibrant_vertexConstant A (hZ.comp_equivalence _)
  segal a := isNUpleSegalSpace_vertexConstant A hZ hZc a.unop
  complete a i k _ := isCompleteSegalSpace_direction_vertexConstant A hZ hZc a.unop i k
  lines v := isSegalSpace_firstLine_vertexConstant A hZ hZc v.unop
  vertex v := isWeakEquivalence_map_vertexConstant_zero A hZc v

/-- **The suspension step.** The suspension of an inverted map is inverted. -/
theorem IsInvertedByComplete.suspension_map {A B : NUpleSimplicialSpace.{u} n} {f : A ⟶ B}
    (hf : IsInvertedByComplete f) : IsInvertedByComplete (suspension.map f) := by
  intro P G hP hG cG
  let R : NUpleSimplicialSpace.{u} (n + 1) := Canon.InjectiveReplacement.obj G
  have kG : ∀ K, SSet.KanComplex (G.obj K) := fun K => hG.2.1 K.unop
  have hR : Canon.IsInjectivelyFibrant R := Canon.InjectiveReplacement.isInjectivelyFibrant kG
  have hRc := (canon_isCompleteNFoldSegalSpace_replacement hG).1
  have hv := isIso_vertexRestriction_vertexConstantMap (split R) f
  refine (isWeakEquivalence_precomp_split_iff (P ◁ suspension.map f) kG).1
    (isWeakEquivalence_precomp_whiskerLeft_suspension_map (hR.comp_equivalence _)
      ((splitFirstIndex n).obj P) f fun C hC => ?_)
  refine isWeakEquivalence_postcomp_of_suspension_tests (isFirstSegalFamily_vertexConstant hR hRc A)
    (isFirstSegalFamily_vertexConstant hR hRc B) _
    (Canon.IsWeakEquivalence.of_isIso
      (((vertexRestriction n).map (vertexConstantMap (split R) f)).app (op (zeroIndex n))))
    (fun C hC => isWeakEquivalence_postcomp_splitSuspension hf hG cG hC)
    fun i => ?_
  rcases hC with rfl | rfl
  · exact isConstantAbove_tensor_splitSuspension_unit hP.1 i
  · exact isConstantAbove_tensor_splitSuspension_emptyDiagram hP.1 i

/-- **Locality.** Given the restriction equivalence at every level, the iterated suspensions of
the inclusions of walking condensation monads are inverted by condensation complete targets. -/
theorem isInvertedByComplete_of_isSuspendedMonadInclusion {A B : NUpleSimplicialSpace.{u} n}
    {f : A ⟶ B} (hf : IsSuspendedMonadInclusion f)
    (hU : ∀ m, m < n → RestrictionEquivalence.{u} m) : IsInvertedByComplete f := by
  induction hf with
  | @monad m R i hi =>
    exact fun P G hP hG cG => isWeakEquivalence_precomp_whiskerLeft_monadι i P
      (fun j hW hT hD cD hj hc => hU m m.lt_succ_self _ _ _ j hW hT hD cD hj hc) hi hP hG cG
  | suspend _ ih => exact (ih fun m hm => hU m (Nat.lt_succ_of_lt hm)).suspension_map

end HigherFusion.Condensation

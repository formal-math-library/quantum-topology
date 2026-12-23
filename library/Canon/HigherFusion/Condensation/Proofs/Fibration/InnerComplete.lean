import Canon.HigherFusion.Condensation.Proofs.Fibration.InnerLines

/-!
# Right fibrations with complete fibres have complete inner lines

## Main results

* `HigherFusion.Condensation.IsRightFibration.isCompleteSegalSpace_direction_succ`: over a complete
  (n+1)-fold Segal base, a right fibration with complete fibres over the objects has complete lines
  in every direction after the first.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen

universe u

namespace HigherFusion.Condensation

open Canon

variable {n : ℕ}

/-- The lines of the values at a first index are lines of the space. -/
theorem isCompleteSegalSpace_direction_succ_iff {X : MultiSimplicialSpace.{u} (n + 1)}
    (hX : IsInjectivelyFibrant X) (i : Fin n) (k : MultiSimplex (n + 1)) :
    ((X.slice.obj (op (k 0))).direction i (Fin.tail k)).IsCompleteSegalSpace ↔
      (X.direction i.succ k).IsCompleteSegalSpace := by
  have e : (MultiSimplex.consFunctor (k 0)).obj (Fin.tail k) = k := Fin.cons_self_tail k
  have h : ((X.slice.obj (op (k 0))).direction i (Fin.tail k)).IsCompleteSegalSpace ↔
      (X.direction i.succ
        ((MultiSimplex.consFunctor (k 0)).obj (Fin.tail k))).IsCompleteSegalSpace :=
    ⟨fun h => h.of_levelwise (F := (MultiSimplicialSpace.sliceDirectionIso X _ i _).hom)
      (fun x => Canon.IsWeakEquivalence.of_isIso
        ((MultiSimplicialSpace.sliceDirectionIso X _ i _).hom.app x))
      fun _ => hX.kanComplex_obj _,
    fun h => h.of_levelwise (F := (MultiSimplicialSpace.sliceDirectionIso X _ i _).inv)
      (fun x => Canon.IsWeakEquivalence.of_isIso
        ((MultiSimplicialSpace.sliceDirectionIso X _ i _).inv.app x))
      fun _ => hX.kanComplex_obj _⟩
  rwa [e] at h

/-- Over a complete fold base, a right fibration with complete fibres has complete lines in the
directions after the first. -/
theorem IsRightFibration.isCompleteSegalSpace_direction_succ
    {B E : MultiSimplicialSpace.{u} (n + 1)} {p : E ⟶ B} (hB : IsInjectivelyFibrant B)
    (hBc : B.IsCompleteNFoldSegalSpace) (hp : IsRightFibration p)
    (hfib : ∀ z, ((pullback p (constSection z)).slice.obj (op ⦋0⦌)).IsCompleteNFoldSegalSpace)
    (i : Fin n) (k : MultiSimplex (n + 1)) :
    (E.direction i.succ k).IsCompleteSegalSpace := by
  refine (isCompleteSegalSpace_direction_succ_iff
    (hp.isInjectiveFibration.isInjectivelyFibrant hB) i k).1
    ((hp.slice_lines hB (fun j => hBc.isCompleteSegalSpace_direction hB j.succ)
      (fun _ hl => MultiSimplicialSpace.isWeakEquivalence_map_toZero hBc.toIsNFoldSegalSpace hl)
      (fun j z l hl => ?_) (k 0)).2 i _)
  have hP := (hp.isInjectiveFibration.of_isPullback
    (IsPullback.of_hasPullback p (constSection z))).isInjectivelyFibrant
      isInjectivelyFibrant_pointDiagram
  refine (isCompleteSegalSpace_direction_succ_iff hP j l).1 ?_
  rw [hl]
  exact (hfib z).isCompleteSegalSpace_direction
    (MultiSimplicialSpace.isInjectivelyFibrant_slice hP _) j _

end HigherFusion.Condensation

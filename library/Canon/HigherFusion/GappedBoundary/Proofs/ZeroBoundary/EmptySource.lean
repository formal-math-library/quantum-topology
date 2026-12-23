/-
The empty source of a surface times the half-interval.
-/
import Canon.HigherFusion.GappedBoundary.BoundaryTheory
import Canon.HigherFusion.GappedBoundary.Proofs.DualizablePart.Existence
import Canon.Lemmas.FurtherNotions.HalfIntervalProduct.FreeBoundary

/-!
# The empty source of a surface times the half-interval

## Main results

* `HigherFusion.exists_unitPush_source`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open HigherBord CobordismProgram
attribute [local instance] Canon.TopologicalSimplex.uniqueZero

noncomputable section

namespace HigherFusion

/-- **The source of a surface times the half-interval in the direction `2` is empty.** -/
theorem exists_unitPush_source
    {q : (((PBordFrGamma 2 2).obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 0)))) _⦋0⦌}
    {p : (((freeBoundaryBord 2).obj (1 : ℕ)).obj (op (loopIndex 3 (zeroIndex 0)))) _⦋0⦌}
    (hp : IsTimesHalfInterval 2 (Fin.last 2) q p.1.1.1 (p.1.1.2 0)) :
    ∃ e : (((freeBoundaryBord 2).obj (0 : ℕ)).obj (op (loopIndex 2 (zeroIndex 1)))) _⦋0⦌,
      SSet.π₀.mk ((((freeBoundaryBord 2).obj (1 : ℕ)).map (DualizablePart.topFace 0).op).app
          (op ⦋0⦌) p) =
        SSet.π₀.mk ((((freeBoundaryBord 2).map (SegalGamma.unitHom (1 : ℕ))).app
          (op (loopIndex 2 (zeroIndex 1)))).app (op ⦋0⦌) e) := by
  obtain ⟨-, -, -, c, hc₀, -, hmem⟩ := FurtherNotions.HalfInterval.toColoured_iff.1 hp
  let p' : (((freeBoundaryBord 2).obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 1)))) _⦋0⦌ :=
    (((freeBoundaryBord 2).obj (1 : ℕ)).map (DualizablePart.topFace 0).op).app (op ⦋0⦌) p
  refine ⟨(((freeBoundaryBord 2).map (SegalGamma.ofFun (m' := 0) ![0])).app
    (op (loopIndex 2 (zeroIndex 1)))).app (op ⦋0⦌) p', congrArg SSet.π₀.mk
      (Subtype.ext (Subtype.ext (Prod.ext rfl (funext fun j => ?_))))⟩
  refine Eq.trans (b := ∅) (Set.eq_empty_of_forall_notMem ?_)
    (Set.eq_empty_of_forall_notMem ?_).symm
  · rintro z ⟨hz, hbox⟩
    fin_cases j
    obtain ⟨h0, -, hx, -⟩ := (hmem z).1 hz
    have h2 : z.1.1.2.1 2 < (p.1.1.1 2).b 0 z.1.1.2.2 := (hbox 2).2
    rw [Subsingleton.elim z.1.1.2.2 (ExtSimplex.vertex 0)] at h2
    linarith
  · intro z hz
    obtain ⟨β, -⟩ := Set.mem_iUnion.1 hz
    exact Fin.elim0 β

end HigherFusion

end

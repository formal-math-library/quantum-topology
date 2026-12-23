import Canon.Lemmas.InfinityCat.CommutativeModules.InertLift
import Canon.Lemmas.InfinityCat.CommutativeModules.Over

/-!
# The algebra in its modules and inert maps

A commutative algebra `A`, as an algebra in the modules over `A`, carries inert maps of pointed
finite sets to coCartesian edges, without further conditions on the modules.

## Main results

* `ComplementaryLemmas.isCoCartesianEdge_regularAlgebra_of_isInertEdge`
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat

noncomputable section

namespace ComplementaryLemmas

/-- An algebra, as an algebra in its modules, carries inert maps to coCartesian edges. -/
theorem isCoCartesianEdge_regularAlgebra_of_isInertEdge {C : SSet.{u}} {q : C ⟶ NFin.{u}}
    [InnerFibration q] (A : (InfinityCat.operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌)
    {e : NFin.{u} _⦋1⦌} (he : NFin.IsInertEdge e) :
    IsCoCartesianEdge (commutativeModulesOver.proj q A) ((regularAlgebra q A).app _ e) := by
  have hp : (commutativeModulesOver.proj q A).app _ ((regularAlgebra q A).app _ e) = e :=
    Equiv.apply_symm_apply _ e
  refine IsCoCartesianEdge.of_isPullback (commutativeModulesOver.isPullback_proj q A)
    (commutativeModules.isCoCartesianEdge_proj_of_inert _ (hp.symm ▸ he) fun s _ ⟨T, hT⟩ => ?_)
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  change IsCoCartesianEdge q ((algebraSection q A).app _ (semiInertArrows.target.app _ s))
  rw [hT, show (algebraSection q A).app _ (NFin.{u}.σ 0 T) =
    C.σ 0 ((algebraSection q A).app _ T) from NatTrans.naturality_apply _ _ _]
  exact isCoCartesianEdge_of_isInvertibleEdge ‹_› (Edge.id _)
    ⟨(Edge.InvStruct.invStructId _).ofEq rfl⟩

end ComplementaryLemmas

end

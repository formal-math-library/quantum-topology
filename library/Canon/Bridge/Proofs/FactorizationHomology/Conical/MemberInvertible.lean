/-
An edge of families with one member is invertible when the edge of its member is.
-/
import Canon.AlgebraicTopology.FactorizationHomology.ConicalTensor
import Canon.Bridge.Proofs.Export.Higher.Cofinal
import Canon.Bridge.Proofs.HigherCat.Morita.PredicateSpace
import Canon.Bridge.Proofs.InfinityCat.RightFibrationConservative
import Canon.HomologyTheories.Proofs.Currying.Invertible
import Canon.Lemmas.InfinityCat.RightFibrationSpheres
import Canon.Lemmas.StratifiedFactorization.ManifoldProperty
import Canon.Lemmas.StratifiedFactorization.UnderlyingMember

/-!
# Invertible edges of `B`-manifolds

Forgetting structures is a right fibration, so reflects invertible edges, and a `B`-manifold is
determined by its member.  So an edge of the underlying ∞-category of families of `B`-manifolds is
invertible as soon as the embedding of its member is an invertible edge of singular manifolds.

## Main results

* `BManifold.isInvertibleEdge_underlying_of_member`
-/

open CategoryTheory Opposite Simplicial SSet Topology InfinityCat Topology.SnglrFam

noncomputable section

namespace BManifold

variable {B : CategoryOfBasics} {P : ∀ (X : Type) [TopologicalSpace X], Prop}
  [IsManifoldProperty P] [Quasicategory snglrNerve]

/-- An edge of the underlying ∞-category of families of `B`-manifolds whose member gives an
invertible edge of singular manifolds is invertible. -/
theorem isInvertibleEdge_underlying_of_member
    {x y : (fibre (familyProj (forgetOn B P)) (NFin.pt 1) : SSet.{1}) _⦋0⦌} (e : Edge x y)
    {a b : snglrNerve _⦋0⦌} {e' : Edge a b}
    (h : e'.edge = snglrMarkedNerve.member.app _ (markAt (isOverPt_base (forgetOn B P) e.edge.2) 0))
    (he' : IsInvertibleEdge e') : IsInvertibleEdge e := by
  have hp : IsRightFibration_o (forgetOn B P) :=
    (Export.isRightFibration_iff_o _).1 (forgetOn_isRightFibration B P)
  have : InnerFibration (forgetOn B P) := (forgetOn_isRightFibration B P).innerFibration
  have : Quasicategory (mfldOn B P) := quasicategory_of_innerFibration (forgetOn B P)
  have hm : IsInvertibleEdge ((e.map (theMember (forgetOn B P))).map (forgetOn B P)) :=
    isInvertibleEdge_of_edge_eq (h.trans (theMember_comp (forgetOn B P) e.edge).symm) he'
  have hmem : IsInvertibleEdge (e.map (theMember (forgetOn B P))) :=
    (isInvertibleEdge_iff_isEquivalenceEdge _).2
      (hp.isEquivalenceEdge_of_map _ ((isInvertibleEdge_iff_isEquivalenceEdge _).1 hm))
  have : Mono (theMember (forgetOn B P)) := (NatTrans.mono_iff_mono_app _).2 fun d =>
    (mono_iff_injective _).2 (theMember_injective (forgetOn B P) d)
  exact HomologyTheories.isInvertibleEdge_of_map (theMember (forgetOn B P))
    (fun z _ => exists_theMember_eq (forgetOn B P) z) e hmem

end BManifold

end

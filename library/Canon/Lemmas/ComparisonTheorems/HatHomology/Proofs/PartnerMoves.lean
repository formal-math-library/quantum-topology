/-
Lemmas only: the relation of admissible diagrams that are partners can be traced through isotopies.
-/
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.DiffeoPartners
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.DualPartners
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.MarkedPartners
import Canon.Lemmas.FloerAnalysis.ISO.Reachable

/-!
# Admissible diagrams that are partners

Among admissible pointed diagrams with marks off their circles, partnership is symmetric and
transitive, holds along biholomorphisms and passes from the diagrams with the families interchanged.
So it can be traced through isotopies.

## Main definition

* `ComparisonTheorems.HatHomology.AreAdmissiblePartners P Q`: the relation.

## Main results

* `ComparisonTheorems.HatHomology.isMoveRelation_areAdmissiblePartners`: the four properties.

This file contains lemmas and one auxiliary predicate.
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.Isotopy
open FarFloer.Signs (toBasedDiagram)
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.HatHomology

/-- Both marked diagrams are admissible with their marks off the circles, and they are partners. -/
structure AreAdmissiblePartners (P Q : BP.MarkedDiagram) : Prop where
  /-- The first diagram is admissible. -/
  left_isAdmissible : P.1.IsAdmissible
  /-- The second diagram is admissible. -/
  right_isAdmissible : Q.1.IsAdmissible
  /-- The marks of the first diagram are off its circles. -/
  left_notMem : ∀ p ∈ P.2, p ∉ Manifold3.circleSet P.1.lower ∪ Manifold3.circleSet P.1.upper
  /-- The marks of the second diagram are off its circles. -/
  right_notMem : ∀ p ∈ Q.2, p ∉ Manifold3.circleSet Q.1.lower ∪ Manifold3.circleSet Q.1.upper
  /-- The diagrams are partners. -/
  arePartners : ArePartners P Q

/-- **Admissible partners** can be traced through isotopies. -/
theorem isMoveRelation_areAdmissiblePartners : IsMoveRelation AreAdmissiblePartners where
  symm h := ⟨h.2, h.1, h.4, h.3, h.5.symm⟩
  trans h h' := ⟨h.1, h'.2, h.3, h'.4, h.5.trans h'.5⟩
  biholomorphism {D D'} e hl hu hw {z z'} hez hD hz := by
    have hz₀ : ∀ p ∈ z, p ∉ Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper :=
      fun p hp h => h.elim (fun h => (mem_iUnion.1 h).elim fun i => (hz p hp i).1) fun h =>
        (mem_iUnion.1 h).elim fun i => (hz p hp i).2
    have hD' : D'.IsAdmissible := Transport.isAdmissible_map hl hu hw hD
    have he : D.IsPointedDiffeomorphism D' (Transport.realMap e) :=
      ⟨fun x _ => BP.det_mfderiv_pos_of_complex (e.contMDiff.mdifferentiable (by simp) x)
        (e.mfderivToContinuousLinearEquiv (by simp) x).injective, hl, hu, hw⟩
    have hmap : z.map (Transport.realMap e).toEquiv.toEmbedding = z' :=
      Finset.coe_injective ((Finset.coe_map _ _).trans hez)
    refine ⟨hD, hD', hz₀, fun p hp h => ?_,
      hasPartners_of_isPointedDiffeomorphism (P := ⟨toBasedDiagram D, z⟩)
        (Q := ⟨toBasedDiagram D', z'⟩) (Transport.realMap e) hD hD' he hmap hz₀⟩
    obtain ⟨q, hq, rfl⟩ := hez.ge hp
    rw [Transport.circleSet_eq_image hl, Transport.circleSet_eq_image hu, ← image_union,
      (show Function.Injective (⇑e) from e.injective).mem_set_image] at h
    exact hz₀ q hq h
  dual {D D' z z'} h := by
    have hD : D.IsAdmissible := Duality.isAdmissible_dual _ h.1
    have hD' : D'.IsAdmissible := Duality.isAdmissible_dual _ h.2
    have hz : ∀ p ∈ z, p ∉ Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper :=
      fun p hp h' => h.3 p hp h'.symm
    have hz' : ∀ p ∈ z', p ∉ Manifold3.circleSet D'.lower ∪ Manifold3.circleSet D'.upper :=
      fun p hp h' => h.4 p hp h'.symm
    exact ⟨hD, hD', hz, hz', hasPartners_of_dual hD hD' hz hz' h.5.1,
      hasPartners_of_dual hD' hD hz' hz h.5.2⟩

end ComparisonTheorems.HatHomology

end

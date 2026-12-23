import Canon.Bridge.Proofs.DerivedGeometry.AffineSheaves.Pushforward
import Canon.Bridge.Proofs.DerivedGeometry.VectRigid
import Canon.Lemmas.InfinityCat.Operators.DualisableTrivialFibration
import Canon.Lemmas.InfinityCat.Transport.Equivalence

/-!
# Compact sheaves on the point are dualisable

Evaluation at the ground ring is a symmetric monoidal trivial fibration from the sheaves on the
point to complexes, whose compact objects are dualisable.  So those of the sheaves are.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, I.1.9.

## Main results

* `DerivedGeometry.Prestack.isDualisable_qcoh_point`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k]

/-- **Compact sheaves on the point are dualisable.** -/
theorem isDualisable_qcoh_point {x : (QCoh (point k) : SSet.{u + 1}) _⦋0⦌}
    (hx : SSet.IsCardinalCompact.{u} Cardinal.aleph0.{u} x) :
    InfinityCat.IsDualisable (qcohProj (point k)) x := by
  have hqf := isCoCartesianFamily_moduleFamilyProj k
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have hg : IsStronglyInitial (groundPoint k) :=
    (isStronglyInitial_dgPoint_iff (point k) trivialFibrations_point (groundPoint k)).1
      (isStronglyInitial_groundSemifree k)
  have := hqf.1.1
  have : InnerFibration (modProj ((dgPoints.algebra (point k)).app _ (groundPoint k))) :=
    ⟨MorphismProperty.of_isPullback (P := innerFibrations) (isPullback_mod _)
      (mem_innerFibrations _)⟩
  have : Quasicategory (underlying (modProj ((dgPoints.algebra (point k)).app _
      (groundPoint k))) : SSet.{u + 1}) := quasicategory_fibre (modProj _) _
  obtain ⟨e, he, hei⟩ := exists_isEquivalence_of_isStronglyInitial hqf.1 (point k) hg
  obtain rfl : e = underlyingEvaluation (point k) (groundPoint k) :=
    (cancel_mono (underlying (modProj _)).ι).1 (hei.trans (Subcomplex.lift_ι _ _).symm)
  refine Operators.isDualisable_of_rlp (C := qcohMonoidal hqf (point k))
    (D := ⟨_, vectProj k, isSymmetricMonoidal_modProj (groundSemifree k)⟩)
    (F := evaluation (point k) (groundPoint k))
    (isSymMonFunctor_evaluation hqf (point k) (groundPoint k))
    (rlp_evaluation_of_isStronglyInitial hqf.1 (point k) hg)
    (vect_isDualisable_of_isCardinalCompact ?_)
  exact (he.isCardinalCompact_iff _ x).2 hx

end DerivedGeometry.Prestack

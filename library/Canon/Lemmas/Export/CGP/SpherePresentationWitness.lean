/-
Examples of surgery presentations of the 3-sphere and of their steps.
-/
import Canon.Export.CGP.SpherePresentation
import Canon.Lemmas.Export.CGP.SurgeryDataWitness
import Canon.Lemmas.Kirby.UnknotTrace

/-!
# Examples of surgery presentations of the 3-sphere

The empty link with the identity and the unknot of framing `-1` with the twist present the
3-sphere, and blowing down the unknot gives the empty presentation.  A step of isotopy keeps the
number of components and a unit-circle step changes it by one.

## Main results

* `Export.emptyPresentation`, `Export.unknotPresentation`: two presentations.
* `Export.isBlowDownStep_unknotPresentation`: one blow-down between them.
* `Export.SpherePresentation.IsIsotopyStep.components_eq`,
  `Export.SpherePresentation.IsUnitCircleStep.components_eq`: the numbers of components.
-/

open Metric Set
open scoped Manifold ContDiff

noncomputable section

namespace Export

open Knot.SphereTube Manifold3.UnknotSurgery

/-- The presentation of the 3-sphere by the empty link and the identity. -/
def emptyPresentation : SpherePresentation :=
  ⟨0, ⟨CGP.emptyLink, finZeroElim⟩, id, CGP.emptyTube, isSurgeryAlong_empty _⟩

/-- The presentation of the 3-sphere by the unknot of framing `-1` and the twist. -/
def unknotPresentation : SpherePresentation :=
  ⟨1, ⟨greatCircle, fun _ => -1⟩, unknotTwist, tube (-1), isSurgeryAlong_unknot_neg_one⟩

/-- The blow-down of the unknot of framing `-1` is the empty presentation. -/
theorem isBlowDownStep_unknotPresentation :
    unknotPresentation.IsBlowDownStep emptyPresentation := by
  refine ⟨(0 : Fin 1), ⟨finZeroElim, fun i => i.elim0⟩, Diffeomorph.refl _ _ _, ?_, Or.inr rfl,
    Manifold.Orientation.Preserves.id _, fun t => coe_greatCircle 0 t, fun i => i.elim0, ?_⟩
  · ext i
    exact ⟨fun ⟨j, _⟩ => j.elim0, fun h => absurd (Subsingleton.elim (α := Fin 1) i 0) h⟩
  · intro x hx y hy
    refine Subtype.ext (hy.trans ?_)
    change Kirby.fullTwist (-(-1 : ℤ)) x = _
    exact ((congrArg Subtype.val (unknotTwist_coe ⟨x, hx⟩)).trans
      (congrArg Subtype.val (Kirby.fullTwistSphere_eq_twistMap 1 ⟨x, hx⟩)).symm).symm

namespace SpherePresentation

/-- Every presentation is isotopic to itself. -/
theorem isIsotopyStep_refl (A : SpherePresentation) : A.IsIsotopyStep A :=
  ⟨fun _ => Diffeomorph.refl _ _ _, Equiv.refl _, contMDiff_snd, fun _ => rfl,
    fun _ => image_id _, fun _ => rfl, fun _ _ => rfl⟩

/-- An isotopy step keeps the number of components. -/
theorem IsIsotopyStep.components_eq {A B : SpherePresentation} (h : A.IsIsotopyStep B) :
    A.components = B.components := by
  obtain ⟨-, e, -⟩ := h
  exact (Fin.equiv_iff_eq.1 ⟨e⟩).symm

/-- A blow-down removes one component. -/
theorem IsBlowDownStep.components_eq {A B : SpherePresentation} (h : A.IsBlowDownStep B) :
    A.components = B.components + 1 := by
  obtain ⟨k, ι, -, hι, -⟩ := h
  have h1 : (range ι).ncard = B.components := by
    rw [Set.ncard_range_of_injective ι.injective, Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [hι, Set.ncard_compl, Set.ncard_singleton, Nat.card_eq_fintype_card, Fintype.card_fin] at h1
  have := k.pos
  omega

/-- A unit-circle step adds or removes one component. -/
theorem IsUnitCircleStep.components_eq {A B : SpherePresentation} (h : A.IsUnitCircleStep B) :
    A.components = B.components + 1 ∨ B.components = A.components + 1 :=
  h.imp IsBlowDownStep.components_eq IsBlowDownStep.components_eq

end SpherePresentation

end Export

end

/-
Commutators of pure braids are trivial as tangles modulo weight four.
-/
import Canon.Bridge.Proofs.Braid.Pure
import Canon.Bridge.Proofs.Clasper.SlabCommutator.DegreeCommute
import Canon.Bridge.Proofs.Clasper.SlabCommutator.BraidTangle
import Canon.Lemmas.Braid.Magnus.GradedLieEquiv

/-!
# Braid tangles of commutators

Without fixed lines every tangle is trivial modulo weight two, so any two tangles commute modulo
weight four.  So the tangle of a commutator of pure braids is congruent to the straight one
modulo weight four.

## Main results

* `FiniteTypeFoundations.Slots.isCongruent_four_braidTangle`.
-/

open Canon (SlabTangle BraidWord)
open Canon.SlabTangle

noncomputable section

namespace FiniteTypeFoundations.Slots

variable {m : ℕ}

/-- Every tangle without fixed lines is trivial modulo weight two. -/
theorem isCongruent_two (X : SlabTangle m 0) : IsCongruent (2 * 1) X (straight m 0) :=
  IsCongruent.succ_of_odd (a := 0) (isCongruent_one _ _)

/-- Classes modulo weight four commute. -/
theorem commute_classes_four (x y : Classes m 0 4) : Commute x y := by
  obtain ⟨X, rfl⟩ := cls_surjective 4 x
  obtain ⟨Y, rfl⟩ := cls_surjective 4 y
  show cls 4 X * cls 4 Y = cls 4 Y * cls 4 X
  rw [← cls_stackOn, ← cls_stackOn]
  exact cls_eq_iff.2 (isCongruent_stackOn_comm le_rfl le_rfl (isCongruent_two X)
    (isCongruent_two Y))

/-- **The tangle of a commutator of pure braids is trivial modulo weight four.** -/
theorem isCongruent_four_braidTangle {c : ↥(Braid.PureBraidGroup m)}
    (hc : c ∈ Braid.pureLCS m 1) {w : BraidWord m}
    (hwc : Bridge.Braid.groupEquiv m ↑c = Canon.BraidGroup.ofWord w)
    (hw : Canon.BraidGroup.toPerm (Canon.BraidGroup.ofWord w) = 1) :
    IsCongruent 4 (braidTangle w hw) (straight m 0) := by
  let f : ↥(Braid.PureBraidGroup m) →* Classes m 0 4 := (braidHom 4).comp
    (((Bridge.Braid.groupEquiv m).toMonoidHom.comp (Braid.PureBraidGroup m).subtype).codRestrict
      (Canon.BraidGroup.pureBraidGroup m) fun p =>
        Braid.map_groupEquiv_pureBraidGroup m ▸ Subgroup.mem_map_of_mem _ p.2)
  have hker : Braid.pureLCS m 1 ≤ f.ker := by
    rw [Braid.pureLCS, Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_zero,
      Subgroup.commutator_le]
    exact fun p _ q _ => by
      rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
      exact commute_classes_four _ _
  refine cls_eq_iff.1 (Eq.trans ?_ ((hker hc).trans (cls_straight 4).symm))
  rw [← braidHom_ofWord]
  exact congrArg _ (Subtype.ext hwc.symm)

end FiniteTypeFoundations.Slots

end

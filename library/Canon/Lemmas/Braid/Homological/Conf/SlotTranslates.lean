import Canon.Lemmas.Braid.Homological.Conf.SlotChart
import Canon.Lemmas.SingularHomology.ZeroSetPairing

/-!
# The translates of the chart of slots

The group `ℤ^κ`, written multiplicatively, acts on the cover by logarithms through the covering
transformations.  The translates of the sheet of slots are disjoint, and the union of the lifted
zero sets is the preimage of a closed set, so they are locally finite and the chart has a group
ring valued pairing.

## Main results

* `LogCover.instMulActionTotal`: the action.
* `Braid.SlotData.translatesLocallyFinite`: local finiteness.
-/

open Set Function Topology AlgebraicTopology UnorderedConfigurationSpace
open scoped Pointwise

namespace LogCover

variable {C : Type*} [TopologicalSpace C] {ι : Type*} {g : ι → C → ℂ}

/-- The covering transformations as an action of `ℤ^ι`, written multiplicatively. -/
noncomputable instance instMulActionTotal : MulAction (Multiplicative (ι → ℤ)) (Total g) where
  smul a x := deck a.toAdd x
  one_smul := deck_zero
  mul_smul _ _ x := deck_add _ _ x

omit [TopologicalSpace C] in
/-- The action is the translation of the logarithms. -/
theorem smul_eq_deck (a : Multiplicative (ι → ℤ)) (x : Total g) : a • x = deck a.toAdd x :=
  rfl

/-- The covering transformations are continuous. -/
instance instContinuousConstSMulTotal :
    ContinuousConstSMul (Multiplicative (ι → ℤ)) (Total g) :=
  ⟨fun a => continuous_deck a.toAdd⟩

end LogCover

namespace Braid.SlotData

variable {M : Type} [TopologicalSpace M] {n : ℕ} {κ : Type} [Finite κ]
  {g : κ → UnorderedConfigurationSpace (Fin n) M → ℂ} (D : SlotData g)

/-- The translates of the sheet are pairwise disjoint. -/
theorem disjoint_smul_nhd :
    Pairwise (Function.onFun Disjoint fun a : Multiplicative (κ → ℤ) => a • D.chart.nhd) := by
  intro a b hab
  rw [Function.onFun, disjoint_left]
  rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩ ⟨_, ⟨c', rfl⟩, he⟩
  change LogCover.deck b.toAdd (D.sheet c') = LogCover.deck a.toAdd (D.sheet c) at he
  obtain rfl : c' = c := Subtype.ext (congrArg LogCover.proj he)
  refine hab (Multiplicative.toAdd.injective (funext fun i => ?_))
  have h := congrArg (fun y => LogCover.log y i) he
  simp only [LogCover.log_deck, add_right_inj, mul_eq_mul_right_iff, Complex.two_pi_I_ne_zero,
    or_false, Int.cast_inj] at h
  exact h.symm

/-- The union of the translates of the lifted zero set is closed. -/
theorem isClosed_iUnion_smul_zeroSet :
    IsClosed (⋃ a : Multiplicative (κ → ℤ), a • D.chart.zeroSet) := by
  have h : IsClosed
      ((↑) '' (D.coordVec ⁻¹' {0}) : Set (UnorderedConfigurationSpace (Fin n) M)) := by
    rw [coordVec, image_zero_slotCoord]
    exact isClosed_slots D.isClosed_zero
  convert h.preimage (LogCover.continuous_proj (g := g)) using 1
  ext y
  simp only [mem_iUnion, mem_preimage]
  constructor
  · rintro ⟨a, _, ⟨⟨_, c, rfl⟩, h0, rfl⟩, rfl⟩
    exact ⟨c, h0, rfl⟩
  · rintro ⟨c, h0, hc⟩
    obtain ⟨a, ha⟩ := LogCover.exists_deck_eq (x := D.sheet c) (y := y) hc
    exact ⟨Multiplicative.ofAdd a, D.sheet c, ⟨⟨_, mem_range_self c⟩, h0, rfl⟩, ha⟩

/-- **The translates of the chart are locally finite.** -/
theorem translatesLocallyFinite :
    D.chart.TranslatesLocallyFinite (Multiplicative (κ → ℤ)) :=
  D.chart.translatesLocallyFinite_of_disjoint D.disjoint_smul_nhd D.isClosed_iUnion_smul_zeroSet

end Braid.SlotData

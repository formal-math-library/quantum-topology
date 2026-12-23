/-
The shift of a gap as a commutator of bijections of the line.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.GapShift
import Mathlib.Algebra.Group.Commutator

/-!
# The shift of a gap as a commutator

The shift of a gap is the commutator of two diffeomorphisms of an interval across the junction. If
both are extended to the line by the identity, the shift is their commutator everywhere.

## Main result

* `FieldTheoryResults.ConformalNets.GapShift.commutator_apply`
-/

open scoped commutatorElement

namespace FieldTheoryResults.ConformalNets

/-- **The shift of a gap** is the commutator of two bijections of the line that extend the two
diffeomorphisms of the gap by the identity. -/
theorem GapShift.commutator_apply (G : GapShift) {a b : Equiv.Perm ℝ}
    (ha : ∀ x : G.gap.carrier, a x = G.first x) (ha0 : ∀ x ∉ G.gap.carrier, a x = x)
    (hb : ∀ x : G.gap.carrier, b x = G.second x) (hb0 : ∀ x ∉ G.gap.carrier, b x = x) (x : ℝ) :
    ⁅a, b⁆ x = G.shift x := by
  rw [commutatorElement_def, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  by_cases hx : x ∈ G.gap.carrier
  · have ha' (y : G.gap.carrier) : a⁻¹ y = G.firstInv y := by
      rw [Equiv.Perm.inv_eq_iff_eq, ha]
      exact congrArg (fun f : G.gap.Emb G.gap => (f y : ℝ)) G.first_comp.symm
    have hb' (y : G.gap.carrier) : b⁻¹ y = G.secondInv y := by
      rw [Equiv.Perm.inv_eq_iff_eq, hb]
      exact congrArg (fun f : G.gap.Emb G.gap => (f y : ℝ)) G.second_comp.symm
    rw [hb' ⟨x, hx⟩, ha', hb, ha]
    exact G.commutator_eq ⟨x, hx⟩
  · rw [(Equiv.Perm.inv_eq_iff_eq).2 (hb0 x hx).symm, (Equiv.Perm.inv_eq_iff_eq).2 (ha0 x hx).symm,
      hb0 x hx, ha0 x hx, G.shift_fixed]
    by_contra! h
    exact hx ⟨by linarith [G.gap_lo, G.margin_pos], by linarith [G.gap_hi, G.margin_pos]⟩

end FieldTheoryResults.ConformalNets

/-
The admissible colourings of level three are the one-dimensional cocycles modulo two.
-/
import Canon.Lemmas.TuraevViro.Colouring
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic.IntervalCases

/-!
# Admissible colourings of level three

At the level `3` the colours are `0` and `1`, and a triple of them is admissible when its sum is
even.  So the admissible colourings of a triangulation are its one-dimensional cocycles with
coefficients in `ℤ/2`.  This is how Detcherry, Kalfagianni and Yang read the third Turaev–Viro
invariant off the homology of the manifold, in Theorem 2.9 of their work on the growth of the
invariants.

## Main results

* `Checks.TuraevViro.mem_admissibleColourings_three_iff`: the cocycle condition.
* `Checks.TuraevViro.card_admissibleColourings_three`: the number of colourings, a power of two.
-/

namespace Checks.TuraevViro

open _root_.TuraevViro

variable {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)

/-- The one-dimensional cocycles of a triangulation with coefficients in `ℤ/2`: the functions of
the edges whose values on the three sides of each triangle add up to zero. -/
def cocycles : Submodule (ZMod 2) (T.Edge → ZMod 2) where
  carrier := {z | ∀ (t : T.Tet) (a b d : Fin 4) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d),
    z (T.edge t ⟨{a, b}, Finset.card_pair hab⟩) + z (T.edge t ⟨{b, d}, Finset.card_pair hbd⟩) +
      z (T.edge t ⟨{a, d}, Finset.card_pair had⟩) = 0}
  add_mem' := fun {y z} hy hz t a b d hab had hbd => by
    have h := congrArg₂ (· + ·) (hy t a b d hab had hbd) (hz t a b d hab had hbd)
    simp only [add_zero] at h
    rw [← h]
    simp only [Pi.add_apply]
    ring
  zero_mem' := fun t a b d hab had hbd => by simp
  smul_mem' := fun r z hz t a b d hab had hbd => by
    have h := congrArg (r * ·) (hz t a b d hab had hbd)
    simp only [mul_zero] at h
    rw [← h]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

/-- A colouring is admissible at the level `3` if and only if its colours are `0` and `1` and it is
a cocycle modulo two. -/
theorem mem_admissibleColourings_three_iff (c : T.Edge → ℕ) :
    c ∈ T.admissibleColourings 3 ↔ (∀ e, c e < 2) ∧ (fun e => (c e : ZMod 2)) ∈ cocycles T := by
  classical
  have key : ∀ {i j k : ℕ}, i < 2 → j < 2 → k < 2 →
      (Admissible 3 i j k ↔ (i : ZMod 2) + k + j = 0) := by
    intro i j k hi hj hk
    interval_cases i <;> interval_cases j <;> interval_cases k <;> decide
  simp only [GluedTetrahedra.admissibleColourings, Finset.mem_filter, Fintype.mem_piFinset,
    Finset.mem_range]
  refine and_congr_right fun hc => ⟨fun h t a b d hab had hbd => ?_, fun h x => ?_⟩
  · obtain ⟨x, hx⟩ := T.exists_sideMultiset_eq c t a b d hab had hbd
    exact (key (hc _) (hc _) (hc _)).1
      ((admissible_congr (hx.trans (T.sideColours_multiset c (t, x)).symm)).2 (h (t, x)))
  · exact (key (hc _) (hc _) (hc _)).2 (h x.1 _ _ _ (succAbove_ne x.2 (by decide))
      (succAbove_ne x.2 (by decide)) (succAbove_ne x.2 (by decide)))

/-- The admissible colourings of level `3` are as many as the cocycles modulo two. -/
theorem card_admissibleColourings_three :
    (T.admissibleColourings 3).card = 2 ^ Module.finrank (ZMod 2) (cocycles T) := by
  have e : T.admissibleColourings 3 ≃ cocycles T :=
    { toFun c := ⟨fun e => (c.1 e : ZMod 2), ((mem_admissibleColourings_three_iff T c.1).1 c.2).2⟩
      invFun z := ⟨fun e => (z.1 e).val, (mem_admissibleColourings_three_iff T _).2
        ⟨fun e => ZMod.val_lt _, by simp⟩⟩
      left_inv c := Subtype.ext (funext fun e => ZMod.val_cast_of_lt
        (((mem_admissibleColourings_three_iff T c.1).1 c.2).1 e))
      right_inv z := Subtype.ext (funext fun e => ZMod.natCast_zmod_val (z.1 e)) }
  have : Fintype (cocycles T) := Fintype.ofEquiv _ e
  rw [← Fintype.card_coe, Fintype.card_congr e, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]

end Checks.TuraevViro

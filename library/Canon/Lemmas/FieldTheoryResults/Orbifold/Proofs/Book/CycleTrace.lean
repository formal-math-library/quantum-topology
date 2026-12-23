/-
Traces that follow the cycles of a permutation.
-/
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Functions on powers of a monoid that follow a permutation

Let a function `Ψ` on families in a monoid satisfy `Ψ (a * b) = Ψ (b * a ∘ σ)`, as the trace of
a closed braid with beads at its strands does.  Along a cycle of `σ` a bead may be slid to any
place, so at one place of the cycle it is cyclic, and an idempotent at one place spreads over the
whole cycle.

## Main results

* `FieldTheoryResults.Orbifold.twistedTrace_slide`: a bead slides.
* `FieldTheoryResults.Orbifold.twistedTrace_mulSingle_comm`: cyclicity at one place of a cycle.
* `FieldTheoryResults.Orbifold.twistedTrace_spread`: an idempotent spreads over its cycle.
-/

namespace FieldTheoryResults.Orbifold

variable {ι M V : Type*} [DecidableEq ι] [Monoid M] {σ : Equiv.Perm ι} {Ψ : (ι → M) → V}
  (hΨ : ∀ a b, Ψ (a * b) = Ψ (b * a ∘ σ))
include hΨ

/-- A bead moves to the place before. -/
theorem twistedTrace_step (s : ι) (a : M) (y : ι → M) :
    Ψ (Pi.mulSingle s a * y) = Ψ (y * Pi.mulSingle (σ.symm s) a) := by
  rw [hΨ]
  congr 2
  funext i
  simp only [Function.comp_apply, Pi.mulSingle_apply, Equiv.eq_symm_apply]

/-- A bead slides along the places at which it commutes with the others. -/
theorem twistedTrace_slide (s : ι) (a : M) (y : ι → M) :
    ∀ j : ℕ, (∀ i, 0 < i → i ≤ j → Commute a (y ((⇑σ.symm)^[i] s))) →
      Ψ (Pi.mulSingle s a * y) = Ψ (Pi.mulSingle ((⇑σ.symm)^[j] s) a * y)
  | 0, _ => rfl
  | j + 1, h => by
    rw [twistedTrace_slide s a y j fun i h₀ h₁ => h i h₀ (h₁.trans j.le_succ),
      twistedTrace_step hΨ, Function.iterate_succ_apply']
    congr 1
    refine (Commute.eq ?_).symm
    have hc := h (j + 1) j.succ_pos le_rfl
    rw [Function.iterate_succ_apply'] at hc
    refine Pi.commute_iff.2 fun i => ?_
    rw [Pi.mulSingle_apply]
    split
    · rename_i e
      exact e ▸ hc
    · exact Commute.one_left _

/-- **Cyclicity at one place of a cycle** of the permutation, beside beads that commute with
the moving one along the rest of the cycle. -/
theorem twistedTrace_mulSingle_comm (b : ι) {p : ℕ} (hp : 0 < p) (hb : (⇑σ.symm)^[p] b = b)
    (hmin : ∀ i, 0 < i → i < p → (⇑σ.symm)^[i] b ≠ b) (a c : M) (y : ι → M)
    (hy : ∀ i, Commute a (y ((⇑σ.symm)^[i] b))) :
    Ψ (Pi.mulSingle b (a * c) * y) = Ψ (Pi.mulSingle b (c * a) * y) := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have hy' : ∀ i, Commute (Pi.mulSingle ((⇑σ.symm)^[i] b) a) y := fun i =>
    Pi.commute_iff.2 fun l => by
      rw [Pi.mulSingle_apply]
      split
      · rename_i e
        exact e ▸ hy i
      · exact Commute.one_left _
  have hs := twistedTrace_slide hΨ b a (Pi.mulSingle b c * y) q fun i h₀ h₁ => by
    rw [Pi.mul_apply, Pi.mulSingle_eq_of_ne (hmin i h₀ (by omega)), one_mul]
    exact hy i
  rw [Pi.mulSingle_mul, mul_assoc, hs, twistedTrace_step hΨ,
    ← Function.iterate_succ_apply' ⇑σ.symm q b, hb, mul_assoc]
  have h0 : Commute (Pi.mulSingle b a) y := hy' 0
  rw [← h0.eq, ← mul_assoc, ← Pi.mulSingle_mul]

/-- **An idempotent spreads over its cycle**, beside beads that commute with it there. -/
theorem twistedTrace_spread [Fintype ι] (b : ι) (P : M) (hP : P * P = P) (y : ι → M)
    (hy : ∀ i, Commute P (y ((⇑σ.symm)^[i] b))) (j : ℕ) :
    Ψ (Pi.mulSingle b P * y) =
      Ψ ((fun l => if ∃ i ≤ j, (⇑σ.symm)^[i] b = l then P else 1) * y) := by
  induction j with
  | zero =>
    congr 2
    funext l
    simp [Pi.mulSingle_apply, eq_comm]
  | succ j ih =>
    let U : ι → M := fun l => if ∃ i ≤ j, (⇑σ.symm)^[i] b = l then P else 1
    have hU : Pi.mulSingle b P * U = U := by
      funext l
      by_cases e : l = b
      · subst e
        simp only [Pi.mul_apply, Pi.mulSingle_eq_same, U]
        rw [if_pos ⟨0, j.zero_le, rfl⟩, hP]
      · simp [e]
    rw [ih]
    change Ψ (U * y) = _
    rw [← hU, mul_assoc, twistedTrace_slide hΨ b P (U * y) (j + 1) fun i _ _ => by
      refine Commute.mul_right ?_ (hy i)
      simp only [U]
      split
      · exact Commute.refl _
      · exact Commute.one_right _, ← mul_assoc]
    congr 2
    funext l
    simp only [Pi.mul_apply, Pi.mulSingle_apply, U]
    have hsucc : ∀ l', (⇑σ.symm)^[j + 1] b = l' →
        ∃ i ≤ j + 1, (⇑σ.symm)^[i] b = l' := fun _ h => ⟨j + 1, le_rfl, h⟩
    by_cases e : (⇑σ.symm)^[j + 1] b = l
    · rw [if_pos e.symm, if_pos (hsucc l e)]
      split
      · exact hP
      · exact mul_one P
    · rw [if_neg (Ne.symm e), one_mul]
      refine if_congr ⟨fun ⟨i, hi, h⟩ => ⟨i, hi.trans j.le_succ, h⟩, fun ⟨i, hi, h⟩ =>
        ⟨i, ?_, h⟩⟩ rfl rfl
      by_contra hlt
      obtain rfl : i = j + 1 := by omega
      exact e h

end FieldTheoryResults.Orbifold

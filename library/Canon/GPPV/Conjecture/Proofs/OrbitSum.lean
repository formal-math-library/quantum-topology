/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.GPPV.Conjecture.Proofs.ConjectureProofs.Weights
import Mathlib.Algebra.BigOperators.Field

/-!
# The sum of the GPPV formula

The formula of Gukov, Pei, Putrov and Vafa is a sum over the orbits of the signs on a finite group
with a form in `ℚ/ℤ` and over the orbits of the conjugation on the spinᶜ structures.  For limits
that are the same at conjugate structures it is half the sum over all elements and all structures.

## Main results

* `ConjectureProofs.GPPV.exists_orbits_sum_eq`
-/

open Finset

noncomputable section

namespace ConjectureProofs.GPPV

/-- A form on a group with rational values which is biadditive modulo one, as a homomorphism. -/
def formHom {G : Type*} [AddCommGroup G] (lk : G → G → ℚ)
    (hl : ∀ x y z, (lk (x + y) z : AddCircle (1 : ℚ)) = lk x z + lk y z)
    (hr : ∀ x y z, (lk x (y + z) : AddCircle (1 : ℚ)) = lk x y + lk x z) :
    G →+ G →+ AddCircle (1 : ℚ) :=
  AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y => (lk x y : AddCircle (1 : ℚ))) (hr x))
    fun x y => AddMonoidHom.ext (hl x y)

variable {G E : Type*} [AddCommGroup G] [Fintype G] [Fintype E] {conj : E → E}

open Classical in
/-- **The sum over the orbits is half the sum over everything.**  Let `lk` be a form on the finite
group `G` with rational values that is biadditive modulo one, `ι` a bijection of `E` with `G` that
carries the involution `conj` to the sign, and `R` a function on `E` invariant under `conj`.  Then
the summands `w x e` of the formula with the limits `R e` are the same for all elements of an orbit,
the orbits have representatives, and for all representatives the sum of `w` is the one over all
elements of `G` and of `E`, divided by two. -/
theorem exists_orbits_sum_eq {lk : G → G → ℚ}
    (hl : ∀ x y z, (lk (x + y) z : AddCircle (1 : ℚ)) = lk x z + lk y z)
    (hr : ∀ x y z, (lk x (y + z) : AddCircle (1 : ℚ)) = lk x y + lk x z) {ι : E ≃ G}
    (hconj : ∀ e, conj (conj e) = e) (hι : ∀ e, ι (conj e) = -ι e) {R : E → ℂ}
    (hR : ∀ e, R (conj e) = R e) (k : ℕ) (N : ℂ) {w : G → E → ℂ}
    (hw : ∀ x e, w x e = Complex.exp (2 * Real.pi * Complex.I * k * (lk x x : ℂ)) *
      ((∑ y ∈ {x, -x}, Complex.exp (2 * Real.pi * Complex.I * (lk y (ι e) : ℂ))) / N) /
        (if e = conj e then 2 else 1) * R e) :
    (∀ x e, w (-x) e = w x e ∧ w x (conj e) = w x e) ∧
      (∃ (A : Finset G) (B : Finset E), (∀ x, ∃! y, y ∈ A ∧ (x = y ∨ x = -y)) ∧
        ∀ e, ∃! b, b ∈ B ∧ (e = b ∨ e = conj b)) ∧
      ∀ (A : Finset G) (B : Finset E), (∀ x, ∃! y, y ∈ A ∧ (x = y ∨ x = -y)) →
        (∀ e, ∃! b, b ∈ B ∧ (e = b ∨ e = conj b)) →
        ∑ x ∈ A, ∑ e ∈ B, w x e = (∑ e, (∑ x, Complex.exp
          (2 * Real.pi * Complex.I * ((k * lk x x + lk x (ι e) : ℚ) : ℂ))) * R e) / (2 * N) := by
  let b := formHom lk hl hr
  have hb : ∀ x y, b x y = (lk x y : AddCircle (1 : ℚ)) := fun x y => rfl
  -- twice the inverse of the order of a stabiliser
  let c : E → ℂ := fun e => if e = conj e then 1 else 2
  have hc : ∀ e, c (conj e) = c e := fun e => by simp only [c, hconj, eq_comm (a := e)]
  have hwv : ∀ x e, w x e = orbitWeight b k (ι e) x * (c e * R e / (2 * N)) := by
    intro x e
    have h : Complex.exp (2 * Real.pi * Complex.I * k * (lk x x : ℂ)) = circleExp (k • b x x) := by
      rw [hb, ← QuotientAddGroup.mk_nsmul, circleExp_coe, nsmul_eq_mul]
      push_cast
      ring_nf
    rw [hw, orbitWeight, h]
    simp only [hb, circleExp_coe, c]
    rcases eq_or_ne x (-x) with hx | hx
    · rw [if_pos hx, ← hx, Finset.pair_eq_singleton, Finset.sum_singleton]
      split_ifs <;> ring
    · rw [if_neg hx, Finset.sum_pair hx]
      split_ifs <;> ring
  refine ⟨fun x e => ⟨?_, ?_⟩, ⟨_, _, (exists_transversal fun x : G => neg_neg x).choose_spec,
    (exists_transversal hconj).choose_spec⟩, fun A B hA hB => ?_⟩
  · rw [hwv, hwv, orbitWeight_neg_left]
  · rw [hwv, hwv, hι, orbitWeight_neg_right, hc, hR]
  set f : E → ℂ := fun e => (∑ x, circleExp (k • b x x + b x (ι e))) * R e
  have hf : ∀ e, f (conj e) = f e := fun e => by
    simp only [f, ← sum_orbitWeight b k _ hA, hι, orbitWeight_neg_right, hR]
  have hfe : ∀ e, f e = (∑ x, Complex.exp
      (2 * Real.pi * Complex.I * ((k * lk x x + lk x (ι e) : ℚ) : ℂ))) * R e := fun e => by
    refine congrArg (· * R e) (sum_congr rfl fun x _ => ?_)
    rw [← circleExp_coe, hb, hb, QuotientAddGroup.mk_add, ← nsmul_eq_mul, QuotientAddGroup.mk_nsmul]
  calc ∑ x ∈ A, ∑ e ∈ B, w x e = ∑ e ∈ B, f e * c e / (2 * N) := by
        rw [sum_comm]
        refine sum_congr rfl fun e _ => ?_
        simp only [hwv, ← sum_mul, sum_orbitWeight b k _ hA, f]
        ring
    _ = (∑ e, f e) / (2 * N) := by
        rw [← sum_div, ← sum_transversal hB f]
        refine congrArg (· / _) (sum_congr rfl fun e _ => ?_)
        simp only [hf, c]
        split_ifs <;> ring
    _ = _ := by simp only [hfe]

end ConjectureProofs.GPPV

end

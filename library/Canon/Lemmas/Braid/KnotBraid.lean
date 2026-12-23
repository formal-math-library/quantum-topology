/-
Braids whose permutation is one cycle.
-/
import Canon.Braid.Stabilisation
import Canon.Lemmas.Braid.PureStabilisation
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Braids whose permutation is one cycle

The closure of a braid is a knot exactly when its permutation is one cycle through all strands.
This property is kept by conjugation (`Braid.BraidGroup.forall_sameCycle_toPerm_conj`) and by
putting a new last point into the cycle of a point
(`Equiv.Perm.forall_sameCycle_iff_of_insert_last`), which is what adding a strand together with
one crossing of the two last strands does to the permutation of a braid
(`Braid.BraidGroup.toPerm_inclSucc_mul_adjSwap`).
-/

namespace Equiv.Perm

/-- Let `τ` be a permutation of `n + 1` points and `π` a permutation of the first `n` of them
such that the cycles of `τ` are those of `π` with the last point put in after the point `a`:
`τ` sends `a` to the last point, the last point to `π a`, and moves the other points as `π`
does.  Then `τ` is one cycle through all points if and only if `π` is. -/
theorem forall_sameCycle_iff_of_insert_last {n : ℕ} {τ : Equiv.Perm (Fin (n + 1))}
    {π : Equiv.Perm (Fin n)} {a : Fin n}
    (h1 : ∀ x : Fin n, x ≠ a → τ x.castSucc = (π x).castSucc)
    (h2 : τ a.castSucc = Fin.last n) (h3 : τ (Fin.last n) = (π a).castSucc) :
    (∀ x y, τ.SameCycle x y) ↔ ∀ x y, π.SameCycle x y := by
  constructor
  · intro h x y
    obtain ⟨m, hm⟩ := (h x.castSucc y.castSucc).exists_nat_pow_eq
    induction m using Nat.strong_induction_on generalizing x with
    | _ m ih =>
      rcases m with _ | m
      · rw [pow_zero, Equiv.Perm.one_apply] at hm
        rw [Fin.castSucc_injective n hm]
      · rw [pow_succ, Equiv.Perm.mul_apply] at hm
        by_cases hx : x = a
        · subst hx
          rw [h2] at hm
          rcases m with _ | m
          · rw [pow_zero, Equiv.Perm.one_apply] at hm
            exact absurd hm.symm (Fin.castSucc_lt_last y).ne
          · rw [pow_succ, Equiv.Perm.mul_apply, h3] at hm
            exact sameCycle_apply_left.mp (ih m (by omega) _ hm)
        · rw [h1 x hx] at hm
          exact sameCycle_apply_left.mp (ih m (by omega) _ hm)
  · intro h
    have step : ∀ x : Fin n, τ.SameCycle x.castSucc (π x).castSucc := by
      intro x
      by_cases hx : x = a
      · subst hx
        rw [← h3, ← h2]
        exact sameCycle_apply_right.mpr (sameCycle_apply_right.mpr (SameCycle.refl _ _))
      · rw [← h1 x hx]
        exact sameCycle_apply_right.mpr (SameCycle.refl _ _)
    have pow : ∀ (k : ℕ) (x : Fin n), τ.SameCycle x.castSucc ((π ^ k) x).castSucc := by
      intro k
      induction k with
      | zero => intro x; exact SameCycle.refl _ _
      | succ k ih =>
        intro x
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact (ih x).trans (step _)
    have cast : ∀ x y : Fin n, τ.SameCycle x.castSucc y.castSucc := by
      intro x y
      obtain ⟨k, hk⟩ := (h x y).exists_nat_pow_eq
      rw [← hk]
      exact pow k x
    have last : ∀ x : Fin n, τ.SameCycle x.castSucc (Fin.last n) := by
      intro x
      rw [← h2]
      exact sameCycle_apply_right.mpr (cast x a)
    intro x y
    induction x using Fin.lastCases with
    | last =>
      induction y using Fin.lastCases with
      | last => exact SameCycle.refl _ _
      | cast y => exact (last y).symm
    | cast x =>
      induction y using Fin.lastCases with
      | last => exact last x
      | cast y => exact cast x y

end Equiv.Perm

namespace Braid

namespace BraidGroup

variable {n : ℕ}

/-- The permutation of a conjugate of a braid is one cycle through all strands if and only if
the permutation of the braid is. -/
theorem forall_sameCycle_toPerm_conj (α γ : BraidGroup n) :
    (∀ x y, (toPerm n (α⁻¹ * γ * α)).SameCycle x y) ↔ ∀ x y, (toPerm n γ).SameCycle x y := by
  have e : toPerm n (α⁻¹ * γ * α) = (toPerm n α)⁻¹ * toPerm n γ * (toPerm n α)⁻¹⁻¹ := by
    rw [map_mul, map_mul, map_inv, inv_inv]
  rw [e]
  constructor
  · intro h x y
    have := Equiv.Perm.sameCycle_conj.mp (h ((toPerm n α)⁻¹ x) ((toPerm n α)⁻¹ y))
    simpa using this
  · intro h x y
    exact Equiv.Perm.sameCycle_conj.mpr (h _ _)

/-- The permutation of the braid obtained from a braid `γ` on `n` strands by adding a strand and
a transposition of the two last strands: it puts the new point into the cycle of the last point
`a` of `γ`, after `a`. -/
theorem toPerm_inclSucc_mul_adjSwap (γ : BraidGroup n) (i : Fin n) (hi : i.val + 1 = n) :
    (∀ x : Fin n, x ≠ i → (toPerm (n + 1) (inclSucc n γ) * adjSwap (n + 1) i) x.castSucc =
        (toPerm n γ x).castSucc) ∧
      (toPerm (n + 1) (inclSucc n γ) * adjSwap (n + 1) i) i.castSucc = Fin.last n ∧
      (toPerm (n + 1) (inclSucc n γ) * adjSwap (n + 1) i) (Fin.last n) =
        (toPerm n γ i).castSucc := by
  have e1 : (⟨i.val, by omega⟩ : Fin (n + 1)) = i.castSucc := rfl
  have e2 : (⟨i.val + 1, by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext hi
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, adjSwap, e1, e2, Equiv.swap_apply_of_ne_of_ne
      (fun h => hx (Fin.castSucc_injective n h)) (Fin.castSucc_lt_last x).ne,
      toPerm_inclSucc_castSucc]
  · rw [Equiv.Perm.mul_apply, adjSwap, e1, e2, Equiv.swap_apply_left, toPerm_inclSucc_last]
  · rw [Equiv.Perm.mul_apply, adjSwap, e1, e2, Equiv.swap_apply_right, toPerm_inclSucc_castSucc]

end BraidGroup

end Braid

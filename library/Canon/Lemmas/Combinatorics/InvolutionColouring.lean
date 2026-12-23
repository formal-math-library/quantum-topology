import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Logic.Equiv.Defs

/-!
# Two-colourings for a pair of involutions

* `exists_colouring_two_involutions`: two involutions without fixed points of one type have a
  common two-colouring, both changing the colour.
* `exists_colouring_involution_partial`: the same when the second involution may fix points, the
  colour changing at the points that it moves.
-/

open Function Equiv

/-- Two involutions without fixed points have a common two-colouring that both reverse: the
orbits of their product come in pairs exchanged by either of them. -/
theorem exists_colouring_two_involutions {X : Type*} (σ τ : X → X) (hσ : Involutive σ)
    (hσ' : ∀ x, σ x ≠ x) (hτ : Involutive τ) (hτ' : ∀ x, τ x ≠ x) :
    ∃ c : X → Bool, (∀ x, c (σ x) = !c x) ∧ ∀ x, c (τ x) = !c x := by
  classical
  let S : Perm X := hσ.toPerm σ
  let T : Perm X := hτ.toPerm τ
  let p : Perm X := S * T
  have hSS : S * S = 1 := Equiv.ext hσ
  have hTT : T * T = 1 := Equiv.ext hτ
  have hS : S⁻¹ = S := inv_eq_of_mul_eq_one_right hSS
  have hT : T⁻¹ = T := inv_eq_of_mul_eq_one_right hTT
  have hconj : ∀ k : ℤ, ∀ x, σ ((p ^ k) x) = (p ^ (-k)) (σ x) := by
    intro k x
    have h : SemiconjBy S p p⁻¹ := by
      change S * (S * T) = (S * T)⁻¹ * S
      rw [mul_inv_rev, hT, hS, mul_assoc, hSS, mul_one, ← mul_assoc, hSS, one_mul]
    have h2 : S * p ^ k = p ^ (-k) * S := by
      rw [zpow_neg, ← inv_zpow]
      exact h.zpow_right k
    exact congrArg (fun q : Perm X => q x) h2
  have hne : ∀ x, ¬ p.SameCycle x (σ x) := by
    rintro x ⟨k, hk⟩
    obtain ⟨j, rfl⟩ | ⟨j, rfl⟩ := Int.even_or_odd k
    · refine hσ' ((p ^ j) x) ?_
      rw [hconj, ← hk, ← Perm.mul_apply, ← zpow_add, neg_add_cancel_left]
    · refine hτ' (σ ((p ^ (j + 1)) x)) ?_
      have e : σ ((p ^ (j + 1)) x) = (p ^ j) x := by
        rw [hconj, ← hk, ← Perm.mul_apply, ← zpow_add]
        congr 2
        omega
      have e' : σ (τ ((p ^ j) x)) = (p ^ (j + 1)) x := by
        rw [add_comm j 1, zpow_add, zpow_one]
        rfl
      rw [e]
      rw [← e', hσ] at e
      exact e
  let O := Quotient (Perm.SameCycle.setoid p)
  let mk : X → O := Quotient.mk _
  have hmk : ∀ x y, p.SameCycle x y → mk x = mk y := fun x y h => Quotient.sound h
  have hstep : ∀ x, mk (τ x) = mk (σ x) := fun x => by
    refine hmk _ _ ⟨1, ?_⟩
    simp [p, S, T, hτ x]
  let _ : LinearOrder O := IsWellOrder.linearOrder (WellOrderingRel : O → O → Prop)
  have hc : ∀ x, decide (mk (σ x) < mk x) = !decide (mk x < mk (σ x)) := fun x => by
    have h : mk x ≠ mk (σ x) := fun h => hne x (Quotient.exact h)
    rcases lt_or_gt_of_ne h with h' | h' <;> simp [h', h'.not_gt]
  refine ⟨fun x => decide (mk x < mk (σ x)), fun x => by simp [hσ x, hc], fun x => ?_⟩
  have h2 : mk (σ (τ x)) = mk x := by
    refine (hmk _ _ ⟨1, ?_⟩).symm
    simp [p, S, T]
  simp [hstep, h2, hc]

/-- An involution without fixed points and one that may fix points have a two-colouring that
both reverse, the second one at the points that it moves. -/
theorem exists_colouring_involution_partial {X : Type*} (σ τ : X → X) (hσ : Involutive σ)
    (hσ' : ∀ x, σ x ≠ x) (hτ : Involutive τ) :
    ∃ c : X → Bool, (∀ x, c (σ x) = !c x) ∧ ∀ x, τ x ≠ x → c (τ x) = !c x := by
  classical
  let σ' : X × Bool → X × Bool := fun p => (σ p.1, p.2)
  let τ' : X × Bool → X × Bool := fun p => (τ p.1, if τ p.1 = p.1 then !p.2 else p.2)
  have hτi : Involutive τ' := fun ⟨x, b⟩ => by
    by_cases h : τ x = x
    · simp [τ', h]
    · simp [τ', h, hτ x, Ne.symm h]
  have hτn : ∀ q, τ' q ≠ q := fun ⟨x, b⟩ => by
    by_cases h : τ x = x <;> simp [τ', h]
  obtain ⟨c, h1, h2⟩ := exists_colouring_two_involutions σ' τ' (fun q => Prod.ext (hσ q.1) rfl)
    (fun q h => hσ' q.1 (congrArg Prod.fst h)) hτi hτn
  exact ⟨fun x => c (x, true), fun x => h1 (x, true), fun x hx => by
    simpa [τ', hx] using h2 (x, true)⟩

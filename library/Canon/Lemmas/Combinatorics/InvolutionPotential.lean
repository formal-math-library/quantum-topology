/-
Potentials on the orbit of two involutions without fixed points.
-/
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic

/-!
# Two involutions without fixed points make cycles

The orbit of a point under two involutions without fixed points of a set is a line or a cycle,
never a segment with reflecting ends.  So a weight `L` that the second involution inverts has a
potential on the orbit up to the powers of one element, its product once round the cycle.

## Main results

* `Function.exists_potential_of_involutive`.
* `Function.Involutive.zpow_trans_apply_ne`: the cycle is not reflected.
-/

open Function Subgroup

namespace Function

/-- **A weight on two involutions without fixed points is a difference up to one period.** -/
theorem exists_potential_of_involutive {H G : Type*} [Group G] (π τ : H → H) (hπ : Involutive π)
    (hτ : Involutive τ) (hπ' : ∀ h, π h ≠ h) (hτ' : ∀ h, τ h ≠ h) (L : H → G)
    (hL : ∀ h, L (τ h) = (L h)⁻¹) (h₀ : H) :
    ∃ (ω : G) (p : H → G) (O : Set H), h₀ ∈ O ∧ (∀ h ∈ O, π h ∈ O ∧ τ h ∈ O) ∧
      ∀ h ∈ O, p (π h) * (p h)⁻¹ ∈ zpowers ω ∧ p (τ h) * (p h * L h)⁻¹ ∈ zpowers ω := by
  classical
  let σ : Equiv.Perm H := hτ.toPerm.trans hπ.toPerm
  let s : ℤ → H := fun n => (σ ^ n) h₀
  have hs : ∀ n, s (n + 1) = π (τ (s n)) := fun n => by
    show (σ ^ (n + 1)) h₀ = _
    rw [add_comm, zpow_add, zpow_one]
    rfl
  have hsπ : ∀ n, π (s (n + 1)) = τ (s n) := fun n => by rw [hs, hπ]
  -- no reflection
  have hne : ∀ n m, s n ≠ π (s m) := by
    intro n m e
    have key : ∀ k : ℕ, s (n - k) = π (s (m + k)) := by
      intro k
      induction k with
      | zero => simpa using e
      | succ k ih =>
        have h1 := hsπ (n - (k + 1 : ℕ))
        rw [show n - ((k + 1 : ℕ) : ℤ) + 1 = n - k by push_cast; ring, ih, hπ] at h1
        rw [show m + ((k + 1 : ℕ) : ℤ) = (m + k) + 1 by push_cast; ring, hsπ, h1, hτ]
    have key' : ∀ k : ℤ, s (n - k) = π (s (m + k)) := by
      intro k
      induction k using Int.induction_on with
      | zero => simpa using e
      | succ k _ => exact key (k + 1)
      | pred k ih =>
        have h1 := hsπ (m + (-(k : ℤ) - 1))
        rw [show m + (-(k : ℤ) - 1) + 1 = m + -(k : ℤ) by ring, ← ih] at h1
        rw [show n - (-(k : ℤ) - 1) = (n - -(k : ℤ)) + 1 by ring, hs, h1, hτ]
    obtain ⟨j, hj⟩ := Int.even_or_odd' (n - m)
    have h2 := key' j
    rcases hj with hj | hj
    · rw [show n - j = m + j by omega] at h2
      exact hπ' _ h2.symm
    · rw [show n - j = m + j + 1 by omega, hs] at h2
      exact hτ' _ (hπ.injective h2)
  -- the potential along the line
  let g : ℤ → G := fun n => Int.rec
    (fun k => Nat.rec 1 (fun i u => u * L (s i)) k)
    (fun k => Nat.rec ((L (s (-1)))⁻¹) (fun i u => u * (L (s (-((i : ℤ) + 2))))⁻¹) k) n
  have hg : ∀ n, g (n + 1) = g n * L (s n) := by
    intro n
    cases n with
    | ofNat k => rfl
    | negSucc k =>
      cases k with
      | zero =>
        show (1 : G) = (L (s (-1)))⁻¹ * L (s (-1))
        rw [inv_mul_cancel]
      | succ k =>
        have e : (Int.negSucc (k + 1) : ℤ) + 1 = Int.negSucc k := by omega
        rw [e]
        show g (Int.negSucc k) =
          g (Int.negSucc k) * (L (s (-((k : ℤ) + 2))))⁻¹ * L (s (Int.negSucc (k + 1)))
        rw [show (Int.negSucc (k + 1) : ℤ) = -((k : ℤ) + 2) by omega, inv_mul_cancel_right]
  have hg0 : g 0 = 1 := rfl
  let T : AddSubgroup ℤ :=
    { carrier := {a | (σ ^ a) h₀ = h₀}
      zero_mem' := by simp
      add_mem' := fun {a b} (ha : (σ ^ a) h₀ = h₀) (hb : (σ ^ b) h₀ = h₀) => by
        show (σ ^ (a + b)) h₀ = h₀
        rw [zpow_add, Equiv.Perm.mul_apply, hb, ha]
      neg_mem' := fun {a} (ha : (σ ^ a) h₀ = h₀) => by
        show (σ ^ (-a)) h₀ = h₀
        rw [zpow_neg, Equiv.Perm.inv_eq_iff_eq]
        exact ha.symm }
  have hshift : ∀ a ∈ T, ∀ n, s (n + a) = s n := fun a ha n => by
    show (σ ^ (n + a)) h₀ = (σ ^ n) h₀
    rw [zpow_add, Equiv.Perm.mul_apply]
    exact congrArg _ ha
  have hgT : ∀ a ∈ T, ∀ n, g (n + a) = g a * g n := fun a ha n => by
    induction n using Int.induction_on with
    | zero => simp [hg0]
    | succ k ih => rw [add_right_comm, hg, ih, hshift a ha, hg, mul_assoc]
    | pred k ih =>
      have e := hg (-(k : ℤ) - 1 + a)
      have e' := hg (-(k : ℤ) - 1)
      rw [show -(k : ℤ) - 1 + a + 1 = -(k : ℤ) + a by ring, ih, hshift a ha] at e
      rw [sub_add_cancel] at e'
      rw [e', ← mul_assoc] at e
      exact (mul_right_cancel e).symm
  obtain ⟨N, hN⟩ := Int.subgroup_cyclic T
  have hNT : N ∈ T := hN ▸ AddSubgroup.subset_closure rfl
  let φ : T →+ Additive G := AddMonoidHom.mk' (fun a => Additive.ofMul (g a)) fun a b => by
    show Additive.ofMul (g ((a : ℤ) + b)) = _
    rw [add_comm, hgT a a.2]
    rfl
  have hperiod : ∀ a ∈ T, g a ∈ zpowers (g N) := fun a ha => by
    obtain ⟨k, hk⟩ := AddSubgroup.mem_closure_singleton.1 (hN ▸ ha)
    have h := map_zsmul φ k ⟨N, hNT⟩
    refine mem_zpowers_iff.2 ⟨k, ?_⟩
    have := congrArg Additive.toMul h
    simp only [φ, AddMonoidHom.mk'_apply, toMul_ofMul, toMul_zsmul] at this
    rw [← hk]
    exact this.symm
  have hdiff : ∀ n m, s n = s m → g n * (g m)⁻¹ ∈ zpowers (g N) := fun n m e => by
    have ha : n - m ∈ T := by
      show (σ ^ (n - m)) h₀ = h₀
      rw [sub_eq_neg_add, zpow_add, Equiv.Perm.mul_apply, zpow_neg, Equiv.Perm.inv_eq_iff_eq]
      exact e
    rw [show n = m + (n - m) by ring, hgT _ ha, mul_inv_cancel_right]
    exact hperiod _ ha
  let O : Set H := {x | ∃ n, x = s n ∨ x = π (s n)}
  let p : H → G := fun x => if h : x ∈ O then g h.choose else 1
  have hp : ∀ x n, (x = s n ∨ x = π (s n)) → p x * (g n)⁻¹ ∈ zpowers (g N) := by
    intro x n hx
    have hO : x ∈ O := ⟨n, hx⟩
    simp only [p, dif_pos hO]
    refine hdiff _ _ ?_
    rcases hx with rfl | rfl <;> rcases hO.choose_spec with e | e
    · exact e.symm
    · exact absurd e (hne _ _)
    · exact absurd e.symm (hne _ _)
    · exact (hπ.injective e).symm
  have hconn : ∀ x y n m, (x = s n ∨ x = π (s n)) → (y = s m ∨ y = π (s m)) → ∀ u,
      g m * (g n * u)⁻¹ ∈ zpowers (g N) → p y * (p x * u)⁻¹ ∈ zpowers (g N) := by
    intro x y n m hx hy u hu
    obtain ⟨i, hi⟩ := mem_zpowers_iff.1 (hp x n hx)
    obtain ⟨j, hj⟩ := mem_zpowers_iff.1 (hp y m hy)
    obtain ⟨k, hk⟩ := mem_zpowers_iff.1 hu
    refine mem_zpowers_iff.2 ⟨j + k - i, ?_⟩
    rw [zpow_sub, zpow_add, hi, hj, hk]
    group
  refine ⟨g N, p, O, ⟨0, Or.inl (by simp [s])⟩, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨n, rfl | rfl⟩ := hx
    · exact ⟨⟨n, Or.inr rfl⟩, ⟨n + 1, Or.inr (hsπ n).symm⟩⟩
    · refine ⟨⟨n, Or.inl (hπ _)⟩, ⟨n - 1, Or.inl ?_⟩⟩
      rw [show π (s n) = τ (s (n - 1)) by rw [← hsπ, sub_add_cancel], hτ]
  · obtain ⟨n, rfl | rfl⟩ := hx
    · refine ⟨?_, ?_⟩
      · simpa using hconn _ _ n n (Or.inl rfl) (Or.inr rfl) 1 (by simp)
      · refine hconn _ _ n (n + 1) (Or.inl rfl) (Or.inr (hsπ n).symm) _ ?_
        rw [hg, mul_inv_cancel]
        exact one_mem _
    · refine ⟨?_, ?_⟩
      · simpa using hconn _ (π (π (s n))) n n (Or.inr rfl) (Or.inl (hπ _)) 1 (by simp)
      · have e : π (s n) = τ (s (n - 1)) := by rw [← hsπ, sub_add_cancel]
        refine hconn _ _ n (n - 1) (Or.inr rfl) (Or.inl (by rw [e, hτ])) _ ?_
        rw [e, hL]
        have := hg (n - 1)
        rw [sub_add_cancel] at this
        rw [this, mul_inv_cancel_right, mul_inv_cancel]
        exact one_mem _

/-- **The cycle is not reflected.**  No power of the product of two involutions without fixed
points takes a point to its image under the second. -/
theorem Involutive.zpow_trans_apply_ne {H : Type*} {π τ : H → H} (hπ : Involutive π)
    (hτ : Involutive τ) (hπ' : ∀ h, π h ≠ h) (hτ' : ∀ h, τ h ≠ h) (n : ℤ) (h : H) :
    ((hπ.toPerm.trans hτ.toPerm) ^ n) h ≠ τ h := by
  set σ : Equiv.Perm H := hπ.toPerm.trans hτ.toPerm
  have hσ : ∀ h, σ h = τ (π h) := fun h => rfl
  have key : ∀ (n : ℕ) (h : H), (σ ^ n) h ≠ τ h := by
    intro n
    induction n using Nat.twoStepInduction with
    | zero => exact fun h e => hτ' h (by simpa using e.symm)
    | one =>
      intro h e
      rw [pow_one, hσ] at e
      exact hπ' h (hτ.injective e)
    | more n ih _ =>
      intro h e
      refine ih (σ h) (σ.injective ?_)
      rw [show σ ((σ ^ n) (σ h)) = (σ ^ (n + 2)) h by
        rw [pow_succ, pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply], e, hσ (τ (σ h)), hσ h,
        hτ, hπ]
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · rw [zpow_natCast]
    exact key m h
  · intro e
    refine key m (τ h) ?_
    rw [hτ, ← e, zpow_neg, zpow_natCast, Equiv.Perm.coe_inv, Equiv.apply_symm_apply]

end Function

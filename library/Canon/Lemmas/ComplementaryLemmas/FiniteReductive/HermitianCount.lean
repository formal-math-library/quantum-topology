import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# The number of zeros of a Hermitian form over a finite field

The balance of a function on a finite set is the number of its zeros, less the number of points at
which its value is one. A Hermitian form over the field with `q ^ 2` elements takes its values other
than zero equally often. Hence the square of its balance is the number of vectors times the number
of vectors in the radical. The elements of norm one act freely on the vectors other than zero, so
that the balance is congruent to one modulo `q + 1`, and this determines its sign.

## Main results

* `ComplementaryLemmas.HermitianCount.balance_sq`: the square of the balance.
* `ComplementaryLemmas.HermitianCount.card_dvd_balance_sub_one`: the congruence.
* `ComplementaryLemmas.HermitianCount.eq_neg_pow_of_sq_eq`: the sign.
-/

noncomputable section

namespace ComplementaryLemmas.HermitianCount

section Balance

variable {X Y k : Type*} [Field k]

/-- The number of zeros of a function, less the number of points at which its value is one. -/
def balance (h : X → k) : ℤ := Nat.card {x // h x = 0} - Nat.card {x // h x = 1}

theorem balance_comp (e : X ≃ Y) (h : Y → k) : balance (fun x ↦ h (e x)) = balance h := by
  have key : ∀ c : k, Nat.card {x // h (e x) = c} = Nat.card {y // h y = c} := fun c ↦
    Nat.card_congr (e.subtypeEquiv fun x ↦ Iff.rfl)
  rw [balance, balance, key, key]

theorem balance_prod [Fintype X] [Finite Y] (h : X → Y → k) :
    balance (fun p : X × Y ↦ h p.1 p.2) = ∑ x, balance (h x) := by
  have key : ∀ c : k, Nat.card {p : X × Y // h p.1 p.2 = c} = ∑ x, Nat.card {y // h x y = c} :=
    fun c ↦ by
      rw [← Nat.card_sigma]
      exact Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype fun x y ↦ h x y = c)
  simp only [balance, key, Nat.cast_sum, Finset.sum_sub_distrib]

theorem balance_zero : balance (fun _ : X ↦ (0 : k)) = Nat.card X := by
  have h1 : Nat.card {_x : X // (0 : k) = 0} = Nat.card X :=
    Nat.card_congr (Equiv.subtypeUnivEquiv fun _ ↦ rfl)
  have h2 : IsEmpty {_x : X // (0 : k) = 1} := ⟨fun x ↦ zero_ne_one x.2⟩
  rw [balance, h1, Nat.card_of_isEmpty (α := {_x : X // (0 : k) = 1}), Nat.cast_zero, sub_zero]

/-- A translate of an additive function with the value one takes the values zero and one equally
often. -/
theorem balance_add [AddGroup X] (β : X → k) (hβ : ∀ x y, β (x + y) = β x + β y) {x₀ : X}
    (h : β x₀ = 1) (c : k) : balance (fun x ↦ c + β x) = 0 := by
  rw [balance, sub_eq_zero, Nat.cast_inj]
  refine Nat.card_congr ((Equiv.addRight x₀).subtypeEquiv fun x ↦ ?_)
  rw [Equiv.coe_addRight, hβ, h, ← add_assoc, add_eq_right]

end Balance

section Hermitian

variable {k V : Type*} [Field k] [Fintype V] {H : V → k} {S : Subfield k}

/-- For a function that takes its values other than zero equally often. -/
theorem balance_sub (hS : ∀ v, H v ∈ S)
    (hN : ∀ t ∈ S, t ≠ 0 → Nat.card {v // H v = t} = Nat.card {v // H v = 1}) :
    balance (fun p : V × V ↦ H p.2 - H p.1) = balance H ^ 2 := by
  classical
  have hw : ∀ w, balance (fun v ↦ H v - H w) =
      (if H w = 0 then balance H else 0) - if H w = -1 then balance H else 0 := fun w ↦ by
    have h : balance (fun v ↦ H v - H w) =
        Nat.card {v // H v = H w} - Nat.card {v // H v = H w + 1} := by
      rw [balance, Nat.card_congr (Equiv.subtypeEquivRight fun v ↦ sub_eq_zero),
        Nat.card_congr (Equiv.subtypeEquivRight fun v ↦ sub_eq_iff_eq_add')]
    rw [h]
    by_cases h0 : H w = 0
    · rw [if_pos h0, if_neg (by rw [h0]; exact (neg_ne_zero.2 one_ne_zero).symm), h0, zero_add,
        sub_zero, balance]
    · rw [if_neg h0, hN _ (hS w) h0]
      by_cases h1 : H w = -1
      · rw [if_pos h1, h1, neg_add_cancel, zero_sub, balance, neg_sub]
      · rw [if_neg h1, hN _ (add_mem (hS w) (one_mem S)) fun h ↦ h1 (eq_neg_of_add_eq_zero_left h),
          sub_self, sub_self]
  have hsum : ∀ t : k, ∑ w, (if H w = t then balance H else 0) =
      Nat.card {v // H v = t} * balance H := fun t ↦ by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.card_eq_fintype_card,
      Fintype.card_subtype]
  rw [balance_prod fun w v ↦ H v - H w, Finset.sum_congr rfl fun w _ ↦ hw w,
    Finset.sum_sub_distrib, hsum, hsum, hN (-1) (neg_mem (one_mem S)) (neg_ne_zero.2 one_ne_zero),
    ← sub_mul, sq]
  rfl

/-- The square of the balance of a quadratic function `H` is the number of elements times the number
of elements of the radical. -/
theorem balance_sq [AddCommGroup V] (hS : ∀ v, H v ∈ S)
    (hN : ∀ t ∈ S, t ≠ 0 → Nat.card {v // H v = t} = Nat.card {v // H v = 1}) {B : V → V → k}
    (hHB : ∀ v w, H (v + w) = H v + H w + B v w)
    (hB : ∀ v w w', B v (w + w') = B v w + B v w')
    (hB1 : ∀ v w, B v w ≠ 0 → ∃ w', B v w' = 1) (hB0 : ∀ v, (∀ w, B v w = 0) → H v = 0) :
    balance H ^ 2 = Nat.card V * Nat.card {v // ∀ w, B v w = 0} := by
  classical
  let e : V × V ≃ V × V :=
    { toFun p := (p.2, p.1 + p.2)
      invFun p := (p.2 - p.1, p.1)
      left_inv p := by simp
      right_inv p := by simp }
  have he : ∀ p, H (e p).2 - H (e p).1 = H p.1 + B p.1 p.2 := fun p ↦ by
    show H (p.1 + p.2) - H p.2 = _
    rw [hHB]
    ring
  rw [← balance_sub hS hN, ← balance_comp e, funext he, balance_prod fun v w ↦ H v + B v w]
  have hv : ∀ v, balance (fun w ↦ H v + B v w) = if ∀ w, B v w = 0 then (Nat.card V : ℤ) else 0 :=
    fun v ↦ by
      split_ifs with h
      · simp only [hB0 v h, h, add_zero]
        exact balance_zero
      · push Not at h
        obtain ⟨w, hw⟩ := h
        obtain ⟨w', hw'⟩ := hB1 v w hw
        exact balance_add (B v) (hB v) hw' (H v)
  rw [Finset.sum_congr rfl fun v _ ↦ hv v, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    Nat.card_eq_fintype_card (α := {v // ∀ w, B v w = 0}), Fintype.card_subtype, mul_comm]

end Hermitian

section Congruence

variable {G X k : Type*} [Group G] [MulAction G X] [Field k]

/-- The order of a group that acts freely divides the number of points. -/
theorem card_dvd_card_of_free (h : ∀ (g : G) (x : X), g • x = x → g = 1) :
    Nat.card G ∣ Nat.card X := by
  have h' : ∀ x : X, MulAction.stabilizer G x = ⊥ := fun x ↦
    (Subgroup.eq_bot_iff_forall _).2 fun g hg ↦ h g x hg
  rw [Nat.card_congr (MulAction.selfEquivOrbitsQuotientProd h'), Nat.card_prod]
  exact dvd_mul_left _ _

/-- The balance of an invariant function, for a group that acts freely outside one zero of it. -/
theorem card_dvd_balance_sub_one [Finite X] {H : X → k} (hG : ∀ (g : G) x, H (g • x) = H x) {z : X}
    (hz : H z = 0) (hGz : ∀ g : G, g • z = z) (hfree : ∀ (g : G) x, g • x = x → x ≠ z → g = 1) :
    (Nat.card G : ℤ) ∣ balance H - 1 := by
  classical
  have key : ∀ c : k, Nat.card G ∣ Nat.card {x // H x = c ∧ x ≠ z} := fun c ↦ by
    let S : SubMulAction G X :=
      { carrier := {x | H x = c ∧ x ≠ z}
        smul_mem' := fun g x hx ↦ ⟨(hG g x).trans hx.1, fun h ↦ hx.2 (by
          rw [← inv_smul_smul g x, h, hGz])⟩ }
    exact card_dvd_card_of_free (G := G) (X := S) fun g x hg ↦
      hfree g x (congrArg Subtype.val hg) x.2.2
  have h0 : Nat.card {x // H x = 0} = Nat.card {x // H x = 0 ∧ x ≠ z} + 1 :=
    (Set.ncard_sdiff_singleton_add_one (s := {x | H x = 0}) hz (Set.toFinite _)).symm
  have h1 : Nat.card {x // H x = 1} = Nat.card {x // H x = 1 ∧ x ≠ z} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ ⟨fun h ↦ ⟨h, fun hx ↦ by
      rw [hx, hz] at h
      exact zero_ne_one h⟩, And.left⟩)
  rw [balance, h0, h1]
  push_cast
  rw [add_sub_right_comm, add_sub_cancel_right]
  exact dvd_sub (Int.natCast_dvd_natCast.2 (key 0)) (Int.natCast_dvd_natCast.2 (key 1))

/-- An integer with the square `q ^ (2 j)` that is congruent to one modulo `q + 1`. -/
theorem eq_neg_pow_of_sq_eq {q j : ℕ} (hq : 1 < q) {D : ℤ} (h : D ^ 2 = q ^ (2 * j))
    (hD : (q + 1 : ℤ) ∣ D - 1) : D = (-q) ^ j := by
  have h1 : (q + 1 : ℤ) ∣ (-q) ^ j - 1 := by
    have h2 := sub_dvd_pow_sub_pow (-q : ℤ) 1 j
    rw [one_pow] at h2
    exact (Dvd.intro (-1) (by ring)).trans h2
  have h3 : D ^ 2 = ((-q : ℤ) ^ j) ^ 2 := by
    rw [h, ← pow_mul, mul_comm j, pow_mul, pow_mul, neg_sq]
  refine (sq_eq_sq_iff_eq_or_eq_neg.1 h3).resolve_right fun h4 ↦ ?_
  have h5 : (q + 1 : ℤ) ∣ 2 := by
    have h6 := dvd_add hD h1
    rw [h4] at h6
    exact (dvd_neg (a := (q + 1 : ℤ))).1 (by convert h6 using 1; ring)
  have h7 := Int.le_of_dvd two_pos h5
  omega

end Congruence

end ComplementaryLemmas.HermitianCount

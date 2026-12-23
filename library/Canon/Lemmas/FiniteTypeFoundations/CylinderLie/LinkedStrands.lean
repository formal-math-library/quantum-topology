/-
The braids that link the first strand with the third.
-/
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.ForgetStrands

/-!
# The normal closure of one generator

The generator `A p q` generates as a normal subgroup the same as its conjugates by the pure braids
that avoid the strand `q`.  The climb `σ 2 * ⋯ * σ (k + 1)` carries the braids that avoid the
strand `k + 2` onto those that avoid the third one.

## Main results

* `FiniteTypeFoundations.PureBraid.normalClosure_A_le`: the normal closure of a generator.
* `FiniteTypeFoundations.PureBraid.climb_conj`, `exists_avoid_conj`: the climb.
-/

open Braid Braid.BraidGroup Braid.PureBraidGroup Braid.Combing

namespace FiniteTypeFoundations.PureBraid

variable {n : ℕ}

/-- The conjugates of the generator `A p q` by braids avoiding `q` generate its normal closure. -/
theorem normalClosure_A_le {p q : Fin n} (hpq : p ≠ q) {x : ↥(PureBraidGroup n)}
    (hx : (x : BraidGroup n) = A p q) (K : Subgroup ↥(PureBraidGroup n))
    (h : ∀ k ∈ Subgroup.closure
        {z : ↥(PureBraidGroup n) | ∃ a b, a ≠ q ∧ b ≠ q ∧ (z : BraidGroup n) = A a b},
      k * x * k⁻¹ ∈ K) :
    Subgroup.normalClosure {x} ≤ K := by
  obtain ⟨rp, hrp, hker⟩ := exists_forget_one p
  obtain ⟨rq, hrq, -⟩ := exists_forget_one q
  set S := Subgroup.closure
    {z : ↥(PureBraidGroup n) | ∃ a b, a ≠ q ∧ b ≠ q ∧ (z : BraidGroup n) = A a b}
  set N := Subgroup.closure {z : ↥(PureBraidGroup n) | ∃ k ∈ S, z = k * x * k⁻¹}
  have hNK : N ≤ K := (Subgroup.closure_le _).2 fun z ⟨k, hk, e⟩ => e ▸ h k hk
  refine le_trans ?_ hNK
  intro y hy
  -- forgetting either strand kills `y`
  have hdie : ∀ r : ↥(PureBraidGroup n) →* ↥(PureBraidGroup n), r x = 1 → r y = 1 := fun r hr =>
    (Subgroup.normalClosure_le_normal (by simpa using hr) : Subgroup.normalClosure {x} ≤ r.ker) hy
  have hyp : rp y = 1 := hdie rp (by rw [hrp p q x hx, if_pos (Or.inl rfl)])
  have hyq : rq y = 1 := hdie rq (by rw [hrq p q x hx, if_pos (Or.inr rfl)])
  -- so it is a product of conjugates and a braid avoiding `q`
  have hnorm : ∀ k ∈ S, ∀ z ∈ N, k * z * k⁻¹ ∈ N := by
    intro k hk z hz
    have hle : N ≤ N.comap (MulAut.conj k).toMonoidHom := by
      rw [Subgroup.closure_le]
      rintro _ ⟨k', hk', rfl⟩
      refine Subgroup.subset_closure ⟨k * k', mul_mem hk hk', ?_⟩
      show k * (k' * x * k'⁻¹) * k⁻¹ = _
      group
    exact hle hz
  let NS : Subgroup ↥(PureBraidGroup n) :=
    { carrier := {z | ∃ k ∈ S, z * k⁻¹ ∈ N}
      one_mem' := ⟨1, one_mem _, by simp⟩
      mul_mem' := fun {z z'} ⟨k, hk, hz⟩ ⟨k', hk', hz'⟩ => ⟨k * k', mul_mem hk hk', by
        rw [show z * z' * (k * k')⁻¹ = z * k⁻¹ * (k * (z' * k'⁻¹) * k⁻¹) by group]
        exact mul_mem hz (hnorm k hk _ hz')⟩
      inv_mem' := fun {z} ⟨k, hk, hz⟩ => ⟨k⁻¹, inv_mem hk, by
        rw [show z⁻¹ * k⁻¹⁻¹ = k⁻¹ * (z * k⁻¹)⁻¹ * k⁻¹⁻¹ by group]
        exact hnorm _ (inv_mem hk) _ (inv_mem hz)⟩ }
  have hgen : Subgroup.closure (Set.range (A p)) ≤ NS.map (PureBraidGroup n).subtype := by
    rw [Subgroup.closure_le]
    rintro _ ⟨b, rfl⟩
    refine ⟨⟨A p b, A_mem p b⟩, ?_, rfl⟩
    rcases eq_or_ne b q with rfl | hb
    · refine ⟨1, one_mem _, Subgroup.subset_closure ⟨1, one_mem _, ?_⟩⟩
      simpa using Subtype.ext hx.symm
    · refine ⟨⟨A p b, A_mem p b⟩, Subgroup.subset_closure ⟨p, b, hpq, hb, rfl⟩, ?_⟩
      rw [mul_inv_cancel]
      exact one_mem _
  obtain ⟨z, ⟨k, hk, hzN⟩, hzy⟩ := hgen (hker y hyp)
  obtain rfl : z = y := Subtype.ext hzy
  have hkill : N ≤ rq.ker := by
    rw [Subgroup.closure_le]
    rintro _ ⟨k', -, rfl⟩
    simp [hrq p q x hx]
  have hfix : S ≤ rq.eqLocus (MonoidHom.id _) := by
    rw [Subgroup.closure_le]
    rintro z ⟨a, b, ha, hb, e⟩
    show rq z = z
    rw [hrq a b z e, if_neg (by tauto)]
  have hk1 : k = 1 := by
    have e : rq (z * k⁻¹) = 1 := hkill hzN
    rw [map_mul, hyq, one_mul, map_inv, inv_eq_one] at e
    exact (hfix hk).symm.trans e
  simpa [hk1] using hzN

/-- The product `σ i * ⋯ * σ (i + k - 1)`. -/
noncomputable def climb (n i : ℕ) : ℕ → BraidGroup n
  | 0 => 1
  | k + 1 => climb n i k * gen n (i + k)

/-- A climb commutes with the generators beyond it. -/
theorem commute_climb (n i : ℕ) : ∀ {k l : ℕ}, i + k + 1 ≤ l → Commute (climb n i k) (gen n l)
  | 0, l, _ => Commute.one_left _
  | k + 1, l, h => (commute_climb n i (by omega)).mul_left (gen_commute n (i + k) l (by omega))

/-- The braids avoiding the strand `k + 2` are carried onto those avoiding the third. -/
theorem exists_avoid_conj : ∀ (k : ℕ) (a b : Fin n), k + 2 < n → a.val ≠ 2 → b.val ≠ 2 →
    ∃ a' b' : Fin n, a'.val ≠ k + 2 ∧ b'.val ≠ k + 2 ∧
      climb n 2 k * A a' b' * (climb n 2 k)⁻¹ = A a b
  | 0, a, b, _, ha, hb => ⟨a, b, ha, hb, by simp [climb]⟩
  | k + 1, a, b, hk, ha, hb => by
    obtain ⟨a', b', ha', hb', e⟩ := exists_avoid_conj k a b (by omega) ha hb
    have hl : 2 + k < n - 1 := by omega
    set sw := Equiv.swap (⟨2 + k, by omega⟩ : Fin n) ⟨2 + k + 1, by omega⟩ with hsw
    have hne : ∀ c : Fin n, c.val ≠ k + 2 → (sw c).val ≠ k + 1 + 2 := by
      intro c hc h
      have e₁ : sw c = ⟨2 + k + 1, by omega⟩ := Fin.ext (by simp only; omega)
      rw [hsw, Equiv.swap_apply_eq_iff, Equiv.swap_apply_right] at e₁
      exact hc (by rw [e₁]; simp only; omega)
    refine ⟨sw a', sw b', hne a' ha', hne b' hb', ?_⟩
    rw [← e, climb, mul_inv_rev, show climb n 2 k * gen n (2 + k) * A (sw a') (sw b') *
        ((gen n (2 + k))⁻¹ * (climb n 2 k)⁻¹) = climb n 2 k *
          (gen n (2 + k) * A (sw a') (sw b') * (gen n (2 + k))⁻¹) * (climb n 2 k)⁻¹ by group,
      gen_conj_A_of_ne _ hl (fun h => hne a' ha' (by omega)) (fun h => hne b' hb' (by omega)),
      toPerm_gen hl, hsw, Equiv.swap_apply_self, Equiv.swap_apply_self]

/-- **The climb carries the clasp of the first strand with the last one to a conjugate of the
clasp with the third.** -/
theorem climb_conj : ∀ (k : ℕ) (h : k + 2 < n),
    climb n 2 k * (climb n 0 (k + 1) * gen n (k + 1) ^ 2 * (climb n 0 (k + 1))⁻¹) *
      (climb n 2 k)⁻¹ = A (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ *
        A (⟨0, by omega⟩ : Fin n) ⟨2, by omega⟩ * (A (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩)⁻¹
  | 0, h => by
    have e : gen n 0 * A (⟨0, by omega⟩ : Fin n) ⟨2, by omega⟩ * (gen n 0)⁻¹ =
        gen n 1 * gen n 1 := by
      rw [gen_conj_A_of_ne 0 (by omega) (by simp) (by simp), toPerm_gen (show 0 < n - 1 by omega),
        gen_mul_gen 1 (by omega)]
      congr 1
    rw [← gen_mul_gen 0 (by omega : 0 + 1 < n)]
    simp only [climb, one_mul, inv_one, mul_one, Nat.zero_add, pow_two]
    rw [← e]
    group
  | k + 1, h => by
    rw [← climb_conj k (by omega)]
    have hc := commute_climb n 0 (k := k + 1) (l := k + 2) (by omega)
    have hb := gen_braid n (k + 1) (by omega)
    show climb n 2 k * gen n (2 + k) * (climb n 0 (k + 1) * gen n (0 + (k + 1)) *
      gen n (k + 2) ^ 2 * (climb n 0 (k + 1) * gen n (0 + (k + 1)))⁻¹) *
        (climb n 2 k * gen n (2 + k))⁻¹ = _
    simp only [Nat.zero_add, Nat.add_comm 2 k]
    set g := climb n 2 k
    set c := climb n 0 (k + 1)
    set p := gen n (k + 1)
    set q := gen n (k + 2)
    have hpq : q * p * q ^ 2 * (q * p)⁻¹ = p ^ 2 := by
      rw [mul_inv_eq_iff_eq_mul]
      calc q * p * q ^ 2 = (q * p * q) * q := by rw [pow_two]; simp only [mul_assoc]
        _ = p * (q * p * q) := by conv_lhs => rw [← hb]
                                  simp only [mul_assoc]
        _ = p ^ 2 * (q * p) := by rw [← hb, pow_two]; simp only [mul_assoc]
    calc g * q * (c * p * q ^ 2 * (c * p)⁻¹) * (g * q)⁻¹
        = g * ((q * c) * (p * q ^ 2 * p⁻¹) * (q * c)⁻¹) * g⁻¹ := by group
      _ = g * (c * (q * p * q ^ 2 * (q * p)⁻¹) * c⁻¹) * g⁻¹ := by
          rw [← hc.eq]; group
      _ = _ := by rw [hpq]

end FiniteTypeFoundations.PureBraid

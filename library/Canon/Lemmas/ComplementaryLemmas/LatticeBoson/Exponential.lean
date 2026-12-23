import Canon.Lemmas.Vertex.BosonFock
import Mathlib.RingTheory.HahnSeries.PowerSeries

/-!
# Exponentials of the modes of a free boson

On the Fock space of a free boson the operator
`exp (q ∑ α₋ⱼ zʲ / j) exp (-q ∑ αⱼ z⁻ʲ / j)` is a Laurent series of endomorphisms. Its coefficients
are `expMode q i`. They are covariant for the modes of the current, and the product of two of these
operators applied to the vacuum is an expansion of a power of the difference of the variables.
-/

open MvPolynomial VertexOperator.Local BosonFock

noncomputable section

namespace ComplementaryLemmas.LatticeBoson

/-- The coefficients of `exp (q ∑ α₋ⱼ zʲ / j)`. -/
def creation (q : ℂ) : ℕ → Fock
  | 0 => 1
  | m + 1 => (q / (m + 1)) • ∑ j : Fin (m + 1), X (j : ℕ) * creation q (m - j)

theorem creation_zero (q : ℂ) : creation q 0 = 1 := by rw [creation]

theorem creation_succ (q : ℂ) (m : ℕ) : ((m : ℂ) + 1) • creation q (m + 1) =
    q • ∑ j ∈ Finset.range (m + 1), X j * creation q (m - j) := by
  rw [creation, smul_smul, mul_div_cancel₀ _ (Nat.cast_add_one_ne_zero m),
    Finset.sum_range fun j => X j * creation q (m - j)]

/-- The automorphism `exp (-q ∑ αⱼ z⁻ʲ / j)` of the Fock space. -/
def annihilation (q : ℂ) : Fock →+* HahnSeries ℤ Fock :=
  eval₂Hom (HahnSeries.C.comp C) fun j =>
    HahnSeries.C (X j) - HahnSeries.single (-(j : ℤ) - 1) (C q)

theorem annihilation_C (q a : ℂ) : annihilation q (C a) = HahnSeries.C (C a) :=
  eval₂Hom_C _ _ _

theorem annihilation_X (q : ℂ) (j : ℕ) : annihilation q (X j) =
    HahnSeries.C (X j) - HahnSeries.single (-(j : ℤ) - 1) (C q) :=
  eval₂Hom_X' _ _ _

/-- The coefficient of `zⁱ` in `exp (q ∑ α₋ⱼ zʲ / j) exp (-q ∑ αⱼ z⁻ʲ / j)`. -/
def expMode (q : ℂ) (i : ℤ) : Module.End ℂ Fock where
  toFun f :=
    (HahnSeries.ofPowerSeries ℤ Fock (PowerSeries.mk (creation q)) * annihilation q f).coeff i
  map_add' f g := by rw [map_add, mul_add, HahnSeries.coeff_add]
  map_smul' c f := by
    rw [smul_eq_C_mul, map_mul, annihilation_C, mul_left_comm, HahnSeries.C_apply,
      HahnSeries.coeff_single_zero_mul, RingHom.id_apply, smul_eq_C_mul]

theorem expMode_apply (q : ℂ) (i : ℤ) (f : Fock) : expMode q i f =
    (HahnSeries.ofPowerSeries ℤ Fock (PowerSeries.mk (creation q)) * annihilation q f).coeff i :=
  rfl

theorem expMode_one (q : ℂ) (m : ℕ) : expMode q m 1 = creation q m := by
  rw [expMode_apply, map_one, mul_one, HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk]

theorem expMode_one_of_neg (q : ℂ) {i : ℤ} (hi : i < 0) : expMode q i 1 = 0 := by
  rw [expMode_apply, map_one, mul_one, HahnSeries.ofPowerSeries_apply]
  refine HahnSeries.embDomain_of_notMem_range ?_
  rintro ⟨n, hn⟩
  simp at hn
  omega

theorem expMode_mul_X (q : ℂ) (i : ℤ) (f : Fock) (j : ℕ) :
    expMode q i (f * X j) = expMode q i f * X j - q • expMode q (i + j + 1) f := by
  simp only [expMode_apply, map_mul]
  rw [annihilation_X, mul_sub, mul_sub, HahnSeries.coeff_sub, ← mul_assoc, ← mul_assoc,
    HahnSeries.coeff_mul_single, mul_comm _ (C q), ← smul_eq_C_mul, HahnSeries.C_apply,
    HahnSeries.coeff_mul_single, sub_zero, show i - (-(j : ℤ) - 1) = i + j + 1 by ring]

/-- The derivatives of the coefficients of the creation exponential. -/
theorem mode_creation (p q : ℂ) (k m : ℕ) : mode p (k + 1) (creation q m) =
    if k < m then q • creation q (m - k - 1) else 0 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    cases m with
    | zero => rw [creation_zero, if_neg (Nat.not_lt_zero k), mode_pos, pderiv_one, smul_zero]
    | succ m =>
      have h : ((m : ℂ) + 1) • mode p (k + 1) (creation q (m + 1)) =
          ((m : ℂ) + 1) • if k < m + 1 then q • creation q (m + 1 - k - 1) else 0 := by
        rw [← map_smul, creation_succ, map_smul, map_sum]
        have hs : ∀ j ∈ Finset.range (m + 1), mode p (k + 1) (X j * creation q (m - j)) =
            (if j = k then ((k : ℂ) + 1) • creation q (m - k) else 0) +
              if j < m - k then q • (X j * creation q (m - k - 1 - j)) else 0 := fun j hj => by
          rw [Finset.mem_range] at hj
          rw [mul_comm, mode_pos, pderiv_mul_X, smul_add, ← smul_mul_assoc, ← mode_pos p,
            ih _ (by omega), add_comm]
          congr 1
          · by_cases hjk : j = k
            · rw [if_pos hjk.symm, if_pos hjk, hjk]
            · rw [if_neg (Ne.symm hjk), if_neg hjk, smul_zero]
          · by_cases h : j < m - k
            · rw [if_pos (by omega), if_pos h, smul_mul_assoc, mul_comm,
                show m - j - k - 1 = m - k - 1 - j by omega]
            · rw [if_neg (by omega), if_neg h, zero_mul]
        rw [Finset.sum_congr rfl hs, Finset.sum_add_distrib, Finset.sum_ite_eq']
        by_cases hk : k < m + 1
        · rw [if_pos (Finset.mem_range.2 hk), if_pos hk, show m + 1 - k - 1 = m - k by omega,
            ← Finset.sum_filter, show (Finset.range (m + 1)).filter (· < m - k) =
              Finset.range (m - k) by ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega]
          rcases (Nat.lt_succ_iff.1 hk).eq_or_lt with rfl | hk
          · rw [Nat.sub_self, Finset.range_zero, Finset.sum_empty, add_zero, smul_comm]
          · obtain ⟨l, rfl⟩ : ∃ l, m = k + 1 + l := ⟨m - k - 1, by omega⟩
            have h := creation_succ q l
            rw [show k + 1 + l - k = l + 1 by omega, ← Finset.smul_sum, Nat.add_sub_cancel,
              ← h]
            push_cast
            module
        · rw [if_neg (fun h => hk (Finset.mem_range.1 h)), if_neg hk,
            Finset.sum_eq_zero fun j _ => if_neg (by omega), add_zero, smul_zero, smul_zero]
      exact smul_right_injective _ (Nat.cast_add_one_ne_zero m) h

/-- The exponentials are covariant for the modes of the current, and raise the momentum by `q`. -/
theorem expMode_mode (p q : ℂ) (i n : ℤ) (f : Fock) :
    expMode q i (mode p n f) = mode (p + q) n (expMode q i f) - q • expMode q (i - n) f := by
  induction n using int_cases with
  | hneg k => rw [mode_neg, mode_neg, expMode_mul_X, show i - (-(k : ℤ) - 1) = i + k + 1 by ring]
  | h0 => rw [mode_zero, mode_zero, map_smul, sub_zero]; module
  | hpos k =>
    have hp : ∀ p' : ℂ, mode p' (k + 1) = mode 0 (k + 1) := fun p' => LinearMap.ext fun f => by
      rw [mode_pos, mode_pos]
    rw [hp p, hp (p + q)]
    induction f using MvPolynomial.induction_on generalizing i with
    | C a =>
      rw [← mul_one (C a), ← smul_eq_C_mul, map_smul, mode_pos, pderiv_one, smul_zero, smul_zero,
        map_zero, map_smul, map_smul, map_smul, eq_comm, sub_eq_zero, smul_comm q a]
      congr 1
      rcases lt_or_ge i 0 with hi | hi
      · rw [expMode_one_of_neg q hi, expMode_one_of_neg q (by omega), map_zero, smul_zero]
      · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hi
        rw [expMode_one, mode_creation]
        split_ifs with hk
        · rw [show (m : ℤ) - (k + 1) = (m - k - 1 : ℕ) by omega, expMode_one]
        · rw [expMode_one_of_neg q (by omega), smul_zero]
    | add f g hf hg =>
      simp only [map_add, hf, hg, smul_add]
      abel
    | mul_X f j hf =>
      have h := mode_commutator 0 (k + 1) (-j - 1)
      simp only [mode_neg] at h
      rw [h, map_add, expMode_mul_X, hf, hf, expMode_mul_X, map_sub, map_smul, h, expMode_mul_X,
        sub_mul, smul_mul_assoc, show i - (k + 1) + j + 1 = i + j + 1 - (k + 1) by ring]
      split_ifs
      · rw [map_smul]
        module
      · rw [map_zero]
        module

/-- The partial sums of the binomial coefficients with alternating signs. -/
theorem mul_choose_eq_sum (κ : ℤ) (L : ℕ) : (L : ℤ) * ((-1) ^ L * Ring.choose κ L) =
    -κ * ∑ l ∈ Finset.range L, (-1) ^ l * Ring.choose κ l := by
  induction L with
  | zero => simp
  | succ L ih =>
    have h := Ring.choose_smul_choose κ (Nat.le_succ L)
    rw [Nat.choose_succ_self_right, Nat.succ_sub (le_refl L), Nat.sub_self, Ring.choose_one_right,
      nsmul_eq_mul, Nat.succ_eq_add_one] at h
    rw [Finset.sum_range_succ, mul_add, ← ih, mul_left_comm, h]
    ring

/-- The product of two exponentials on the vacuum, for momenta with an integral product. -/
theorem expMode_creation {q q' : ℂ} {κ : ℤ} (hκ : (κ : ℂ) = q * q') (m : ℕ) (i : ℤ) :
    expMode q i (creation q' m) = ∑ l ∈ Finset.range (m + 1),
      ((-1) ^ l * Ring.choose κ l : ℤ) • (expMode q (i + l) 1 * creation q' (m - l)) := by
  induction m using Nat.strong_induction_on generalizing i with
  | _ m ih =>
    cases m with
    | zero => simp [creation_zero]
    | succ m =>
      refine smul_right_injective _ (Nat.cast_add_one_ne_zero (R := ℂ) m) ?_
      dsimp only
      have h₁ : ∀ j ∈ Finset.range (m + 1), expMode q i (X j * creation q' (m - j)) =
          ∑ l ∈ Finset.range (m - j + 1), (((-1) ^ l * Ring.choose κ l : ℤ) •
            (expMode q (i + l) 1 * (X j * creation q' (m - l - j))) -
              q • ((-1) ^ l * Ring.choose κ l : ℤ) •
                (expMode q (i + (j + l + 1 : ℕ)) 1 * creation q' (m - (j + l)))) := fun j hj => by
        rw [mul_comm, expMode_mul_X, ih _ (by omega), ih _ (by omega), Finset.sum_mul,
          Finset.smul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun l hl => ?_
        rw [show m - j - l = m - l - j by omega, show m - (j + l) = m - l - j by omega,
          show i + j + 1 + l = i + (j + l + 1 : ℕ) by push_cast; ring, smul_mul_assoc]
        congr 2
        ring
      rw [← map_smul, creation_succ, map_smul, map_sum, Finset.sum_congr rfl h₁]
      simp only [Finset.sum_sub_distrib, smul_sub]
      have h₂ : ∑ j ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (m - j + 1),
          ((-1) ^ l * Ring.choose κ l : ℤ) •
            (expMode q (i + l) 1 * (X j * creation q' (m - l - j))) =
          ∑ l ∈ Finset.range (m + 1), ((-1) ^ l * Ring.choose κ l : ℤ) •
            (expMode q (i + l) 1 *
              ∑ j ∈ Finset.range (m - l + 1), X j * creation q' (m - l - j)) := by
        rw [Finset.sum_comm' (t' := Finset.range (m + 1)) (s' := fun l => Finset.range (m - l + 1))
          fun j l => by simp only [Finset.mem_range]; omega]
        simp only [Finset.mul_sum, Finset.smul_sum]
      have h₃ : ∑ j ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (m - j + 1),
          q • ((-1) ^ l * Ring.choose κ l : ℤ) •
            (expMode q (i + (j + l + 1 : ℕ)) 1 * creation q' (m - (j + l))) =
          ∑ L ∈ Finset.range (m + 1), q • (∑ l ∈ Finset.range (L + 1),
            (-1) ^ l * Ring.choose κ l : ℤ) •
              (expMode q (i + (L + 1 : ℕ)) 1 * creation q' (m - L)) := by
        simp only [Finset.sum_smul, Finset.smul_sum]
        rw [Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_nbij' (fun x => ⟨x.1 + x.2, x.2⟩) (fun x => ⟨x.1 - x.2, x.2⟩)
          ?_ ?_ ?_ ?_ ?_
        · simp only [Finset.mem_sigma, Finset.mem_range]
          omega
        · simp only [Finset.mem_sigma, Finset.mem_range]
          omega
        · rintro ⟨j, l⟩ _
          simp
        · rintro ⟨L, l⟩ h
          simp only [Finset.mem_sigma, Finset.mem_range] at h
          simp only [Sigma.mk.injEq, heq_eq_eq, and_true]
          omega
        · rintro ⟨j, l⟩ _
          rfl
      have h₄ : ∀ l ∈ Finset.range (m + 1 + 1), ((m : ℂ) + 1) •
          ((-1) ^ l * Ring.choose κ l : ℤ) • (expMode q (i + l) 1 * creation q' (m + 1 - l)) =
          ((m : ℂ) + 1 - l) • ((-1) ^ l * Ring.choose κ l : ℤ) •
            (expMode q (i + l) 1 * creation q' (m + 1 - l)) +
          ((l : ℤ) * ((-1) ^ l * Ring.choose κ l) : ℤ) •
            (expMode q (i + l) 1 * creation q' (m + 1 - l)) := fun l _ => by
        generalize ((-1) ^ l * Ring.choose κ l : ℤ) = c
        generalize expMode q (i + l) 1 * creation q' (m + 1 - l) = x
        rw [mul_smul, ← Int.cast_smul_eq_zsmul ℂ (l : ℤ) (c • x), ← add_smul]
        congr 1
        push_cast
        ring
      rw [h₂, h₃, Finset.smul_sum (r := (m : ℂ) + 1), Finset.sum_congr rfl h₄,
        Finset.sum_add_distrib, sub_eq_add_neg]
      congr 1
      · rw [Finset.sum_range_succ (n := m + 1), show (m : ℂ) + 1 - (m + 1 : ℕ) = 0 by
          push_cast; ring, zero_smul, add_zero, Finset.smul_sum]
        refine Finset.sum_congr rfl fun l hl => ?_
        rw [Finset.mem_range] at hl
        rw [smul_comm q', ← mul_smul_comm, ← creation_succ, mul_smul_comm,
          smul_comm ((m : ℂ) + 1 - l), show m + 1 - l = m - l + 1 by omega,
          Nat.cast_sub (by omega), sub_add_eq_add_sub]
      · rw [Finset.sum_range_succ' (n := m + 1), Nat.cast_zero, zero_mul, zero_smul, add_zero,
          Finset.smul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun L _ => ?_
        rw [mul_choose_eq_sum, smul_smul, ← hκ.trans (mul_comm q q'), Int.cast_smul_eq_zsmul,
          smul_smul, ← neg_smul, neg_mul, Nat.add_sub_add_right]

/-- The product of two exponentials on the vacuum is an expansion of `(x - y) ^ κ`. -/
theorem expMode_expMode_one {q q' : ℂ} {κ : ℤ} (hκ : (κ : ℂ) = q * q') (a b : ℤ) :
    expMode q (-a - 1) (expMode q' (-b - 1) 1) =
      expansion (fun m n => expMode q (-m - 1) 1 * expMode q' (-n - 1) 1) κ (a - κ) b := by
  have h0 : ∀ m n : ℤ, 0 ≤ n → expMode q (-m - 1) 1 * expMode q' (-n - 1) 1 = 0 := fun m n hn => by
    rw [expMode_one_of_neg q' (by omega), mul_zero]
  rcases le_or_gt 0 b with hb | hb
  · rw [expMode_one_of_neg q' (by omega), map_zero, expansion_eq_sum h0 (M := 0) _ _ _ (by omega),
      Finset.sum_range_zero]
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, b = -m - 1 := ⟨(-b - 1).toNat, by omega⟩
    rw [expansion_eq_sum h0 (M := m + 1) _ _ _ (by omega), show -(-(m : ℤ) - 1) - 1 = m by ring,
      expMode_one, expMode_creation hκ]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [Finset.mem_range] at hl
    rw [show -(a - κ + κ - (l : ℤ)) - 1 = -a - 1 + l by ring,
      show -(-(m : ℤ) - 1 + l) - 1 = (m - l : ℕ) by omega, expMode_one]

/-- A polynomial is killed by the coefficients of small index. -/
theorem exists_expMode_eq_zero (q : ℂ) (f : Fock) : ∃ N : ℤ, ∀ i < N, expMode q i f = 0 :=
  ⟨_, fun i hi => (expMode_apply q i f).trans (HahnSeries.coeff_eq_zero_of_lt_order hi)⟩

end ComplementaryLemmas.LatticeBoson

import Canon.Lemmas.ComplementaryLemmas.SpinField.Translate

/-!
# The stress tensor on the translated ground state

On the series `exp (z L_{-1}) Ω` the combinations `L_{-n} - z L_{-n-1}` of the Virasoro modes are
sums of products of two twisted modes.
-/

open Finset HahnSeries

noncomputable section

namespace ComplementaryLemmas.SpinField

open Majorana

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {ψ L : ℤ → Module.End ℂ V} {Ω : V}

/-- The sums `½ ∑ p a_{-p} a_{-q}` over `p + q = n` of products of twisted modes on a series. -/
def pairSum (ψ : ℤ → Module.End ℂ V) (u : HahnSeries ℤ V) (n : ℕ) : HahnSeries ℤ V :=
  (2⁻¹ : ℂ) • ∑ p ∈ antidiagonal n, (p.1 : ℂ) • twisted ψ (-p.1) (twisted ψ (-p.2) u)

/-- Translation on the sums `pairSum`. -/
theorem vir_neg_one_pairSum {h : ℂ}
    (hL : ∀ m k : ℤ, L m * ψ k - ψ k * L m = -((m : ℂ) / 2 + k) • ψ (m + k)) {u : HahnSeries ℤ V}
    (hu : vir L h (-1) u = 0) (n : ℕ) :
    vir L h (-1) (pairSum ψ u n) = (n : ℂ) • (pairSum ψ u (n + 1) - pairSum ψ u n) := by
  set X : ℕ → ℕ → HahnSeries ℤ V := fun p q => twisted ψ (-p) (twisted ψ (-q) u) with hX
  have h1 : ∀ p q : ℕ, vir L h (-1) (X p q) = ((q : ℂ) + 1) • X p (q + 1) +
      ((p : ℂ) + 1) • X (p + 1) q - ((p : ℂ) + q) • X p q := by
    intro p q
    have e : ∀ i : ℕ, (-i + -1 : ℤ) = -((i + 1 : ℕ) : ℤ) := fun i => by push_cast; ring
    simp only [hX]
    rw [vir_neg_one_twisted hL, vir_neg_one_twisted hL, hu, map_zero, e, e]
    simp only [zero_smul, map_add, map_sub, map_smul, map_zero]
    push_cast
    module
  have h2 : ∑ p ∈ antidiagonal (n + 1), ((p.1 : ℂ) * p.2) • X p.1 p.2 =
      ∑ p ∈ antidiagonal n, ((p.1 : ℂ) * (p.2 + 1)) • X p.1 (p.2 + 1) := by
    rw [Nat.sum_antidiagonal_succ']
    simp
  have h3 : ∑ p ∈ antidiagonal (n + 1), ((p.1 : ℂ) * (p.1 - 1)) • X p.1 p.2 =
      ∑ p ∈ antidiagonal n, (((p.1 : ℂ) + 1) * p.1) • X (p.1 + 1) p.2 := by
    rw [Nat.sum_antidiagonal_succ]
    simp
  have h4 : ∑ p ∈ antidiagonal (n + 1), ((n : ℂ) * p.1) • X p.1 p.2 =
      ∑ p ∈ antidiagonal (n + 1), ((p.1 : ℂ) * p.2) • X p.1 p.2 +
        ∑ p ∈ antidiagonal (n + 1), ((p.1 : ℂ) * (p.1 - 1)) • X p.1 p.2 := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun p hp => ?_
    have : ((p.1 : ℂ) + p.2) = n + 1 := by exact_mod_cast mem_antidiagonal.1 hp
    rw [← add_smul]
    congr 1
    linear_combination -(p.1 : ℂ) * this
  have h5 : ∀ p ∈ antidiagonal n, (p.1 : ℂ) • vir L h (-1) (X p.1 p.2) =
      ((p.1 : ℂ) * (p.2 + 1)) • X p.1 (p.2 + 1) + (((p.1 : ℂ) + 1) * p.1) • X (p.1 + 1) p.2 -
        (n : ℂ) • (p.1 : ℂ) • X p.1 p.2 := fun p hp => by
    have : ((p.1 : ℂ) + p.2) = n := by exact_mod_cast mem_antidiagonal.1 hp
    rw [h1, ← this]
    module
  have h6 : ∀ i, pairSum ψ u i = (2⁻¹ : ℂ) • ∑ p ∈ antidiagonal i, (p.1 : ℂ) • X p.1 p.2 :=
    fun _ => rfl
  simp only [h6, map_smul, map_sum]
  rw [sum_congr rfl h5, sum_sub_distrib, sum_add_distrib, ← h2, ← h3, ← h4, ← smul_sum]
  simp only [mul_smul, ← smul_sum]
  module

variable (H : IsFock 0 ψ Ω) (hL : IsVirasoro 0 ψ L)

include H hL in
/-- The stress tensor on `exp (z L_{-1}) Ω`, in terms of the twisted modes. -/
theorem virasoro_sub_coeff_translate {n : ℕ} (hn : 0 < n) (d : ℕ) :
    L (-n) ((translate L Ω).coeff d) - L (-n - 1) ((translate L Ω).coeff (d - 1)) =
      (pairSum ψ (translate L Ω) n).coeff (d + n) := by
  have hL' := virasoro_mul_sub_of_isFock H hL
  have hu : ∀ i < 0, (translate L Ω).coeff i = 0 := fun i hi => coeff_translate_of_neg hi
  induction d generalizing n with
  | zero =>
    rw [Nat.cast_zero, zero_sub, coeff_translate_zero, hu (-1) (by norm_num), map_zero, sub_zero,
      zero_add, virasoro_neg_vacuum_eq_sum_antidiagonal H hL rfl hn, pairSum, coeff_smul, coeff_sum]
    refine congrArg _ (sum_congr rfl fun p hp => ?_)
    rw [HasAntidiagonal.mem_antidiagonal] at hp
    rw [coeff_smul, coeff_twisted_of_le (l := p.2), if_pos (by omega), coeff_twisted_of_le hu,
      if_pos (by omega), coeff_translate_zero]
    · omega
    · intro i hi
      rw [coeff_twisted_of_le hu (by omega), if_neg (by omega)]
    · omega
  | succ d ih =>
    have h1 := congrArg (fun u : HahnSeries ℤ V => u.coeff ((d + 1 : ℕ) + n))
      (vir_neg_one_pairSum hL' (vir_translate H hL le_rfl) n)
    simp only [coeff_vir, coeff_smul, coeff_sub] at h1
    have h2 := ih n.succ_pos
    have h3 : ∀ k j : ℤ, L (-1) (L k ((translate L Ω).coeff j)) =
        ((j : ℂ) + 1) • L k ((translate L Ω).coeff (j + 1)) +
          (-1 - k : ℂ) • L (k - 1) ((translate L Ω).coeff j) := fun k j => by
      have h4 := congrArg (fun T => T ((translate L Ω).coeff j))
        (H.virasoro_mul_virasoro_sub hL (Or.inl rfl) (-1) k)
      have h5 : (if -1 + k = 0 then (((-1 : ℤ) : ℂ) ^ 3 - (-1 : ℤ)) / 24 else 0) = 0 := by
        norm_num
      rw [h5, zero_smul, add_zero] at h4
      simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply] at h4
      rw [sub_eq_iff_eq_add.1 h4, apply_coeff_translate, map_smul, show -1 + k = k - 1 by ring]
      push_cast
      module
    rw [show (((d + 1 : ℕ) : ℤ) + n + -1) = d + n by push_cast; ring, ← ih hn,
      show (((d + 1 : ℕ) : ℤ) + n) = d + (n + 1 : ℕ) by push_cast; ring, ← h2, map_sub, h3,
      h3] at h1
    rw [show (-(n.succ : ℤ)) = -n - 1 by push_cast; ring, sub_add_cancel] at h1
    rw [show (((d + 1 : ℕ) : ℤ) + n) = d + (n + 1 : ℕ) by push_cast; ring,
      show ((d + 1 : ℕ) : ℤ) - 1 = d by push_cast; ring, Nat.cast_succ, ← sub_eq_zero]
    have h0 : ((d : ℂ) + 1) ≠ 0 := by exact_mod_cast d.succ_ne_zero
    refine (smul_eq_zero.1 (Eq.trans ?_ (sub_eq_zero.2 h1))).resolve_left h0
    push_cast
    module

end ComplementaryLemmas.SpinField

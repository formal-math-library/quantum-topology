import Canon.Lemmas.ComplementaryLemmas.SpinField.Pair
import Canon.Lemmas.ComplementaryLemmas.SpinField.Vacuum

/-!
# The translated ground state

The series `exp (z L_{-1}) Ω` of a ground state `Ω` of a free fermion with integral modes: it solves
the differential equations of a primary field that creates `Ω` from the vacuum, and the twisted
modes `twisted ψ j`, `j > 0`, kill it.
-/

open Finset HahnSeries

noncomputable section

namespace ComplementaryLemmas.SpinField

open Majorana

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The series `exp (z L_{-1}) Ω`. -/
def translate (L : ℤ → Module.End ℂ V) (Ω : V) : HahnSeries ℤ V :=
  ofSuppBddBelow
    (fun k => if 0 ≤ k then ((k.toNat.factorial : ℂ)⁻¹) • (L (-1) ^ k.toNat) Ω else 0)
    ⟨0, fun k hk => by by_contra h; exact hk (if_neg h)⟩

variable {ψ L : ℤ → Module.End ℂ V} {Ω : V}

theorem coeff_translate_of_neg {k : ℤ} (hk : k < 0) : (translate L Ω).coeff k = 0 :=
  if_neg (not_le.2 hk)

theorem coeff_translate_natCast (n : ℕ) :
    (translate L Ω).coeff n = ((n.factorial : ℂ)⁻¹) • (L (-1) ^ n) Ω :=
  if_pos (c := 0 ≤ (n : ℤ)) (e := (0 : V)) (Int.natCast_nonneg n)

theorem coeff_translate_zero : (translate L Ω).coeff 0 = Ω := by
  simpa using coeff_translate_natCast (L := L) (Ω := Ω) 0

/-- The differential equation of the exponential function. -/
theorem apply_coeff_translate (k : ℤ) :
    L (-1) ((translate L Ω).coeff k) = ((k : ℂ) + 1) • (translate L Ω).coeff (k + 1) := by
  rcases lt_trichotomy k (-1) with hk | rfl | hk
  · rw [coeff_translate_of_neg (by omega), coeff_translate_of_neg (by omega), map_zero, smul_zero]
  · rw [coeff_translate_of_neg (by omega)]
    simp
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ k by omega)
    rw [coeff_translate_natCast, ← Nat.cast_succ, coeff_translate_natCast, map_smul, smul_smul,
      Nat.factorial_succ, pow_succ', Module.End.mul_apply]
    congr 1
    have h1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
    have h2 : ((n.factorial : ℂ)) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    push_cast
    field_simp

variable (H : IsFock 0 ψ Ω) (hL : IsVirasoro 0 ψ L)

include H hL in
/-- The Virasoro modes `L_m` with `m ≥ -1` on the coefficients of `exp (z L_{-1}) Ω`. -/
theorem virasoro_coeff_translate {m : ℤ} (hm : -1 ≤ m) (p : ℕ) :
    L m ((translate L Ω).coeff p) =
      ((p : ℂ) - m + 16⁻¹ * (m + 1)) • (translate L Ω).coeff (p - m) := by
  induction p generalizing m with
  | zero =>
    rw [Nat.cast_zero, coeff_translate_zero]
    rcases lt_trichotomy m 0 with h | rfl | h
    · obtain rfl : m = -1 := by omega
      have := apply_coeff_translate (L := L) (Ω := Ω) 0
      rw [coeff_translate_zero] at this
      rw [this]
      norm_num
    · rw [H.virasoro_zero_vacuum hL, vacuumEnergy, if_pos rfl, sub_zero, coeff_translate_zero]
      norm_num
    · rw [H.virasoro_vacuum hL h, coeff_translate_of_neg (by omega), smul_zero]
  | succ p ih =>
    have h0 : ((p : ℂ) + 1) ≠ 0 := by exact_mod_cast p.succ_ne_zero
    have h1 := apply_coeff_translate (L := L) (Ω := Ω) p
    rcases eq_or_lt_of_le hm with rfl | hm'
    · have := apply_coeff_translate (L := L) (Ω := Ω) (p + 1 : ℕ)
      rw [this]
      push_cast
      rw [sub_neg_eq_add]
      congr 1
      ring
    · have h2 := congrArg (fun T => T ((translate L Ω).coeff p))
        (H.virasoro_mul_virasoro_sub hL (Or.inl rfl) m (-1))
      have h3 : (if m + -1 = 0 then ((m : ℂ) ^ 3 - m) / 24 else 0) = 0 := by
        split_ifs with h
        · obtain rfl : m = 1 := by omega
          norm_num
        · rfl
      rw [h3, zero_smul, add_zero] at h2
      simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply] at h2
      rw [h1, ih hm, ih (show -1 ≤ m + -1 by omega), map_smul, map_smul,
        apply_coeff_translate, sub_eq_iff_eq_add] at h2
      refine smul_right_injective V h0 ?_
      simp only
      push_cast at h2 ⊢
      rw [h2, show (p : ℤ) - (m + -1) = p + 1 - m by ring, show (p : ℤ) - m + 1 = p + 1 - m by ring]
      module

include H hL in
/-- `exp (z L_{-1}) Ω` solves the differential equations of a primary field of weight `1 / 16`. -/
theorem vir_translate {m : ℤ} (hm : -1 ≤ m) : vir L (16⁻¹ : ℂ) m (translate L Ω) = 0 := by
  ext k
  rw [coeff_vir, coeff_zero, sub_eq_zero]
  rcases lt_or_ge (k + m) 0 with hk | hk
  · rw [coeff_translate_of_neg hk, map_zero]
    rcases lt_or_ge k 0 with h | h
    · rw [coeff_translate_of_neg h, smul_zero]
    · obtain rfl : k = 0 := by omega
      obtain rfl : m = -1 := by omega
      norm_num
  · obtain ⟨p, hp⟩ := Int.eq_ofNat_of_zero_le hk
    have := virasoro_coeff_translate H hL hm p
    rw [← hp, add_sub_cancel_right] at this
    rw [this]
    congr 1
    have : ((k + m : ℤ) : ℂ) = (p : ℤ) := congrArg _ hp
    push_cast at this
    rw [← this]
    ring

/-- The modes of the Ramond sector anticommute to numbers. -/
theorem anticomm_of_isFock (H : IsFock 0 ψ Ω) (j k : ℤ) :
    ψ j * ψ k + ψ k * ψ j = if j + k = 0 then 1 else 0 := by
  rw [H.anticomm, add_zero]
  split_ifs <;> simp

include H hL in
/-- The commutators of the Ramond modes with the Virasoro modes. -/
theorem virasoro_mul_sub_of_isFock (m k : ℤ) :
    L m * ψ k - ψ k * L m = -((m : ℂ) / 2 + k) • ψ (m + k) := by
  rw [H.virasoro_mul_sub hL, neg_smul, Int.cast_zero, zero_div, add_zero]

include H hL in
/-- The twisted modes with positive number kill `exp (z L_{-1}) Ω`. -/
theorem twisted_translate {j : ℤ} (hj : 0 < j) : twisted ψ j (translate L Ω) = 0 := by
  have key : ∀ j : ℤ, 0 < j → ((j : ℂ) - 1) • twisted ψ (j - 1) (translate L Ω) = 0 →
      twisted ψ j (translate L Ω) = 0 := by
    intro j hj h0
    have h1 := vir_neg_one_twisted (h := (16⁻¹ : ℂ)) (virasoro_mul_sub_of_isFock H hL) j
      (translate L Ω)
    rw [vir_translate H hL le_rfl, map_zero, ← sub_eq_add_neg, ← sub_eq_add_neg, h0, zero_smul,
      add_zero, sub_zero, zero_add, add_zero] at h1
    have h2 : ∀ d : ℕ, (twisted ψ j (translate L Ω)).coeff (d - j) = 0 := by
      intro d
      induction d with
      | zero =>
        rw [coeff_twisted_of_le (l := 0) (fun i hi => coeff_translate_of_neg hi) (by simp),
          coeff_translate_zero, H.apply_vacuum j (by omega), ite_self]
      | succ d ih =>
        have h3 := congrArg (fun u : HahnSeries ℤ V => u.coeff ((d + 1 : ℕ) - j)) h1
        simp only [coeff_vir, coeff_smul] at h3
        rw [show ((d + 1 : ℕ) : ℤ) - j + -1 = d - j by push_cast; ring, ih, map_zero, zero_sub,
          neg_eq_iff_add_eq_zero, ← add_smul] at h3
        refine (smul_eq_zero.1 h3).resolve_left ?_
        push_cast
        have : ((d : ℂ) + 1) ≠ 0 := by exact_mod_cast d.succ_ne_zero
        intro h
        exact this (by linear_combination h)
    ext k
    rw [coeff_zero]
    rcases lt_or_ge (k + j) 0 with hk | hk
    · rw [coeff_twisted_of_le (l := 0) (fun i hi => coeff_translate_of_neg hi) (by omega),
        if_neg (by omega)]
    · obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le hk
      rw [show k = d - j by omega, h2]
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = n + 1 := ⟨(j - 1).toNat, by omega⟩
  induction n with
  | zero => exact key _ hj (by simp)
  | succ n ih =>
    refine key _ hj ?_
    rw [show ((n + 1 : ℕ) : ℤ) + 1 - 1 = n + 1 by push_cast; ring, ih (by omega), smul_zero]

end ComplementaryLemmas.SpinField

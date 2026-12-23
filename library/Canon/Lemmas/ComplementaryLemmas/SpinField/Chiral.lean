import Canon.Lemmas.ComplementaryLemmas.Majorana.SpinField
import Canon.Lemmas.ComplementaryLemmas.SpinField.Adjoint

/-!
# The chiral components of the spin field

The chiral spin field from the Neveu-Schwarz to the Ramond sector has integral and half-integral
exponents. Its adjoint is the chiral spin field from the Ramond to the Neveu-Schwarz sector, with
exponents in `-1 / 8 + ℤ` on the way to the even states and in `3 / 8 + ℤ` on the way to the odd
states. Both are primary of weight `1 / 16`.

## Main definitions

* `ComplementaryLemmas.SpinField.spinCoeff`: from the Neveu-Schwarz to the Ramond sector.
* `ComplementaryLemmas.SpinField.dualCoeff`: from the Ramond to the Neveu-Schwarz sector.
-/

open Finset MajoranaFermion FermionSector

noncomputable section

namespace ComplementaryLemmas.SpinField

open Majorana

open Classical in
/-- The coefficient of `z ^ a` in the chiral spin field on the Neveu-Schwarz sector. -/
def spinCoeff (a : ℝ) : SectorSpace neveuSchwarz →ₗ[ℂ] SectorSpace ramond :=
  if h : ∃ n : ℤ, a = n then spinMode h.choose
  else if h : ∃ n : ℤ, a = n + 1 / 2 then spinHalfMode h.choose else 0

/-- The coefficients of the integral powers. -/
theorem spinCoeff_intCast (n : ℤ) : spinCoeff n = spinMode n := by
  have h : ∃ k : ℤ, (n : ℝ) = k := ⟨n, rfl⟩
  rw [spinCoeff, dif_pos h, ← Int.cast_injective (α := ℝ) h.choose_spec]

/-- A half-integer is not an integer. -/
theorem add_half_ne (m n : ℤ) : (n : ℝ) + 1 / 2 ≠ m := fun h => by
  have h1 : ((2 * n + 1 : ℤ) : ℝ) = (2 * m : ℤ) := by push_cast; linarith
  have := Int.cast_injective h1
  omega

/-- The coefficients of the half-integral powers. -/
theorem spinCoeff_intCast_add_half (n : ℤ) : spinCoeff (n + 1 / 2) = spinHalfMode n := by
  have h : ∃ k : ℤ, (n : ℝ) + 1 / 2 = k + 1 / 2 := ⟨n, rfl⟩
  rw [spinCoeff, dif_neg fun ⟨m, hm⟩ => add_half_ne m n hm, dif_pos h,
    ← Int.cast_injective (α := ℝ) (add_right_cancel h.choose_spec)]

/-- Only integral and half-integral powers occur. -/
theorem spinCoeff_of_forall_ne {a : ℝ} (h : ∀ n : ℤ, a ≠ n) (h' : ∀ n : ℤ, a ≠ n + 1 / 2) :
    spinCoeff a = 0 := by
  rw [spinCoeff, dif_neg (not_exists.2 h), dif_neg (not_exists.2 h')]

/-- The exponents of the chiral spin field. -/
theorem spinCoeff_cases (a : ℝ) :
    (∃ n : ℤ, a = n) ∨ (∃ n : ℤ, a = n + 1 / 2) ∨ ∀ m : ℤ, spinCoeff (a - m) = 0 := by
  by_cases h : ∃ n : ℤ, a = n
  · exact Or.inl h
  by_cases h' : ∃ n : ℤ, a = n + 1 / 2
  · exact Or.inr (Or.inl h')
  refine Or.inr (Or.inr fun m => spinCoeff_of_forall_ne (fun n hn => h ⟨n + m, ?_⟩)
    fun n hn => h' ⟨n + m, ?_⟩)
  · push_cast; linarith
  · push_cast; linarith

/-- **The chiral spin field is primary of weight `1 / 16`.** -/
theorem virasoroMode_spinCoeff (m : ℤ) (a : ℝ) (v : SectorSpace neveuSchwarz) :
    virasoroMode ramond m (spinCoeff a v) - spinCoeff a (virasoroMode neveuSchwarz m v) =
      ((a - m + 1 / 16 * (m + 1) : ℝ) : ℂ) • spinCoeff (a - m) v := by
  rcases spinCoeff_cases a with ⟨n, rfl⟩ | ⟨n, rfl⟩ | h
  · rw [← Int.cast_sub, spinCoeff_intCast, spinCoeff_intCast, virasoroMode_spinMode]
    congr 1
    push_cast
    ring
  · rw [show (n : ℝ) + 1 / 2 - m = (n - m : ℤ) + 1 / 2 by push_cast; ring,
      spinCoeff_intCast_add_half, spinCoeff_intCast_add_half, virasoroMode_spinHalfMode]
    congr 1
    push_cast
    ring
  · have h0 := h 0
    rw [Int.cast_zero, sub_zero] at h0
    simp only [h0, h m, LinearMap.zero_apply, map_zero, sub_zero]
    exact (smul_zero (A := SectorSpace ramond) (_ : ℂ)).symm

/-- The values of the chiral spin field are even. -/
theorem spinCoeff_mem_evenStates (a : ℝ) (v : SectorSpace neveuSchwarz) :
    spinCoeff a v ∈ evenStates ramond := by
  rw [spinCoeff]
  split_ifs
  · exact spinMode_mem_evenStates _ _
  · exact spinHalfMode_mem_evenStates _ _
  · exact zero_mem _

open Classical in
/-- The sign with which the parity of the Neveu-Schwarz sector acts on a coefficient. -/
def spinSign (a : ℝ) : ℂ := if ∃ n : ℤ, a = n then 1 else -1

/-- The sign squares to one. -/
theorem spinSign_mul_self (a : ℝ) : spinSign a * spinSign a = 1 := by
  rw [spinSign]
  split_ifs <;> norm_num

/-- The sign depends on the exponent modulo integers. -/
theorem spinSign_add_intCast (a : ℝ) (n : ℤ) : spinSign (a + n) = spinSign a := by
  have h : (∃ m : ℤ, a + n = m) ↔ ∃ m : ℤ, a = m :=
    ⟨fun ⟨m, hm⟩ => ⟨m - n, by push_cast; linarith⟩, fun ⟨m, hm⟩ => ⟨m + n, by push_cast; linarith⟩⟩
  by_cases h' : ∃ m : ℤ, a = m
  · rw [spinSign, spinSign, if_pos (h.2 h'), if_pos h']
  · rw [spinSign, spinSign, if_neg fun h1 => h' (h.1 h1), if_neg h']

/-- The integral powers occur on the even states, the half-integral ones on the odd states. -/
theorem spinCoeff_parity (a : ℝ) (v : SectorSpace neveuSchwarz) :
    spinCoeff a (parity neveuSchwarz v) = spinSign a • spinCoeff a v := by
  rcases spinCoeff_cases a with ⟨n, rfl⟩ | ⟨n, rfl⟩ | h
  · rw [spinCoeff_intCast, spinMode_parity, spinSign, if_pos ⟨n, rfl⟩]
    exact (one_smul ℂ (spinMode n v)).symm
  · rw [spinCoeff_intCast_add_half, spinHalfMode_parity, spinSign,
      if_neg fun ⟨m, hm⟩ => add_half_ne m n hm]
    exact (neg_one_smul ℂ (spinHalfMode n v)).symm
  · have h0 := h 0
    rw [Int.cast_zero, sub_zero] at h0
    simp only [h0, LinearMap.zero_apply]
    exact (smul_zero (A := SectorSpace ramond) (_ : ℂ)).symm

/-- The energy of a state with occupied modes `S`. -/
theorem virasoroMode_zero_occupied (S : Finset ℕ) :
    virasoroMode neveuSchwarz 0 (occupied S) = (∑ n ∈ S, (n + 1 / 2 : ℂ)) • occupied S := by
  refine ((isFock neveuSchwarz).virasoro_zero_state (isVirasoro neveuSchwarz) S).trans ?_
  rw [vacuumEnergy, if_neg (by decide), zero_add, show neveuSchwarz.shift = 1 from rfl,
    Int.cast_one]
  rfl

/-- The energy is a real number. -/
theorem energy_re {S : Finset ℕ} {c : ℂ} (h : ∑ n ∈ S, (n + 1 / 2 : ℂ) = c) :
    ∑ n ∈ S, (n + 1 / 2 : ℝ) = c.re := by
  rw [← h, ← Complex.ofReal_re (∑ n ∈ S, (n + 1 / 2 : ℝ))]
  push_cast
  rfl

/-- Finitely many sets of modes have a given energy. -/
theorem finite_energy (c : ℂ) : {S : Finset ℕ | ∑ n ∈ S, (n + 1 / 2 : ℂ) = c}.Finite := by
  obtain ⟨N, hN⟩ := exists_nat_gt c.re
  refine (finite_toSet (range N).powerset).subset fun S hS => ?_
  rw [mem_coe, mem_powerset]
  intro n hn
  have h := energy_re hS
  have h1 := single_le_sum (f := fun n : ℕ => (n + 1 / 2 : ℝ)) (fun n _ => by positivity) hn
  rw [mem_range, ← Nat.cast_lt (α := ℝ)]
  linarith

/-- The energies for which a coefficient of the spin field has a matrix element. -/
theorem energy_eq_of_form_ne_zero {a : ℝ} {c : ℂ} {u : SectorSpace ramond}
    (hu : virasoroMode ramond 0 u = c • u) {S : Finset ℕ}
    (hS : form ramond u (spinCoeff a (occupied S)) ≠ 0) :
    ∑ n ∈ S, (n + 1 / 2 : ℂ) = c - 1 / 16 - a := by
  have h1 := virasoroMode_spinCoeff 0 a (occupied S)
  rw [virasoroMode_zero_occupied, (spinCoeff a).map_smul, Int.cast_zero, sub_zero,
    sub_eq_iff_eq_add] at h1
  have h2 := form_virasoroMode 0 u (spinCoeff a (occupied S))
  rw [neg_zero, h1, hu, (form ramond).map_smul, map_add, (form ramond u).map_smul,
    (form ramond u).map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    ← add_mul] at h2
  have h3 := mul_right_cancel₀ hS h2
  push_cast at h3
  linear_combination -h3

/-- A state of the Ramond sector sees the spin field on finitely many of the orthonormal states. -/
theorem finite_form_spinCoeff (a : ℝ) (u : SectorSpace ramond) :
    {S | form ramond u (spinCoeff a (occupied S)) ≠ 0}.Finite := by
  have hu : u ∈ ⨆ m : ℕ, (virasoroMode ramond 0).eigenspace (16⁻¹ + m : ℂ) :=
    iSup_eigenspace_ramond ▸ Submodule.mem_top
  induction hu using Submodule.iSup_induction' with
  | zero => simp
  | add u v _ _ hu hv =>
    refine (hu.union hv).subset fun S hS => ?_
    by_contra h
    rw [Set.mem_union, not_or, Set.mem_ofPred_eq, Set.mem_ofPred_eq, not_not, not_not] at h
    exact hS (by rw [map_add, LinearMap.add_apply, h.1, h.2, add_zero])
  | mem m u hu =>
    exact (finite_energy _).subset fun S hS =>
      energy_eq_of_form_ne_zero (Module.End.mem_eigenspace_iff.1 hu) hS

/-- The coefficient of `z ^ b` in the chiral spin field on the Ramond sector: the adjoint of the
field on the Neveu-Schwarz sector. -/
def dualCoeff (b : ℝ) : SectorSpace ramond →ₗ[ℂ] SectorSpace neveuSchwarz :=
  represent ((spinCoeff (-b - 1 / 8)).dualMap ∘ₗ form ramond) (finite_form_spinCoeff (-b - 1 / 8))

/-- The adjoint of the spin field. -/
theorem form_dualCoeff (b : ℝ) (u : SectorSpace ramond) (v : SectorSpace neveuSchwarz) :
    form neveuSchwarz (dualCoeff b u) v = form ramond u (spinCoeff (-b - 1 / 8) v) :=
  form_represent _ _ u v

/-- **The adjoint of the spin field is primary of weight `1 / 16`.** -/
theorem virasoroMode_dualCoeff (m : ℤ) (b : ℝ) (u : SectorSpace ramond) :
    virasoroMode neveuSchwarz m (dualCoeff b u) - dualCoeff b (virasoroMode ramond m u) =
      ((b - m + 1 / 16 * (m + 1) : ℝ) : ℂ) • dualCoeff (b - m) u := by
  rw [← sub_eq_zero]
  refine eq_zero_of_form fun v => ?_
  have h := virasoroMode_spinCoeff (-m) (-b - 1 / 8) v
  rw [show -b - 1 / 8 - ((-m : ℤ) : ℝ) = -(b - m) - 1 / 8 by push_cast; ring] at h
  have h1 := congrArg (form ramond u) h
  rw [map_sub, (form ramond u).map_smul, smul_eq_mul] at h1
  simp only [map_sub, LinearMap.sub_apply, (form neveuSchwarz).map_smul, LinearMap.smul_apply,
    form_virasoroMode, form_dualCoeff, smul_eq_mul]
  push_cast at h1 ⊢
  linear_combination -h1

/-- The parity of the values of the adjoint. -/
theorem parity_dualCoeff (b : ℝ) (u : SectorSpace ramond) :
    parity neveuSchwarz (dualCoeff b u) = spinSign (-b - 1 / 8) • dualCoeff b u := by
  rw [← sub_eq_zero]
  refine eq_zero_of_form fun v => ?_
  simp only [map_sub, LinearMap.sub_apply, (form neveuSchwarz).map_smul, LinearMap.smul_apply,
    form_parity, form_dualCoeff, spinCoeff_parity, (form ramond u).map_smul, sub_self]

/-- The adjoint of the spin field in the presence of one set of modes of the right energy. -/
theorem dualCoeff_eq_smul_occupied {b : ℝ} {c : ℂ} {u : SectorSpace ramond}
    (hu : virasoroMode ramond 0 u = c • u) {S : Finset ℕ}
    (hS : ∀ S' : Finset ℕ, ∑ n ∈ S', (n + 1 / 2 : ℂ) = c + 1 / 16 + b → S' = S) :
    dualCoeff b u = form ramond u (spinCoeff (-b - 1 / 8) (occupied S)) • occupied S := by
  rw [← sub_eq_zero]
  refine eq_zero_of_form fun w => LinearMap.congr_fun (g := 0)
    (LinearMap.ext_on_range span_occupied fun S' => ?_) w
  rw [map_sub, LinearMap.sub_apply, (form neveuSchwarz).map_smul, LinearMap.smul_apply,
    form_dualCoeff, form_occupied, smul_eq_mul, LinearMap.zero_apply, sub_eq_zero]
  split_ifs with h
  · rw [h, mul_one]
  · rw [mul_zero]
    by_contra h0
    refine h (hS S' ((energy_eq_of_form_ne_zero hu h0).trans ?_)).symm
    push_cast
    ring

/-- Only the vacuum of the Neveu-Schwarz sector has energy zero. -/
theorem eq_empty_of_energy {S : Finset ℕ} (h : ∑ n ∈ S, (n + 1 / 2 : ℂ) = 0) : S = ∅ := by
  refine eq_empty_of_forall_notMem fun n hn => ?_
  have h2 := (sum_eq_zero_iff_of_nonneg fun n _ => by positivity).1 (energy_re h) n hn
  have h3 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

/-- Only the state of the lowest mode has energy `1 / 2`. -/
theorem eq_singleton_of_energy {S : Finset ℕ} (h : ∑ n ∈ S, (n + 1 / 2 : ℂ) = 1 / 2) :
    S = {0} := by
  have h1 : ∑ n ∈ S, (n + 1 / 2 : ℝ) = 1 / 2 := (energy_re h).trans (by norm_num)
  refine eq_singleton_iff_nonempty_unique_mem.2 ⟨nonempty_iff_ne_empty.2 fun h0 => ?_, ?_⟩
  · rw [h0, sum_empty] at h1
    norm_num at h1
  · intro n hn
    have h2 := single_le_sum (f := fun n : ℕ => (n + 1 / 2 : ℝ)) (fun n _ => by positivity) hn
    have h3 : (n : ℝ) ≤ 0 := by linarith
    exact Nat.le_zero.1 (by exact_mod_cast h3)

/-- The energy of the ground state of the Ramond sector. -/
theorem virasoroMode_zero_vacuum_ramond :
    virasoroMode ramond 0 (vacuum ramond) = (1 / 16 : ℂ) • vacuum ramond := by
  refine ((isFock ramond).virasoro_zero_vacuum (isVirasoro ramond)).trans ?_
  rw [vacuumEnergy, if_pos (show ramond.shift = 0 from rfl), one_div]

/-- **The spin field takes the ground state of the Ramond sector to the vacuum.** -/
theorem dualCoeff_vacuum : dualCoeff (-(1 / 8)) (vacuum ramond) = vacuum neveuSchwarz := by
  rw [dualCoeff_eq_smul_occupied (S := ∅) virasoroMode_zero_vacuum_ramond fun S hS =>
    eq_empty_of_energy (hS.trans (by push_cast; ring)), occupied_empty,
    show -(-(1 / 8 : ℝ)) - 1 / 8 = (0 : ℤ) by norm_num, spinCoeff_intCast, spinMode_zero_vacuum,
    form_vacuum, expectation_vacuum]
  exact one_smul ℂ (vacuum neveuSchwarz)

/-- The state of one fermion. -/
theorem occupied_singleton : occupied {0} = mode neveuSchwarz (-1) • vacuum neveuSchwarz := by
  rw [← insert_empty_eq, occupied_insert fun n hn => absurd hn (notMem_empty n), occupied_empty]
  norm_num

/-- **The spin field takes the ground state of the Ramond sector to the state of one fermion.** -/
theorem dualCoeff_vacuum_fermion : dualCoeff (3 / 8) (vacuum ramond) =
    -(((√2 : ℝ) : ℂ)⁻¹ • mode neveuSchwarz (-1) • vacuum neveuSchwarz) := by
  rw [dualCoeff_eq_smul_occupied (S := {0}) virasoroMode_zero_vacuum_ramond fun S hS =>
    eq_singleton_of_energy (hS.trans (by push_cast; ring)), occupied_singleton,
    show -(3 / 8 : ℝ) - 1 / 8 = (-1 : ℤ) + 1 / 2 by norm_num, spinCoeff_intCast_add_half,
    spinHalfMode_mode_smul_vacuum, map_neg, (form ramond _).map_smul, form_vacuum,
    expectation_vacuum, smul_eq_mul, mul_one]
  exact neg_smul (R := ℂ) _ (mode neveuSchwarz (-1) • vacuum neveuSchwarz)

end ComplementaryLemmas.SpinField

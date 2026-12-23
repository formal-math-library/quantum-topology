import Canon.Lemmas.ComplementaryLemmas.Majorana.Weights
import Canon.Lemmas.ComplementaryLemmas.SpinField.Expectation
import Canon.Lemmas.ComplementaryLemmas.SpinField.Vacuum

/-!
# The invariant form on the states of a free fermion

The states of a sector of a free fermion have a symmetric bilinear form for which the adjoint of the
mode `ψ_r` is `ψ_{-r}` and that of `L_m` is `L_{-m}`. In the Neveu-Schwarz sector the states with
finitely many occupied modes are orthonormal.

## Main results

* `ComplementaryLemmas.SpinField.form`: the form.
* `ComplementaryLemmas.SpinField.form_virasoroMode`: the adjoints of the Virasoro modes.
-/

open Finset MajoranaFermion

noncomputable section

namespace ComplementaryLemmas.SpinField

open Majorana

variable {s : FermionSector}

/-- A functional that vanishes on the created states is determined by its values on the ground
states. -/
theorem functional_eq_zero {f : SectorSpace s →ₗ[ℂ] ℂ}
    (hf : ∀ k, 2 * k + s.shift < 0 → ∀ v, f (mode s k • v) = 0) (h0 : f (vacuum s) = 0)
    (h1 : f (mode s 0 • vacuum s) = 0) : f = 0 := by
  refine LinearMap.ext_on_range (span_state s) fun S => ?_
  rw [LinearMap.zero_apply]
  induction S using Finset.induction_on_max with
  | empty => rw [state_empty, h0]
  | insert a S ha _ =>
    rw [state_insert ha]
    rcases Nat.eq_zero_or_pos a with rfl | h
    · obtain rfl : S = ∅ := eq_empty_of_forall_notMem fun n hn => Nat.not_lt_zero n (ha n hn)
      rw [state_empty]
      rcases shift_eq s with h | h
      · rw [h]; exact h1
      · exact hf _ (by rw [h]; norm_num) _
    · exact hf _ (by have := shift_eq s; omega) _

/-- The invariant form. -/
def form (s : FermionSector) : SectorSpace s →ₗ[ℂ] Module.Dual ℂ (SectorSpace s) :=
  liftSector (s := s) (b := fun k => (op s (-k - s.shift)).dualMap) (m := expectation s)
    (fun j k => LinearMap.ext fun f => LinearMap.ext fun v => by
      have h := congrArg (fun T => f (T v)) ((isFock s).anticomm (-k - s.shift) (-j - s.shift))
      simp only [LinearMap.add_apply, map_add, Module.End.mul_apply, LinearMap.smul_apply,
        map_smul, Module.End.one_apply] at h
      refine h.trans ?_
      by_cases h0 : j + k + s.shift = 0
      · rw [if_pos (by omega), if_pos h0, one_smul]
        rfl
      · rw [if_neg (by omega), if_neg h0, zero_smul]
        rfl)
    (fun k hk => LinearMap.ext fun v => expectation_mode_smul (by omega) v)

/-- The form on the vacuum is the vacuum expectation value. -/
theorem form_vacuum (v : SectorSpace s) : form s (vacuum s) v = expectation s v :=
  LinearMap.congr_fun (liftSector_vacuum _ _) v

/-- The adjoints of the modes. -/
theorem form_mode_smul (k : ℤ) (v w : SectorSpace s) :
    form s (mode s k • v) w = form s v (mode s (-k - s.shift) • w) :=
  LinearMap.congr_fun (liftSector_mode_smul _ _ k v) w

/-- The form is symmetric. -/
theorem form_comm (v w : SectorSpace s) : form s v w = form s w v := by
  have key := (isFock s).eq_top (LinearMap.ker (form s - (form s).flip)) ?_ fun k v hv => ?_
  · have hv : v ∈ (⊤ : Submodule ℂ (SectorSpace s)) := Submodule.mem_top
    rw [← key, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at hv
    exact LinearMap.congr_fun hv w
  · rw [LinearMap.mem_ker, LinearMap.sub_apply]
    refine functional_eq_zero (fun k hk v => ?_) ?_ ?_
    · have h : mode s (-k - s.shift) • vacuum s = 0 := (isFock s).apply_vacuum _ (by omega)
      rw [LinearMap.sub_apply, LinearMap.flip_apply, form_vacuum, expectation_mode_smul hk,
        form_mode_smul, h, map_zero, sub_zero]
    · rw [LinearMap.sub_apply, LinearMap.flip_apply, sub_self]
    · rw [LinearMap.sub_apply, LinearMap.flip_apply, form_mode_smul, form_vacuum, form_vacuum,
        expectation_mode_smul_vacuum, expectation_mode_smul_vacuum, sub_zero]
  · rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at hv ⊢
    have h1 : ∀ w, form s v w = form s w v := LinearMap.congr_fun hv
    refine LinearMap.ext fun w => ?_
    change form s (mode s k • v) w = form s w (mode s k • v)
    have h2 := form_mode_smul (-k - s.shift) w v
    rw [show -(-k - s.shift) - s.shift = k by ring] at h2
    rw [form_mode_smul, h1, h2]

/-- The expectation value of the energy. -/
theorem expectation_virasoroMode_zero (v : SectorSpace s) :
    expectation s (virasoroMode s 0 v) = vacuumEnergy s.shift * expectation s v := by
  have h : ∀ k v, virasoroMode s 0 (mode s k • v) =
      mode s k • virasoroMode s 0 v - (k + s.shift / 2 : ℂ) • mode s k • v := fun k v => by
    have := virasoroMode_mode_smul 0 k v
    rw [Int.cast_zero, zero_div, zero_add, zero_add] at this
    rw [sub_eq_iff_eq_add.1 this, neg_add_eq_sub]
  have h0 := (isFock s).virasoro_zero_vacuum (isVirasoro s)
  have key := functional_eq_zero
    (f := expectation s ∘ₗ virasoroMode s 0 - vacuumEnergy s.shift • expectation s)
    (fun k hk v => ?_) ?_ ?_
  · exact sub_eq_zero.1 (LinearMap.congr_fun key v)
  · rw [LinearMap.sub_apply, LinearMap.comp_apply, h, map_sub, (expectation s).map_smul,
      LinearMap.smul_apply, expectation_mode_smul hk, expectation_mode_smul hk, smul_zero,
      smul_zero, sub_zero, sub_zero]
  · rw [LinearMap.sub_apply, LinearMap.comp_apply, h0, map_smul, LinearMap.smul_apply, sub_self]
  · rw [LinearMap.sub_apply, LinearMap.comp_apply, h, h0, map_sub, (expectation s).map_smul,
      LinearMap.smul_apply, smul_comm (mode s 0) (vacuumEnergy s.shift), (expectation s).map_smul,
      expectation_mode_smul_vacuum, smul_zero, smul_zero, sub_zero, sub_zero]

/-- Only the states with the energy of the vacuum have an expectation value. -/
theorem expectation_eq_zero {v : SectorSpace s} {c : ℂ} (hv : virasoroMode s 0 v = c • v)
    (hc : c ≠ vacuumEnergy s.shift) : expectation s v = 0 := by
  have h := expectation_virasoroMode_zero v
  rw [hv, map_smul, smul_eq_mul, ← sub_eq_zero, ← sub_mul] at h
  exact (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 hc)

/-- The expectation value is even. -/
theorem expectation_parity (v : SectorSpace s) : expectation s (parity s v) = expectation s v := by
  have key := functional_eq_zero (f := expectation s ∘ₗ parity s - expectation s)
    (fun k hk v => ?_) ?_ ?_
  · exact sub_eq_zero.1 (LinearMap.congr_fun key v)
  · rw [LinearMap.sub_apply, LinearMap.comp_apply, parity_mode_smul, map_neg,
      expectation_mode_smul hk, expectation_mode_smul hk, neg_zero, sub_zero]
  · rw [LinearMap.sub_apply, LinearMap.comp_apply, parity_vacuum, sub_self]
  · rw [LinearMap.sub_apply, LinearMap.comp_apply, parity_mode_smul, map_neg, parity_vacuum,
      expectation_mode_smul_vacuum, neg_zero, sub_zero]

/-- The expectation value of an odd state is zero. -/
theorem expectation_mode_smul_of_even {v : SectorSpace s} (hv : parity s v = v) (k : ℤ) :
    expectation s (mode s k • v) = 0 := by
  have h := expectation_parity (mode s k • v)
  rw [parity_mode_smul, hv, map_neg] at h
  exact self_eq_neg.1 h.symm

/-- The adjoints of the Virasoro modes. -/
theorem form_virasoroMode (m : ℤ) (v w : SectorSpace s) :
    form s (virasoroMode s m v) w = form s v (virasoroMode s (-m) w) := by
  let D : SectorSpace s →ₗ[ℂ] Module.Dual ℂ (SectorSpace s) :=
    form s ∘ₗ virasoroMode s m - (virasoroMode s (-m)).dualMap ∘ₗ form s
  have hD' : ∀ v w, D v w = form s (virasoroMode s m v) w - form s v (virasoroMode s (-m) w) :=
    fun _ _ => rfl
  have hD : ∀ k v w, D (mode s k • v) w = D v (mode s (-k - s.shift) • w) := fun k v w => by
    have h1 := virasoroMode_mode_smul m k v
    have h2 := virasoroMode_mode_smul (-m) (-k - s.shift) w
    rw [sub_eq_iff_eq_add] at h1 h2
    rw [hD', hD', h1, h2]
    simp only [map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply, (form s).map_smul,
      (form s v).map_smul, LinearMap.smul_apply, form_mode_smul, smul_eq_mul]
    rw [show -(m + k) - s.shift = -m + (-k - s.shift) by ring]
    push_cast
    ring
  have hΩ : ∀ m, expectation s (virasoroMode s m (vacuum s)) =
      if m = 0 then vacuumEnergy s.shift else 0 := fun m => by
    split_ifs with h
    · rw [h, expectation_virasoroMode_zero, expectation_vacuum, mul_one]
    · refine expectation_eq_zero ((isFock s).virasoro_zero_virasoro_vacuum (isVirasoro s) m) ?_
      simpa using h
  have hP : ∀ m, parity s (virasoroMode s m (vacuum s)) = virasoroMode s m (vacuum s) := fun m =>
    (LinearMap.congr_fun (parity_mul_virasoroMode s m) (vacuum s)).trans
      (congrArg (virasoroMode s m) (parity_vacuum s))
  have key := (isFock s).eq_top (LinearMap.ker D) ?_ fun k v hv => ?_
  · have hv : v ∈ (⊤ : Submodule ℂ (SectorSpace s)) := Submodule.mem_top
    rw [← key, LinearMap.mem_ker] at hv
    exact sub_eq_zero.1 (LinearMap.congr_fun hv w)
  · rw [LinearMap.mem_ker]
    refine functional_eq_zero (fun k hk v => ?_) ?_ ?_
    · have h1 := hD (-k - s.shift) (vacuum s) v
      have h2 : mode s (-k - s.shift) • vacuum s = 0 := (isFock s).apply_vacuum _ (by omega)
      rw [h2, map_zero, LinearMap.zero_apply, show -(-k - s.shift) - s.shift = k by ring] at h1
      exact h1.symm
    · rw [hD', form_comm, form_vacuum, form_vacuum, hΩ, hΩ]
      simp
    · have h1 := virasoroMode_mode_smul (-m) 0 (vacuum s)
      rw [sub_eq_iff_eq_add] at h1
      rw [hD', form_comm, form_mode_smul, form_vacuum, form_vacuum,
        expectation_mode_smul_of_even (hP m), h1, map_add, map_neg, (expectation s).map_smul,
        expectation_mode_smul_vacuum, expectation_mode_smul_of_even (hP _)]
      simp
  · rw [LinearMap.mem_ker] at hv ⊢
    exact LinearMap.ext fun w => (hD k v w).trans (LinearMap.congr_fun hv _)

/-- The parity is its own adjoint. -/
theorem form_parity (v w : SectorSpace s) : form s (parity s v) w = form s v (parity s w) := by
  have key := (isFock s).eq_top
    (LinearMap.ker (form s ∘ₗ parity s - (parity s).dualMap ∘ₗ form s)) ?_ fun k v hv => ?_
  · have hv : v ∈ (⊤ : Submodule ℂ (SectorSpace s)) := Submodule.mem_top
    rw [← key, LinearMap.mem_ker] at hv
    exact sub_eq_zero.1 (LinearMap.congr_fun hv w)
  · rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
    refine LinearMap.ext fun w => ?_
    change form s (parity s (vacuum s)) w = form s (vacuum s) (parity s w)
    rw [parity_vacuum, form_vacuum, form_vacuum, expectation_parity]
  · rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at hv ⊢
    refine LinearMap.ext fun w => ?_
    have h : ∀ w, form s (parity s v) w = form s v (parity s w) := LinearMap.congr_fun hv
    change form s (parity s (mode s k • v)) w = form s (mode s k • v) (parity s w)
    rw [parity_mode_smul, map_neg, LinearMap.neg_apply, form_mode_smul, form_mode_smul, h,
      parity_mode_smul, map_neg, neg_neg]

open FermionSector

/-- The state of the Neveu-Schwarz sector with occupied modes `S`. -/
def occupied (S : Finset ℕ) : SectorSpace neveuSchwarz :=
  state neveuSchwarz.shift (op neveuSchwarz) (vacuum neveuSchwarz) S

/-- The states with finitely many occupied modes span the Neveu-Schwarz sector. -/
theorem span_occupied : Submodule.span ℂ (Set.range occupied) = ⊤ := span_state neveuSchwarz

/-- No mode is occupied in the vacuum. -/
theorem occupied_empty : occupied ∅ = vacuum neveuSchwarz := state_empty

/-- The creation of one more mode. -/
theorem occupied_insert {S : Finset ℕ} {a : ℕ} (h : ∀ n ∈ S, n < a) :
    occupied (insert a S) = mode neveuSchwarz (-a - 1) • occupied S := state_insert h

/-- The annihilation of a mode that is not occupied. -/
theorem mode_smul_occupied {S : Finset ℕ} {a : ℕ} (h : ∀ n ∈ S, n < a) :
    mode neveuSchwarz a • occupied S = 0 := by
  induction S using Finset.induction_on_max with
  | empty =>
    rw [occupied_empty]
    exact (isFock neveuSchwarz).apply_vacuum _ (by
      rw [show neveuSchwarz.shift = 1 from rfl]; omega)
  | insert b S hb ih =>
    have hba := h b (mem_insert_self b S)
    have h1 := apply_apply_swap (isFock neveuSchwarz) (j := a) (k := -b - 1) (by
      rw [show neveuSchwarz.shift = 1 from rfl]; omega) (occupied S)
    rw [occupied_insert hb]
    refine h1.trans ?_
    change -(mode neveuSchwarz (-b - 1) • mode neveuSchwarz a • occupied S) = 0
    rw [ih fun n hn => (hb n hn).trans hba, smul_zero, neg_zero]

/-- The annihilation of the highest occupied mode. -/
theorem mode_smul_occupied_insert {S : Finset ℕ} {a : ℕ} (h : ∀ n ∈ S, n < a) :
    mode neveuSchwarz a • occupied (insert a S) = occupied S := by
  have h1 := LinearMap.congr_fun ((isFock neveuSchwarz).anticomm a (-a - 1)) (occupied S)
  rw [if_pos (by rw [show neveuSchwarz.shift = 1 from rfl]; omega)] at h1
  have h2 : mode neveuSchwarz a • mode neveuSchwarz (-a - 1) • occupied S +
    mode neveuSchwarz (-a - 1) • mode neveuSchwarz a • occupied S = occupied S :=
      h1.trans (one_smul ℂ (occupied S))
  rwa [mode_smul_occupied h, smul_zero, add_zero, ← occupied_insert h] at h2

/-- **The states with finitely many occupied modes are orthonormal.** -/
theorem form_occupied (S S' : Finset ℕ) :
    form neveuSchwarz (occupied S) (occupied S') = if S = S' then 1 else 0 := by
  have h0 : ∀ (a : ℕ) (S : Finset ℕ), (∀ n ∈ S, n < a) →
      form neveuSchwarz (vacuum neveuSchwarz) (occupied (insert a S)) = 0 := fun a S ha => by
    rw [occupied_insert ha, form_vacuum, expectation_mode_smul (by
      rw [show neveuSchwarz.shift = 1 from rfl]; omega)]
  have h1 : ∀ (a : ℕ) (S : Finset ℕ) (v : SectorSpace neveuSchwarz), (∀ n ∈ S, n < a) →
      form neveuSchwarz (occupied (insert a S)) v =
        form neveuSchwarz (occupied S) (mode neveuSchwarz a • v) := fun a S v ha => by
    rw [occupied_insert ha, form_mode_smul, show neveuSchwarz.shift = 1 from rfl,
      show -(-(a : ℤ) - 1) - 1 = a by ring]
  induction S using Finset.induction_on_max generalizing S' with
  | empty =>
    rw [occupied_empty]
    induction S' using Finset.induction_on_max with
    | empty => rw [occupied_empty, form_vacuum, expectation_vacuum, if_pos rfl]
    | insert b S' hb _ => rw [h0 b S' hb, if_neg (insert_ne_empty b S').symm]
  | insert a S ha ih =>
    induction S' using Finset.induction_on_max with
    | empty => rw [form_comm, occupied_empty, h0 a S ha, if_neg (insert_ne_empty a S)]
    | insert b S' hb _ =>
      rcases lt_trichotomy a b with h | rfl | h
      · have hab : ∀ n ∈ insert a S, n < b := fun n hn => by
          rcases mem_insert.1 hn with rfl | hn
          exacts [h, (ha n hn).trans h]
        rw [form_comm, h1 b S' _ hb, mode_smul_occupied hab, map_zero,
          if_neg fun he : insert a S = insert b S' => (hab b (he ▸ mem_insert_self b S')).false]
      · rw [h1 a S _ ha, mode_smul_occupied_insert hb, ih]
        refine if_congr ⟨fun he => he ▸ rfl, fun he => ?_⟩ rfl rfl
        rw [← erase_insert fun h => (ha a h).false, he, erase_insert fun h => (hb a h).false]
      · have hba : ∀ n ∈ insert b S', n < a := fun n hn => by
          rcases mem_insert.1 hn with rfl | hn
          exacts [h, (hb n hn).trans h]
        rw [h1 a S _ ha, mode_smul_occupied hba, map_zero,
          if_neg fun he : insert a S = insert b S' => (hba a (he ▸ mem_insert_self a S)).false]

end ComplementaryLemmas.SpinField

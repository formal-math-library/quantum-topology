import Canon.Lemmas.ComplementaryLemmas.LatticeBoson.Representation

/-!
# The pairing of opposite momenta

A bilinear form pairs the summand of momentum `p` of the sum of the Fock spaces with that of
momentum `-p`. The adjoint of the mode `αₙ` of the current is `-α₋ₙ`, and the adjoint of a mode of a
vertex operator is a mode of the same vertex operator.
-/

open MvPolynomial VertexOperator VertexOperator.Local BosonFock

noncomputable section

namespace ComplementaryLemmas.LatticeBoson

theorem exists_fockForm : ∃ β : Fock →ₗ[ℂ] Fock →ₗ[ℂ] ℂ, β 1 1 = 1 ∧
    ∀ p n f g, β (mode p n f) g = -β f (mode (-p) (-n) g) := by
  obtain ⟨φ, hφ⟩ := exists_algHom (M := Fock)
    (fun j => -((j : ℂ) + 1) • (pderiv j).toLinearMap) fun i j => LinearMap.ext fun f => by
      simp [pderiv_comm i j, mul_comm, smul_smul]
  let β : Fock →ₗ[ℂ] Fock →ₗ[ℂ] ℂ := φ.toLinearMap.compr₂ (lcoeff ℂ 0)
  have hβ : ∀ f g, β f g = coeff 0 (φ f g) := fun f g => rfl
  have hneg : ∀ (k : ℕ) f g, β (f * X k) g = -β f (((k : ℂ) + 1) • pderiv k g) := fun k f g => by
    rw [hβ, hβ, map_mul, hφ, Module.End.mul_apply, LinearMap.smul_apply, neg_smul, map_neg,
      coeff_neg]
    rfl
  have hpos : ∀ (k : ℕ) f g, β (((k : ℂ) + 1) • pderiv k f) g = -β f (g * X k) := fun k f => by
    induction f using MvPolynomial.induction_on with
    | C a =>
      intro g
      rw [pderiv_C, smul_zero, map_zero, LinearMap.zero_apply, ← mul_one (C a), ← smul_eq_C_mul,
        map_smul, LinearMap.smul_apply, hβ, map_one, Module.End.one_apply, coeff_mul_X',
        if_neg (by simp), smul_zero, neg_zero]
    | add f f' hf hf' =>
      intro g
      simp only [map_add, smul_add, LinearMap.add_apply, hf, hf', neg_add]
    | mul_X f l hf =>
      intro g
      rw [pderiv_mul_X, smul_add, map_add, LinearMap.add_apply, ← smul_mul_assoc, hneg, hf, hneg,
        pderiv_mul_X, smul_add, map_add, neg_neg, neg_neg, smul_mul_assoc]
      congr 1
      rcases eq_or_ne k l with rfl | hkl
      · rw [if_pos rfl, if_pos rfl, map_smul, map_smul, LinearMap.smul_apply]
      · rw [if_neg hkl, if_neg hkl.symm, smul_zero, smul_zero, map_zero, map_zero,
          LinearMap.zero_apply]
  refine ⟨β, by rw [hβ, map_one φ, Module.End.one_apply, coeff_zero_one], fun p n f g => ?_⟩
  induction n using int_cases with
  | hneg k => rw [mode_neg, hneg, show -(-(k : ℤ) - 1) = k + 1 by ring, mode_pos]
  | h0 =>
    rw [neg_zero, mode_zero, mode_zero, map_smul, map_smul, LinearMap.smul_apply, neg_smul, neg_neg]
  | hpos k => rw [mode_pos, hpos, neg_add', mode_neg]

/-- The bilinear form on the Fock space for which the adjoint of `αₙ` is `-α₋ₙ`. -/
def fockForm : Fock →ₗ[ℂ] Fock →ₗ[ℂ] ℂ := exists_fockForm.choose

theorem fockForm_one_one : fockForm 1 1 = 1 := exists_fockForm.choose_spec.1

theorem fockForm_mode (p : ℂ) (n : ℤ) (f g : Fock) :
    fockForm (mode p n f) g = -fockForm f (mode (-p) (-n) g) :=
  exists_fockForm.choose_spec.2 p n f g

theorem eq_zero_of_fockForm_left {f : Fock} (hf : ∀ g, fockForm f g = 0) : f = 0 := by
  by_contra h
  have h1 := one_mem_of_mode_mem 0 (N := LinearMap.ker fockForm) (fun n f hf => ?_)
    (LinearMap.mem_ker.2 (LinearMap.ext hf)) h
  · have h2 := fockForm_one_one
    rw [LinearMap.mem_ker.1 h1, LinearMap.zero_apply] at h2
    exact zero_ne_one h2
  · rw [LinearMap.mem_ker] at hf ⊢
    refine LinearMap.ext fun g => ?_
    rw [fockForm_mode, hf, LinearMap.zero_apply, LinearMap.zero_apply, neg_zero]

theorem eq_zero_of_fockForm_right {g : Fock} (hg : ∀ f, fockForm f g = 0) : g = 0 := by
  by_contra h
  have h1 := one_mem_of_mode_mem 0 (N := LinearMap.ker fockForm.flip) (fun n g hg => ?_)
    (LinearMap.mem_ker.2 (LinearMap.ext hg)) h
  · have h2 := fockForm_one_one
    rw [← LinearMap.flip_apply, LinearMap.mem_ker.1 h1, LinearMap.zero_apply] at h2
    exact zero_ne_one h2
  · rw [LinearMap.mem_ker] at hg ⊢
    refine LinearMap.ext fun f => ?_
    have h2 := fockForm_mode 0 (-n) f g
    have h3 : fockForm (mode 0 (-n) f) g = 0 := LinearMap.congr_fun hg _
    rw [neg_neg, neg_zero, h3, eq_comm, neg_eq_zero] at h2
    exact h2

theorem fockForm_creation_one (q : ℂ) (m : ℕ) :
    fockForm (creation q m) 1 = if m = 0 then 1 else 0 := by
  cases m with
  | zero => rw [creation_zero, fockForm_one_one, if_pos rfl]
  | succ m =>
    have h := congrArg (fockForm · 1) (creation_succ q m)
    simp only [map_smul, LinearMap.smul_apply, map_sum, LinearMap.sum_apply] at h
    rw [Finset.sum_eq_zero fun j _ => by
      rw [mul_comm, ← mode_neg 0, fockForm_mode, show -(-(j : ℤ) - 1) = j + 1 by ring, mode_pos,
        pderiv_one, smul_zero, map_zero, neg_zero], smul_zero] at h
    rw [(smul_eq_zero.1 h).resolve_left (Nat.cast_add_one_ne_zero m), if_neg m.succ_ne_zero]

theorem fockForm_one_creation (q : ℂ) (m : ℕ) :
    fockForm 1 (creation q m) = if m = 0 then 1 else 0 := by
  cases m with
  | zero => rw [creation_zero, fockForm_one_one, if_pos rfl]
  | succ m =>
    have h := congrArg (fockForm 1) (creation_succ q m)
    rw [map_smul, map_smul, map_sum, Finset.sum_eq_zero fun j _ => ?_, smul_zero] at h
    · rw [(smul_eq_zero.1 h).resolve_left (Nat.cast_add_one_ne_zero m), if_neg m.succ_ne_zero]
    · have h' := fockForm_mode 0 (j + 1) 1 (creation q (m - j))
      rw [mode_pos, pderiv_one, smul_zero, map_zero, LinearMap.zero_apply, neg_add', mode_neg,
        eq_comm, neg_eq_zero] at h'
      rw [mul_comm, h']

/-- The adjoint of a mode of the exponential. -/
theorem fockForm_expMode (q : ℂ) (i : ℤ) (f g : Fock) :
    fockForm (expMode q i f) g = fockForm f (expMode q (-i) g) := by
  have h : ∀ (n i : ℤ) (f g : Fock),
      fockForm (expMode q i (mode 0 n f)) g - fockForm (mode 0 n f) (expMode q (-i) g) =
        -(fockForm (expMode q i f) (mode (-q) (-n) g) -
          fockForm f (expMode q (-i) (mode (-q) (-n) g))) -
        q * (fockForm (expMode q (i - n) f) g - fockForm f (expMode q (-(i - n)) g)) :=
    fun n i f g => by
      rw [expMode_mode, expMode_mode, map_sub, LinearMap.sub_apply, fockForm_mode, fockForm_mode,
        map_smul, LinearMap.smul_apply, map_sub, map_smul, zero_add, neg_add_cancel, neg_zero,
        show -(i - n) = -i - -n by ring, smul_eq_mul, smul_eq_mul]
      ring
  have h1 : ∀ (i : ℤ) (g : Fock),
      fockForm (expMode q i 1) g - fockForm 1 (expMode q (-i) g) = 0 := fun i g => by
    induction g using MvPolynomial.induction_on generalizing i with
    | C a =>
      rw [← mul_one (C a), ← smul_eq_C_mul, map_smul, map_smul, map_smul, ← smul_sub]
      rcases lt_trichotomy i 0 with hi | rfl | hi
      · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -i)
        rw [expMode_one_of_neg q hi, map_zero, LinearMap.zero_apply, hm, expMode_one,
          fockForm_one_creation, if_neg (by omega), sub_zero, smul_zero]
      · rw [neg_zero, ← Nat.cast_zero, expMode_one, creation_zero, sub_self, smul_zero]
      · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hi.le
        rw [expMode_one_of_neg q (by omega : -i < 0), map_zero, hm, expMode_one,
          fockForm_creation_one, if_neg (by omega), sub_zero, smul_zero]
    | add g g' hg hg' =>
      rw [map_add, map_add, map_add, add_sub_add_comm, hg, hg', add_zero]
    | mul_X g k hg =>
      have h2 := h (k + 1) i 1 g
      rw [mode_pos, pderiv_one, smul_zero, map_zero, map_zero, LinearMap.zero_apply,
        LinearMap.zero_apply, sub_zero, hg, mul_zero, sub_zero, neg_add', mode_neg, eq_comm,
        neg_eq_zero] at h2
      exact h2
  rw [← sub_eq_zero]
  induction f using MvPolynomial.induction_on generalizing i g with
  | C a =>
    rw [← mul_one (C a), ← smul_eq_C_mul, map_smul, map_smul, map_smul, LinearMap.smul_apply,
      LinearMap.smul_apply, ← smul_sub, h1, smul_zero]
  | add f f' hf hf' =>
    rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, add_sub_add_comm, hf,
      hf', add_zero]
  | mul_X f k hf =>
    rw [← mode_neg 0, h, hf, hf, mul_zero, neg_zero, sub_zero]

theorem currentMode_apply (r : ℂ) (n : ℤ) (v : FockSum) (j : ℤ) :
    currentMode r n v j = mode (j / r) n (v j) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => rw [map_add, Finsupp.add_apply, hv, hw, Finsupp.add_apply, map_add]
  | single i f =>
    rw [currentMode_single]
    rcases eq_or_ne i j with rfl | h
    · rw [Finsupp.single_eq_same, Finsupp.single_eq_same]
    · rw [Finsupp.single_eq_of_ne h.symm, Finsupp.single_eq_of_ne h.symm, map_zero]

variable (N : ℕ)

/-- The sign that makes the vertex operators their own adjoints up to the sign of their weight. -/
def pairingSign (p : ℤ) : ℤ := ((N * (p / (2 * N)) : ℤ).negOnePow : ℤ)

/-- The form that pairs the momentum `p` with the momentum `-p`. -/
def form : FockSum →ₗ[ℂ] FockSum →ₗ[ℂ] ℂ :=
  Finsupp.lsum ℂ fun p => pairingSign N p • fockForm.compl₂ (Finsupp.lapply (-p))

theorem form_single (p : ℤ) (f : Fock) (v : FockSum) :
    form N (Finsupp.single p f) v = pairingSign N p • fockForm f (v (-p)) := by
  rw [form, Finsupp.lsum_single]
  rfl

theorem form_single_right (u : FockSum) (q : ℤ) (g : Fock) :
    form N u (Finsupp.single q g) = pairingSign N (-q) • fockForm (u (-q)) g := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u u' hu hu' =>
    rw [map_add, LinearMap.add_apply, hu, hu', Finsupp.add_apply, map_add, LinearMap.add_apply,
      smul_add]
  | single p f =>
    rw [form_single]
    rcases eq_or_ne p (-q) with rfl | h
    · rw [neg_neg, Finsupp.single_eq_same, Finsupp.single_eq_same]
    · rw [Finsupp.single_eq_of_ne h.symm, Finsupp.single_eq_of_ne (by omega), map_zero, map_zero,
        LinearMap.zero_apply, smul_zero, smul_zero]

theorem pairingSign_ne_zero (p : ℤ) : pairingSign N p ≠ 0 := Units.ne_zero _

/-- The adjoint of a mode of the current. -/
theorem form_currentMode (n : ℤ) (u v : FockSum) :
    form N (currentMode (root N) n u) v = -form N u (currentMode (root N) (-n) v) := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u u' hu hu' => simp only [map_add, LinearMap.add_apply, hu, hu', neg_add]
  | single p f =>
    rw [currentMode_single, form_single, form_single, fockForm_mode, currentMode_apply, smul_neg,
      Int.cast_neg, neg_div]

variable [NeZero N]

theorem pairingSign_add (p k : ℤ) :
    pairingSign N (p + 2 * N * k) = ((N * k : ℤ).negOnePow : ℤ) * pairingSign N p := by
  rw [pairingSign, pairingSign, Int.add_mul_ediv_left _ _ (two_mul_ne_zero' N), mul_add, add_comm,
    Int.negOnePow_add, Units.val_mul]

theorem vertexMode_apply (k n : ℤ) (v : FockSum) (j : ℤ) :
    vertexMode (root N) (2 * N) (2 * N * k) n v j =
      expMode (k * root N) (-n - 1 - k * (j - 2 * N * k)) (v (j - 2 * N * k)) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => rw [map_add, Finsupp.add_apply, hv, hw, Finsupp.add_apply, map_add]
  | single i f =>
    rw [vertexMode_single, cocycle, if_pos (dvd_mul_right _ _), one_smul, intCast_div_root,
      mul_assoc _ k i, Int.mul_ediv_cancel_left _ (two_mul_ne_zero' N)]
    rcases eq_or_ne (i + 2 * N * k) j with rfl | h
    · rw [Finsupp.single_eq_same, add_sub_cancel_right, Finsupp.single_eq_same]
    · rw [Finsupp.single_eq_of_ne h.symm, Finsupp.single_eq_of_ne (by omega), map_zero]

/-- The adjoint of a mode of a vertex operator whose charge lies in the lattice. -/
theorem form_vertexMode (k n : ℤ) (u v : FockSum) :
    form N (vertexMode (root N) (2 * N) (2 * N * k) n u) v = ((N * k : ℤ).negOnePow : ℤ) •
      form N u (vertexMode (root N) (2 * N) (2 * N * k) (2 * (N * k ^ 2) - 2 - n) v) := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u u' hu hu' => simp only [map_add, LinearMap.add_apply, hu, hu', smul_add]
  | single p f =>
    rw [vertexMode_single, cocycle, if_pos (dvd_mul_right _ _), one_smul, intCast_div_root,
      mul_assoc _ k p, Int.mul_ediv_cancel_left _ (two_mul_ne_zero' N), form_single, form_single,
      fockForm_expMode, vertexMode_apply, pairingSign_add, mul_smul, neg_add']
    congr 5
    ring

end ComplementaryLemmas.LatticeBoson

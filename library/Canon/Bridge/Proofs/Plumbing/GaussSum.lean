import Canon.Other.Proofs.Lemmas.LinearAlgebra.GaussSum.Reciprocity
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Reciprocity of Gauss sums for a negative definite matrix

For a negative definite symmetric integer matrix `M` of size `s`, a level `k ≥ 1` and an integer
vector `n`, the sum of `e(-k aM⁻¹a + aM⁻¹n - nM⁻¹n/4k)` over representatives `a` of `ℤˢ / Mℤˢ` is
`e(s/8) √|det M| / √(2k)ˢ` times the sum of `e(μMμ/4k + μn/2k)` over the `μ` modulo `2k`, where
`e(x) = exp (2πix)`. This is the reciprocity of lattice Gauss sums at the even form `-2M`.

## Main results

* `Plumbing.sum_representatives_eq_sum_box`: a periodic function summed over representatives.
* `Plumbing.sum_exp_reciprocity`: the reciprocity.
-/

noncomputable section

open Finset Matrix Complex Canon

namespace Plumbing

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The signature of a positive definite integer matrix is its size. -/
theorem signature_eq_card_of_posDef {A : Matrix V V ℤ}
    (hA : (A.map (Int.cast : ℤ → ℝ)).PosDef) : IntegralForm.signature A = Fintype.card V := by
  have hpos : (IntegralForm.realForm A).PosDef := fun x hx => by
    simpa [IntegralForm.realForm, Matrix.toQuadraticForm',
      LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toLinearMap₂'_apply']
      using hA.dotProduct_mulVec_pos hx
  have h1 := le_sigPos_of_posDef (V := (⊤ : Submodule ℝ (V → ℝ))) (IntegralForm.realForm A)
    fun x hx => hpos x.1 fun h => hx (Subtype.ext h)
  have h2 := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := IntegralForm.realForm A)
  rw [finrank_top, Module.finrank_fintype_fun_eq_card] at h1
  rw [Module.finrank_fintype_fun_eq_card] at h2
  rw [IntegralForm.signature]
  omega

/-- The phase `exp (2πi q)` as the character `exp (πi ·)` at `2 q`. -/
theorem exp_two_pi_eq_expPiI (q : ℚ) :
    cexp (2 * Real.pi * I * (q : ℂ)) = expPiI (2 * q) := by
  rw [expPiI_apply]
  push_cast
  ring_nf

/-- A function periodic under `Mℤⱽ`, summed over representatives of `ℤⱽ / Mℤⱽ`, is
`|det M| / Kⱽ` times its sum over a box of a modulus `K` that kills the quotient. -/
theorem sum_representatives_eq_sum_box {M : Matrix V V ℤ} (hM : M.det ≠ 0) {K : ℕ} [NeZero K]
    (hK : ∀ y : V → ℤ, ∃ u, M *ᵥ u = (K : ℤ) • y) {f : (V → ℤ) → ℂ}
    (hf : ∀ y z, f (y + M *ᵥ z) = f y) {R : Finset (V → ℤ)}
    (hR : ∀ x, ∃! a, a ∈ R ∧ x - a ∈ LinearMap.range M.mulVecLin) :
    (K : ℂ) ^ Fintype.card V * ∑ a ∈ R, f a =
      (M.det.natAbs : ℂ) * ∑ x : V → Fin K, f fun v => ((x v : ℕ) : ℤ) := by
  classical
  have := finite_matrixCokernel hM
  have : Fintype (MatrixCokernel M) := Fintype.ofFinite _
  have hg : ∀ y, f (Quotient.out (Submodule.Quotient.mk y : MatrixCokernel M)) = f y := fun y => by
    have hmk : (Submodule.Quotient.mk (Quotient.out (Submodule.Quotient.mk y : MatrixCokernel M)) :
        MatrixCokernel M) = Submodule.Quotient.mk y := Quotient.out_eq _
    obtain ⟨z, hz⟩ := mem_range_mulVecLin.1 ((Submodule.Quotient.eq _).1 hmk)
    rw [← hf y z, hz, add_sub_cancel]
  have hbox := natAbs_det_mul_sum_box hM hK fun q => f (Quotient.out q)
  simp only [hg] at hbox
  rw [sum_zmod_val f] at hbox
  rw [hbox]
  congr 1
  refine Finset.sum_bij (fun a _ => Submodule.Quotient.mk a) (fun a _ => mem_univ _)
    (fun a ha b hb hab => ?_) (fun q _ => ?_) fun a _ => (hg a).symm
  · exact (hR a).unique ⟨ha, by simp⟩ ⟨hb, (Submodule.Quotient.eq _).1 hab⟩
  · obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨a, ⟨ha, hy⟩, -⟩ := hR y
    exact ⟨a, ha, ((Submodule.Quotient.eq _).2 hy).symm⟩

/-- A sum over a box of residues as a sum over integer vectors with coordinates in `[0, K)`. -/
theorem sum_box_eq_sum_piFinset (K : ℕ) (f : (V → ℤ) → ℂ) :
    ∑ x : V → Fin K, f (fun v => ((x v : ℕ) : ℤ)) =
      ∑ μ ∈ Fintype.piFinset fun _ : V => Finset.Ico (0 : ℤ) K, f μ := by
  refine Finset.sum_bij (fun x _ v => ((x v : ℕ) : ℤ)) (fun x _ => ?_) (fun x _ y _ h => ?_)
    (fun μ hμ => ?_) fun x _ => rfl
  · exact Fintype.mem_piFinset.2 fun v => Finset.mem_Ico.2
      ⟨Int.natCast_nonneg _, Int.ofNat_lt.2 (x v).isLt⟩
  · funext v
    exact Fin.ext (Int.ofNat.inj (congrFun h v))
  · have h : ∀ v, 0 ≤ μ v ∧ μ v < K := fun v =>
      Finset.mem_Ico.1 (Fintype.mem_piFinset.1 hμ v)
    exact ⟨fun v => ⟨(μ v).toNat, by have := h v; omega⟩, mem_univ _,
      funext fun v => Int.toNat_of_nonneg (h v).1⟩

/-- **Reciprocity of Gauss sums for a negative definite matrix**: the sum over representatives of
`ℤⱽ / Mℤⱽ` in terms of the sum over vectors modulo `2 k`. -/
theorem sum_exp_reciprocity {M : Matrix V V ℤ} (hsymm : M.IsSymm)
    (hneg : (-M.map (Int.cast : ℤ → ℝ)).PosDef) {k : ℕ} (hk : 0 < k) (n : V → ℤ)
    {R : Finset (V → ℤ)} (hR : ∀ x, ∃! a, a ∈ R ∧ x - a ∈ LinearMap.range M.mulVecLin) :
    ∑ a ∈ R, cexp (2 * Real.pi * I *
        ((-(k : ℚ) * dualPairing M a a + dualPairing M a n - dualPairing M n n / (4 * k) : ℚ) : ℂ)) =
      cexp (2 * Real.pi * I * ((Fintype.card V : ℂ) / 8)) * (Real.sqrt (M.det.natAbs : ℕ) : ℂ) /
          (Real.sqrt (2 * k) : ℂ) ^ Fintype.card V *
        ∑ μ ∈ Fintype.piFinset fun _ : V => Finset.Ico (0 : ℤ) (2 * k),
          cexp (2 * Real.pi * I *
            (((μ ⬝ᵥ M *ᵥ μ : ℤ) : ℂ) / (4 * k) + ((μ ⬝ᵥ n : ℤ) : ℂ) / (2 * k))) := by
  classical
  set s := Fintype.card V
  set d := M.det.natAbs
  have hdet : M.det ≠ 0 := fun h0 => by
    have := hneg.det_pos
    rw [det_neg, show (M.map (Int.cast : ℤ → ℝ)).det = (M.det : ℝ) from
      (RingHom.map_det (Int.castRingHom ℝ) M).symm, h0, Int.cast_zero, mul_zero] at this
    exact lt_irrefl _ this
  set C : Matrix V V ℤ := (-2 : ℤ) • M with hCdef
  have hC : IntegralForm.IsEven C :=
    ⟨hsymm.smul _, fun i => ⟨-M i i, by rw [hCdef, Matrix.smul_apply, smul_eq_mul]; ring⟩⟩
  have hCdet : C.det ≠ 0 := by
    rw [hCdef, det_smul]; exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hdet
  have hsig : IntegralForm.signature C = (s : ℤ) := by
    refine signature_eq_card_of_posDef ?_
    rw [show C.map (Int.cast : ℤ → ℝ) = (2 : ℝ) • -M.map (Int.cast : ℤ → ℝ) by
      ext i j
      simp only [hCdef, Matrix.map_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
      push_cast
      ring]
    exact hneg.smul two_pos
  have hδ : C.det.natAbs = 2 ^ s * d := by
    rw [hCdef, det_smul, Int.natAbs_mul, Int.natAbs_pow]; rfl
  have hdp : ∀ y z, dualPairing C y z = dualPairing M y z / (-2) := fun y z => by
    rw [hCdef, dualPairing_smul (by norm_num) hdet]; norm_num
  have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  have hk0' : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  set c : ℂ := expPiI (dualPairing M n n / (2 * k)) with hc
  have hcne : c ≠ 0 := by rw [hc, expPiI_apply]; exact Complex.exp_ne_zero _
  -- the summands
  set f : (V → ℤ) → ℂ := fun y =>
    expPiI (-2 * k * dualPairing M y y + 2 * dualPairing M n y) with hf
  set g : (V → ℤ) → ℂ := fun μ =>
    expPiI (((μ ⬝ᵥ M *ᵥ μ : ℤ) : ℚ) / (2 * k) + ((μ ⬝ᵥ n : ℤ) : ℚ) / k) with hg
  have hfper : ∀ y z, f (y + M *ᵥ z) = f y := fun y z => by
    rw [hf]
    simp only
    rw [show -2 * (k : ℚ) * dualPairing M (y + M *ᵥ z) (y + M *ᵥ z) +
          2 * dualPairing M n (y + M *ᵥ z) = -2 * k * dualPairing M y y + 2 * dualPairing M n y +
          2 * ((-(k : ℤ) * (2 * (y ⬝ᵥ z) + z ⬝ᵥ M *ᵥ z) + n ⬝ᵥ z : ℤ) : ℚ) by
        simp only [dualPairing_add_left, dualPairing_add_right, dualPairing_comm hsymm (M *ᵥ z) y,
          dualPairing_mulVec_right hdet, add_dotProduct, dotProduct_comm (M *ᵥ z) z]
        push_cast
        ring,
      AddChar.map_add_eq_mul, expPiI_two_mul, mul_one]
  have hgper : ∀ μ u : V → ℤ, g (μ + ((2 * k : ℕ) : ℤ) • u) = g μ := fun μ u => by
    have hsym' : u ⬝ᵥ M *ᵥ μ = μ ⬝ᵥ M *ᵥ u := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hsymm.eq, dotProduct_comm]
    rw [hg]
    simp only
    rw [show (((μ + ((2 * k : ℕ) : ℤ) • u) ⬝ᵥ M *ᵥ (μ + ((2 * k : ℕ) : ℤ) • u) : ℤ) : ℚ) /
          (2 * k) + (((μ + ((2 * k : ℕ) : ℤ) • u) ⬝ᵥ n : ℤ) : ℚ) / k =
        ((μ ⬝ᵥ M *ᵥ μ : ℤ) : ℚ) / (2 * k) + ((μ ⬝ᵥ n : ℤ) : ℚ) / k +
          2 * ((μ ⬝ᵥ M *ᵥ u + (k : ℤ) * (u ⬝ᵥ M *ᵥ u) + u ⬝ᵥ n : ℤ) : ℚ) by
        simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
          dotProduct_smul, smul_eq_mul, hsym']
        push_cast
        field_simp
        ring,
      AddChar.map_add_eq_mul, expPiI_two_mul, mul_one]
  -- the reciprocity at `C = -2M`
  have : NeZero (2 ^ s * d) :=
    ⟨mul_ne_zero (pow_ne_zero _ two_ne_zero) (Int.natAbs_ne_zero.2 hdet)⟩
  have : NeZero (2 * k) := ⟨by omega⟩
  have key := sum_expPiI_reciprocity hC hCdet (a := ((2 * (2 * k) : ℕ) : ℤ))
    (by exact_mod_cast (by omega : 2 * (2 * k) ≠ 0)) one_ne_zero ((-2 : ℤ) • n)
  rw [hδ, hsig, Int.natAbs_natCast,
    Int.sign_eq_one_of_pos (a := ((2 * (2 * k) : ℕ) : ℤ)) (by positivity), one_mul,
    mul_one (2 ^ s * d)] at key
  have hl : ∀ y : V → ℤ, expPiI (((((2 * (2 * k) : ℕ) : ℤ) : ℚ) * dualPairing C y y +
      2 * dualPairing C ((-2 : ℤ) • n) y) / ((1 : ℕ) : ℚ)) = f y := fun y => by
    rw [hf]
    simp only [dualPairing_smul_left, hdp]
    congr 1
    push_cast
    ring
  have hr : ∀ v : V → ℤ,
      expPiI (-dualPairing C ((-2 : ℤ) • n + ((1 : ℕ) : ℤ) • (C *ᵥ v))
        ((-2 : ℤ) • n + ((1 : ℕ) : ℤ) • (C *ᵥ v)) /
          (((((2 * (2 * k) : ℕ) : ℤ)) : ℚ) * ((1 : ℕ) : ℚ))) = c * g v := fun v => by
    rw [hc, hg]
    simp only
    rw [← AddChar.map_add_eq_mul]
    congr 1
    have hexp : ∀ ψ : V → ℤ, dualPairing C (ψ + C *ᵥ v) (ψ + C *ᵥ v) =
        dualPairing C ψ ψ + 2 * ((ψ ⬝ᵥ v : ℤ) : ℚ) + ((v ⬝ᵥ C *ᵥ v : ℤ) : ℚ) := fun ψ => by
      rw [dualPairing_add_left, dualPairing_add_right, dualPairing_add_right,
        dualPairing_comm hC.1 (C *ᵥ v) ψ, dualPairing_mulVec_right hCdet,
        dualPairing_mulVec_right hCdet, dotProduct_comm (C *ᵥ v) v]
      ring
    have hCv : v ⬝ᵥ C *ᵥ v = -2 * (v ⬝ᵥ M *ᵥ v) := by
      rw [hCdef, smul_mulVec, dotProduct_smul, smul_eq_mul]
    simp only [Nat.cast_one, one_smul, hexp, hCv, dualPairing_smul_left, dualPairing_smul_right,
      smul_dotProduct, smul_eq_mul, hdp, dotProduct_comm n v]
    push_cast
    field_simp
    ring
  simp only [hl, hr, ← mul_sum] at key
  have hbox := sum_representatives_eq_sum_box hdet (K := 2 ^ s * d)
    (fun y => by
      obtain ⟨u, hu⟩ := exists_mulVec_eq_natAbs_det_smul C y
      exact ⟨(-2 : ℤ) • u, by rw [mulVec_smul, ← smul_mulVec, ← hCdef, hu, hδ]⟩)
    hfper hR
  have hhalf := sum_zmod_box_mul (t := 2) g hgper
  rw [sum_zmod_val g, sum_zmod_val g, Nat.cast_ofNat, sum_box_eq_sum_piFinset (2 * k) g] at hhalf
  rw [hhalf] at key
  -- back to the two sums
  have hlhs : ∀ a : V → ℤ, cexp (2 * Real.pi * I *
      ((-(k : ℚ) * dualPairing M a a + dualPairing M a n - dualPairing M n n / (4 * k) : ℚ) : ℂ)) =
      f a / c := fun a => by
    rw [exp_two_pi_eq_expPiI, eq_div_iff hcne, hc]
    simp only [hf]
    rw [← AddChar.map_add_eq_mul, dualPairing_comm hsymm a n]
    congr 1
    field_simp
    ring
  have hrhs : ∀ μ : V → ℤ, cexp (2 * Real.pi * I *
      (((μ ⬝ᵥ M *ᵥ μ : ℤ) : ℂ) / (4 * k) + ((μ ⬝ᵥ n : ℤ) : ℂ) / (2 * k))) = g μ := fun μ => by
    simp only [hg, expPiI_apply]
    congr 1
    push_cast
    field_simp
    ring
  have hε : cexp (2 * Real.pi * I * ((s : ℂ) / 8)) =
      cexp (Real.pi * I / 4 * ((s : ℤ) : ℂ)) := by
    congr 1; push_cast; ring
  rw [sum_congr rfl fun a _ => hlhs a, ← sum_div, sum_congr rfl fun μ _ => hrhs μ, hε]
  push_cast at key hbox ⊢
  set T := ∑ a ∈ R, f a
  set G := ∑ μ ∈ Fintype.piFinset fun _ : V => Finset.Ico (0 : ℤ) (2 * k), g μ
  set B := ∑ x : V → Fin (2 ^ s * d), f fun v => ((x v : ℕ) : ℤ)
  set ε := cexp (Real.pi * I / 4 * (s : ℂ))
  -- the constants
  have hsD : (Real.sqrt ((2 : ℝ) ^ s * d) : ℂ) = (Real.sqrt 2 : ℂ) ^ s * Real.sqrt d := by
    rw [← ofReal_pow, ← ofReal_mul, ofReal_inj, Real.sqrt_mul (by positivity),
      ← Real.sqrt_sq (show (0 : ℝ) ≤ Real.sqrt 2 ^ s by positivity), ← pow_mul, mul_comm s,
      pow_mul, Real.sq_sqrt zero_le_two]
  have hsq : (Real.sqrt (1 / (2 * (2 * (k : ℝ)))) : ℂ) * 2 * Real.sqrt (2 * k) =
      (Real.sqrt 2 : ℂ) := by
    rw [← ofReal_ofNat, ← ofReal_mul, ← ofReal_mul, ofReal_inj]
    have h4 : (2 : ℝ) = Real.sqrt (2 * 2) := (Real.sqrt_mul_self zero_le_two).symm
    nth_rw 3 [h4]
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
  rw [hsD] at key
  set q := (Real.sqrt (1 / (2 * (2 * (k : ℝ)))) : ℂ)
  have hb0 : (Real.sqrt (2 * k) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]; positivity
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Int.natAbs_ne_zero.2 hdet)
  have h2s : (2 : ℂ) ^ s ≠ 0 := pow_ne_zero _ two_ne_zero
  have hsq' : q ^ s * 2 ^ s * (Real.sqrt (2 * k) : ℂ) ^ s = (Real.sqrt 2 : ℂ) ^ s := by
    rw [← mul_pow, ← mul_pow, hsq]
  have hss : (Real.sqrt 2 : ℂ) ^ s * (Real.sqrt 2 : ℂ) ^ s = 2 ^ s := by
    rw [← mul_pow, ← ofReal_mul, Real.mul_self_sqrt zero_le_two, ofReal_ofNat]
  field_simp
  refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero s (mul_ne_zero h2s hd0)) h2s) hd0)
    ?_
  simp only [mul_pow] at key hbox ⊢
  linear_combination
    ((2 : ℂ) ^ s * d * (Real.sqrt (2 * k) : ℂ) ^ s) * hbox +
      ((d : ℂ) * (Real.sqrt (2 * k) : ℂ) ^ s) * key +
      (((2 : ℂ) ^ s) ^ s * (d : ℂ) ^ s * d * (Real.sqrt 2 : ℂ) ^ s * Real.sqrt d * ε * c * G) *
          hsq' +
      (((2 : ℂ) ^ s) ^ s * (d : ℂ) ^ s * d * Real.sqrt d * ε * c * G) * hss

end Plumbing

end

import Canon.Lemmas.BMW.GenericRingDomain
import Canon.Lemmas.BMW.GenericSemisimple

/-!
# Evaluations of the generic ring that separate its elements

Every element of the generic ring `Λ`, multiplied by a power of `(λ z) ^ 2 δ`, is a polynomial in
`λ` and `z`.  Hence an element that vanishes at the points `λ = q ^ (2 m)`, `z = q⁻¹ - q` of the
odd orthogonal series, for all real `q > 1` and all large `m`, is zero.

## Main results

* `BWMAlgebra.GenericRing.exists_ringHom`: evaluations of `Λ` in a commutative ring.
* `BWMAlgebra.GenericRing.eq_zero_of_forall_point`: the points of the series separate `Λ`.
-/

namespace BWMAlgebra.GenericRing

open MvPolynomial

/-- The generic ring maps to a ring wherever the parameters satisfy its equation. -/
theorem exists_ringHom {K : Type*} [CommRing K] (A D : Kˣ) (Z : K)
    (h : ((A⁻¹ : Kˣ) : K) - A = Z * (D - 1)) :
    ∃ f : GenericRing →+* K, f lam = A ∧ f delta = D ∧ f z = Z := by
  refine ⟨Ideal.Quotient.lift genericIdeal (eval₂Hom (Int.castRingHom K)
    ![(A : K), ((A⁻¹ : Kˣ) : K), (D : K), ((D⁻¹ : Kˣ) : K), Z]) (fun p hp => ?_), ?_, ?_, ?_⟩
  · refine RingHom.mem_ker.1 (Ideal.span_le.2 ?_ hp)
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rw [SetLike.mem_coe, RingHom.mem_ker]
    rcases hx with rfl | rfl | rfl <;>
      simp only [map_sub, map_mul, map_one, eval₂Hom_X', Matrix.cons_val]
    · rw [Units.mul_inv, sub_self]
    · rw [Units.mul_inv, sub_self]
    · rw [h, sub_self]
  · show Ideal.Quotient.lift genericIdeal _ _ (mk (X 0)) = (A : K)
    erw [Ideal.Quotient.lift_mk]
    simp
  · show Ideal.Quotient.lift genericIdeal _ _ (mk (X 2)) = (D : K)
    erw [Ideal.Quotient.lift_mk]
    simp
  · show Ideal.Quotient.lift genericIdeal _ _ (mk (X 4)) = Z
    erw [Ideal.Quotient.lift_mk]
    simp

/-- The common denominator `(λ z) ^ 2 δ`. -/
noncomputable def denominator : GenericRing :=
  ((lam : GenericRing) * z) ^ 2 * (delta : GenericRing)

/-- The denominator is not zero. -/
theorem denominator_ne_zero : denominator ≠ 0 :=
  have := isDomain
  mul_ne_zero (pow_ne_zero 2 (mul_ne_zero lam.ne_zero z_ne_zero)) delta.ne_zero

/-- A power of the denominator brings every element to a polynomial in `λ` and `z`. -/
theorem exists_denominator_pow_mul (x : GenericRing) :
    ∃ (k : ℕ) (p : MvPolynomial (Fin 2) ℤ),
      denominator ^ k * x = aeval ![(lam : GenericRing), z] p := by
  set φ : MvPolynomial (Fin 2) ℤ →ₐ[ℤ] GenericRing := aeval ![(lam : GenericRing), z] with hφ
  have hl : φ (X 0) = lam := by simp [hφ]
  have hz : φ (X 1) = z := by simp [hφ]
  have hpoly : (lam : GenericRing) * z * (delta : GenericRing) =
      φ (X 0 * X 1 + 1 - X 0 * X 0) := by
    simp only [map_sub, map_add, map_mul, map_one, hl, hz]
    have h1 : (lam : GenericRing) * ((lam⁻¹ : GenericRingˣ) : GenericRing) = 1 := Units.mul_inv _
    linear_combination (-(lam : GenericRing)) * lam_inv_sub_lam + h1
  have hden : φ (X 0 * X 1 * (X 0 * X 1 + 1 - X 0 * X 0)) = denominator := by
    rw [map_mul, map_mul, hl, hz, ← hpoly, denominator]
    ring
  obtain ⟨P, rfl⟩ : ∃ P, mk P = x := Ideal.Quotient.mk_surjective x
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨0, C c, by simp [hφ, eq_intCast, map_intCast]⟩
  | add P Q hP hQ =>
    obtain ⟨k, p, hp⟩ := hP
    obtain ⟨l, q, hq⟩ := hQ
    refine ⟨k + l, (X 0 * X 1 * (X 0 * X 1 + 1 - X 0 * X 0)) ^ l * p +
      (X 0 * X 1 * (X 0 * X 1 + 1 - X 0 * X 0)) ^ k * q, ?_⟩
    rw [map_add, map_add φ, map_mul φ, map_mul φ, map_pow φ, map_pow φ, hden, ← hp, ← hq]
    ring
  | mul_X P i hP =>
    obtain ⟨k, p, hp⟩ := hP
    obtain ⟨q, hq⟩ : ∃ q, denominator * mk (X i) = φ q := by
      have h1 : ((lam : GenericRing) * mk (X 1)) = 1 := Units.mul_inv lam
      have h3 : ((delta : GenericRing) * mk (X 3)) = 1 := Units.mul_inv delta
      fin_cases i
      · exact ⟨X 0 * X 1 * (X 0 * X 1 + 1 - X 0 * X 0) * X 0, by rw [map_mul, hden, hl]; rfl⟩
      · refine ⟨X 1 * (X 0 * X 1 + 1 - X 0 * X 0), ?_⟩
        rw [map_mul, hz, ← hpoly, denominator]
        show _ * mk (X 1) = _
        linear_combination ((lam : GenericRing) * z ^ 2 * (delta : GenericRing)) * h1
      · refine ⟨(X 0 * X 1 + 1 - X 0 * X 0) ^ 2, ?_⟩
        rw [map_pow, ← hpoly, denominator]
        show _ * (delta : GenericRing) = _
        ring
      · refine ⟨(X 0 * X 1) ^ 2, ?_⟩
        rw [map_pow, map_mul, hl, hz, denominator]
        show _ * mk (X 3) = _
        linear_combination ((lam : GenericRing) * z) ^ 2 * h3
      · exact ⟨X 0 * X 1 * (X 0 * X 1 + 1 - X 0 * X 0) * X 1, by rw [map_mul, hden, hz]; rfl⟩
    refine ⟨k + 1, p * q, ?_⟩
    rw [map_mul, map_mul φ, ← hp, ← hq]
    ring

/-- An element of `Λ` that vanishes at all points `λ = q ^ (2 m)`, `z = q⁻¹ - q`, `q > 1` real,
`m ≥ n`, is zero. -/
theorem eq_zero_of_forall_point (x : GenericRing) (n : ℕ)
    (h : ∀ (q : ℝ), 1 < q → ∀ m, n ≤ m → ∀ f : GenericRing →+* ℂ,
      f lam = (q : ℂ) ^ (2 * m) → f z = (q : ℂ)⁻¹ - q → f x = 0) : x = 0 := by
  have := isDomain
  obtain ⟨k, p, hp⟩ := exists_denominator_pow_mul x
  suffices hp0 : p = 0 by
    rw [hp0, map_zero] at hp
    exact (mul_eq_zero.1 hp).resolve_left (pow_ne_zero k denominator_ne_zero)
  by_contra hne
  set pC : MvPolynomial (Fin 2) ℂ := MvPolynomial.map (Int.castRingHom ℂ) p with hpC
  have hpC0 : pC ≠ 0 := fun h0 =>
    hne (MvPolynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective (by
      rw [← hpC, h0, map_zero]))
  set σ : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
    aeval fun i => C Complex.I * X i
  have hσ : σ pC ≠ 0 := fun h0 => hpC0 <| by
    have hinv : (aeval fun i => C (-Complex.I) * X i :
        MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ).comp σ = AlgHom.id ℂ _ := by
      ext1 i
      simp only [σ, AlgHom.comp_apply, aeval_X, map_mul, aeval_C, AlgHom.id_apply,
        MvPolynomial.algebraMap_eq]
      rw [← mul_assoc, ← map_mul, mul_neg, Complex.I_mul_I, neg_neg, map_one, one_mul]
    simpa [h0] using (DFunLike.congr_fun hinv pC).symm
  obtain ⟨q, hq, m, hm, hev⟩ := BMW.exists_eval_ne_zero_of_infinite (σ pC) hσ (Set.Ioi (1 : ℝ))
    (Set.Ioi_infinite 1) (fun _ h => h) n
  have hq1 : (1 : ℝ) < q := hq
  have hqC : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
  have hzC : (q : ℂ) ^ 2 - 1 ≠ 0 := by
    have : q ^ 2 - 1 ≠ 0 := by nlinarith
    exact_mod_cast this
  have hloop := BMW.loopValue_unit_iter_ne_zero q hq1 hqC hzC m
  set d := (BMW.Datum.unit ℂ ℂ (q : ℂ) hqC hzC).iter m with hd
  have hda : d.a = (q : ℂ) ^ (2 * m) := by
    rw [hd, BMW.Datum.iter_a]
    exact one_mul _
  have hdq : d.q = (q : ℂ) := by
    rw [hd, BMW.Datum.iter_q]
    rfl
  have hz' : (q : ℂ) - (q : ℂ)⁻¹ ≠ 0 := by
    intro h0
    rw [sub_eq_zero] at h0
    have := mul_inv_cancel₀ hqC
    rw [← h0] at this
    exact hzC (by rw [sq, this, sub_self])
  obtain ⟨f, hfl, -, hfz⟩ := exists_ringHom (.mk0 d.a d.ha) (.mk0 d.loopValue hloop)
    ((q : ℂ)⁻¹ - q) (by
      rw [Units.val_inv_eq_inv_val, Units.val_mk0, Units.val_mk0, BMW.Datum.loopValue, hdq]
      field_simp
      ring)
  rw [Units.val_mk0, hda] at hfl
  have hfx : f x = 0 := h q hq1 m hm f hfl hfz
  apply hev
  have h2 := congrArg f hp
  rw [map_mul, hfx, mul_zero] at h2
  have h3 : ∀ P : MvPolynomial (Fin 2) ℤ, f (aeval ![(lam : GenericRing), z] P) =
      eval ![(q : ℂ) ^ (2 * m), (q : ℂ)⁻¹ - q] (MvPolynomial.map (Int.castRingHom ℂ) P) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C c => simp
    | add P Q hP hQ => simp only [map_add, hP, hQ]
    | mul_X P i hP =>
      simp only [map_mul, aeval_X, map_X, eval_X, hP]
      fin_cases i <;> simp [hfl, hfz]
  rw [h3] at h2
  have h4 : ∀ P : MvPolynomial (Fin 2) ℂ,
      eval ![-(Complex.I * (q : ℂ) ^ (2 * m)), Complex.I * ((q : ℂ) - (q : ℂ)⁻¹)] (σ P) =
        eval ![(q : ℂ) ^ (2 * m), (q : ℂ)⁻¹ - q] P := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C c => simp [σ]
    | add P Q hP hQ => simp only [map_add, hP, hQ]
    | mul_X P i hP =>
      simp only [σ, map_mul, aeval_X, eval_X, eval_C] at hP ⊢
      rw [hP]
      fin_cases i <;> simp [← mul_assoc, Complex.I_mul_I]
  rw [h4]
  exact h2.symm

end BWMAlgebra.GenericRing

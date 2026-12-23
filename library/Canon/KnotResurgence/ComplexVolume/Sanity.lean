/-
Tests for Galois conjugates and complex volumes of Neumann–Zagier data.
-/
import Canon.KnotResurgence.ComplexVolume
import Canon.Lemmas.Algebra.ComplexAutomorphism
import Canon.Lemmas.KnotResurgence.VolumeData
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.NumberTheory.NumberField.Basic

/-!
# Tests: conjugate data and complex volumes

* the two regular tetrahedra of the figure-eight knot complement have as complex volumes `-i Vol`
  and its translates by `π² / 6`, with `Vol` the hyperbolic volume, and their complex conjugates
  have `i Vol`;
* the figure-eight triangulation at two real shapes has only real complex volumes;
* two complex volumes of any datum differ by a multiple of `π² / 6`, and they do not depend on the
  flattening;
* the imaginary part of a complex volume is the sum of the Bloch–Wigner dilogarithms at `1/z`;
* conjugation is functorial, keeps the symplectic property of the matrices and commutes with the
  one-loop torsion, and every embedding of the field of the shapes gives a conjugate.
-/

noncomputable section

open Complex Finset

open scoped Real

namespace NeumannZagierDatum.ComplexVolumeTests

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The complex volumes of the figure-eight knot complement at its complete structure are
`-i Vol + m π² / 6`: so `e^(S₀/ħ)` grows like `e^(Vol N / 2π)` at `ħ = -2 π i / N`. -/
theorem isComplexVolume_regularPair (V : ℂ) :
    regularPair.IsComplexVolume V ↔ ∃ m : ℤ,
      V = (m : ℂ) * (π ^ 2 / 6 : ℝ) - I * ((Hyperbolic.figureEightVolume 0 : ℝ) : ℂ) := by
  have hz : ∀ j, regularPair.z j = regularShape := fun _ => rfl
  constructor
  · rintro ⟨m, Z, Z'', hexp, -, rfl⟩
    choose a ha using fun j => exp_eq_exp_iff_exists_int.1 ((hexp j).1.trans (hz j))
    choose b hb using fun j => exp_eq_exp_iff_exists_int.1
      ((hexp j).2.trans (by rw [hz, one_sub_one_div_regularShape]; rfl))
    refine ⟨m + 3 + ((8 * a 0 - 2 * b 0 - 12 * a 0 * b 0) + (8 * a 1 - 2 * b 1 - 12 * a 1 * b 1)),
      ?_⟩
    simp only [hz, ha, hb, one_sub_one_div_regularShape, log_regularShape,
      dilog_one_div_regularShape, Fin.sum_univ_two]
    simp [regularPair]
    linear_combination (-(π : ℂ) ^ 2 * ((4 : ℂ) / 9 + 4 * ((a 0 : ℂ) + a 1) / 3 -
      ((b 0 : ℂ) + b 1) / 3 - 2 * ((a 0 : ℂ) * b 0 + a 1 * b 1))) * I_sq
  · rintro ⟨m, rfl⟩
    refine ⟨m - 3, fun _ => π * I / 3, fun _ => π * I / 3, fun i => ?_, fun i => ?_, ?_⟩
    · rw [hz, one_sub_one_div_regularShape, regularShape]
      exact ⟨rfl, rfl⟩
    · simp only [Fin.sum_univ_two]
      fin_cases i <;> simp [regularPair] <;> ring
    · simp only [hz, one_sub_one_div_regularShape, log_regularShape, dilog_one_div_regularShape,
        Fin.sum_univ_two]
      simp [regularPair]
      linear_combination (4 * (π : ℂ) ^ 2 / 9) * I_sq

/-- The complex conjugate shapes of the figure-eight knot have complex volumes
`i Vol + m π² / 6`. -/
theorem isComplexVolume_conjugate_regularPair (V : ℂ) :
    (regularPair.conjugate (starRingEnd ℂ)).IsComplexVolume V ↔ ∃ m : ℤ,
      V = (m : ℂ) * (π ^ 2 / 6 : ℝ) + I * ((Hyperbolic.figureEightVolume 0 : ℝ) : ℂ) := by
  have hz : ∀ j, (regularPair.conjugate (starRingEnd ℂ)).z j = starRingEnd ℂ regularShape :=
    fun _ => rfl
  constructor
  · rintro ⟨m, Z, Z'', hexp, -, rfl⟩
    choose a ha using fun j => exp_eq_exp_iff_exists_int.1
      (show exp (Z j) = exp (-π * I / 3) by rw [(hexp j).1, hz, conj_regularShape])
    choose b hb using fun j => exp_eq_exp_iff_exists_int.1
      (show exp (Z'' j) = exp (-π * I / 3) by
        rw [(hexp j).2, hz, one_sub_one_div_conj_regularShape, conj_regularShape])
    refine ⟨m - 1 + ((4 * a 0 + 2 * b 0 - 12 * a 0 * b 0) + (4 * a 1 + 2 * b 1 - 12 * a 1 * b 1)),
      ?_⟩
    have h1 : 1 - regularShape = starRingEnd ℂ regularShape := by
      simpa only [one_div_conj_regularShape] using one_sub_one_div_conj_regularShape
    simp only [hz, ha, hb, one_div_conj_regularShape, h1, log_conj_regularShape, dilog_regularShape,
      Fin.sum_univ_two]
    simp [regularPair, conjugate]
    linear_combination (-(π : ℂ) ^ 2 * (-(2 : ℂ) / 9 + 2 * ((a 0 : ℂ) + a 1) / 3 +
      ((b 0 : ℂ) + b 1) / 3 - 2 * ((a 0 : ℂ) * b 0 + a 1 * b 1))) * I_sq
  · rintro ⟨m, rfl⟩
    refine ⟨m - 3, fun _ => -π * I / 3, fun _ => 5 * π * I / 3, fun i => ?_, fun i => ?_, ?_⟩
    · rw [hz, one_sub_one_div_conj_regularShape, conj_regularShape]
      refine ⟨rfl, ?_⟩
      rw [show 5 * (π : ℂ) * I / 3 = -π * I / 3 + 2 * π * I by ring, exp_periodic]
    · simp only [Fin.sum_univ_two]
      fin_cases i <;> simp [regularPair, conjugate] <;> ring
    · simp only [hz, Fin.sum_univ_two]
      rw [one_sub_one_div_conj_regularShape, one_div_conj_regularShape, log_conj_regularShape,
        dilog_regularShape]
      simp [regularPair, conjugate]
      linear_combination (4 * (π : ℂ) ^ 2 / 9) * I_sq

/-- `-i Vol` is a complex volume of the figure-eight knot complement. -/
theorem isComplexVolume_regularPair_vol :
    regularPair.IsComplexVolume (-(I * ((Hyperbolic.figureEightVolume 0 : ℝ) : ℂ))) :=
  (isComplexVolume_regularPair _).2 ⟨0, by simp⟩

/-- `0` is no complex volume of the figure-eight knot complement. -/
theorem not_isComplexVolume_regularPair_zero : ¬ regularPair.IsComplexVolume 0 := by
  rw [isComplexVolume_regularPair]
  rintro ⟨m, h⟩
  have := congrArg Complex.im h
  simp [pow_two] at this
  linarith [Hyperbolic.figureEightVolume_zero_bounds.1]

/-- The complex conjugate solution does not have the complex volume `-i Vol` of the geometric
one. -/
theorem not_isComplexVolume_conjugate_regularPair :
    ¬ (regularPair.conjugate (starRingEnd ℂ)).IsComplexVolume
      (-(I * ((Hyperbolic.figureEightVolume 0 : ℝ) : ℂ))) := by
  rw [isComplexVolume_conjugate_regularPair]
  rintro ⟨m, h⟩
  have := congrArg Complex.im h
  simp [pow_two] at this
  linarith [Hyperbolic.figureEightVolume_zero_bounds.1]

/-- Real shapes have zero volume: every complex volume is real. -/
theorem im_eq_zero_of_isComplexVolume_goldenPair (V : ℂ)
    (h : goldenPair.IsComplexVolume V) : V.im = 0 := by
  obtain ⟨m, Z, Z'', hexp, heq, rfl⟩ := h
  have hz : ∀ j, goldenPair.z j = (goldenRoot : ℂ) := fun _ => rfl
  have hne : 1 - 1 / (goldenRoot : ℂ) ≠ 0 := by
    rw [sub_ne_zero]; intro e; exact goldenRoot_ne.2 (by field_simp [goldenRoot_ne.1] at e; exact e)
  choose a ha using fun j => exp_eq_exp_iff_exists_int.1
    ((hexp j).1.trans (by rw [hz]; exact (exp_log goldenRoot_ne.1).symm))
  choose b hb using fun j => exp_eq_exp_iff_exists_int.1
    ((hexp j).2.trans (by rw [hz]; exact (exp_log hne).symm))
  have e0 := congrArg Complex.im (heq 0)
  simp only [Fin.sum_univ_two, ha, hb, hz, log_goldenRoot, log_one_sub_one_div_goldenRoot] at e0 ⊢
  simp [goldenPair] at e0
  have hab : (b 0 : ℝ) + b 1 + 2 * a 0 + 2 * a 1 = -1 := by
    have : π * ((b 0 : ℝ) + b 1 + 2 * a 0 + 2 * a 1 + 1) = 0 := by linarith
    linarith [(mul_eq_zero.1 this).resolve_left Real.pi_ne_zero]
  simp [goldenPair, dilog_one_div_goldenRoot_im, pow_two, -one_div, Real.log_neg_eq_log]
  linear_combination (π * Real.log goldenRoot) * hab

/-- The real shapes have a complex volume. -/
theorem exists_isComplexVolume_goldenPair : ∃ V, goldenPair.IsComplexVolume V := by
  refine ⟨_, 0, fun j => log (goldenRoot : ℂ) + (![-1, 0] j : ℤ) * (2 * π * I),
    fun j => log (1 - 1 / (goldenRoot : ℂ)) + (![1, 0] j : ℤ) * (2 * π * I),
    fun j => ⟨?_, ?_⟩, fun i => ?_, rfl⟩
  · rw [exp_add, exp_int_mul_two_pi_mul_I, mul_one, exp_log goldenRoot_ne.1]; rfl
  · rw [exp_add, exp_int_mul_two_pi_mul_I, mul_one, exp_log]
    · rfl
    rw [one_sub_one_div_goldenRoot]
    exact_mod_cast (by linarith [goldenRoot_mem_Ioo.2] : (0 : ℝ) < 2 - goldenRoot).ne'
  · fin_cases i <;>
      simp [goldenPair, log_goldenRoot, log_one_sub_one_div_goldenRoot, Fin.sum_univ_two,
        -one_div] <;>
      ring

/-- Two complex volumes of a datum differ by a multiple of `π² / 6`: the value does not depend on
the logarithms chosen. -/
theorem isComplexVolume_sub (D : NeumannZagierDatum ι) {V V' : ℂ}
    (h : D.IsComplexVolume V) (h' : D.IsComplexVolume V') :
    ∃ m : ℤ, V - V' = (m : ℂ) * (π ^ 2 / 6 : ℝ) := by
  obtain ⟨m, Z, Z'', hexp, heq, rfl⟩ := h
  obtain ⟨m', W, W'', hexp', heq', rfl⟩ := h'
  have h2π : (2 : ℂ) * π * I ≠ 0 := two_pi_I_ne_zero
  have hne : ∀ j, 1 - 1 / D.z j ≠ 0 := fun j => by rw [← (hexp j).2]; exact exp_ne_zero _
  choose a ha using fun j => exp_eq_exp_iff_exists_int.1 ((hexp j).1.trans (hexp' j).1.symm)
  choose b hb using fun j => exp_eq_exp_iff_exists_int.1 ((hexp j).2.trans (hexp' j).2.symm)
  choose k hk using fun j => exp_eq_exp_iff_exists_int.1 ((hexp' j).2.trans (exp_log (hne j)).symm)
  have hd : ∀ i, ∑ j, ((D.A i j : ℂ) * (a j : ℂ) + (D.B i j : ℂ) * (b j : ℂ)) = 0 := fun i => by
    refine (mul_eq_zero.1 ?_).resolve_left h2π
    rw [mul_sum, ← sub_eq_zero.2 ((heq i).trans (heq' i).symm), ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by rw [ha j, hb j]; ring
  have hflat : ∀ i, ∑ j, ((D.A i j : ℂ) * (W j - π * I * D.f j) +
      (D.B i j : ℂ) * (W'' j - π * I * D.f'' j)) = 0 := fun i => by
    have hν : (D.ν i : ℂ) = ∑ j, ((D.A i j : ℂ) * D.f j + (D.B i j : ℂ) * D.f'' j) := by
      rw [← congrFun D.flattening i]
      simp [Matrix.mulVec, dotProduct, sum_add_distrib]
    have := heq' i
    rw [hν, mul_sum] at this
    rw [← sub_eq_zero.2 this, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  have hs := sum_symplectic_eq_zero D hflat hd
  refine ⟨m - m' + 6 * ∑ j, (2 * (a j * D.f'' j - b j * D.f j) - 4 * k j * a j - 2 * a j * b j),
    ?_⟩
  have key : ∑ j, (dilog (1 / D.z j) + (Z'' j - log (1 - 1 / D.z j)) * Z j -
        (Z j - π * I * D.f j) * (Z'' j + π * I * D.f'' j) / 2) -
      ∑ j, (dilog (1 / D.z j) + (W'' j - log (1 - 1 / D.z j)) * W j -
        (W j - π * I * D.f j) * (W'' j + π * I * D.f'' j) / 2) =
      π * I * 0 + ∑ j, (π : ℂ) ^ 2 *
        (2 * ((a j : ℂ) * D.f'' j - b j * D.f j) - 4 * k j * a j - 2 * a j * b j) := by
    rw [← hs, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [ha j, hb j, hk j]
    linear_combination ((π : ℂ) ^ 2) *
      (2 * (b j : ℂ) * a j + 4 * (k j : ℂ) * a j + 2 * b j * D.f j - 2 * a j * D.f'' j) * I_sq
  rw [← mul_sum, mul_zero, zero_add] at key
  push_cast
  linear_combination key

/-- The complex volumes do not depend on the flattening: data with the same equations and shapes
have the same ones. -/
theorem isComplexVolume_flattening (D D' : NeumannZagierDatum ι) {V : ℂ} (hA : D'.A = D.A)
    (hB : D'.B = D.B) (hν : D'.ν = D.ν) (hz : D'.z = D.z) (h : D.IsComplexVolume V) :
    D'.IsComplexVolume V := by
  obtain ⟨m, Z, Z'', hexp, heq, rfl⟩ := h
  have hflat : ∀ (f g : ι → ℤ), D.A.mulVec f + D.B.mulVec g = D.ν → ∀ i,
      ∑ j, ((D.A i j : ℂ) * f j + (D.B i j : ℂ) * g j) = D.ν i := fun f g e i => by
    rw [← congrFun e i]
    simp [Matrix.mulVec, dotProduct, sum_add_distrib]
  have e' : D.A.mulVec D'.f + D.B.mulVec D'.f'' = D.ν := by
    rw [← hA, ← hB, ← hν]; exact D'.flattening
  have hd : ∀ i, ∑ j, ((D.A i j : ℂ) * ((D'.f j : ℂ) - D.f j) +
      (D.B i j : ℂ) * ((D'.f'' j : ℂ) - D.f'' j)) = 0 := fun i => by
    rw [← sub_self ((D.ν i : ℂ))]
    nth_rewrite 1 [← hflat _ _ e' i]
    rw [← hflat _ _ D.flattening i, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  have hu : ∀ i, ∑ j, ((D.A i j : ℂ) * (Z j - π * I * D.f j) +
      (D.B i j : ℂ) * (Z'' j - π * I * D.f'' j)) = 0 := fun i => by
    rw [← sub_self (π * I * (D.ν i : ℂ))]
    nth_rewrite 1 [← heq i]
    rw [← hflat _ _ D.flattening i, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  have hs := sum_symplectic_eq_zero D hu hd
  refine ⟨m + 3 * ∑ j, (2 * (D'.f j - D.f j) * D.f'' j + (D'.f j - D.f j) * (D'.f'' j - D.f'' j)),
    Z, Z'', by rw [hz]; exact hexp, by rw [hA, hB, hν]; exact heq, ?_⟩
  rw [hz]
  push_cast
  rw [← sub_eq_zero]
  simp only [mul_sum, add_mul, sum_mul, add_assoc, ← sum_add_distrib]
  rw [add_sub_add_left_eq_sub, ← sum_sub_distrib]
  refine Eq.trans (sum_congr rfl fun j _ => ?_)
    (show ∑ j, -(π * I / 2) * ((Z j - π * I * D.f j) * ((D'.f'' j : ℂ) - D.f'' j) -
      (Z'' j - π * I * D.f'' j) * ((D'.f j : ℂ) - D.f j)) * (-1) = 0 by
        rw [← sum_mul, ← mul_sum, hs]; ring)
  linear_combination (-(π : ℂ) ^ 2 / 2) * ((D'.f j : ℂ) - D.f j) *
    ((D.f'' j : ℂ) + D'.f'' j) * I_sq

/-- The imaginary part of a complex volume is the sum over the shapes of the Bloch–Wigner
dilogarithm at `1/z`, which is minus its value at `z`. -/
theorem im_eq_sum_of_isComplexVolume (D : NeumannZagierDatum ι) {V : ℂ}
    (h : D.IsComplexVolume V) :
    V.im = ∑ j, ((dilog (1 / D.z j)).im + (1 - 1 / D.z j).arg * Real.log ‖1 / D.z j‖) := by
  obtain ⟨m, Z, Z'', hexp, heq, rfl⟩ := h
  have hx : ∀ j, Real.log ‖D.z j‖ = (Z j).re := fun j => by
    rw [← (hexp j).1, norm_exp, Real.log_exp]
  have hy : ∀ j, Real.log ‖1 - (D.z j)⁻¹‖ = (Z'' j).re := fun j => by
    rw [← one_div, ← (hexp j).2, norm_exp, Real.log_exp]
  have hν : ∀ i, ∑ j, ((D.A i j : ℂ) * D.f j + (D.B i j : ℂ) * D.f'' j) = D.ν i := fun i => by
    rw [← congrFun D.flattening i]
    simp [Matrix.mulVec, dotProduct, sum_add_distrib]
  have hre : ∀ i, ∑ j, ((D.A i j : ℂ) * ((Z j).re : ℂ) + (D.B i j : ℂ) * ((Z'' j).re : ℂ)) = 0 :=
    fun i => by
      have := congrArg Complex.re (heq i)
      simp at this
      exact_mod_cast this
  have him : ∀ i, ∑ j, ((D.A i j : ℂ) * (((Z j).im - π * D.f j : ℝ) : ℂ) +
      (D.B i j : ℂ) * (((Z'' j).im - π * D.f'' j : ℝ) : ℂ)) = 0 := fun i => by
    have h1 := congrArg Complex.im (heq i)
    have h2 := congrArg Complex.re (hν i)
    simp at h1 h2
    rw [← h2, mul_sum] at h1
    push_cast
    have h3 : ((∑ j, ((D.A i j : ℝ) * ((Z j).im - π * D.f j) +
        (D.B i j : ℝ) * ((Z'' j).im - π * D.f'' j)) : ℝ) : ℂ) = 0 := by
      rw [ofReal_eq_zero, ← sub_eq_zero.2 h1, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by ring
    exact_mod_cast h3
  have hs := congrArg Complex.re (sum_symplectic_eq_zero D hre him)
  simp at hs
  simp only [sub_im, add_im, mul_im, im_sum, ← ofReal_intCast, ofReal_re, ofReal_im, zero_mul,
    mul_zero, add_zero, zero_add]
  simp [log_re, log_im, hx, hy, div_ofNat_im]
  rw [← sub_eq_zero]
  simp only [← sum_sub_distrib]
  refine Eq.trans (sum_congr rfl fun j _ => ?_)
    (show ∑ j, ((1 : ℝ) / 2) * ((Z j).re * ((Z'' j).im - π * D.f'' j) -
      (Z'' j).re * ((Z j).im - π * D.f j)) = 0 by rw [← mul_sum, sum_sub_distrib, hs, mul_zero])
  ring

/-- Translates of a complex volume by `π² / 6` are complex volumes. -/
theorem isComplexVolume_add (D : NeumannZagierDatum ι) {V : ℂ} (h : D.IsComplexVolume V)
    (k : ℤ) : D.IsComplexVolume (V + (k : ℂ) * (π ^ 2 / 6 : ℝ)) := by
  obtain ⟨m, Z, Z'', hexp, heq, rfl⟩ := h
  exact ⟨m + k, Z, Z'', hexp, heq, by push_cast; ring⟩

/-- Translating a complex volume of the real shapes by `π² / 6` gives one. -/
theorem isComplexVolume_goldenPair_add (V : ℂ) (h : goldenPair.IsComplexVolume V) :
    goldenPair.IsComplexVolume (V + (π ^ 2 / 6 : ℝ)) := by
  simpa using isComplexVolume_add goldenPair h 1

/-- Conjugating by the identity changes nothing. -/
theorem conjugate_id (D : NeumannZagierDatum ι) : D.conjugate (RingHom.id ℂ) = D := rfl

/-- Conjugating twice is conjugating by the composite. -/
theorem conjugate_conjugate (D : NeumannZagierDatum ι) (σ τ : ℂ →+* ℂ) :
    (D.conjugate σ).conjugate τ = D.conjugate (τ.comp σ) := rfl

/-- **Every embedding of the field of the shapes gives a conjugate datum**: it is the restriction of
an endomorphism of `ℂ`. -/
theorem exists_conjugate_z_eq (D : NeumannZagierDatum ι) {K : Type*} [Field K] [NumberField K]
    (i τ : K →+* ℂ) {s : ι → K} (h : ∀ j, D.z j = i (s j)) :
    ∃ σ : ℂ →+* ℂ, ∀ j, (D.conjugate σ).z j = τ (s j) := by
  have : IsAlgClosure ℚ (algebraicClosure ℚ ℂ) := algebraicClosure.isAlgClosure ℚ ℂ
  have : Normal ℚ (algebraicClosure ℚ ℂ) := IsAlgClosure.normal ℚ _
  let lift (f : K →+* ℂ) : K →ₐ[ℚ] algebraicClosure ℚ ℂ :=
    f.toRatAlgHom.codRestrict (algebraicClosure ℚ ℂ).toSubalgebra fun x =>
      mem_algebraicClosure_iff.2
        ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).algHom f.toRatAlgHom)
  let e (f : K →+* ℂ) : K ≃ₐ[ℚ] (lift f).fieldRange := AlgEquiv.ofInjectiveField (lift f)
  obtain ⟨σ, hσ⟩ := Complex.exists_ringEquiv_extending
    (((e i).symm.trans (e τ)).liftNormal (algebraicClosure ℚ ℂ))
  refine ⟨σ, fun j => (congrArg σ (h j)).trans ((hσ (lift i (s j))).trans ?_)⟩
  have h' := AlgEquiv.liftNormal_commutes ((e i).symm.trans (e τ)) (algebraicClosure ℚ ℂ)
    (e i (s j))
  rw [AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply] at h'
  exact congrArg Subtype.val h'

/-- **The conjugate keeps the laws of Neumann and Zagier**: its matrices have `A Bᵀ = B Aᵀ` and
`A Aᵀ + B Bᵀ` is non-singular, so that they are the upper half of a symplectic matrix. -/
theorem conjugate_symplectic (D : NeumannZagierDatum ι) (σ : ℂ →+* ℂ) :
    let E := D.conjugate σ
    E.A * E.B.transpose = E.B * E.A.transpose ∧
      (E.A * E.A.transpose + E.B * E.B.transpose).det ≠ 0 := by
  intro E
  refine ⟨E.mul_transpose_eq, fun h => ?_⟩
  obtain ⟨v, hv, h0⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h
  have hs : Matrix.vecMul v E.A ⬝ᵥ Matrix.vecMul v E.A +
      Matrix.vecMul v E.B ⬝ᵥ Matrix.vecMul v E.B = 0 := by
    have := congrArg (v ⬝ᵥ ·) h0
    simpa only [Matrix.vecMul_add, dotProduct_add, dotProduct_zero, ← Matrix.vecMul_vecMul,
      Matrix.vecMul_transpose, Matrix.dotProduct_mulVec] using this
  have hn : ∀ u : ι → ℤ, 0 ≤ u ⬝ᵥ u := fun u => sum_nonneg fun i _ => mul_self_nonneg (u i)
  have hA := hn (Matrix.vecMul v E.A)
  have hB := hn (Matrix.vecMul v E.B)
  exact hv (E.full_rank v (dotProduct_self_eq_zero.1 (by omega))
    (dotProduct_self_eq_zero.1 (by omega)))

/-- Complex conjugation sends the regular shape to `exp (-π i / 3)`. -/
theorem z_conjugate_regularPair (j : Fin 2) :
    (regularPair.conjugate (starRingEnd ℂ)).z j = exp (-π * I / 3) :=
  conj_regularShape

/-- The one-loop torsion of the conjugate datum is the conjugate torsion. -/
theorem oneLoop_conjugate (D : NeumannZagierDatum ι) (σ : ℂ →+* ℂ) :
    (D.conjugate σ).oneLoop = σ D.oneLoop := by
  simp only [oneLoop, conjugate, map_mul, map_prod, map_zpow₀, map_sub, map_one, map_div₀,
    map_ofNat]
  congr 2
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [Matrix.mul_diagonal, Matrix.add_apply]

end NeumannZagierDatum.ComplexVolumeTests

end

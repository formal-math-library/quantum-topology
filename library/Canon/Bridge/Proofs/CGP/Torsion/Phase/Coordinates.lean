/-
The differential of the change of coordinates of a new solid torus.
-/
import Canon.Bridge.Proofs.CGP.Torsion.Phase.Gluing
import Canon.Lemmas.Knot.PolarChart

/-!
# Vectors of a directed tube in the coordinates of the new solid tori

The new solid tori of a directed tube are the tube after the change of coordinates
`(t, z) ↦ (2πt, e^{-2πist} conj (compressDisc z))`.  At a point with the disc coordinates `z` and
`ζ` a vector `(α, ζη)` of the tube has the coordinates `(α / 2π, z b)`, where the real part of `b`
is a positive multiple of that of `η` and the imaginary part is `-Im η - s α`.  So radial vectors
stay radial and the rule does not depend on the angle.

## Main definitions

* `Knot.Tube.discPoint s t z`: the disc coordinate `ζ`.
* `Knot.Tube.solidCoeff s z α η`: the coefficient `b`.

## Main results

* `Knot.Tube.mfderiv_compress_flipChange`: the rule.
-/

noncomputable section

open scoped Manifold ContDiff Real ComplexConjugate
open Set Function

namespace Knot.Tube

/-- The disc coordinate in the tube of the point `(t, z)` of a new solid torus. -/
def discPoint (s : ℤ) (t : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (((-(2 * π * s * t) : ℝ) : ℂ) * Complex.I) * conj (compressDisc z)

/-- The change of coordinates of a new solid torus, the compression included. -/
def coordChange (s : ℤ) (p : ℝ × ℂ) : ℝ × ℂ := (2 * π * p.1, discPoint s p.1 p.2)

/-- The coefficient of the disc coordinate of the vector `(α, ζη)`. -/
def solidCoeff (s : ℤ) (z : ℂ) (α : ℝ) (η : ℂ) : ℂ :=
  ⟨η.re * (1 + 64 / 3 * Complex.normSq z), -η.im - s * α⟩

theorem discPoint_eq (s : ℤ) (t : ℝ) (z : ℂ) :
    discPoint s t z = Complex.exp (((-(2 * π * s * t) : ℝ) : ℂ) * Complex.I) *
      ((compressScale / √(1 + 64 / 3 * Complex.normSq z) : ℝ) * conj z) := by
  rw [discPoint, compressDisc_apply, Complex.normSq_eq_norm_sq, map_mul, Complex.conj_ofReal]

theorem discPoint_zero_left (s : ℤ) (z : ℂ) : discPoint s 0 z = conj (compressDisc z) := by
  simp [discPoint]

theorem norm_discPoint (s : ℤ) (t : ℝ) (z : ℂ) : ‖discPoint s t z‖ = compressRadius ‖z‖ := by
  rw [discPoint, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_conj,
    norm_compressDisc]

theorem contDiff_compressDisc : ContDiff ℝ ∞ compressDisc :=
  contDiff_const.mul (contDiff_radialShrink (E := ℂ) contDiff_const contDiff_id fun _ => by
    norm_num)

theorem contDiff_coordChange (s : ℤ) : ContDiff ℝ ∞ (coordChange s) :=
  (contDiff_const.mul contDiff_fst).prodMk
    ((((Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul contDiff_fst).neg)).mul
      contDiff_const).cexp).mul
        (Complex.conjCLE.contDiff.comp (contDiff_compressDisc.comp contDiff_snd)))

/-- The differential of the change of coordinates. -/
theorem fderiv_coordChange (s : ℤ) (t : ℝ) (z : ℂ) (α : ℝ) (η : ℂ) :
    fderiv ℝ (coordChange s) (t, z) (α / (2 * π), z * solidCoeff s z α η) =
      (α, discPoint s t z * η) := by
  refine fderiv_apply_eq_of_hasDerivAt ((contDiff_coordChange s).differentiable (by simp) _) ?_
  have hπ : (2 * π) ≠ 0 := by positivity
  set q := 1 + 64 / 3 * Complex.normSq z with hq
  have hq0 : 0 < q := by
    have := Complex.normSq_nonneg z
    positivity
  set a := α / (2 * π)
  set b := solidCoeff s z α η
  have h1 : HasDerivAt (fun ε : ℝ => 2 * π * (t + ε * a)) α 0 := by
    refine ((((hasDerivAt_id (0 : ℝ)).mul_const a).const_add t).const_mul (2 * π)).congr_deriv ?_
    simp only [a]
    field_simp
  have h2 : HasDerivAt
      (fun ε : ℝ => Complex.exp (((-(2 * π * s * (t + ε * a)) : ℝ) : ℂ) * Complex.I))
      (Complex.exp (((-(2 * π * s * t) : ℝ) : ℂ) * Complex.I) *
        (((-(2 * π * s * a) : ℝ) : ℂ) * Complex.I)) 0 := by
    have h : HasDerivAt (fun ε : ℝ => -(2 * π * s * (t + ε * a))) (-(2 * π * s * a)) 0 := by
      simpa using
        ((((hasDerivAt_id (0 : ℝ)).mul_const a).const_add t).const_mul (2 * π * s)).fun_neg
    simpa using (h.ofReal_comp.mul_const Complex.I).cexp
  have h3 : HasDerivAt
      (fun ε : ℝ => √(1 + 64 / 3 * (Complex.normSq z *
        ((1 + ε * b.re) ^ 2 + (ε * b.im) ^ 2))))
      (64 / 3 * Complex.normSq z * b.re / √q) 0 := by
    have hi : HasDerivAt (fun ε : ℝ => ε * b.re) b.re 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const b.re
    have hj : HasDerivAt (fun ε : ℝ => ε * b.im) b.im 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const b.im
    have h := ((((hi.const_add 1).fun_pow 2).fun_add (hj.fun_pow 2)).const_mul
      (Complex.normSq z)).const_mul (64 / 3 : ℝ) |>.const_add 1
    have h' := h.sqrt (by simpa [hq] using hq0.ne')
    refine h'.congr_deriv ?_
    simp only [zero_mul, add_zero, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_one, ← hq]
    ring
  have hs : √q ≠ 0 := (Real.sqrt_pos.2 hq0).ne'
  have h4 : HasDerivAt (fun ε : ℝ => ((compressScale / √(1 + 64 / 3 * (Complex.normSq z *
        ((1 + ε * b.re) ^ 2 + (ε * b.im) ^ 2))) : ℝ) : ℂ) * (1 + (ε : ℂ) * conj b) * conj z)
      ((((compressScale / √q : ℝ) : ℂ) * conj z) *
        (((b.re / q - b.re : ℝ) : ℂ) + conj b)) 0 := by
    have h5 := ((hasDerivAt_const (0 : ℝ) compressScale).fun_div h3
      (by simpa [hq] using hs)).ofReal_comp
    have h6 : HasDerivAt (fun ε : ℝ => (1 + (ε : ℂ) * conj b)) (conj b) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const (conj b)).const_add 1
    refine ((h5.fun_mul h6).mul_const (conj z)).congr_deriv ?_
    simp only [zero_mul, add_zero, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_one, ← hq, Complex.ofReal_zero, zero_sub]
    rw [Real.sq_sqrt hq0.le]
    have e : -(compressScale * (64 / 3 * Complex.normSq z * b.re / √q)) / q =
        compressScale / √q * (b.re / q - b.re) := by
      field_simp
      rw [hq]
      ring
    rw [e]
    push_cast
    ring
  have key := h1.prodMk (h2.fun_mul h4)
  refine HasDerivAt.congr_of_eventuallyEq (key.congr_deriv ?_)
    (Filter.Eventually.of_forall fun ε => Prod.ext ?_ ?_)
  · refine Prod.ext rfl ?_
    show _ = discPoint s t z * η
    rw [discPoint_eq]
    simp only [zero_mul, add_zero, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_one, Complex.ofReal_zero, ← hq]
    have e : ((-(2 * π * s * a) : ℝ) : ℂ) * Complex.I +
        (((b.re / q - b.re : ℝ) : ℂ) + conj b) = η := by
      refine Complex.ext ?_ ?_
      · simp [b, solidCoeff, ← hq, hq0.ne']
      · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
          Complex.I_re, Complex.I_im, Complex.conj_im, b, solidCoeff, a]
        field_simp
        ring
    rw [← e]
    ring
  · show 2 * π * (t + ε * a) = 2 * π * (t + ε * a)
    rfl
  · show discPoint s (t + ε * a) (z + (ε : ℝ) • (z * b)) = _
    have e : z + (ε : ℝ) • (z * b) = z * (1 + (ε : ℂ) * b) := by
      rw [Complex.real_smul]
      ring
    rw [e, discPoint_eq, map_mul Complex.normSq]
    have e' : Complex.normSq (1 + (ε : ℂ) * b) = (1 + ε * b.re) ^ 2 + (ε * b.im) ^ 2 := by
      rw [Complex.normSq_apply]
      simp
      ring
    simp only [e', map_mul, map_add, map_one, Complex.conj_ofReal]
    ring

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ} {K : Link (𝓡 3) M n}

omit [IsManifold (𝓡 3) ∞ M] in
theorem compress_flipChange (T : Tube K) (j : Fin n) (s : ℤ) :
    (fun p => T.compress j (SpaceReading.flipChange s p)) = T j ∘ coordChange s := by
  funext p
  simp only [comp_apply, coordChange, SpaceReading.flipChange, compress_apply, discPoint]
  refine congrArg (fun w => T j (2 * π * p.1, w)) ?_
  simp only [compressDisc_apply, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
    Complex.norm_conj, map_mul, Complex.conj_ofReal]
  ring

omit [IsManifold (𝓡 3) ∞ M] in
theorem mfderiv_prod_eq_self (T : Tube K) (j : Fin n) (p : ℝ × ℂ) (v : ℝ × ℂ) :
    (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T j) p v : EuclideanSpace ℝ (Fin 3)) =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T j) p v := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]

omit [IsManifold (𝓡 3) ∞ M] in
/-- **A vector of the tube in the coordinates of the new solid torus.** -/
theorem mfderiv_compress_flipChange (T : Tube K) (j : Fin n) (s : ℤ) (t : ℝ) (z : ℂ) (α : ℝ)
    (η : ℂ) :
    (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (fun p => T.compress j (SpaceReading.flipChange s p)) (t, z)
        (α / (2 * π), z * solidCoeff s z α η) : EuclideanSpace ℝ (Fin 3)) =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T j) (2 * π * t, discPoint s t z)
        (α, discPoint s t z * η) := by
  rw [compress_flipChange]
  have h := mfderiv_comp (I := 𝓘(ℝ, ℝ × ℂ)) (I' := 𝓘(ℝ, ℝ × ℂ)) (I'' := 𝓡 3) (t, z)
    ((T.contMDiff_self j).mdifferentiableAt (x := coordChange s (t, z)) (by simp))
    ((contDiff_coordChange s).differentiable (by simp) (t, z)).mdifferentiableAt
  rw [h, mfderiv_eq_fderiv]
  exact congrArg (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T j) (coordChange s (t, z)))
    (fderiv_coordChange s t z α η)

end Knot.Tube

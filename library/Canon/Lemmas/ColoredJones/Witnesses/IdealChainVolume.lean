/-
The volume of a chain of a group in terms of the cross-ratios of its ideal simplices.
-/
import Canon.Lemmas.Hyperbolic.IdealCycleVolume
import Canon.Published2.ChainVolume.Sanity
import Canon.Published2.RegulatorForm.Sanity

/-!
# The volume of a chain at infinity

A simplex of a group which acts on hyperbolic space through `SL(2, ℂ)` has the vertices `gᵢ ∞`.  Its
signed volume is the Bloch–Wigner function of their cross-ratio.

## Main result

* `ColoredJones.chainVolume_infty`
-/

noncomputable section

open Complex Hyperbolic Published2 Published2.KleinModel Published2.StraightSimplex
open FiniteTypeFoundations
open scoped MatrixGroups OnePoint

namespace ColoredJones

/-- The determinant of two of the points with the homogeneous coordinates `a i` and `b i`. -/
private def minor (a b : Fin 4 → ℂ) (i j : Fin 4) : ℂ := a i * b j - b i * a j

/-- The vector on the light cone of homogeneous coordinates. -/
private def nullVector (a b : ℂ) : Fin 4 → ℝ :=
  ![normSq a + normSq b, 2 * (a * star b).re, 2 * (a * star b).im, normSq a - normSq b]

/-- The determinant of four vectors on the light cone. -/
private theorem det_nullVector (a b : Fin 4 → ℂ) :
    (Matrix.of fun i => nullVector (a i) (b i)).det =
      8 * (minor a b 3 0 * minor a b 2 1 * star (minor a b 3 1 * minor a b 2 0)).im := by
  rw [Matrix.det_succ_row_zero]
  simp [Matrix.det_fin_three, nullVector, minor, Fin.sum_univ_succ, Fin.succAbove, normSq_apply]
  ring

/-- The point of the Riemann sphere. -/
private theorem exists_nullVector_eq {a b : ℂ} (h : a ≠ 0 ∨ b ≠ 0) :
    ∃ (x : OnePoint ℂ) (c : ℝ) (s : ℂ), 0 < c ∧ s ≠ 0 ∧ nullVector a b = c • idealPoint x ∧
      a = s * (PreBloch.coord x).1 ∧ b = s * (PreBloch.coord x).2 := by
  by_cases hb : b = 0
  · subst hb
    have ha : a ≠ 0 := by simpa using h
    refine ⟨∞, normSq a, a, normSq_pos.2 ha, ha, ?_, (mul_one a).symm, (mul_zero a).symm⟩
    ext i
    fin_cases i <;> simp [nullVector, idealPoint]
  · have e (z : ℂ) : (normSq z + 1) • idealPoint z =
        ![normSq z + 1, 2 * z.re, 2 * z.im, normSq z - 1] :=
      smul_inv_smul₀ (add_pos_of_nonneg_of_pos (normSq_nonneg z) one_pos).ne' _
    refine ⟨(a / b : ℂ), normSq b * (normSq (a / b) + 1), b, mul_pos (normSq_pos.2 hb)
      (add_pos_of_nonneg_of_pos (normSq_nonneg _) one_pos), hb, ?_,
      (mul_div_cancel₀ a hb).symm, (mul_one b).symm⟩
    obtain ⟨z, rfl⟩ : ∃ z, a = b * z := ⟨a / b, (mul_div_cancel₀ a hb).symm⟩
    rw [mul_div_cancel_left₀ z hb, mul_smul, e]
    ext i
    fin_cases i <;> simp [nullVector, normSq_apply] <;> ring

/-- The Bloch–Wigner function of a shape. -/
private theorem wignerShape_eq_blochWigner (z : PreBloch.Shape) :
    wignerShape z = Complex.blochWigner z.1 := by
  by_cases h : 1 - z.1 ∈ slitPlane
  · rw [wignerShape_eq_dilog z h, log_re, log_im, mul_comm]
    rfl
  · have him : z.1.im = 0 := by
      by_contra him
      exact h (mem_slitPlane_iff.2 (.inr (by simpa using him)))
    rw [wignerShape_eq_zero him, show z.1 = z.1.re from Complex.ext rfl him]
    exact (FurtherTheory.QuadType.blochWigner_ofReal _).symm

/-- **The signed volume of an ideal simplex.** -/
private theorem signedVolume_nullVector {a b : Fin 4 → ℂ} (h : ∀ i, a i ≠ 0 ∨ b i ≠ 0) :
    signedVolume (fun i => nullVector (a i) (b i)) = Complex.blochWigner
      (minor a b 3 0 * minor a b 2 1 / (minor a b 3 1 * minor a b 2 0)) := by
  choose x c s hc hs hx ha hb using fun i => exists_nullVector_eq (h i)
  set N := minor a b 3 0 * minor a b 2 1
  set D := minor a b 3 1 * minor a b 2 0
  have h1 : (N / D).im = (Matrix.of fun i => nullVector (a i) (b i)).det * (8 * normSq D)⁻¹ := by
    rw [det_nullVector, div_eq_mul_inv, inv_def, ← mul_assoc, im_mul_ofReal, mul_inv]
    field_simp
    rfl
  have h2 : (Matrix.of fun i => nullVector (a i) (b i)).det =
      (∏ i, c i) * (Matrix.of fun i => idealPoint (x i)).det := by
    simp only [hx]
    exact Matrix.det_mul_column c (Matrix.of fun i => idealPoint (x i))
  by_cases h3 : (Matrix.of fun i => nullVector (a i) (b i)).det = 0
  · rw [h3, zero_mul] at h1
    rw [signedVolume, h3, sign_zero, SignType.coe_zero, zero_mul, show N / D = (N / D).re from
      Complex.ext rfl h1]
    exact (FurtherTheory.QuadType.blochWigner_ofReal _).symm
  have hx' : Function.Injective x := fun i j e => by
    by_contra hij
    exact h3 (h2.trans (mul_eq_zero_of_right _
      (Matrix.det_zero_of_row_eq hij (congrArg idealPoint e))))
  have h4 (i j : Fin 4) : minor a b i j = s i * s j * PreBloch.det (x i) (x j) := by
    rw [minor, PreBloch.det, ha i, ha j, hb i, hb j]
    ring
  have h5 : (PreBloch.shape x hx').1 = N / D := by
    have h6 (i j : Fin 4) (hij : i ≠ j) : PreBloch.det (x i) (x j) ≠ 0 := fun e =>
      hij (hx' ((PreBloch.det_eq_zero_iff _ _).1 e))
    have s0 := hs 0
    have s1 := hs 1
    have s2 := hs 2
    have s3 := hs 3
    have d1 := h6 3 1 (by decide)
    have d2 := h6 2 0 (by decide)
    show PreBloch.det _ _ * PreBloch.det _ _ / (PreBloch.det _ _ * PreBloch.det _ _) = _
    simp only [N, D, h4]
    field_simp
  have h6 : 0 < normSq D := normSq_pos.2 fun e => h3 (by
    rw [det_nullVector, show minor a b 3 1 * minor a b 2 0 = 0 from e, star_zero, mul_zero, zero_im,
      mul_zero])
  have h7 : 0 < (8 * normSq D)⁻¹ := by positivity
  have h8 := sign_blochWignerHom_symbol (PreBloch.shape x hx')
  rw [h5, h1, sign_mul, sign_pos h7, mul_one] at h8
  simp only [signedVolume, ← h8]
  rw [funext hx, StraightSimplexTests.simplex_smul _ hc,
    StraightSimplexTests.simplex_idealPoint, volume_idealSimplex x hx', ENNReal.toReal_ofReal
      (abs_nonneg _), sign_mul_abs, blochWignerHom_symbol, wignerShape_eq_blochWigner, h5]

/-- The determinant of the points `g ∞` and `h ∞`. -/
theorem inv_mul_apply (g h : SL(2, ℂ)) :
    (g⁻¹ * h).1 1 0 = g.1 0 0 * h.1 1 0 - g.1 1 0 * h.1 0 0 := by
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
    Matrix.adjugate_fin_two, Matrix.mul_apply]
  simp
  ring

/-- **The volume of a chain at infinity.**  The vertices of a simplex `(g₀, g₁, g₂, g₃)` are the
points `gᵢ ∞`, and the lower left entry of `gᵢ⁻¹ gⱼ` is the determinant of two of them. -/
theorem chainVolume_infty {G : Type*} [Group G] (ρ : G →* SL(2, ℂ)) (z : (Fin 4 → G) →₀ ℤ) :
    ChainVolume.chainVolume (moebius.comp ρ) (idealPoint ∞) z = z.sum fun g k =>
      k * Complex.blochWigner ((ρ ((g 3)⁻¹ * g 0)).1 1 0 * (ρ ((g 2)⁻¹ * g 1)).1 1 0 /
        ((ρ ((g 3)⁻¹ * g 1)).1 1 0 * (ρ ((g 2)⁻¹ * g 0)).1 1 0)) := by
  rw [ChainVolume.chainVolume, Finsupp.linearCombination_apply]
  refine Finset.sum_congr rfl fun g _ => (zsmul_eq_mul _ _).trans (congrArg _ ?_)
  simp only [map_mul, map_inv, inv_mul_apply]
  refine Eq.trans (congrArg signedVolume (funext fun i => ?_)) (signedVolume_nullVector
    (a := fun i => (ρ (g i)).1 0 0) (b := fun i => (ρ (g i)).1 1 0) fun i => ?_)
  · exact ChainVolumeTests.lorentzRepresentation_infty (ρ (g i))
  · have h := (ρ (g i)).det_coe
    rw [Matrix.det_fin_two] at h
    by_contra! e
    simp [e.1, e.2] at h

end ColoredJones

end

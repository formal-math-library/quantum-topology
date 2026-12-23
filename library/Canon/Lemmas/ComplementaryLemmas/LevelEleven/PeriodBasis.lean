import Canon.Lemmas.ComplementaryLemmas.WeightTwoPeriods.GenusOne
import Canon.Lemmas.ComplementaryLemmas.WeightTwoPeriods.PeterssonEleven
import Canon.Lemmas.ComplementaryLemmas.WeightTwoPeriods.Positive

/-!
# The homology of the modular curve of level eleven

If there is a nonzero cusp form of weight two for `Γ₀(11)`, the lattice of periods is free on the
periods of the two matrices `(7 -2; 11 -3)` and `(8 -3; 11 -4)`, and their intersection number
is `1`.

## Main results

* `ComplementaryLemmas.LevelEleven.latticeEquiv`
* `ComplementaryLemmas.LevelEleven.intersectionForm`
* `ComplementaryLemmas.LevelEleven.intersectionForm_eq`
-/

open CongruenceSubgroup
open ComplementaryLemmas.WeightTwoPeriods ComplementaryLemmas.Haberland
open scoped Real ComplexConjugate MatrixGroups

noncomputable section

namespace ComplementaryLemmas.LevelEleven

/-- The cycle of the matrix `(7 -2; 11 -3)`. -/
def cycleA : ModularCurve.jacobianPeriodLattice 11 :=
  ⟨periodFunctional ⟨elevenA, elevenA_mem⟩, mem_jacobianPeriodLattice_iff.2 ⟨_, rfl⟩⟩

/-- The cycle of the matrix `(8 -3; 11 -4)`. -/
def cycleB : ModularCurve.jacobianPeriodLattice 11 :=
  ⟨periodFunctional ⟨elevenB, elevenB_mem⟩, mem_jacobianPeriodLattice_iff.2 ⟨_, rfl⟩⟩

/-- The combinations of the two cycles. -/
def combination : ℤ × ℤ →ₗ[ℤ] ModularCurve.jacobianPeriodLattice 11 :=
  (LinearMap.toSpanSingleton ℤ _ cycleA).coprod (LinearMap.toSpanSingleton ℤ _ cycleB)

/-- The period of `f` along a combination of the two cycles. -/
theorem combination_apply (x : ℤ × ℤ) (f : CuspForm (Gamma0 11) 2) :
    (combination x : Module.Dual ℂ (CuspForm (Gamma0 11) 2)) f =
      x.1 * f.eichlerPeriod ⟨elevenA, elevenA_mem⟩ +
        x.2 * f.eichlerPeriod ⟨elevenB, elevenB_mem⟩ := by
  simp only [combination, LinearMap.coprod_apply, LinearMap.toSpanSingleton_apply,
    AddSubgroup.coe_add, AddSubgroup.coe_zsmul, LinearMap.add_apply, LinearMap.smul_apply,
    zsmul_eq_mul]
  rfl

/-- The two cycles generate the lattice. -/
theorem combination_surjective : Function.Surjective combination := by
  rintro ⟨φ, hφ⟩
  rw [jacobianPeriodLattice_eleven_eq_closure] at hφ
  obtain ⟨m, n, h⟩ := AddSubgroup.mem_closure_pair.1 hφ
  exact ⟨(m, n), Subtype.ext h⟩

variable {f : CuspForm (Gamma0 11) 2} (hf : f ≠ 0)

include hf in
/-- The periods of a nonzero form along the two cycles are linearly independent over `ℝ`. -/
theorem im_conj_mul_pos : 0 < (conj (f.eichlerPeriod ⟨elevenA, elevenA_mem⟩) *
    f.eichlerPeriod ⟨elevenB, elevenB_mem⟩).im := by
  obtain ⟨r, hr, h⟩ := peterssonProduct_self_pos hf
  have h1 := peterssonProduct_self_eleven f
  rw [h] at h1
  have h2 : 4 * π ^ 2 * r = (conj (f.eichlerPeriod ⟨elevenA, elevenA_mem⟩) *
    f.eichlerPeriod ⟨elevenB, elevenB_mem⟩).im := by exact_mod_cast h1
  rw [← h2]
  positivity

include hf in
/-- The two cycles are linearly independent. -/
theorem combination_injective : Function.Injective combination := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  have h := combination_apply x f
  have hpos := im_conj_mul_pos hf
  set a := f.eichlerPeriod ⟨elevenA, elevenA_mem⟩
  set b := f.eichlerPeriod ⟨elevenB, elevenB_mem⟩
  rw [hx, AddSubgroup.coe_zero, LinearMap.zero_apply] at h
  have h2 : (x.2 : ℝ) * (conj a * b).im = 0 := by
    have h3 := congrArg (fun z => (conj a * z).im) h
    simp only [mul_zero, Complex.zero_im, Complex.mul_im, Complex.mul_re, Complex.add_im,
      Complex.add_re, Complex.conj_re, Complex.conj_im, Complex.intCast_re,
      Complex.intCast_im] at h3 ⊢
    linear_combination -h3
  have hx2 : x.2 = 0 := by exact_mod_cast (mul_eq_zero.1 h2).resolve_right hpos.ne'
  have ha : a ≠ 0 := fun ha => by simp [ha] at hpos
  rw [hx2, Int.cast_zero, zero_mul, add_zero] at h
  have hx1 : x.1 = 0 := by exact_mod_cast (mul_eq_zero.1 h.symm).resolve_right ha
  exact Prod.ext hx1 hx2

/-- The lattice of periods is free on the two cycles. -/
def latticeEquiv : (ℤ × ℤ) ≃ₗ[ℤ] ModularCurve.jacobianPeriodLattice 11 :=
  LinearEquiv.ofBijective combination ⟨combination_injective hf, combination_surjective⟩

/-- The alternating form `x₁ y₂ - x₂ y₁` on `R × R`. -/
def alternatingForm (R : Type*) [CommRing R] : LinearMap.BilinForm R (R × R) :=
  LinearMap.mk₂ R (fun x y => x.1 * y.2 - x.2 * y.1)
    (fun x x' y => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun c x y => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (fun x y y' => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun c x y => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)

/-- The alternating form for which the two cycles have intersection number `1`. -/
def intersectionForm : LinearMap.BilinForm ℤ (ModularCurve.jacobianPeriodLattice 11) :=
  (alternatingForm ℤ).compl₁₂ (latticeEquiv hf).symm.toLinearMap (latticeEquiv hf).symm.toLinearMap

include hf in
/-- Every cusp form of weight two for `Γ₀(11)` is a multiple of a nonzero one. -/
theorem exists_eq_smul (g : CuspForm (Gamma0 11) 2) : ∃ c : ℂ, g = c • f := by
  have h1 : (UpperHalfPlane.qExpansion 1 f).coeff 1 ≠ 0 := fun h =>
    hf (eq_zero_of_coeff_one_eq_zero f h)
  refine ⟨(UpperHalfPlane.qExpansion 1 g).coeff 1 / (UpperHalfPlane.qExpansion 1 f).coeff 1, ?_⟩
  rw [div_eq_inv_mul, mul_smul, ← coeff_one_smul_eq, inv_smul_smul₀ h1]

/-- **Riemann's bilinear relation at level eleven**: if the periods along `φ` and `ψ` are
`h ↦ ⟨h, F⟩` and `h ↦ ⟨h, G⟩`, then `4 π²` times their intersection number is `Im ⟨F, G⟩`. -/
theorem intersectionForm_eq {φ ψ : ModularCurve.jacobianPeriodLattice 11}
    {F G : CuspForm (Gamma0 11) 2}
    (hφ : ∀ h, (φ : Module.Dual ℂ (CuspForm (Gamma0 11) 2)) h =
      CuspForm.peterssonProduct (Gamma0 11) 2 h F)
    (hψ : ∀ h, (ψ : Module.Dual ℂ (CuspForm (Gamma0 11) 2)) h =
      CuspForm.peterssonProduct (Gamma0 11) 2 h G) :
    4 * π ^ 2 * (intersectionForm hf φ ψ : ℝ) =
      (CuspForm.peterssonProduct (Gamma0 11) 2 F G).im := by
  obtain ⟨x, rfl⟩ := (latticeEquiv hf).surjective φ
  obtain ⟨y, rfl⟩ := (latticeEquiv hf).surjective ψ
  obtain ⟨c, rfl⟩ := exists_eq_smul hf F
  obtain ⟨d, rfl⟩ := exists_eq_smul hf G
  have hx := (combination_apply x f).symm.trans (hφ f)
  have hy := (combination_apply y f).symm.trans (hψ f)
  have hsmul (e : ℂ) (γ : Gamma0 11) : (e • f).eichlerPeriod γ = e * f.eichlerPeriod γ :=
    (periodFunctional γ).map_smul e f
  have h1 := peterssonProduct_eleven f (c • f)
  have h2 := peterssonProduct_eleven f (d • f)
  have h3 := peterssonProduct_eleven (c • f) (d • f)
  have hpos := im_conj_mul_pos hf
  rw [← hx] at h1
  rw [← hy] at h2
  simp only [hsmul, map_mul] at h1 h2 h3
  set a := f.eichlerPeriod ⟨elevenA, elevenA_mem⟩
  set b := f.eichlerPeriod ⟨elevenB, elevenB_mem⟩
  set P := CuspForm.peterssonProduct (Gamma0 11) 2 (c • f) (d • f)
  have he : (intersectionForm hf (latticeEquiv hf x) (latticeEquiv hf y) : ℝ) =
      x.1 * y.2 - x.2 * y.1 := by
    simp [intersectionForm, alternatingForm]
  rw [he]
  set J := (conj a * b).im
  have hD : b * conj a - a * conj b = 2 * Complex.I * J := by
    refine Complex.ext ?_ ?_ <;> simp [J] <;> ring
  have hI := Complex.I_ne_zero
  have hc : 4 * π ^ 2 * (x.1 * conj a + x.2 * conj b) = c * J := by
    have h := congrArg conj h1
    simp only [map_mul, map_sub, map_add, map_pow, map_ofNat, Complex.conj_conj, Complex.conj_I,
      Complex.conj_ofReal, map_intCast] at h
    refine mul_left_cancel₀ (mul_ne_zero two_ne_zero hI) ?_
    linear_combination -h + c * hD
  have hd : 4 * π ^ 2 * (y.1 * a + y.2 * b) = conj d * J := by
    refine mul_left_cancel₀ (mul_ne_zero two_ne_zero hI) ?_
    linear_combination h2 + conj d * hD
  have hP : 4 * π ^ 2 * P = c * conj d * J := by
    refine mul_left_cancel₀ (mul_ne_zero two_ne_zero hI) ?_
    linear_combination h3 + c * conj d * hD
  have hkey : P * J = 4 * π ^ 2 * ((x.1 * conj a + x.2 * conj b) * (y.1 * a + y.2 * b)) := by
    have hπ : (4 * π ^ 2 : ℂ) ≠ 0 := by
      exact_mod_cast (by positivity : (0 : ℝ) < 4 * π ^ 2).ne'
    refine mul_left_cancel₀ hπ ?_
    linear_combination (J : ℂ) * hP - c * J * hd - 4 * π ^ 2 * (y.1 * a + y.2 * b) * hc
  have him : (P * J).im = (4 * π ^ 2 * (x.1 * y.2 - x.2 * y.1)) * J := by
    rw [hkey]
    have h4 : (4 * π ^ 2 : ℂ) = ((4 * π ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [h4, Complex.im_ofReal_mul]
    simp [J]
    ring
  rw [Complex.im_mul_ofReal] at him
  exact (mul_right_cancel₀ hpos.ne' him).symm

end ComplementaryLemmas.LevelEleven

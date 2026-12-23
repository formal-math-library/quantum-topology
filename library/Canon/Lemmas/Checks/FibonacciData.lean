import Canon.FusionRules.SmallRank
import Canon.Lemmas.FrobeniusSchur.Rotation
import Canon.Lemmas.FusionMat.FibonacciGalois
import Canon.Lemmas.FusionMat.FibonacciRules
import Canon.Lemmas.TensorCat.SimpleClassSum
import Canon.TensorCat.HigherGaussSum
import Canon.YangLee.Category

/-!
# The printed data of the Fibonacci modular category

For the Fibonacci category, `YangLee.FibonacciConjugate` at the identity of `ℂ`, the remaining lines
of the list of Rowell, Stong and Wang are proved: the S-matrix `[[1, φ], [φ, -1]] / √(2 + φ)`
(`sMatrix_div_totalOrder`), the total quantum order `√(2 + φ) = 2 cos (π/10) = √5 / (2 sin (π/5))`
(`premodularDim_id`, `totalOrder`), the topological central charge `14/5` (`higherCentralCharge_id`)
and the Frobenius–Schur indicator `1` of `τ`, the same for every conjugate (`indicator_tau`). By
Verlinde's formula the S-matrix gives back the table `FusionRules.fibonacci` (`verlinde`).
-/

noncomputable section

namespace Checks.FibonacciData

open CategoryTheory MonoidalCategory TensorCat FSymbol.Fibonacci YangLee
open YangLee.FibonacciConjugate

variable (σ : ℂ →+* ℂ)

/-- The parameter `a` is `z - z⁴ - 1` for the image `z` of `ζ`. -/
theorem conjugateParameters_a : (conjugateParameters σ).a = σ zeta - σ zeta ^ 4 - 1 := by
  simp [conjugateParameters]

/-- A sum over the classes of simple objects has two terms, one for each label. -/
theorem finsum_out (g : (FibonacciConjugate σ).Obj → ℂ)
    (hg : ∀ X Y, Simple X → Simple Y → Nonempty (X ≅ Y) → g X = g Y) :
    ∑ᶠ a : SimpleClass (FibonacciConjugate σ).Obj, g a.out = g (label σ 0) + g (label σ 1) := by
  have h : HasFusionRules ℂ FusionRules.fibonacci (label σ) :=
    Fib.hasFusionRules (conjugateParameters σ)
  rw [SimpleClass.finsum_out_eq_sum_of_complete (label σ) h.2.2.1 h.2.2.2.1 g hg, Fin.sum_univ_two]

/-- The fusion rules of the two simple objects. -/
theorem fusionCoeff_label (i j l : Fin 2) :
    fusionCoeff ℂ (label σ i) (label σ j) (label σ l) = FusionRules.fibonacci i j l :=
  (Fib.hasFusionRules (conjugateParameters σ)).2.2.2.2 i j l

/-- The twists of the two simple objects. -/
theorem twistScalar_label (i : Fin 2) :
    twistScalar ℂ (twist σ) (label σ i) = ![1, σ zeta ^ 4] i := by
  refine (Fib.twistScalar_obj (conjugateParameters σ) (cyclotomic_sigma_zeta σ) i).trans ?_
  fin_cases i <;> simp [Fib.twistUnit]

variable [RightRigidCategory (FibonacciConjugate σ).Obj]

/-- The ribbon structure of a conjugate is that of a modular category. -/
theorem isModular : IsModular ℂ (twist σ) := by
  let _ : RightRigidCategory (Fib (conjugateParameters σ)) :=
    ‹RightRigidCategory (FibonacciConjugate σ).Obj›
  obtain ⟨h, hfin, hS⟩ : IsModularTensorCategory ℂ (twist σ) :=
    Fib.isModularTensorCategory (conjugateParameters σ) (cyclotomic_sigma_zeta σ)
      (conjugateParameters_a σ) (by norm_num)
  classical
  exact ⟨h, Finite.of_fintype _, Matrix.nondegenerate_iff_det_ne_zero.2
    ((Matrix.isUnit_iff_isUnit_det _).1 hS).ne_zero⟩

/-- The dimensions of the two simple objects. -/
theorem ribbonScalarDim_label (i : Fin 2) :
    ribbonScalarDim ℂ (twist σ) (label σ i) = ![1, (σ (zeta - zeta ^ 4 - 1))⁻¹] i := by
  let _ : RightRigidCategory (Fib (conjugateParameters σ)) :=
    ‹RightRigidCategory (FibonacciConjugate σ).Obj›
  refine (Fib.ribbonScalarDim_obj (conjugateParameters σ) (cyclotomic_sigma_zeta σ)
    (conjugateParameters_a σ) i).trans ?_
  fin_cases i <;> rfl

/-- The Gauss sums. -/
theorem higherGaussSum_eq (n : ℤ) : higherGaussSum ℂ (twist σ) n =
    1 + (σ zeta ^ 4) ^ n * (σ (zeta - zeta ^ 4 - 1))⁻¹ ^ 2 := by
  rw [higherGaussSum, if_pos (isModular σ).1, finsum_out σ
    (fun X => twistScalar ℂ (twist σ) X ^ n * ribbonScalarDim ℂ (twist σ) X ^ 2)
    fun X Y _ _ ⟨e⟩ => by
      rw [twistScalar_eq_of_iso ℂ _ e, ribbonScalarDim_eq_of_iso ℂ _ e]]
  simp [twistScalar_label, ribbonScalarDim_label]

/-- The traces of the double braidings of the two simple objects. -/
theorem sMatrix_label (i j : Fin 2) :
    sMatrix ℂ (twist σ) (SimpleClass.mk (label σ i)) (SimpleClass.mk (label σ j)) =
      !![1, (σ (zeta - zeta ^ 4 - 1))⁻¹; (σ (zeta - zeta ^ 4 - 1))⁻¹, -1] i j := by
  let _ : RightRigidCategory (Fib (conjugateParameters σ)) :=
    ‹RightRigidCategory (FibonacciConjugate σ).Obj›
  let _ := Fib.braidedCategory (conjugateParameters σ) (σ zeta) (cyclotomic_sigma_zeta σ)
    (conjugateParameters_a σ)
  exact ((Fib.realization (conjugateParameters σ)).sMatrix_classEquiv
    (Fib.realization_generates _) (Fib.twist _ _ (cyclotomic_sigma_zeta σ)) i j).trans
    (Fib.endScalar_sPairing_obj (conjugateParameters σ) (cyclotomic_sigma_zeta σ)
      (conjugateParameters_a σ) i j)

/-- The second Frobenius–Schur indicator of `τ` is `1`. -/
theorem indicator_tau :
    letI : PivotalCategoryB (FibonacciConjugate σ).Obj := twistPivotal (twist σ) (isModular σ).1.2.1
    FrobeniusSchur.indicator ℂ 2 (label σ 1) = 1 := by
  let _ : Fintype (SimpleClass (FibonacciConjugate σ).Obj) := @Fintype.ofFinite _ (isModular σ).2.1
  have h := FrobeniusSchur.premodularDim_mul_indicator ℂ (isModular σ) (label σ 1) 1
  let F (X Y : (FibonacciConjugate σ).Obj) : ℂ := ribbonScalarDim ℂ (twist σ) X *
    ((fusionCoeff ℂ X (label σ 1) Y : ℂ) *
      ((twistScalar ℂ (twist σ) Y / twistScalar ℂ (twist σ) X) ^ 2 *
        ribbonScalarDim ℂ (twist σ) Y))
  have hF {X X' Y Y' : (FibonacciConjugate σ).Obj} (e : X ≅ X') (f : Y ≅ Y') : F X Y = F X' Y' := by
    simp only [F, ribbonScalarDim_eq_of_iso ℂ _ e, ribbonScalarDim_eq_of_iso ℂ _ f,
      fusionCoeff_congr ℂ e (Iso.refl (label σ 1)) f, twistScalar_eq_of_iso ℂ _ e,
      twistScalar_eq_of_iso ℂ _ f]
  have h1 : ∑ a : SimpleClass (FibonacciConjugate σ).Obj,
      ∑ b : SimpleClass (FibonacciConjugate σ).Obj, F a.out b.out =
        F (label σ 0) (label σ 0) + F (label σ 0) (label σ 1) +
          (F (label σ 1) (label σ 0) + F (label σ 1) (label σ 1)) := by
    rw [← finsum_eq_sum_of_fintype, ← finsum_out σ (fun X => F X (label σ 0) + F X (label σ 1))
      fun X Y _ _ ⟨e⟩ => by simp only [hF e (Iso.refl _)]]
    refine finsum_congr fun a => ?_
    rw [← finsum_eq_sum_of_fintype, finsum_out σ (fun Y => F a.out Y)
      fun X Y _ _ ⟨e⟩ => hF (Iso.refl _) e]
  have h2 := h.trans h1
  have h3 : premodularDim ℂ (twist σ) = 1 + (σ (zeta - zeta ^ 4 - 1))⁻¹ ^ 2 := by
    have h0 := higherGaussSum_eq σ 0
    simp only [higherGaussSum, zpow_zero, one_mul] at h0
    exact h0
  have hz := cyclotomic_sigma_zeta σ
  have h5 := pow_five_eq_neg_one hz
  have hz0 := ne_zero_of_cyclotomic hz
  have hinv : (σ zeta - σ zeta ^ 4 - 1)⁻¹ = σ zeta - σ zeta ^ 4 := by
    refine inv_eq_of_mul_eq_one_right ?_
    linear_combination (σ zeta ^ 3 - 2) * h5 + hz
  have h8 : ((σ zeta ^ 4) ^ 2)⁻¹ = σ zeta ^ 2 := by
    refine inv_eq_of_mul_eq_one_right ?_
    linear_combination (σ zeta ^ 5 - 1) * h5
  refine mul_left_cancel₀ ((isModular σ).premodularDim_ne_zero ℂ) (h2.trans ?_)
  simp only [F, fusionCoeff_label, ribbonScalarDim_label, twistScalar_label, h3,
    FusionRules.fibonacci, map_sub, map_pow, map_one, hinv]
  simp [hz0, h8]
  linear_combination (σ zeta ^ 4 - σ zeta ^ 2 * (σ zeta ^ 5 - 1) - σ zeta) * h5 - hz

omit [RightRigidCategory (FibonacciConjugate σ).Obj]

/-- `ζ - ζ⁴ - 1` is the inverse of the golden ratio. -/
theorem inv_zeta_sub : (zeta - zeta ^ 4 - 1)⁻¹ = (Real.goldenRatio : ℂ) := by
  have h : zeta - zeta ^ 4 - 1 = ((Real.goldenRatio⁻¹ : ℝ) : ℂ) := by
    rw [Real.inv_goldenRatio, Real.goldenConj]
    push_cast
    linear_combination -(1 / 2 : ℂ) * sqrt_five_eq
  rw [h, Complex.ofReal_inv, inv_inv]

/-- The three printed forms of the total quantum order:
`√(2 + φ) = 2 cos (π/10) = √5 / (2 sin (π/5))`. -/
theorem totalOrder : √(2 + Real.goldenRatio) = 2 * Real.cos (Real.pi / 10) ∧
    √(2 + Real.goldenRatio) = √5 / (2 * Real.sin (Real.pi / 5)) := by
  have h5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hφ : Real.goldenRatio = 2 * Real.cos (Real.pi / 5) := by
    rw [Real.cos_pi_div_five, Real.goldenRatio]
    ring
  have hsin : 0 < Real.sin (Real.pi / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hcos : 0 < Real.cos (Real.pi / 10) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hφ0 : 0 < 2 + Real.goldenRatio := by linarith [Real.goldenRatio_pos]
  constructor
  · rw [Real.sqrt_eq_iff_mul_self_eq hφ0.le (by positivity), hφ,
      show Real.pi / 5 = 2 * (Real.pi / 10) by ring, Real.cos_two_mul]
    ring
  · rw [Real.sqrt_eq_iff_eq_sq hφ0.le (by positivity), div_pow, h5, eq_div_iff (by positivity),
      mul_pow, Real.sin_sq, Real.cos_pi_div_five, Real.goldenRatio]
    linear_combination (-(√5 : ℝ) / 8 - 7 / 8) * h5

/-- The printed S-matrix, normalised by the total quantum order. -/
def printedS : Matrix (Fin 2) (Fin 2) ℝ :=
  (√(2 + Real.goldenRatio))⁻¹ • !![1, Real.goldenRatio; Real.goldenRatio, -1]

/-- The S-matrix of the Fibonacci category, divided by the total quantum order, is the printed
one. -/
theorem sMatrix_div_totalOrder [RightRigidCategory (FibonacciConjugate (RingHom.id ℂ)).Obj]
    (i j : Fin 2) :
    sMatrix ℂ (twist (RingHom.id ℂ)) (SimpleClass.mk (label (RingHom.id ℂ) i))
        (SimpleClass.mk (label (RingHom.id ℂ) j)) / (√(2 + Real.goldenRatio) : ℝ) =
      (printedS i j : ℂ) := by
  rw [sMatrix_label, RingHom.id_apply, inv_zeta_sub]
  fin_cases i <;> fin_cases j <;> simp [printedS, div_eq_inv_mul]

/-- Verlinde's formula gives the fusion rules from the printed S-matrix. -/
theorem verlinde (i j l : Fin 2) : (FusionRules.fibonacci i j l : ℝ) =
    ∑ r, printedS i r * printedS j r * printedS l r / printedS 0 r := by
  have hφ := Real.goldenRatio_sq
  have hφ0 := Real.goldenRatio_pos
  have hD : (√(2 + Real.goldenRatio)) ^ 2 = 2 + Real.goldenRatio :=
    Real.sq_sqrt (by linarith)
  have hD0 : 0 < √(2 + Real.goldenRatio) := Real.sqrt_pos.2 (by linarith)
  simp only [printedS]
  generalize √(2 + Real.goldenRatio) = D at *
  generalize Real.goldenRatio = φ at *
  fin_cases i <;> fin_cases j <;> fin_cases l <;>
    simp [FusionRules.fibonacci] <;> field_simp
  all_goals first
    | ring1
    | linear_combination hD - hφ
    | linear_combination φ * hD - (φ ^ 2 + φ + 1) * hφ

/-- The dimension of the Fibonacci category is the square of the total quantum order. -/
theorem premodularDim_id [RightRigidCategory (FibonacciConjugate (RingHom.id ℂ)).Obj] :
    premodularDim ℂ (twist (RingHom.id ℂ)) = ((√(2 + Real.goldenRatio) ^ 2 : ℝ) : ℂ) := by
  have h := higherGaussSum_eq (RingHom.id ℂ) 0
  have h0 : higherGaussSum ℂ (twist (RingHom.id ℂ)) 0 = premodularDim ℂ (twist (RingHom.id ℂ)) := by
    simp only [higherGaussSum, premodularDim, premodularDimAux, zpow_zero, one_mul]
  have hφ : (Real.goldenRatio : ℂ) ^ 2 = Real.goldenRatio + 1 := by
    exact_mod_cast Real.goldenRatio_sq
  rw [← h0, h, Real.sq_sqrt (by linarith [Real.goldenRatio_pos])]
  simp only [RingHom.id_apply, inv_zeta_sub, hφ, zpow_zero, Complex.ofReal_add,
    Complex.ofReal_ofNat]
  ring

/-- The topological central charge of the Fibonacci category is `c = 14/5`: the first central
charge is `exp (2πi c / 8)`. -/
theorem higherCentralCharge_id [RightRigidCategory (FibonacciConjugate (RingHom.id ℂ)).Obj] :
    higherCentralCharge (twist (RingHom.id ℂ)) 1 =
      Complex.exp (2 * Real.pi * Complex.I * (14 / 5) / 8) := by
  have h : higherGaussSum ℂ (twist (RingHom.id ℂ)) 1 = ((2 * Real.cos (Real.pi / 10) : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (14 / 5) / 8) := by
    have h1 : zeta ^ 4 = Complex.exp (Real.pi / 10 * Complex.I) *
        Complex.exp (2 * Real.pi * Complex.I * (14 / 5) / 8) := by
      rw [zeta, ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    have h2 : zeta ^ 3 = Complex.exp (-(Real.pi / 10) * Complex.I) *
        Complex.exp (2 * Real.pi * Complex.I * (14 / 5) / 8) := by
      rw [zeta, ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    have h3 : (2 * Real.cos (Real.pi / 10) : ℝ) = Complex.exp (Real.pi / 10 * Complex.I) +
        Complex.exp (-(Real.pi / 10) * Complex.I) := by
      push_cast
      rw [Complex.two_cos]
    have h4 : (zeta - zeta ^ 4 - 1)⁻¹ = zeta - zeta ^ 4 := by
      refine inv_eq_of_mul_eq_one_right ?_
      linear_combination (zeta ^ 3 - 2) * zeta_pow_five + zeta_cyclotomic
    rw [h3, add_mul, ← h1, ← h2, higherGaussSum_eq]
    simp only [RingHom.id_apply, h4, zpow_one]
    linear_combination (zeta ^ 7 - 2 * zeta ^ 4 - zeta ^ 2 + zeta) * zeta_pow_five + zeta_cyclotomic
  have hcos : 0 < Real.cos (Real.pi / 10) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have he : 2 * Real.pi * Complex.I * (14 / 5) / 8 =
      ((2 * Real.pi * (14 / 5) / 8 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [higherCentralCharge, h, norm_mul, Complex.norm_real, he, Complex.norm_exp_ofReal_mul_I,
    mul_one, Real.norm_of_nonneg (by positivity),
    mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 (by positivity))]

end Checks.FibonacciData

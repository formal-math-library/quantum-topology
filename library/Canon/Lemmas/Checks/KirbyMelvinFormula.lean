/-
The surgery formula of Kirby and Melvin.
-/
import Canon.Lemmas.Diagram.PlanarCrossings
import Canon.Lemmas.GordonLitherland.FormAlgebra
import Canon.Lemmas.WRT.KirbyMelvinCircle
import Canon.Lemmas.WRT.KnotSurgeryFormula
import Canon.Lemmas.WRT.LevelPhaseValue

/-!
# The surgery formula of Kirby and Melvin

Let `b = √(2/r) sin(π/r)` and `c = exp(-3πi(r-2)/(4r))`.  At `A = -exp(πi/(2r))` the unknots with
framings `1` and `-1` have in the Kirby colour the brackets `1 / (b c)` and `1 / (b c⁻¹)`.  So the
quotient of the bracket of a framed link by these brackets, times `b` to the nullity of the linking
matrix, is `b ^ n c ^ σ` times the bracket, with `n` the number of components and `σ` the signature.

## Main results

* `Checks.KirbyMelvinFormula.diagramValue_eq`, `isKirbyMelvinValue_iff`
-/

noncomputable section

open Complex Finset Polynomial WRT
open scoped Manifold ContDiff Real

namespace Checks.KirbyMelvinFormula

variable {r : ℕ}

/-- The quantum integers are quotients of sines. -/
theorem surgeryQuantumInteger_eq (r n : ℕ) :
    surgeryQuantumInteger r n = ((levelInteger r n : ℝ) : ℂ) := by
  have h : ∀ x : ℂ, cexp (x * I) - cexp (-(x * I)) = 2 * I * Complex.sin x := fun x => by
    rw [Complex.sin, neg_mul]
    linear_combination (cexp (x * I) - cexp (-(x * I))) * I_sq
  have h1 := h ((π : ℂ) / r)
  have h2 := h ((π : ℂ) * n / r)
  rw [surgeryQuantumInteger, levelInteger, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
    show (π : ℂ) * I / r = (π : ℂ) / r * I by ring, h1, mul_neg,
    show (n : ℂ) * ((π : ℂ) / r * I) = (π : ℂ) * n / r * I by ring, h2,
    mul_div_mul_left _ _ (by simp)]
  push_cast
  rfl

/-- The number `D` is the inverse of `b = √(2/r) sin(π/r)`. -/
theorem mul_levelNorm (hr : 2 ≤ r) : √(2 / r) * Real.sin (π / r) * levelNorm r = 1 := by
  have h := right_ne_zero_of_mul (sqrt_mul_sin_pos hr).ne'
  have h0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [levelNorm_eq hr, mul_assoc, mul_div_cancel₀ _ h, ← Real.sqrt_mul (by positivity),
    show (2 / r * (r / 2) : ℝ) = 1 by field_simp, Real.sqrt_one]

/-- The unknot with framing `1` in the Kirby colour is `1 / (b c)`. -/
theorem mul_colouredStabilizer_one (hr : 2 ≤ r) :
    ((√(2 / r) * Real.sin (π / r) : ℝ) : ℂ) * cexp (-(3 * π * I * ((r : ℂ) - 2) / (4 * r))) *
      colouredStabilizer (wittenRoot r) (range (r - 1)) 1 = 1 := by
  have hD : ((√(2 / r) * Real.sin (π / r) : ℝ) : ℂ) * ((levelNorm r : ℝ) : ℂ) = 1 := by
    exact_mod_cast mul_levelNorm hr
  have h : colouredStabilizer (wittenRoot r) (range (r - 1)) 1 =
      ((levelNorm r : ℝ) : ℂ) * levelPhase r := by
    rw [levelPhase, mul_inv_cancel_left₀ (right_ne_zero_of_mul_eq_one hD),
      colouredStabilizer_eq_sum, range_eq_Ico,
      show Icc 1 (r - 1) = Ico (0 + 1) (r - 1 + 1) by rfl, ← sum_Ico_add']
    refine sum_congr rfl fun i _ => ?_
    rw [zpow_one, coe_twistFactor_wittenRoot, ← Complex.exp_nat_mul]
    congr 1
    · rw [ofReal_pow, ← surgeryQuantumInteger_eq, surgeryQuantumInteger_succ hr, mul_pow,
        ← pow_mul, mul_comm i, pow_mul, neg_one_sq, one_pow, one_mul]
    · congr 1
      push_cast
      ring
  rw [h, levelPhase_eq_exp hr, Complex.exp_neg]
  have he := Complex.exp_ne_zero (3 * π * I * ((r : ℂ) - 2) / (4 * r))
  field_simp
  exact hD

/-- The unknot with framing `-1` in the Kirby colour is `1 / (b c⁻¹)`. -/
theorem mul_colouredStabilizer_neg_one (hr : 2 ≤ r) :
    ((√(2 / r) * Real.sin (π / r) : ℝ) : ℂ) * (cexp (-(3 * π * I * ((r : ℂ) - 2) / (4 * r))))⁻¹ *
      colouredStabilizer (wittenRoot r) (range (r - 1)) (-1) = 1 := by
  have h0 := isPrimitiveRoot_neg_exp (r := r) (by omega)
  have h1 := mul_colouredStabilizer_one hr
  have h2 := sq_sqrt_mul_sin_mul_colouredStabilizer_zero (wittenRoot r) hr h0 (neg_exp_sq r)
  rw [← colouredStabilizer_one_mul_neg_one (wittenRoot r) hr h0] at h2
  have he := Complex.exp_ne_zero (-(3 * π * I * ((r : ℂ) - 2) / (4 * r)))
  generalize cexp (-(3 * π * I * ((r : ℂ) - 2) / (4 * r))) = c at h1 he ⊢
  generalize colouredStabilizer (wittenRoot r) (range (r - 1)) 1 = x at h1 h2
  generalize colouredStabilizer (wittenRoot r) (range (r - 1)) (-1) = y at h2 ⊢
  generalize ((√(2 / r) * Real.sin (π / r) : ℝ) : ℂ) = b at h1 h2 ⊢
  field_simp
  linear_combination c * h2 - b * y * h1

/-- The linking matrix of a framed diagram is symmetric. -/
theorem isHermitian_framedLinkingMatrix (D : Diagram.PD) (o : D.Orientation)
    (f : D.Component → ℤ) :
    ((framedLinkingMatrix D o f).map (Int.cast : ℤ → ℝ)).IsHermitian := by
  refine Matrix.IsHermitian.ext fun a b => ?_
  simp only [framedLinkingMatrix, Matrix.map_apply, Matrix.of_apply, star_trivial, Int.cast_inj]
  rcases eq_or_ne a b with rfl | h
  · rfl
  · rw [if_neg h, if_neg h.symm]
    unfold Diagram.PD.linking Diagram.PD.overComponent Diagram.PD.underComponent
    exact D.isPlanar.sum_sign_comm o (fun d => D.componentOf d = b) (fun d => D.componentOf d = a)
      (fun d => by rw [D.componentOf_edge]) (fun d => by rw [D.componentOf_opp])
      (fun d => by rw [D.componentOf_edge]) (fun d => by rw [D.componentOf_opp])

/-- **The formula of Kirby and Melvin.**  On a framed diagram with `n` components and signature `σ`
the number in the normalisation of Kirby and Melvin, `b` to the nullity of the linking matrix times
`WRT.diagramInvariant`, is `b ^ n c ^ σ` times the sum over the colours. -/
theorem diagramValue_eq (hr : 2 ≤ r) (D : Diagram.PD) (o : D.Orientation) (f : D.Component → ℤ) :
    IsKirbyMelvinValue.diagramValue r D o f =
      ((√(2 / r) * Real.sin (π / r) : ℝ) : ℂ) ^ Fintype.card D.Component *
        cexp (-(3 * π * I * ((r : ℂ) - 2) / (4 * r))) ^
          ((framedLinkingMatrix D o f).map (Int.cast : ℤ → ℝ)).signature *
        colouredSum (wittenRoot r) (range (r - 1)) D o f := by
  have hB := isHermitian_framedLinkingMatrix D o f
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le
    ((framedLinkingMatrix D o f).map (Int.cast : ℤ → ℝ)).posInertia_add_negInertia_le
  rw [IsKirbyMelvinValue.diagramValue, diagramInvariant, if_neg (by omega), Matrix.signature,
    ← hB.posInertia_add_negInertia_eq_rank, hk, Nat.add_sub_cancel_left]
  have h1 := mul_colouredStabilizer_one hr
  have h2 := mul_colouredStabilizer_neg_one hr
  have he := Complex.exp_ne_zero (-(3 * π * I * ((r : ℂ) - 2) / (4 * r)))
  generalize cexp (-(3 * π * I * ((r : ℂ) - 2) / (4 * r))) = c at h1 h2 he ⊢
  generalize ((√(2 / r) * Real.sin (π / r) : ℝ) : ℂ) = b at h1 h2 ⊢
  rw [eq_inv_of_mul_eq_one_right h1, eq_inv_of_mul_eq_one_right h2, zpow_sub₀ he, zpow_natCast,
    zpow_natCast]
  simp only [mul_inv, inv_inv, mul_pow, inv_pow, pow_add]
  field_simp

/-- The values of a manifold in the normalisation of Kirby and Melvin are the numbers
`b ^ n c ^ σ ∑_k [k] J_{L,k}` of its surgery diagrams. -/
theorem isKirbyMelvinValue_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold J 1 M] {o : Manifold.Orientation J M} {t : ℂ} :
    IsKirbyMelvinValue r M o t ↔ 3 ≤ r ∧ ∃ (D : Diagram.PD) (o' : D.Orientation)
      (f : D.Component → ℤ), IsSurgeryDiagram D o' f M o ∧
        t = ((√(2 / r) * Real.sin (π / r) : ℝ) : ℂ) ^ Fintype.card D.Component *
          cexp (-(3 * π * I * ((r : ℂ) - 2) / (4 * r))) ^
            ((framedLinkingMatrix D o' f).map (Int.cast : ℤ → ℝ)).signature *
          colouredSum (wittenRoot r) (range (r - 1)) D o' f := by
  refine and_congr_right fun hr => exists_congr fun D => exists_congr fun o' =>
    exists_congr fun f => and_congr_right fun _ => ?_
  rw [diagramValue_eq (by omega)]

end Checks.KirbyMelvinFormula

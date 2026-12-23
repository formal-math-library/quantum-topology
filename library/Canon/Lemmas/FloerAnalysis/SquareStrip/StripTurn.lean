/-
A complex structure on pairs of functions on a wide strip.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.PlaneFunctions
import Canon.Lemmas.FloerAnalysis.SquareStrip.WideStrip

/-!
# Complex structures on pairs of functions

On pairs of functions on a strip there is a complex structure with an angle for each component. It
exchanges the two functions where the angle is zero, and it multiplies them by `i` and `-i` where it
is a right angle. Operators on a wide strip commute with it up to terms of order zero. Behind the
edges of the unit strip these terms vanish where the structure is the exchange.

## Main definitions

* `FloerAnalysis.turnVectors`: the complex structure on pairs of vectors.
* `FloerAnalysis.stripTurn`: the complex structure on pairs of functions.
* `FloerAnalysis.turnedPart`: the part of a function off the unit strip where the structure is not
  the exchange.

## Main result

* `FloerAnalysis.norm_wideOperator_stripTurn_sub_le`: the terms of order zero.
-/

open Complex Set
open FurtherProofs.InstantonKnot (wallField_apply)
open scoped BoundedContinuousFunction ComplexConjugate Real

noncomputable section

namespace FloerAnalysis

variable {d : ℕ}

/-- The complex structure on pairs of vectors with the angles `ψ`. -/
def turnVectors (ψ : Fin d → ℝ) (x : EuclideanSpace ℂ (Fin d) × EuclideanSpace ℂ (Fin d)) :
    EuclideanSpace ℂ (Fin d) × EuclideanSpace ℂ (Fin d) :=
  (WithLp.toLp 2 fun i => Real.sin (ψ i) • (I * x.1 i) - Real.cos (ψ i) • x.2 i,
    WithLp.toLp 2 fun i => Real.cos (ψ i) • x.1 i - Real.sin (ψ i) • (I * x.2 i))

/-- This is a complex structure. -/
theorem turnVectors_turnVectors (ψ : Fin d → ℝ)
    (x : EuclideanSpace ℂ (Fin d) × EuclideanSpace ℂ (Fin d)) :
    turnVectors ψ (turnVectors ψ x) = -x := by
  have h (i : Fin d) : (Real.sin (ψ i) : ℂ) ^ 2 + (Real.cos (ψ i) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq (ψ i)
  refine Prod.ext (PiLp.ext fun i => ?_) (PiLp.ext fun i => ?_)
  · simp only [turnVectors, real_smul, Prod.fst_neg, PiLp.neg_apply]
    linear_combination (x.1 i * (Real.sin (ψ i) : ℂ) ^ 2) * I_sq - x.1 i * h i
  · simp only [turnVectors, real_smul, Prod.snd_neg, PiLp.neg_apply]
    linear_combination (x.2 i * (Real.sin (ψ i) : ℂ) ^ 2) * I_sq - x.2 i * h i

/-- The complex structure on pairs of functions on the plane with the angles `ψ`. -/
def stripTurn (ψ : Fin d → ℂ → ℝ)
    (a : (ℂ → EuclideanSpace ℂ (Fin d)) × (ℂ → EuclideanSpace ℂ (Fin d))) :
    (ℂ → EuclideanSpace ℂ (Fin d)) × (ℂ → EuclideanSpace ℂ (Fin d)) :=
  (fun z => (turnVectors (fun i => ψ i z) (a.1 z, a.2 z)).1,
    fun z => (turnVectors (fun i => ψ i z) (a.1 z, a.2 z)).2)

/-- The components of a function behind the edges of the unit strip, where their angles are not
zero. -/
def turnedPart (ψ : Fin d → ℂ → ℝ) (a : ℂ → EuclideanSpace ℂ (Fin d)) :
    ℂ → EuclideanSpace ℂ (Fin d) :=
  cutComponents (fun i => {z | z.re ∉ Icc 0 1 ∧ ψ i z ≠ 0}.indicator 1) a

/-- A vector is bounded by two others if its components are. -/
private theorem norm_le_of_components {x a b : EuclideanSpace ℂ (Fin d)} {k : ℝ} (hk : 0 ≤ k)
    (h : ∀ i, ‖x i‖ ≤ k * (‖a i‖ + ‖b i‖)) : ‖x‖ ≤ k * (‖a‖ + ‖b‖) := by
  have h1 (y : EuclideanSpace ℂ (Fin d)) :
      ‖(WithLp.toLp 2 fun i => ‖y i‖ : EuclideanSpace ℝ (Fin d))‖ = ‖y‖ := by
    simp only [EuclideanSpace.norm_eq, norm_norm]
  have h2 : ‖x‖ ≤ ‖k • (WithLp.toLp 2 (fun i => ‖a i‖) + WithLp.toLp 2 (fun i => ‖b i‖) :
      EuclideanSpace ℝ (Fin d))‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
    refine pow_le_pow_left₀ (norm_nonneg _) ((h i).trans (le_abs_self _)) 2
  refine h2.trans ?_
  rw [norm_smul, Real.norm_of_nonneg hk]
  exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans_eq (by rw [h1, h1])) hk

/-- The part of the turned vectors that does not come from the walls. -/
private theorem norm_turnVectors_le (ψ : Fin d → ℝ)
    (x : EuclideanSpace ℂ (Fin d) × EuclideanSpace ℂ (Fin d)) :
    ‖(turnVectors ψ x).1‖ ≤ ‖x.1‖ + ‖x.2‖ := by
  rw [← one_mul (‖x.1‖ + ‖x.2‖)]
  refine norm_le_of_components zero_le_one fun i => ?_
  rw [one_mul]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, norm_mul, norm_I, one_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)
  · rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)

variable {S S₀ : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d)}
  {m c m₀ c₀ : Fin d → ℝ × ℝ →ᵇ ℝ} {ψ : Fin d → ℂ → ℝ} {z : ℂ} {k l M : ℝ}

/-- The coefficient of a wall. -/
private def wallValue (m c : Fin d → ℝ × ℝ →ᵇ ℝ) (i : Fin d) (z y : ℂ) : ℂ :=
  I * (m i (z.re, z.im) * conj y - 2 * c i (z.re, z.im) * y.im)

private theorem norm_wallValue_le (m c : Fin d → ℝ × ℝ →ᵇ ℝ) (i : Fin d) (z y : ℂ) :
    ‖wallValue m c i z y‖ ≤ (|m i (z.re, z.im)| + 2 * |c i (z.re, z.im)|) * ‖y‖ := by
  rw [wallValue, norm_mul, norm_I, one_mul, add_mul]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, RCLike.norm_conj, norm_real, Real.norm_eq_abs]
  · rw [norm_mul, norm_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs, norm_ofNat]
    exact mul_le_mul_of_nonneg_left (abs_im_le_norm y) (by positivity)

/-- The terms that come from the angles and from the walls. -/
private def turnTerm (m c m₀ c₀ : Fin d → ℝ × ℝ →ᵇ ℝ) (ψ : Fin d → ℂ → ℝ)
    (a b : ℂ → EuclideanSpace ℂ (Fin d)) (z : ℂ) (i : Fin d) : ℂ :=
  (fderiv ℝ (ψ i) z I - I * fderiv ℝ (ψ i) z 1) *
      (Real.cos (ψ i z) * (I * a z i) + Real.sin (ψ i z) * b z i) +
    (Real.sin (ψ i z) * (wallValue m c i z (I * a z i) - I * wallValue m c i z (a z i)) -
      Real.cos (ψ i z) * (wallValue m c i z (b z i) - wallValue m₀ c₀ i z (b z i)))

private theorem norm_turnTerm_le (a b : ℂ → EuclideanSpace ℂ (Fin d)) {i : Fin d}
    (hk : ‖fderiv ℝ (ψ i) z‖ ≤ k)
    (hl : Real.sin (ψ i z) ≠ 0 → |m i (z.re, z.im)| + 2 * |c i (z.re, z.im)| ≤ l)
    (h : Real.cos (ψ i z) ≠ 0 →
      m i (z.re, z.im) = m₀ i (z.re, z.im) ∧ c i (z.re, z.im) = c₀ i (z.re, z.im)) (hl0 : 0 ≤ l) :
    ‖turnTerm m c m₀ c₀ ψ a b z i‖ ≤ 2 * (k + l) * (‖a z i‖ + ‖b z i‖) := by
  have hsin : ‖(Real.sin (ψ i z) : ℂ)‖ ≤ 1 := (norm_real _).trans_le (Real.abs_sin_le_one _)
  have hcos : ‖(Real.cos (ψ i z) : ℂ)‖ ≤ 1 := (norm_real _).trans_le (Real.abs_cos_le_one _)
  have hk' : 0 ≤ k := (norm_nonneg _).trans hk
  have hk0 (w : ℂ) (hw : ‖w‖ ≤ 1) : ‖(fderiv ℝ (ψ i) z w : ℂ)‖ ≤ k :=
    (norm_real _).trans_le (((fderiv ℝ (ψ i) z).le_of_opNorm_le hk w).trans
      (mul_le_of_le_one_right hk' hw))
  have h1 : ‖(fderiv ℝ (ψ i) z I : ℂ) - I * fderiv ℝ (ψ i) z 1‖ ≤ 2 * k := by
    rw [two_mul]
    refine (norm_sub_le _ _).trans (add_le_add (hk0 I norm_I.le) ?_)
    rw [norm_mul, norm_I, one_mul]
    exact hk0 1 norm_one.le
  have h2 : ‖(Real.cos (ψ i z) : ℂ) * (I * a z i) + Real.sin (ψ i z) * b z i‖ ≤
      ‖a z i‖ + ‖b z i‖ := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, norm_mul, norm_I, one_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) hcos
    · rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) hsin
  have h3 : ‖(Real.sin (ψ i z) : ℂ) * (wallValue m c i z (I * a z i) -
      I * wallValue m c i z (a z i))‖ ≤ 2 * l * ‖a z i‖ := by
    by_cases h0 : Real.sin (ψ i z) = 0
    · rw [h0, ofReal_zero, zero_mul, norm_zero]
      positivity
    · have h4 := mul_le_mul_of_nonneg_right (hl h0) (norm_nonneg (a z i))
      have h5 : ‖I * a z i‖ = ‖a z i‖ := by rw [norm_mul, norm_I, one_mul]
      have h6 : ‖I * wallValue m c i z (a z i)‖ = ‖wallValue m c i z (a z i)‖ := by
        rw [norm_mul, norm_I, one_mul]
      refine (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hsin).trans
        ((norm_sub_le _ _).trans ?_))
      rw [h6]
      linarith [norm_wallValue_le m c i z (a z i), h5 ▸ norm_wallValue_le m c i z (I * a z i)]
  have h4 : (Real.cos (ψ i z) : ℂ) *
      (wallValue m c i z (b z i) - wallValue m₀ c₀ i z (b z i)) = 0 := by
    by_cases h0 : Real.cos (ψ i z) = 0
    · rw [h0, ofReal_zero, zero_mul]
    · simp only [wallValue, (h h0).1, (h h0).2, sub_self, mul_zero]
  rw [turnTerm, h4, sub_zero]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_mul_le _ _).trans
    (mul_le_mul h1 h2 (norm_nonneg _) (by positivity))) h3).trans ?_)
  nlinarith [mul_nonneg hl0 (norm_nonneg (b z i))]

private theorem wideOperator_sub_eq {a b : ℂ → EuclideanSpace ℂ (Fin d)}
    (ha : DifferentiableAt ℝ a z) (hb : DifferentiableAt ℝ b z)
    (hψ : ∀ i, DifferentiableAt ℝ (ψ i) z) :
    let P (S : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d)) :=
      {z : ℂ | z.re ∈ Icc 0 1}.indicator (fun z => S (z.re, z.im)) z
    wideOperator S m c (stripTurn ψ (a, b)).1 z - (turnVectors (fun i => ψ i z)
        (wideOperator S m c a z, wideOperator S₀ m₀ c₀ b z)).1 =
      WithLp.toLp 2 (turnTerm m c m₀ c₀ ψ a b z) + (P S ((stripTurn ψ (a, b)).1 z) -
        (turnVectors (fun i => ψ i z) (P S (a z), P S₀ (b z))).1) := by
  intro P
  set U := (stripTurn ψ (a, b)).1 with hU
  have e1 (i : Fin d) := ((hψ i).hasFDerivAt.sin.smul
    (((EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ).hasFDerivAt.comp z
      ha.hasFDerivAt |>.const_mul I)).sub ((hψ i).hasFDerivAt.cos.smul
        (((EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ).hasFDerivAt.comp z hb.hasFDerivAt))
  have e2 : DifferentiableAt ℝ U z :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin d => ℂ).symm.differentiableAt.comp z
      (differentiableAt_pi.2 fun i => (e1 i).differentiableAt)
  have e3 (w : ℂ) (i : Fin d) : fderiv ℝ U z w i =
      Real.sin (ψ i z) • (I * fderiv ℝ a z w i) + (Real.cos (ψ i z) * fderiv ℝ (ψ i) z w) •
        (I * a z i) - (Real.cos (ψ i z) • fderiv ℝ b z w i -
          (Real.sin (ψ i z) * fderiv ℝ (ψ i) z w) • b z i) := by
    have h1 := (((EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ).hasFDerivAt.comp z
      e2.hasFDerivAt).unique (e1 i)
    refine (congrArg (fun L => L w) h1).trans ?_
    simp
    ring
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = P S := ⟨_, rfl⟩
  obtain ⟨Q₀, hQ₀⟩ : ∃ Q, Q = P S₀ := ⟨_, rfl⟩
  rw [← hQ, ← hQ₀]
  refine PiLp.ext fun i => ?_
  simp only [wideOperator, wideField, turnVectors, PiLp.sub_apply, PiLp.add_apply, e3, ← hQ,
    ← hQ₀, add_apply, PiLp.smul_apply, wallField_apply, wallMap_apply, turnTerm, wallValue, P]
  rw [show U z i = Real.sin (ψ i z) • (I * a z i) - Real.cos (ψ i z) • b z i from rfl]
  simp only [real_smul, smul_eq_mul, sub_im, im_ofReal_mul, map_sub, map_mul, conj_ofReal,
    ofReal_sub, ofReal_mul]
  ring

private theorem norm_wideOperator_sub_le {a b : ℂ → EuclideanSpace ℂ (Fin d)}
    (ha : DifferentiableAt ℝ a z) (hb : DifferentiableAt ℝ b z)
    (hψ : ∀ i, DifferentiableAt ℝ (ψ i) z) (hψ' : ∀ i z, ψ i z ∈ Icc 0 (π / 2))
    (hk : ∀ i, ‖fderiv ℝ (ψ i) z‖ ≤ k)
    (hpage : z.re ∈ Icc 0 1 → ∀ i, ψ i z = π / 2 ∧ m i (z.re, z.im) = 0 ∧ c i (z.re, z.im) = 0)
    (hl : z.re ∉ Icc 0 1 → ∀ i, ψ i z ≠ 0 → |m i (z.re, z.im)| + 2 * |c i (z.re, z.im)| ≤ l)
    (h : ∀ i, ψ i z ≠ π / 2 →
      m i (z.re, z.im) = m₀ i (z.re, z.im) ∧ c i (z.re, z.im) = c₀ i (z.re, z.im))
    (hk0 : 0 ≤ k) (hl0 : 0 ≤ l) (hM : ‖S‖ ≤ M) (hM₀ : ‖S₀‖ ≤ M) :
    ‖wideOperator S m c (stripTurn ψ (a, b)).1 z - (turnVectors (fun i => ψ i z)
      (wideOperator S m c a z, wideOperator S₀ m₀ c₀ b z)).1‖ ≤
        2 * (k + l) * (‖turnedPart ψ a z‖ + ‖turnedPart ψ b z‖) + 2 * M * (‖a z‖ + ‖b z‖) := by
  have hP (S : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d)) (hS : ‖S‖ ≤ M) :
      ‖{z : ℂ | z.re ∈ Icc 0 1}.indicator (fun z => S (z.re, z.im)) z‖ ≤ M :=
    (norm_indicator_le_norm_self _ _).trans ((S.norm_coe_le_norm _).trans hS)
  obtain ⟨P, hP1⟩ : ∃ P, P = {z : ℂ | z.re ∈ Icc 0 1}.indicator (fun z => S (z.re, z.im)) z :=
    ⟨_, rfl⟩
  obtain ⟨P₀, hP0⟩ : ∃ P, P = {z : ℂ | z.re ∈ Icc 0 1}.indicator (fun z => S₀ (z.re, z.im)) z :=
    ⟨_, rfl⟩
  have hPM := hP1 ▸ hP S hM
  have hPM₀ := hP0 ▸ hP S₀ hM₀
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hPM
  have e4 := wideOperator_sub_eq (S := S) (m := m) (c := c) (S₀ := S₀) (m₀ := m₀) (c₀ := c₀) ha hb
    hψ
  simp only [← hP1, ← hP0] at e4
  rw [e4]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine norm_le_of_components (by positivity) fun i => ?_
    -- the angle does not change where it is zero or a right angle
    have h0 (hi : ψ i z = 0 ∨ ψ i z = π / 2) : fderiv ℝ (ψ i) z = 0 := by
      rcases hi with hi | hi
      · exact IsLocalMin.fderiv_eq_zero (.of_forall fun y => hi.trans_le (hψ' i y).1)
      · exact IsLocalMax.fderiv_eq_zero (.of_forall fun y => (hψ' i y).2.trans_eq hi.symm)
    have hcos : Real.cos (ψ i z) ≠ 0 → ψ i z ≠ π / 2 := fun h1 h2 =>
      h1 (by rw [h2, Real.cos_pi_div_two])
    have hsin : Real.sin (ψ i z) ≠ 0 → ψ i z ≠ 0 := fun h1 h2 => h1 (by rw [h2, Real.sin_zero])
    by_cases hi : z ∈ {z | z.re ∉ Icc 0 1 ∧ ψ i z ≠ 0}
    · have h1 (a : ℂ → EuclideanSpace ℂ (Fin d)) : turnedPart ψ a z i = a z i :=
        (congrArg (· • a z i) (indicator_of_mem hi _)).trans (one_smul ℝ _)
      rw [h1, h1]
      exact norm_turnTerm_le a b (hk i) (fun h1 => hl hi.1 i (hsin h1)) (fun h1 => h i (hcos h1))
        hl0
    · refine (norm_turnTerm_le a b (k := 0) (l := 0) ?_ (fun h1 => ?_) (fun h1 => h i (hcos h1))
        le_rfl).trans ?_
      · rw [h0, norm_zero]
        by_cases h1 : z.re ∈ Icc 0 1
        exacts [.inr (hpage h1 i).1, .inl (not_not.1 fun h2 => hi ⟨h1, h2⟩)]
      · have h2 : z.re ∈ Icc 0 1 := not_not.1 fun h2 => hi ⟨h2, hsin h1⟩
        rw [(hpage h2 i).2.1, (hpage h2 i).2.2, abs_zero, mul_zero, add_zero]
      · rw [add_zero, mul_zero, zero_mul]
        positivity
  · have h1 (x : EuclideanSpace ℂ (Fin d)) : ‖P x‖ ≤ M * ‖x‖ := P.le_of_opNorm_le hPM x
    have h2 := (norm_sub_le (P ((stripTurn ψ (a, b)).1 z))
      (turnVectors (fun i => ψ i z) (P (a z), P₀ (b z))).1).trans
        (add_le_add ((h1 _).trans (mul_le_mul_of_nonneg_left
          (norm_turnVectors_le (fun i => ψ i z) (a z, b z)) hM0)) (norm_turnVectors_le _ _))
    have h3 : ‖P₀ (b z)‖ ≤ M * ‖b z‖ := P₀.le_of_opNorm_le hPM₀ _
    refine h2.trans ?_
    dsimp only
    linarith [h1 (a z)]

private theorem wideOperator_neg (a : ℂ → EuclideanSpace ℂ (Fin d)) (z : ℂ) :
    wideOperator S m c (-a) z = -wideOperator S m c a z := by
  simp only [wideOperator, fderiv_neg, neg_apply, Pi.neg_apply, map_neg, smul_neg]
  abel

/-- The second function is treated like the first one. -/
private theorem wideOperator_snd_sub_eq
    (a : (ℂ → EuclideanSpace ℂ (Fin d)) × (ℂ → EuclideanSpace ℂ (Fin d))) :
    wideOperator S₀ m₀ c₀ (stripTurn ψ a).2 z - (turnVectors (fun i => ψ i z)
        (wideOperator S m c a.1 z, wideOperator S₀ m₀ c₀ a.2 z)).2 =
      -(wideOperator S₀ m₀ c₀ (stripTurn ψ (a.2, a.1)).1 z - (turnVectors (fun i => ψ i z)
        (wideOperator S₀ m₀ c₀ a.2 z, wideOperator S m c a.1 z)).1) := by
  have h2 (y : EuclideanSpace ℂ (Fin d) × EuclideanSpace ℂ (Fin d)) (φ : Fin d → ℝ) :
      (turnVectors φ y).2 = -(turnVectors φ y.swap).1 := PiLp.ext fun i => (neg_sub _ _).symm
  have h3 : (stripTurn ψ a).2 = -(stripTurn ψ (a.2, a.1)).1 := funext fun z => h2 _ _
  rw [h3, wideOperator_neg, h2, neg_sub_neg, neg_sub]
  rfl

/-- **Operators on a wide strip and the complex structure on pairs**: they commute up to terms of
order zero. Behind the edges of the unit strip these terms vanish where the structure is the
exchange. -/
theorem norm_wideOperator_stripTurn_sub_le
    {a : (ℂ → EuclideanSpace ℂ (Fin d)) × (ℂ → EuclideanSpace ℂ (Fin d))}
    (ha : DifferentiableAt ℝ a.1 z) (ha' : DifferentiableAt ℝ a.2 z)
    (hψ : ∀ i, DifferentiableAt ℝ (ψ i) z) (hψ' : ∀ i z, ψ i z ∈ Icc 0 (π / 2))
    (hk : ∀ i, ‖fderiv ℝ (ψ i) z‖ ≤ k)
    (hpage : z.re ∈ Icc 0 1 → ∀ i, ψ i z = π / 2 ∧ (m i (z.re, z.im) = 0 ∧ c i (z.re, z.im) = 0) ∧
      m₀ i (z.re, z.im) = 0 ∧ c₀ i (z.re, z.im) = 0)
    (hl : z.re ∉ Icc 0 1 → ∀ i, ψ i z ≠ 0 → |m i (z.re, z.im)| + 2 * |c i (z.re, z.im)| ≤ l ∧
      |m₀ i (z.re, z.im)| + 2 * |c₀ i (z.re, z.im)| ≤ l)
    (h : ∀ i, ψ i z ≠ π / 2 →
      m i (z.re, z.im) = m₀ i (z.re, z.im) ∧ c i (z.re, z.im) = c₀ i (z.re, z.im))
    (hk0 : 0 ≤ k) (hl0 : 0 ≤ l) (hM : ‖S‖ ≤ M) (hM₀ : ‖S₀‖ ≤ M) :
    let J := stripTurn ψ a
    let x := turnVectors (fun i => ψ i z) (wideOperator S m c a.1 z, wideOperator S₀ m₀ c₀ a.2 z)
    let C := 2 * (k + l) * (‖turnedPart ψ a.1 z‖ + ‖turnedPart ψ a.2 z‖) +
      2 * M * (‖a.1 z‖ + ‖a.2 z‖)
    ‖wideOperator S m c J.1 z - x.1‖ ≤ C ∧ ‖wideOperator S₀ m₀ c₀ J.2 z - x.2‖ ≤ C := by
  intro J x C
  refine ⟨norm_wideOperator_sub_le ha ha' hψ hψ' hk (fun hz i => ⟨(hpage hz i).1, (hpage hz i).2.1⟩)
    (fun hz i hi => (hl hz i hi).1) h hk0 hl0 hM hM₀, ?_⟩
  rw [wideOperator_snd_sub_eq, norm_neg]
  refine (norm_wideOperator_sub_le ha' ha hψ hψ' hk (fun hz i => ⟨(hpage hz i).1, (hpage hz i).2.2⟩)
    (fun hz i hi => (hl hz i hi).2) (fun i hi => ⟨(h i hi).1.symm, (h i hi).2.symm⟩) hk0 hl0 hM₀
      hM).trans_eq ?_
  rw [add_comm ‖a.2 z‖, add_comm ‖turnedPart ψ a.2 z‖]

end FloerAnalysis

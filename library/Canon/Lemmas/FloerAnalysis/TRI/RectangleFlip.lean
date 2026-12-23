/-
The second degeneration of the rectangle: the automorphism that carries the rectangle of modulus
`R` to the plumbing of the other two triangles at the dual modulus.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleModel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The other end of the modulus

When `R → 0` the rectangle with the vertices `-i`, `stripShift (-R) (-1)`, `stripShift R (-1)`,
`i` degenerates into the two other triangles.  For the dual modulus `R'`, given by
`e^{-2πR} = tanh (π R')`, the composite
`rectangleFlip R R' = stripShift R' ∘ (i ·) ∘ stripShift R`
carries it to the plumbing at `R'` of the triangle of the middle two inputs, below, and, above, of
the third triangle turned so that its vertex `-1` is the end `-∞`.  In this model the upper
triangle is read at exactly `stripShift R z`, so the coordinates of the rectangle at the vertices
`-i`, `i` and `stripShift (-R) (-1)` are those of the first model; at `stripShift R (-1)` the two
coordinates differ by a shear of the half plane and a translation.

## Main results

* `FloerAnalysis.dualModulus`: the dual modulus, an involution of the positive reals.
* `FloerAnalysis.flip_mem_plumbDomain`: off the vertices the plumbed family is defined.
* `FloerAnalysis.plumb_flip_eq_upper`, `FloerAnalysis.plumb_flip_eq_lower`: it is a translate of
  the upper and a turned translate of the lower triangle on two open sets.
* `FloerAnalysis.halfPlanePoint_corner_coordinates`: the two coordinates at the last vertex.
-/

open Complex Set Metric Filter HeegaardFloer
open scoped Real Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis

/-! ### The dual modulus -/

/-- The dual modulus `R'` of `R`, with `e^{-2πR'} = tanh (π R)`. -/
def dualModulus (R : ℝ) : ℝ :=
  -Real.log (Real.tanh (π * R)) / (2 * π)

/-- The hyperbolic tangent of a positive number is positive. -/
theorem tanh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.2 hx) (Real.cosh_pos x)

/-- The dual of a positive modulus is defined by its exponential. -/
theorem exp_neg_dualModulus {R : ℝ} (hR : 0 < R) :
    Real.exp (-(2 * π * dualModulus R)) = Real.tanh (π * R) := by
  have h : -(2 * π * dualModulus R) = Real.log (Real.tanh (π * R)) := by
    rw [dualModulus]
    field_simp
  rw [h, Real.exp_log (tanh_pos_of_pos (mul_pos Real.pi_pos hR))]

/-- The dual of a positive modulus is positive. -/
theorem dualModulus_pos {R : ℝ} (hR : 0 < R) : 0 < dualModulus R := by
  have h0 : 0 < Real.tanh (π * R) := tanh_pos_of_pos (mul_pos Real.pi_pos hR)
  exact div_pos (neg_pos.2 (Real.log_neg h0 (Real.tanh_lt_one _))) (by positivity)

/-- `tanh x = (1 - e^{-2x}) / (1 + e^{-2x})`. -/
theorem tanh_eq_one_sub_exp (x : ℝ) :
    Real.tanh x = (1 - Real.exp (-(2 * x))) / (1 + Real.exp (-(2 * x))) := by
  have h : Real.exp (-(2 * x)) = Real.exp (-x) * Real.exp (-x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hm : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add]
    simp
  rw [Real.tanh_eq, h, div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (2 * Real.exp (-x)) * hm

/-- Duality is symmetric: `e^{-2πR} = tanh (π R')` for the dual `R'` of `R`. -/
theorem tanh_dualModulus {R : ℝ} (hR : 0 < R) :
    Real.tanh (π * dualModulus R) = Real.exp (-(2 * π * R)) := by
  rw [tanh_eq_one_sub_exp, ← mul_assoc, exp_neg_dualModulus hR, tanh_eq_one_sub_exp (π * R),
    ← mul_assoc]
  field_simp
  ring

/-- The dual of the dual is the modulus. -/
theorem dualModulus_dualModulus {R : ℝ} (hR : 0 < R) : dualModulus (dualModulus R) = R := by
  rw [dualModulus, tanh_dualModulus hR, Real.log_exp]
  field_simp

/-- If `tanh A = e^{-2B}` then `tanh 2A` and `1 / cosh 2A` are `1 / cosh 2B` and `tanh 2B`. -/
theorem tanh_two_mul_of_tanh_eq_exp {A B : ℝ} (h : Real.tanh A = Real.exp (-(2 * B))) :
    Real.tanh (2 * A) = 1 / Real.cosh (2 * B) ∧ 1 / Real.cosh (2 * A) = Real.tanh (2 * B) := by
  have hc := Real.cosh_pos A
  have hsq := Real.cosh_sq_sub_sinh_sq A
  have hcs : 0 < Real.cosh A ^ 2 + Real.sinh A ^ 2 := by nlinarith
  have h1 : Real.tanh (2 * A) = 2 * Real.tanh A / (1 + Real.tanh A ^ 2) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh A, Real.sinh_two_mul,
      Real.cosh_two_mul]
    field_simp
  have h2 : 1 / Real.cosh (2 * A) = (1 - Real.tanh A ^ 2) / (1 + Real.tanh A ^ 2) := by
    rw [Real.tanh_eq_sinh_div_cosh A, Real.cosh_two_mul]
    field_simp
    linear_combination -hsq
  have hpos : 0 < Real.exp (-(2 * B)) := Real.exp_pos _
  have hinv : Real.exp (2 * B) = 1 / Real.exp (-(2 * B)) := by
    rw [Real.exp_neg, one_div, inv_inv]
  rw [h1, h2, h]
  constructor
  · rw [Real.cosh_eq, hinv]
    field_simp
  · rw [Real.tanh_eq, hinv]
    field_simp

/-- The translate of `-1` by `a` has the coordinates `-1 / cosh (π a)` and `tanh (π a)`. -/
theorem stripShift_neg_one (a : ℝ) :
    stripShift a (-1) =
      ((-(1 / Real.cosh (π * a)) : ℝ) : ℂ) + (Real.tanh (π * a) : ℂ) * I := by
  have hD : 1 + I * ((-Real.tanh (π * a / 2) : ℝ) : ℂ) * (-1) ≠ 0 :=
    one_add_I_mul_ne_zero (abs_neg_tanh_lt_one _) (by simp)
  rw [stripShift, diskTranslationFun, div_eq_iff hD]
  have h2 : π * a = π * a / 2 + π * a / 2 := by ring
  rw [Real.tanh_eq_sinh_div_cosh (π * a), Real.tanh_eq_sinh_div_cosh (π * a / 2), h2,
    Real.sinh_add, Real.cosh_add, show (π * a / 2 + π * a / 2) / 2 = π * a / 2 by ring]
  have hc := Real.cosh_pos (π * a / 2)
  have hs := Real.cosh_sq_sub_sinh_sq (π * a / 2)
  generalize Real.cosh (π * a / 2) = c at hc hs ⊢
  generalize Real.sinh (π * a / 2) = s at hs ⊢
  have hcs : ((c ^ 2 + s ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by nlinarith)
  have hc' : (c : ℂ) ≠ 0 := ofReal_ne_zero.2 hc.ne'
  have hs' : (c : ℂ) ^ 2 - (s : ℂ) ^ 2 = 1 := by exact_mod_cast hs
  push_cast at hcs ⊢
  rw [← pow_two, ← pow_two]
  field_simp
  linear_combination (-(c : ℂ) - I * s) * hs' + (-2 * (s : ℂ) ^ 2 * c) * I_mul_I

/-! ### The flip -/

/-- The automorphism of the disc from the rectangle of modulus `R` to the plumbing at `R'`. -/
def rectangleFlip (R R' : ℝ) (z : ℂ) : ℂ :=
  stripShift R' (I * stripShift R z)

/-- The flip keeps the closed disc. -/
theorem norm_rectangleFlip_le (R R' : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖rectangleFlip R R' z‖ ≤ 1 :=
  norm_stripShift_le _ (by rw [norm_mul, norm_I, one_mul]; exact norm_stripShift_le _ hz)

/-- The flip keeps the circle. -/
theorem norm_rectangleFlip_eq (R R' : ℝ) {z : ℂ} (hz : ‖z‖ = 1) : ‖rectangleFlip R R' z‖ = 1 :=
  norm_stripShift_eq _ (by rw [norm_mul, norm_I, one_mul]; exact norm_stripShift_eq _ hz)

/-- Translating the flip back recovers the translate of the point. -/
theorem neg_I_mul_stripShift_rectangleFlip (R R' : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    -I * stripShift (-R') (rectangleFlip R R' z) = stripShift R z := by
  rw [rectangleFlip, stripShift_neg_stripShift _ (by
    rw [norm_mul, norm_I, one_mul]; exact norm_stripShift_le _ hz)]
  linear_combination (-(stripShift R z)) * I_mul_I

/-- Translating the flip on gives the turned translate. -/
theorem stripShift_rectangleFlip (R R' : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    stripShift R' (rectangleFlip R R' z) = stripShift (2 * R') (I * stripShift R z) := by
  rw [rectangleFlip, stripShift_add _ _ (by
    rw [norm_mul, norm_I, one_mul]; exact norm_stripShift_le _ hz), two_mul]

/-- The flip is complex differentiable with a derivative without zeros. -/
theorem exists_hasDerivAt_rectangleFlip (R R' : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ∃ c : ℂ, c ≠ 0 ∧ HasDerivAt (rectangleFlip R R') c z := by
  obtain ⟨c, hc, h⟩ := exists_hasDerivAt_stripShift R hz
  obtain ⟨c', hc', h'⟩ := exists_hasDerivAt_stripShift R'
    (z := I * stripShift R z) (by rw [norm_mul, norm_I, one_mul]; exact norm_stripShift_le _ hz)
  exact ⟨c' * (I * c), mul_ne_zero hc' (mul_ne_zero I_ne_zero hc), h'.comp z (h.const_mul I)⟩

/-- The flip is smooth on the closed disc. -/
theorem contDiffOn_rectangleFlip (R R' : ℝ) :
    ContDiffOn ℝ ∞ (rectangleFlip R R') (closedBall 0 1) :=
  (contDiffOn_stripShift R').comp (contDiffOn_const.mul (contDiffOn_stripShift R)) fun z hz => by
    rw [mem_closedBall_zero_iff, norm_mul, norm_I, one_mul]
    exact norm_stripShift_le _ (mem_closedBall_zero_iff.1 hz)

/-- At the dual modulus the flip sends the third vertex to the left vertex of the lower triangle
translated. -/
theorem stripShift_rectangleFlip_vertex {R : ℝ} (hR : 0 < R) :
    stripShift (dualModulus R) (rectangleFlip R (dualModulus R) (stripShift R (-1))) = -1 := by
  set R' := dualModulus R with hR'
  have h1 : I * stripShift (2 * R) (-1) = stripShift (-(2 * R')) (-1) := by
    have ht : Real.tanh (π * R') = Real.exp (-(2 * (π * R))) := by
      rw [tanh_dualModulus hR, ← mul_assoc]
    obtain ⟨e1, e2⟩ := tanh_two_mul_of_tanh_eq_exp ht
    rw [stripShift_neg_one, stripShift_neg_one, mul_neg, Real.cosh_neg, Real.tanh_neg,
      mul_left_comm π 2 R', mul_left_comm π 2 R, e1, e2]
    simp only [ofReal_neg]
    linear_combination (Real.tanh (2 * (π * R)) : ℂ) * I_mul_I
  rw [stripShift_rectangleFlip _ _ (norm_stripShift_le _ (by simp)),
    stripShift_add _ _ (by simp), ← two_mul, h1, stripShift_add _ _ (by simp), add_neg_cancel,
    stripShift_zero]

/-- Off the vertices of the rectangle the flipped point is in the domain of the plumbing of the
punctured lower triangle and the turned punctured upper triangle. -/
theorem flip_mem_plumbDomain (T : ℝ) {R : ℝ} (hR : 0 < R) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) (hv : z ∉ rectangleVertices R) :
    rectangleFlip R (dualModulus R) z ∈ plumbDomain T (dualModulus R)
      (closedBall 0 1 \ {-I, -1, I})
      ((fun ζ => -I * ζ) ⁻¹' (closedBall 0 1 \ {-I, -1, I})) := by
  set R' := dualModulus R with hR'
  simp only [rectangleVertices, mem_insert_iff, mem_singleton_iff, not_or] at hv
  obtain ⟨h1, h2, h3, h4⟩ := hv
  have hzc := mem_closedBall_zero_iff.1 hz
  have hinj : ∀ w v : ℂ, ‖w‖ ≤ 1 → ∀ r, stripShift r w = v → w = stripShift (-r) v :=
    fun w v hw r e => by rw [← e, stripShift_neg_stripShift _ hw]
  refine ⟨mem_closedBall_zero_iff.2 (norm_rectangleFlip_le _ _ hzc), fun hlow => ?_, fun _ => ?_⟩
  · refine ⟨mem_closedBall_zero_iff.2 (norm_stripShift_le _ (norm_rectangleFlip_le _ _ hzc)), ?_⟩
    simp only [mem_insert_iff, mem_singleton_iff, not_or]
    have hback : ∀ v, stripShift R' (rectangleFlip R R' z) = v →
        z = stripShift (-R) (-I * stripShift (-(2 * R')) v) := fun v e => by
      rw [stripShift_rectangleFlip _ _ hzc] at e
      have e1 := hinj _ _ (by rw [norm_mul, norm_I, one_mul]; exact norm_stripShift_le _ hzc) _ e
      have e2 : stripShift R z = -I * stripShift (-(2 * R')) v := by
        rw [← e1]
        linear_combination (stripShift R z) * I_mul_I
      exact hinj _ _ hzc _ e2
    refine ⟨fun e => h2 ?_, fun e => h3 ?_, fun e => ?_⟩
    · rw [hback _ e, stripShift_neg_I]
      congr 1
      linear_combination I_mul_I
    · have e0 : stripShift R' (rectangleFlip R R' (stripShift R (-1))) = -1 :=
        stripShift_rectangleFlip_vertex hR
      rw [stripShift_rectangleFlip _ _ (norm_stripShift_le _ (by simp))] at e0
      have e1 := hinj _ _ (by
        rw [norm_mul, norm_I, one_mul]
        exact norm_stripShift_le _ (norm_stripShift_le _ (by simp))) _ e0
      rw [hback _ e, ← e1, ← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul,
        stripShift_neg_stripShift _ (norm_stripShift_le _ (by simp))]
    · have e1 := hinj _ _ (norm_rectangleFlip_le _ _ hzc) _ e
      rw [stripShift_I] at e1
      rw [e1, show (1 : ℂ) + I * I = 0 by linear_combination I_mul_I, norm_zero] at hlow
      exact absurd hlow (not_lt.2 (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)))
  · rw [mem_preimage, neg_I_mul_stripShift_rectangleFlip _ _ hzc]
    refine ⟨mem_closedBall_zero_iff.2 (norm_stripShift_le _ hzc), ?_⟩
    simp only [mem_insert_iff, mem_singleton_iff, not_or]
    exact ⟨fun e => h1 (by rw [hinj _ _ hzc _ e, stripShift_neg_I]),
      fun e => h2 (hinj _ _ hzc _ e), fun e => h4 (by rw [hinj _ _ hzc _ e, stripShift_I])⟩

/-! ### The plumbed family in the coordinates of the rectangle -/

variable {α : Type*} {T R R' : ℝ} {F₁ F₂ : ℂ → α} {Q : ℝ → α}

/-- A triangle family whose vertex `-1` carries the path that the first family has at its output
is, turned, plumbable above the first. -/
theorem isPlumbable_turned
    (h₁ : ∀ ζ ∈ closedBall (0 : ℂ) 1 \ {-I, -1, I},
      Real.exp (π * T) * ‖1 + I * ζ‖ < ‖1 - I * ζ‖ → F₁ ζ = Q (stripCoordinate ζ))
    (h₂ : ∀ ζ ∈ closedBall (0 : ℂ) 1 \ {-I, -1, I},
      Real.exp (π * T) * ‖1 - I * (I * ζ)‖ < ‖1 + I * (I * ζ)‖ →
        F₂ ζ = Q (stripCoordinate (I * ζ))) :
    IsPlumbable T (closedBall 0 1 \ {-I, -1, I})
      ((fun ζ => -I * ζ) ⁻¹' (closedBall 0 1 \ {-I, -1, I})) F₁ (fun ζ => F₂ (-I * ζ)) Q where
  left := h₁
  right ζ hζ h := by
    have e : I * (-I * ζ) = ζ := by linear_combination (-ζ) * I_mul_I
    rw [h₂ _ hζ (by rwa [e]), e]

/-- In the upper part the flipped plumbing is the upper triangle at the translate of the point. -/
theorem plumb_flip_eq_upper {D : Set ℂ} (hTR : T < R')
    (h : IsPlumbable T D ((fun ζ => -I * ζ) ⁻¹' (closedBall 0 1 \ {-I, -1, I})) F₁
      (fun ζ => F₂ (-I * ζ)) Q) {z : ℂ} (hz : ‖z‖ ≤ 1)
    (hm : rectangleFlip R R' z ∈ plumbDomain T R' D
      ((fun ζ => -I * ζ) ⁻¹' (closedBall 0 1 \ {-I, -1, I})))
    (ha : Real.exp (π * (T - R')) * ‖1 + I * rectangleFlip R R' z‖ <
      ‖1 - I * rectangleFlip R R' z‖) :
    plumb R' F₁ (fun ζ => F₂ (-I * ζ)) (rectangleFlip R R' z) = F₂ (stripShift R z) := by
  rw [plumb_eq_right hTR h hm ha, neg_I_mul_stripShift_rectangleFlip _ _ hz]

/-- In the lower part the flipped plumbing is the lower triangle at the turned translate. -/
theorem plumb_flip_eq_lower {D₁ D₂ : Set ℂ} (hTR : T < R')
    (h : IsPlumbable T D₁ D₂ F₁ F₂ Q) {z : ℂ} (hz : ‖z‖ ≤ 1)
    (hm : rectangleFlip R R' z ∈ plumbDomain T R' D₁ D₂)
    (hb : Real.exp (π * (T - R')) * ‖1 - I * rectangleFlip R R' z‖ <
      ‖1 + I * rectangleFlip R R' z‖) :
    plumb R' F₁ F₂ (rectangleFlip R R' z) = F₁ (stripShift (2 * R') (I * stripShift R z)) := by
  rw [plumb_eq_left hTR h hm hb, stripShift_rectangleFlip _ _ hz]

/-- Near the vertices `-i` and `i` the flipped point is in the upper part. -/
theorem outgoing_rectangleFlip_of_near (hT : 1 ≤ T) (hTR : T ≤ R') {z : ℂ} (hz : ‖z‖ ≤ 1)
    (h : ‖stripShift R z + I‖ ≤ 1 / 7 ∨ ‖stripShift R z - I‖ ≤ 1 / 7) :
    Real.exp (π * (T - R')) * ‖1 + I * rectangleFlip R R' z‖ <
      ‖1 - I * rectangleFlip R R' z‖ := by
  have hw : ‖I * stripShift R z‖ ≤ 1 := by
    rw [norm_mul, norm_I, one_mul]
    exact norm_stripShift_le _ hz
  rw [rectangleFlip, outgoing_stripShift_iff _ _ hw, show T - R' - R' = T - 2 * R' by ring]
  generalize stripShift R z = ζ at h ⊢
  have key : 1 ≤ ‖1 + ζ‖ ∧ ‖1 - ζ‖ ≤ 2 := by
    have h2 : (7 / 5 : ℝ) ≤ Real.sqrt 2 ∧ Real.sqrt 2 ≤ 3 / 2 :=
      ⟨Real.le_sqrt_of_sq_le (by norm_num), Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩⟩
    have hp : ‖(1 : ℂ) + I‖ = Real.sqrt 2 := by simp [Complex.norm_def, normSq_apply]; norm_num
    have hn : ‖(1 : ℂ) - I‖ = Real.sqrt 2 := by simp [Complex.norm_def, normSq_apply]; norm_num
    rcases h with h | h
    · constructor
      · have := norm_sub_norm_le (1 - I) (-(ζ + I))
        rw [show (1 - I) - -(ζ + I) = 1 + ζ by ring, norm_neg] at this
        linarith
      · rw [show (1 : ℂ) - ζ = (1 + I) - (ζ + I) by ring]
        linarith [norm_sub_le (1 + I) (ζ + I)]
    · constructor
      · have := norm_sub_norm_le (1 + I) (-(ζ - I))
        rw [show (1 + I) - -(ζ - I) = 1 + ζ by ring, norm_neg] at this
        linarith
      · rw [show (1 : ℂ) - ζ = (1 - I) - (ζ - I) by ring]
        linarith [norm_sub_le (1 - I) (ζ - I)]
  rw [show (1 : ℂ) + I * (I * ζ) = 1 - ζ by linear_combination ζ * I_mul_I,
    show (1 : ℂ) - I * (I * ζ) = 1 + ζ by linear_combination (-ζ) * I_mul_I]
  have e3 : Real.exp (π * (T - 2 * R')) ≤ 1 / 4 := by
    have h4 : Real.exp (π * (T - 2 * R')) ≤ Real.exp (-π) :=
      Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
    have h5 : (4 : ℝ) ≤ Real.exp π := by linarith [Real.add_one_le_exp π, Real.pi_gt_three]
    rw [Real.exp_neg, ← one_div] at h4
    exact h4.trans (one_div_le_one_div_of_le (by norm_num) h5)
  calc Real.exp (π * (T - 2 * R')) * ‖1 - ζ‖ ≤ 1 / 4 * 2 :=
        mul_le_mul e3 key.2 (norm_nonneg _) (by norm_num)
    _ < ‖1 + ζ‖ := by linarith

/-- At the vertex of the middle two inputs the flipped plumbing is that path in the coordinate
`I * stripShift R z` of the first model. -/
theorem plumb_flip_eq_of_incoming {D₁ D₂ : Set ℂ} (hTR : T < R') (hT : 0 ≤ T)
    {P : ℝ → α} (h : IsPlumbable T D₁ D₂ F₁ F₂ P)
    (hQ : ∀ ζ ∈ D₁, Real.exp (π * T) * ‖1 - I * ζ‖ < ‖1 + I * ζ‖ → F₁ ζ = Q (stripCoordinate ζ))
    {z : ℂ} (hz : ‖z‖ ≤ 1) (hm : rectangleFlip R R' z ∈ plumbDomain T R' D₁ D₂)
    (hb : Real.exp (π * (T + 2 * R')) * ‖1 - I * (I * stripShift R z)‖ <
      ‖1 + I * (I * stripShift R z)‖) :
    plumb R' F₁ F₂ (rectangleFlip R R' z) = Q (stripCoordinate (I * stripShift R z)) := by
  have hw : ‖I * stripShift R z‖ ≤ 1 := by
    rw [norm_mul, norm_I, one_mul]
    exact norm_stripShift_le _ hz
  rw [plumb_eq_of_incoming hTR hT h hQ hm, rectangleFlip, stripCoordinate_stripShift _ hw]
  rw [rectangleFlip, incoming_stripShift_iff _ _ hw]
  convert hb using 4
  ring

/-- At the last vertex the two coordinates differ, in the half plane, by the affine map
`h ↦ sinh (2πR) h + cosh (2πR)`. -/
theorem halfPlanePoint_corner_coordinates {R : ℝ} (hR : 0 < R) {z : ℂ} (hz : ‖z‖ ≤ 1)
    (hne : z ≠ stripShift R (-1)) :
    halfPlanePoint (I * stripShift (dualModulus R) (rectangleFlip R (dualModulus R) z)) =
      (Real.sinh (2 * π * R) : ℂ) * halfPlanePoint (I * stripShift (-R) z) +
        Real.cosh (2 * π * R) := by
  set R' := dualModulus R with hR'
  have hinj : ∀ w v : ℂ, ‖w‖ ≤ 1 → ∀ r, stripShift r w = v → w = stripShift (-r) v :=
    fun w v hw r e => by rw [← e, stripShift_neg_stripShift _ hw]
  have hI : ∀ v, ‖I * stripShift R v‖ = ‖stripShift R v‖ := fun v => by simp
  -- neither coordinate is at its pole
  have hA : I * stripShift R' (rectangleFlip R R' z) ≠ -I := fun e => hne (by
    have e1 : stripShift R' (rectangleFlip R R' z) = -1 := mul_left_cancel₀ I_ne_zero (by simpa)
    have e0 : stripShift R' (rectangleFlip R R' (stripShift R (-1))) = -1 :=
      stripShift_rectangleFlip_vertex hR
    have hvz : ‖stripShift R (-1)‖ ≤ 1 := norm_stripShift_le _ (by simp)
    rw [stripShift_rectangleFlip _ _ hz] at e1
    rw [stripShift_rectangleFlip _ _ hvz] at e0
    have e2 := (hinj _ _ ((hI z).trans_le (norm_stripShift_le _ hz)) _ e1).trans
      (hinj _ _ ((hI _).trans_le (norm_stripShift_le _ hvz)) _ e0).symm
    rw [hinj _ _ hz _ (mul_left_cancel₀ I_ne_zero e2),
      stripShift_neg_stripShift _ hvz])
  have hB : I * stripShift (-R) z ≠ -I := fun e => hne (by
    have h := hinj _ _ hz (-R) (mul_left_cancel₀ I_ne_zero (by simpa using e) :
      stripShift (-R) z = -1)
    rwa [neg_neg] at h)
  have hB' : I * stripShift (-R) z = I * stripShift (-(2 * R)) (stripShift R z) := by
    rw [stripShift_add _ _ hz]
    ring_nf
  rw [stripShift_rectangleFlip _ _ hz] at hA ⊢
  rw [hB'] at hB ⊢
  have hwn : ‖stripShift R z‖ ≤ 1 := norm_stripShift_le _ hz
  generalize stripShift R z = w at hA hB hwn ⊢
  have hIw : ‖I * w‖ ≤ 1 := by simpa using hwn
  set τ := Real.exp (-(2 * π * R)) with hτ
  have hτ0 : 0 < τ := Real.exp_pos _
  have hexp : Real.exp (2 * π * R) = 1 / τ := by rw [hτ, Real.exp_neg, one_div, inv_inv]
  have hc1 : -Real.tanh (π * (2 * R') / 2) = -τ := by
    rw [show π * (2 * R') / 2 = π * R' by ring, hτ, tanh_dualModulus hR]
  have hc2 : -Real.tanh (π * -(2 * R) / 2) = (1 - τ) / (1 + τ) := by
    rw [show π * -(2 * R) / 2 = -(π * R) by ring, Real.tanh_neg, neg_neg, hτ,
      tanh_eq_one_sub_exp, ← mul_assoc]
  set A := I * stripShift (2 * R') (I * w) with hAdef
  set B := I * stripShift (-(2 * R)) w with hBdef
  have h1τ : (1 + τ : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (1 + τ : ℝ) ≠ 0)
  have hDA : A * (1 + τ * w) = -(w + τ) := by
    have hne' := one_add_I_mul_ne_zero (abs_neg_tanh_lt_one (π * (2 * R') / 2)) hIw
    rw [hc1] at hne'
    have h : stripShift (2 * R') (I * w) * (1 + I * ((-τ : ℝ) : ℂ) * (I * w)) =
        I * w - I * ((-τ : ℝ) : ℂ) := by
      rw [stripShift, hc1, diskTranslationFun, div_mul_cancel₀ _ hne']
    push_cast at h
    linear_combination I * h + (A * τ * w + w + τ) * I_mul_I
  have hDB : B * ((1 + τ) + I * (1 - τ) * w) = I * (1 + τ) * w + (1 - τ) := by
    have hne' := one_add_I_mul_ne_zero (abs_neg_tanh_lt_one (π * -(2 * R) / 2)) hwn
    rw [hc2] at hne'
    have h : stripShift (-(2 * R)) w * (1 + I * (((1 - τ) / (1 + τ) : ℝ) : ℂ) * w) =
        w - I * (((1 - τ) / (1 + τ) : ℝ) : ℂ) := by
      rw [stripShift, hc2, diskTranslationFun, div_mul_cancel₀ _ hne']
    push_cast at h
    field_simp at h
    linear_combination I * h - (1 - (τ : ℂ)) * I_mul_I
  have hA1 := one_sub_I_mul_ne_zero hA
  have hB1 := one_sub_I_mul_ne_zero hB
  have hnz1 : (1 + τ * w : ℂ) ≠ 0 := fun h0 => by
    have e1 : (τ : ℂ) * w = -1 := by linear_combination h0
    have e2 := congrArg norm e1
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hτ0, norm_neg, norm_one] at e2
    have : τ < 1 := by
      rw [hτ, Real.exp_lt_one_iff]
      nlinarith [Real.pi_pos]
    nlinarith [norm_nonneg w]
  have hnz2 : ((1 + τ) + I * (1 - τ) * w : ℂ) ≠ 0 := fun h0 => by
    have e2 := congrArg norm (eq_neg_of_add_eq_zero_right h0)
    rw [norm_mul, norm_mul, norm_I, one_mul, norm_neg, ← ofReal_one, ← ofReal_add, ← ofReal_sub,
      norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at e2
    have : |1 - τ| < |1 + τ| := by rw [abs_of_pos (by linarith : 0 < 1 + τ), abs_lt]; constructor <;> linarith
    nlinarith [norm_nonneg w, abs_nonneg (1 - τ)]
  have eA1 : (1 + I * A) * (1 + τ * w) = (1 + τ * w) - I * (w + τ) := by
    linear_combination I * hDA
  have eA2 : (1 - I * A) * (1 + τ * w) = (1 + τ * w) + I * (w + τ) := by
    linear_combination (-I) * hDA
  have eB1 : (1 + I * B) * ((1 + τ) + I * (1 - τ) * w) =
      (1 + τ) * (1 - w) + I * ((1 - τ) * (1 + w)) := by
    linear_combination I * hDB + ((1 + (τ : ℂ)) * w) * I_mul_I
  have eB2 : (1 - I * B) * ((1 + τ) + I * (1 - τ) * w) =
      (1 + τ) * (1 + w) - I * ((1 - τ) * (1 - w)) := by
    linear_combination (-I) * hDB - ((1 + (τ : ℂ)) * w) * I_mul_I
  have hA2 := eA2 ▸ mul_ne_zero hA1 hnz1
  have hB2 := eB2 ▸ mul_ne_zero hB1 hnz2
  have hpA : halfPlanePoint A =
      I * ((1 + τ * w) - I * (w + τ)) / ((1 + τ * w) + I * (w + τ)) := by
    rw [halfPlanePoint, div_eq_div_iff hA1 hA2]
    linear_combination (I * (1 - I * A)) * eA1 - (I * (1 + I * A)) * eA2
  have hpB : halfPlanePoint B = I * ((1 + τ) * (1 - w) + I * ((1 - τ) * (1 + w))) /
      ((1 + τ) * (1 + w) - I * ((1 - τ) * (1 - w))) := by
    rw [halfPlanePoint, div_eq_div_iff hB1 hB2]
    linear_combination (I * (1 - I * B)) * eB1 - (I * (1 + I * B)) * eB2
  have hs : (Real.sinh (2 * π * R) : ℂ) = (1 - (τ : ℂ) ^ 2) / (2 * τ) := by
    rw [Real.sinh_eq, hexp, ← hτ]
    push_cast
    field_simp
  have hc : (Real.cosh (2 * π * R) : ℂ) = (1 + (τ : ℂ) ^ 2) / (2 * τ) := by
    rw [Real.cosh_eq, hexp, ← hτ]
    push_cast
    field_simp
  have hτc : (τ : ℂ) ≠ 0 := ofReal_ne_zero.2 hτ0.ne'
  have key : 2 * τ * (I * ((1 + τ * w) - I * (w + τ))) *
      ((1 + τ) * (1 + w) - I * ((1 - τ) * (1 - w))) =
        ((1 - (τ : ℂ) ^ 2) * (I * ((1 + τ) * (1 - w) + I * ((1 - τ) * (1 + w)))) +
          (1 + (τ : ℂ) ^ 2) * ((1 + τ) * (1 + w) - I * ((1 - τ) * (1 - w)))) *
            ((1 + τ * w) + I * (w + τ)) := by
    linear_combination
      (2 * (τ : ℂ) * (-(w + τ) * ((1 + τ) * (1 + w)) - (1 + τ * w) * ((1 - τ) * (1 - w))) -
        (1 - (τ : ℂ) ^ 2) * ((1 - τ) * (1 + w) * (1 + τ * w) + (1 + τ) * (1 - w) * (w + τ)) +
        (1 + (τ : ℂ) ^ 2) * ((1 - τ) * (1 - w) * (w + τ)) +
        (2 * τ * (w + τ) * ((1 - τ) * (1 - w)) -
          (1 - (τ : ℂ) ^ 2) * ((1 - τ) * (1 + w)) * (w + τ)) * I) * I_mul_I
  rw [hpA, hpB, hs, hc]
  generalize (1 + (τ : ℂ) * w) + I * (w + τ) = p at hA2 key ⊢
  generalize (1 + (τ : ℂ)) * (1 + w) - I * ((1 - τ) * (1 - w)) = q at hB2 key ⊢
  field_simp
  linear_combination key

end FloerAnalysis

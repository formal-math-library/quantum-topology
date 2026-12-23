/-
Operators on a wide strip of which the potential has a zero.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.PhaseTurns
import Canon.Lemmas.FloerAnalysis.SquareStrip.StripProducts
import Canon.Lemmas.FloerAnalysis.SquareStrip.WideStrip
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.InsertedZeros
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.PartSigns

/-!
# Operators with a zero on a wide strip

Operators on the page `[0, 1] × ℝ` are continued to a wider strip.  Multiplication by a function
with a zero carries a complex linear operator to another one, with further solutions.  Beside the
first operator it becomes complex linear for a complex structure which exchanges the two operators
off the page.

## Main definitions

* `FloerAnalysis.Orientation.onPage`: operators on the page, continued by zero.
* `FloerAnalysis.Orientation.speedTerm`: multiplication by the speed of a phase.

## Main result

* `FloerAnalysis.Orientation.becomesLinearBeside_pageStripTerm`: **the operator becomes complex
  linear.**
-/

open scoped Topology BoundedContinuousFunction
open Set Filter MeasureTheory
open FurtherProofs.InstantonKnot

noncomputable section

set_option maxSynthPendingDepth 3

namespace FloerAnalysis

variable {d : ℕ} {α β : ℝ}
  {S S' M K : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d)}

/-- Products with functions on the strip. -/
theorem coeFn_stripTerm (S : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d))
    (t : ℝ) (f : IntervalFunctions d α β) :
    sliceTerm α β S t f =ᵐ[volume.restrict (Icc α β)] fun s => S (s, t) (f s) :=
  coeFn_fibreMul (timeSlice S t) f

/-- Products of fields. -/
theorem stripTerm_add_mul (h : ∀ s ∈ Icc α β, ∀ t x,
      K (s, t) x + S (s, t) (M (s, t) x) = M (s, t) (S' (s, t) x)) :
    sliceTerm α β K + sliceTerm α β S * sliceTerm α β M =
      sliceTerm α β M * sliceTerm α β S' := by
  refine BoundedContinuousFunction.ext fun t => ContinuousLinearMap.ext fun f => Lp.ext ?_
  filter_upwards [Lp.coeFn_add (sliceTerm α β K t f) (sliceTerm α β S t (sliceTerm α β M t f)),
    coeFn_stripTerm K t f, coeFn_stripTerm S t (sliceTerm α β M t f), coeFn_stripTerm M t f,
    coeFn_stripTerm M t (sliceTerm α β S' t f), coeFn_stripTerm S' t f,
    ae_restrict_mem measurableSet_Icc] with s h1 h2 h3 h4 h5 h6 hs
  refine h1.trans ?_
  rw [Pi.add_apply, h2, h3, h4, h s hs]
  refine (h5.trans ?_).symm
  rw [h6]

end FloerAnalysis

namespace FloerAnalysis.Orientation

variable {d : ℕ} {α β c : ℝ} {φ φ' : ℝ →ᵇ ℝ}

/-- The scalar rotation. -/
private theorem coeFn_phaseTurn_one (x : IntervalFunctions d α β) :
    (phaseTurn (fun _ => 1) φ).1 x =ᵐ[volume.restrict (Icc α β)]
      fun s => Complex.exp (φ s * Complex.I) • x s := by
  filter_upwards [coeFn_fibreMul (phaseField (fun _ : Fin d => (1 : ℝ)) φ) x] with s h1
  refine h1.trans ?_
  obtain ⟨v, hv⟩ := (hermitian d).surjective (x s)
  rw [← hv, phaseField_apply]
  ext k
  simp [TR.endRotation_apply, hermitian_apply, mul_comm]

/-- Restrictions are given by the functions. -/
private theorem coeFn_changeInterval_restrict (hI : Icc (0 : ℝ) 1 ⊆ Icc α β)
    (x : IntervalFunctions d α β) : changeInterval α β 0 1 x =ᵐ[volume.restrict (Icc 0 1)] x := by
  filter_upwards [coeFn_changeInterval (α := 0) (β := 1) x, ae_restrict_mem measurableSet_Icc]
    with s h1 hs
  rw [h1, indicator_of_mem (hI hs)]

/-- The rotation on the page. -/
private theorem changeInterval_phaseTurn (hI : Icc (0 : ℝ) 1 ⊆ Icc α β)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, φ s = c) (x : IntervalFunctions d α β) :
    changeInterval α β 0 1 ((phaseTurn (fun _ => 1) φ).1 x) =
      Complex.exp (c * Complex.I) • changeInterval α β 0 1 x := by
  refine Lp.ext ?_
  filter_upwards [coeFn_changeInterval_restrict hI ((phaseTurn (fun _ => 1) φ).1 x),
    ae_restrict_of_ae_restrict_of_subset hI (coeFn_phaseTurn_one (φ := φ) x),
    coeFn_changeInterval_restrict hI x, ae_restrict_mem measurableSet_Icc,
    Lp.coeFn_smul (Complex.exp (c * Complex.I)) (changeInterval α β 0 1 x)] with s h1 h2 h3 hs h4
  rw [h1, h2, h4, Pi.smul_apply, h3, h s hs]

private theorem changeInterval_smul (z : ℂ) (x : IntervalFunctions d 0 1) :
    changeInterval 0 1 α β (z • x) =ᵐ[volume.restrict (Icc α β)]
      (Icc (0 : ℝ) 1).indicator fun s => z • x s := by
  refine (coeFn_changeInterval _).trans ?_
  have h6 := (ae_restrict_iff' measurableSet_Icc).1 (Lp.coeFn_smul z x)
  filter_upwards [ae_restrict_of_ae h6] with s hs
  by_cases h7 : s ∈ Icc (0 : ℝ) 1
  · rw [indicator_of_mem h7, indicator_of_mem h7, hs h7, Pi.smul_apply]
  · rw [indicator_of_notMem h7, indicator_of_notMem h7]

private theorem phaseTurn_changeInterval (h : ∀ s ∈ Icc (0 : ℝ) 1, φ s = c)
    (x : IntervalFunctions d 0 1) : (phaseTurn (fun _ => 1) φ).1 (changeInterval 0 1 α β x) =
      changeInterval 0 1 α β (Complex.exp (c * Complex.I) • x) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_phaseTurn_one (φ := φ) (changeInterval 0 1 α β x),
    changeInterval_smul (α := α) (β := β) (Complex.exp (c * Complex.I)) x,
    coeFn_changeInterval (α := α) (β := β) x] with s h1 h2 h3
  rw [h1, h2, h3]
  by_cases h7 : s ∈ Icc (0 : ℝ) 1
  · rw [indicator_of_mem h7, indicator_of_mem h7, h s h7]
  · rw [indicator_of_notMem h7, indicator_of_notMem h7, smul_zero]

section Page

/-- Operators on the page, continued by zero. -/
def onPage (α β : ℝ) (b : ℝ →ᵇ IntervalFunctions d 0 1 →L[ℝ] IntervalFunctions d 0 1) :
    ℝ →ᵇ IntervalFunctions d α β →L[ℝ] IntervalFunctions d α β :=
  partTerm (changeInterval 0 1 α β) (changeInterval α β 0 1) b

variable (hI : Icc (0 : ℝ) 1 ⊆ Icc α β)
  (b b' : ℝ →ᵇ IntervalFunctions d 0 1 →L[ℝ] IntervalFunctions d 0 1)

theorem onPage_apply (t : ℝ) (x : IntervalFunctions d α β) : onPage α β b t x =
    changeInterval 0 1 α β (b t (changeInterval α β 0 1 x)) := rfl

include hI in
theorem onPage_mul : onPage α β (b * b') = onPage α β b * onPage α β b' := by
  ext1 t
  refine ContinuousLinearMap.ext fun x => ?_
  change _ = onPage α β b t (onPage α β b' t x)
  rw [onPage_apply, onPage_apply, onPage_apply, changeInterval_changeInterval hI]
  rfl

theorem onPage_add : onPage α β (b + b') = onPage α β b + onPage α β b' :=
  map_add _ b b'

theorem onPage_sub : onPage α β (b - b') = onPage α β b - onPage α β b' :=
  map_sub _ b b'

/-- Complex linear operators on the page commute with rotations that are constant there. -/
theorem onPage_mul_phaseTurn (hI : Icc (0 : ℝ) 1 ⊆ Icc α β) (h : ∀ s ∈ Icc (0 : ℝ) 1, φ s = c)
    {b : ℝ →ᵇ IntervalFunctions d 0 1 →L[ℝ] IntervalFunctions d 0 1}
    (hb : ∀ t x, b t (Complex.I • x) = Complex.I • b t x) :
    onPage α β b * (constTurn (phaseTurn (fun _ => 1) φ)).1 =
      (constTurn (phaseTurn (fun _ => 1) φ)).1 * onPage α β b := by
  ext1 t
  refine ContinuousLinearMap.ext fun x => ?_
  change onPage α β b t ((phaseTurn (fun _ => 1) φ).1 x) =
    (phaseTurn (fun _ => 1) φ).1 (onPage α β b t x)
  rw [onPage_apply, onPage_apply, changeInterval_phaseTurn hI h, phaseTurn_changeInterval h]
  have h1 (z : ℂ) (y : IntervalFunctions d 0 1) : b t (z • y) = z • b t y := by
    have h2 (y : IntervalFunctions d 0 1) : z • y = z.re • y + z.im • Complex.I • y := by
      conv_lhs => rw [← Complex.re_add_im z]
      rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
      rfl
    rw [h2, h2, map_add, map_smul, map_smul, hb]
  rw [h1]

end Page


/-- Multiplication by the speed of a phase. -/
def speedTerm (α β : ℝ) (φ' : ℝ →ᵇ ℝ) : IntervalFunctions d α β →L[ℝ] IntervalFunctions d α β :=
  fibreMul (volume.restrict (Icc α β)) 2 (speedField (fun _ => 1) φ')

private theorem coeFn_speedTerm (x : IntervalFunctions d α β) :
    speedTerm α β φ' x =ᵐ[volume.restrict (Icc α β)] fun s => φ' s • x s := by
  filter_upwards [coeFn_fibreMul (speedField (fun _ : Fin d => (1 : ℝ)) φ') x] with s h1
  refine h1.trans ?_
  obtain ⟨v, hv⟩ := (hermitian d).surjective (x s)
  rw [← hv, speedField_apply]
  ext k
  simp [hermitian_apply, diagI, CR.diagTerm_apply, ← mul_assoc]

private theorem phaseTerm_one (x : IntervalFunctions d α β) :
    phaseTerm (fun _ => 1) φ φ' x = speedTerm α β φ' ((phaseTurn (fun _ => 1) φ).1 x) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_fibreMul (speedField (fun _ : Fin d => (1 : ℝ)) φ' *
    phaseField (fun _ => 1) φ) x, coeFn_fibreMul (phaseField (fun _ : Fin d => (1 : ℝ)) φ) x,
    coeFn_fibreMul (speedField (fun _ : Fin d => (1 : ℝ)) φ') ((phaseTurn (fun _ => 1) φ).1 x)]
    with s h1 h2 h3
  exact h1.trans (h3.trans (congrArg (speedField (fun _ => 1) φ' s) h2)).symm

private theorem speedTerm_phaseTurn (x : IntervalFunctions d α β) :
    speedTerm α β φ' ((phaseTurn (fun _ => 1) φ).1 x) =
      (phaseTurn (fun _ => 1) φ).1 (speedTerm α β φ' x) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_speedTerm (φ' := φ') ((phaseTurn (fun _ => 1) φ).1 x),
    coeFn_phaseTurn_one (φ := φ) x, coeFn_phaseTurn_one (φ := φ) (speedTerm α β φ' x),
    coeFn_speedTerm (φ' := φ') x] with s h1 h2 h3 h4
  rw [h1, h2, h3, h4, smul_comm]


private theorem speedTerm_changeInterval (h : ∀ s ∈ Icc (0 : ℝ) 1, φ' s = 0)
    (x : IntervalFunctions d 0 1) : speedTerm α β φ' (changeInterval 0 1 α β x) = 0 := by
  refine Lp.ext ?_
  filter_upwards [coeFn_speedTerm (φ' := φ') (changeInterval 0 1 α β x),
    coeFn_changeInterval (α := α) (β := β) x,
    Lp.coeFn_zero (EuclideanSpace ℂ (Fin d)) 2 (volume.restrict (Icc α β))] with s h1 h2 h3
  rw [h1, h2, h3, Pi.zero_apply]
  by_cases hs : s ∈ Icc (0 : ℝ) 1
  · rw [h s hs, zero_smul]
  · rw [indicator_of_notMem hs, smul_zero]

/-- The speed vanishes on the page. -/
theorem changeInterval_speedTerm (hI : Icc (0 : ℝ) 1 ⊆ Icc α β)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, φ' s = 0) (x : IntervalFunctions d α β) :
    changeInterval α β 0 1 (speedTerm α β φ' x) = 0 := by
  refine Lp.ext ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hI (coeFn_speedTerm (φ' := φ') x),
    coeFn_changeInterval_restrict hI (speedTerm α β φ' x), ae_restrict_mem measurableSet_Icc,
    Lp.coeFn_zero (EuclideanSpace ℂ (Fin d)) 2 (volume.restrict (Icc 0 1))] with s h1 h2 hs h3
  rw [h2, h1, h3, Pi.zero_apply, h s hs, zero_smul]

/-- The phase turns the operators on the strip. -/
private theorem isTurn_phase (hαβ : α < β) (hφ : ∀ s, HasDerivAt φ (φ' s) s) (hα : φ α = 0)
    (hβ : φ β = 0) : FurtherProofs.InstantonKnot.IsTurn (timeGreen (intervalInverse α β))
      (constTurn (phaseTurn (d := d) (α := α) (β := β) (fun _ => 1) φ)).1
        (.const ℝ (speedTerm α β φ') * (constTurn (phaseTurn (fun _ => 1) φ)).1) := by
  have h0 : TR.endRotation (fun _ : Fin d => 1) 0 = 1 := by
    ext v k
    simp [TR.endRotation_apply]
  have h1 := isTurn_phaseTurn (d := d) (ω := fun _ => 1) hαβ subset_rfl hφ
    (by rw [hα, h0]) (by rw [hβ, h0])
  have h2 : (BoundedContinuousFunction.const ℝ (phaseTerm (fun _ => 1) φ φ') :
      ℝ →ᵇ IntervalFunctions d α β →L[ℝ] _) =
        .const ℝ (speedTerm α β φ') * (constTurn (phaseTurn (fun _ => 1) φ)).1 :=
    BoundedContinuousFunction.ext fun _ => ContinuousLinearMap.ext phaseTerm_one
  rwa [h2] at h1


/-- Static operators stay invertible if the speed of a phase is added. -/
private theorem isInvertible_add_smul (hαβ : α < β) (hI : Icc (0 : ℝ) 1 ⊆ Icc α β)
    (hφ : ∀ s, HasDerivAt φ (φ' s) s) (hα : φ α = 0) (hβ : φ β = 0)
    (hc : ∀ s ∈ Icc (0 : ℝ) 1, φ s = c) {b : ℝ →ᵇ IntervalFunctions d 0 1 →L[ℝ] _} {μ : ℝ}
    (hb : ∀ t x, b t (Complex.I • x) = Complex.I • b t x)
    (hi : (greenOperator (timeGreen (intervalInverse α β)) (onPage α β b - μ • 1)).IsInvertible)
    (z : ℝ) : (greenOperator (timeGreen (intervalInverse α β))
      (onPage α β b - μ • 1 + z • .const ℝ (speedTerm α β φ'))).IsInvertible := by
  have h1 := isTurn_phase (d := d) (φ := (-z) • φ) (φ' := (-z) • φ') hαβ
    (fun s => (hφ s).const_smul (-z))
    (by rw [BoundedContinuousFunction.smul_apply, hα, smul_zero])
    (by rw [BoundedContinuousFunction.smul_apply, hβ, smul_zero])
  have h2 := h1.isInvertible_turnedTerm hi
  have h3 := onPage_mul_phaseTurn (φ := (-z) • φ) (c := -z * c) hI (fun s hs => by
    rw [BoundedContinuousFunction.smul_apply, hc s hs, smul_eq_mul]) hb
  have h4 : speedTerm (d := d) α β ((-z) • φ') = (-z) • speedTerm α β φ' := by
    rw [speedTerm, map_smul, map_smul]
    rfl
  convert h2 using 2
  set U := constTurn (phaseTurn (d := d) (α := α) (β := β) (fun _ => 1) ((-z) • φ))
  rw [turnedTerm, mul_sub, ← h3, mul_smul_comm, mul_one, sub_mul, sub_mul, mul_assoc, mul_assoc,
    U.mul_inv, mul_one, mul_one, smul_mul_assoc, U.mul_inv, h4]
  ext1 t
  simp


private theorem onPage_mul_add (hI : Icc (0 : ℝ) 1 ⊆ Icc α β)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, φ s = Real.pi / 2)
    (b : ℝ →ᵇ IntervalFunctions d 0 1 →L[ℝ] IntervalFunctions d 0 1) :
    onPage α β b * ((constTurn (phaseTurn (fun _ => 1) φ)).1 +
      (constTurn (phaseTurn (fun _ => 1) φ))⁻¹.1) = 0 := by
  ext1 t
  refine ContinuousLinearMap.ext fun x => ?_
  change onPage α β b t ((phaseTurn (fun _ => 1) φ).1 x +
    (phaseTurn (fun _ => 1) (-φ)).1 x) = 0
  have h1 := changeInterval_phaseTurn (φ := -φ) (c := -(Real.pi / 2)) hI (fun s hs => by
    rw [BoundedContinuousFunction.neg_apply, h s hs]) x
  have h2 : Complex.exp ((-(Real.pi / 2) : ℝ) * Complex.I) =
      -Complex.exp ((Real.pi / 2 : ℝ) * Complex.I) := by
    push_cast
    rw [neg_mul, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  rw [onPage_apply, map_add, changeInterval_phaseTurn hI h, h1, h2, neg_smul, add_neg_cancel,
    map_zero, map_zero]

private theorem onPage_add_mul (hI : Icc (0 : ℝ) 1 ⊆ Icc α β)
    {b b' m k : ℝ →ᵇ IntervalFunctions d 0 1 →L[ℝ] IntervalFunctions d 0 1}
    (hk : k + b * m = m * b') (μ : ℝ) :
    onPage α β k + (onPage α β b - μ • 1) * (1 + onPage α β (m - 1)) =
      (1 + onPage α β (m - 1)) * (onPage α β b' - μ • 1) := by
  have h1 : onPage α β k + onPage α β b * onPage α β m = onPage α β m * onPage α β b' := by
    rw [← onPage_mul hI, ← onPage_mul hI, ← onPage_add, hk]
  have h2 : onPage α β b * onPage α β 1 = onPage α β b := by rw [← onPage_mul hI, mul_one]
  have h3 : onPage α β 1 * onPage α β b' = onPage α β b' := by rw [← onPage_mul hI, one_mul]
  rw [onPage_sub]
  simp only [sub_mul, mul_sub, add_mul, mul_add, one_mul, mul_one, h2, h3, smul_mul_assoc,
    mul_smul_comm, ← h1]
  module

private theorem onPage_mul_speedTerm (hI : Icc (0 : ℝ) 1 ⊆ Icc α β)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, φ' s = 0)
    (m : ℝ →ᵇ IntervalFunctions d 0 1 →L[ℝ] IntervalFunctions d 0 1) :
    (1 + onPage α β m) * .const ℝ (speedTerm α β φ') = .const ℝ (speedTerm α β φ') ∧
      .const ℝ (speedTerm α β φ') * (1 + onPage α β m) = .const ℝ (speedTerm α β φ') := by
  constructor
  · rw [add_mul, one_mul, add_eq_left]
    ext1 t
    refine ContinuousLinearMap.ext fun x => ?_
    change onPage α β m t (speedTerm α β φ' x) = 0
    rw [onPage_apply, changeInterval_speedTerm hI h, map_zero, map_zero]
  · rw [mul_add, mul_one, add_eq_left]
    ext1 t
    refine ContinuousLinearMap.ext fun x => ?_
    change speedTerm α β φ' (onPage α β m t x) = 0
    rw [onPage_apply, speedTerm_changeInterval h]

/-- Paths of rotated functions on the page. -/
private theorem compLpL_phaseTurn (hI : Icc (0 : ℝ) 1 ⊆ Icc α β)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, φ s = Real.pi / 2) (u : SquarePaths (IntervalFunctions d α β)) :
    (changeInterval α β 0 1).compLpL 2 volume
      (fibreMul volume 2 (constTurn (phaseTurn (fun _ => 1) φ)).1 u) =
        Complex.I • (changeInterval α β 0 1).compLpL 2 volume u := by
  refine Lp.ext ?_
  filter_upwards [(changeInterval α β 0 1).coeFn_compLpL (p := 2)
      (fibreMul volume 2 (constTurn (phaseTurn (fun _ => 1) φ)).1 u),
    coeFn_fibreMul (constTurn (phaseTurn (fun _ => 1) φ)).1 u,
    (changeInterval α β 0 1).coeFn_compLpL (p := 2) u,
    Lp.coeFn_smul Complex.I ((changeInterval α β 0 1).compLpL 2 volume u)] with t h1 h2 h3 h4
  rw [h1, h2, h4, Pi.smul_apply, h3]
  refine (changeInterval_phaseTurn hI h (u t)).trans ?_
  push_cast
  rw [Complex.exp_pi_div_two_mul_I]

/-- Paths on the page and products. -/
private theorem compLpL_onPage (hI : Icc (0 : ℝ) 1 ⊆ Icc α β)
    (m : ℝ →ᵇ IntervalFunctions d 0 1 →L[ℝ] IntervalFunctions d 0 1)
    (u : SquarePaths (IntervalFunctions d α β)) : (changeInterval α β 0 1).compLpL 2 volume
      (fibreMul volume 2 (1 + onPage α β (m - 1)) u) =
        fibreMul volume 2 m ((changeInterval α β 0 1).compLpL 2 volume u) := by
  refine Lp.ext ?_
  filter_upwards [(changeInterval α β 0 1).coeFn_compLpL (p := 2)
      (fibreMul volume 2 (1 + onPage α β (m - 1)) u),
    coeFn_fibreMul (1 + onPage α β (m - 1)) u,
    (changeInterval α β 0 1).coeFn_compLpL (p := 2) u,
    coeFn_fibreMul m ((changeInterval α β 0 1).compLpL 2 volume u)] with t h1 h2 h3 h4
  rw [h1, h2, h4, h3]
  change changeInterval α β 0 1 (u t + onPage α β (m - 1) t (u t)) = _
  rw [map_add, onPage_apply, changeInterval_changeInterval hI]
  exact add_sub_cancel _ _

/-- Operators on the page with a zero become complex linear beside static ones. -/
private theorem becomesLinearBeside_onPage {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hαβ : α < β) (hI : Icc (0 : ℝ) 1 ⊆ Icc α β) (hφ : ∀ s, HasDerivAt φ (φ' s) s) (hα : φ α = 0)
    (hβ : φ β = 0) (hφ1 : ∀ s ∈ Icc (0 : ℝ) 1, φ s = Real.pi / 2)
    (hφ2 : ∀ s ∈ Icc (0 : ℝ) 1, φ' s = 0)
    {b b' m k : ℝ →ᵇ IntervalFunctions d 0 1 →L[ℝ] IntervalFunctions d 0 1} {μ : ℝ}
    (hb : ∀ t x, b t (Complex.I • x) = Complex.I • b t x)
    (hb' : ∀ t x, b' t (Complex.I • x) = Complex.I • b' t x)
    (hm : CommutesUpTo (timeGreen (intervalInverse α β)) (1 + onPage α β (m - 1)) (onPage α β k))
    (hk : k + b * m = m * b') {θ : SquarePaths (IntervalFunctions d 0 1) →L[ℝ] F} {J : F →L[ℝ] F}
    (hJ : ∀ y, J (J y) = -y) (hθ : ∀ u, θ (Complex.I • u) = J (θ u))
    (hi : (clockOperator (timeGreen (intervalInverse α β)) (onPage α β b - μ • 1)
      (θ ∘L (changeInterval α β 0 1).compLpL 2 volume)).IsInvertible)
    (hi' : (greenOperator (timeGreen (intervalInverse α β)) (onPage α β b' - μ • 1)).IsInvertible)
    (h : ∀ f g, greenOperator (timeGreen (intervalInverse α β)) (onPage α β b' - μ • 1) f =
      fibreMul volume 2 (.const ℝ (speedTerm α β φ')) g → θ (fibreMul volume 2 m
        ((changeInterval α β 0 1).compLpL 2 volume (timeGreen (intervalInverse α β) f))) = 0) :
    let U := constTurn (phaseTurn (d := d) (α := α) (β := β) (fun _ => 1) φ)
    BecomesLinearBeside (timeGreen (intervalInverse α β))
      (fibreMul volume 2 ((1 / 2 : ℝ) • (U.1 - U⁻¹.1)))
      (fibreMul volume 2 ((1 / 2 : ℝ) • (U.1 + U⁻¹.1)))
      (greenOperator (timeGreen (intervalInverse α β)) (onPage α β b' - μ • 1))
      (greenOperator (timeGreen (intervalInverse α β)) (onPage α β b - μ • 1))
      (θ ∘L (changeInterval α β 0 1).compLpL 2 volume) J := by
  intro U
  have hU (b : ℝ →ᵇ IntervalFunctions d 0 1 →L[ℝ] IntervalFunctions d 0 1)
      (hb : ∀ t x, b t (Complex.I • x) = Complex.I • b t x) :
      onPage α β b * U.1 = U.1 * onPage α β b := onPage_mul_phaseTurn hI hφ1 hb
  have hw (x : IntervalFunctions d α β) := speedTerm_phaseTurn (φ := φ) (φ' := φ') x
  refine (isTurn_phase hαβ hφ hα hβ).becomesLinearBeside
    (isInverse_timeGreen (isSymmetric_intervalInverse hαβ subset_rfl)
      (injective_intervalInverse hαβ)).injective ?_ ?_ ?_ ?_ hm ?_ ?_ ?_ hJ ?_ hi ?_ ?_
  · exact BoundedContinuousFunction.ext fun _ => ContinuousLinearMap.ext hw
  · rw [sub_mul, mul_sub, hU b hb, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  · rw [sub_mul, mul_sub, hU b' hb', smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  · rw [sub_sub_sub_cancel_right, ← onPage_sub]
    exact onPage_mul_add hI hφ1 _
  · exact onPage_add_mul hI hk μ
  · exact (onPage_mul_speedTerm hI hφ2 _).1
  · exact (onPage_mul_speedTerm hI hφ2 _).2
  · exact fun u => (congrArg θ (compLpL_phaseTurn hI hφ1 u)).trans (hθ _)
  · exact fun z _ => isInvertible_add_smul hαβ hI hφ hα hβ hφ1 hb' hi' z
  · exact fun f g hf => (congrArg θ (compLpL_onPage hI m _)).trans (h f g hf)

/-- Fields which vanish off the page. -/
private theorem stripTerm_eq_onPage (hI : Icc (0 : ℝ) 1 ⊆ Icc α β)
    {K : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d)}
    (hK : ∀ s ∉ Icc (0 : ℝ) 1, ∀ t, K (s, t) = 0) :
    sliceTerm α β K = onPage α β (sliceTerm 0 1 K) := by
  refine BoundedContinuousFunction.ext fun t => ContinuousLinearMap.ext fun f => Lp.ext ?_
  rw [onPage_apply]
  have h1 := (ae_restrict_iff' measurableSet_Icc).1
    (coeFn_stripTerm K t (changeInterval α β 0 1 f))
  have h2 := (ae_restrict_iff' measurableSet_Icc).1 (coeFn_changeInterval_restrict hI f)
  filter_upwards [coeFn_stripTerm K t f, coeFn_changeInterval (α := α) (β := β)
    (sliceTerm 0 1 K t (changeInterval α β 0 1 f)), ae_restrict_of_ae h1, ae_restrict_of_ae h2]
    with s h3 h4 h1 h2
  rw [h3, h4]
  by_cases hs : s ∈ Icc (0 : ℝ) 1
  · rw [indicator_of_mem hs, h1 hs, h2 hs]
  · rw [indicator_of_notMem hs, hK s hs, zero_apply]

/-- Fields which are one off the page. -/
private theorem stripTerm_eq_one_add (hI : Icc (0 : ℝ) 1 ⊆ Icc α β)
    {M : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d)}
    (hM : ∀ s ∉ Icc (0 : ℝ) 1, ∀ t, M (s, t) = 1) :
    sliceTerm α β M = 1 + onPage α β (sliceTerm 0 1 M - 1) := by
  have h1 (a b : ℝ) : sliceTerm a b (M - 1) = sliceTerm a b M - 1 := by
    refine BoundedContinuousFunction.ext fun t => ContinuousLinearMap.ext fun f => Lp.ext ?_
    filter_upwards [coeFn_stripTerm (M - 1) t f, Lp.coeFn_sub (sliceTerm a b M t f) f,
      coeFn_stripTerm M t f] with s h1 h2 h3
    refine h1.trans (Eq.trans ?_ h2.symm)
    rw [Pi.sub_apply, h3]
    rfl
  rw [← h1, ← stripTerm_eq_onPage hI fun s hs t => ?_, h1, add_sub_cancel]
  change M (s, t) - 1 = 0
  rw [hM s hs, sub_self]

theorem pageStripTerm_eq (S : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d)) :
    pageStripTerm α β S = onPage α β (sliceTerm 0 1 S) - intervalMass α β • 1 := rfl

/-- **Potentials with a zero** become complex linear beside potentials without. Multiplication by
`M` carries solutions for `A` to solutions for `S`. -/
theorem becomesLinearBeside_pageStripTerm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hαβ : α < β) (hI : Icc (0 : ℝ) 1 ⊆ Icc α β) (hφ : ∀ s, HasDerivAt φ (φ' s) s) (hα : φ α = 0)
    (hβ : φ β = 0) (hφ1 : ∀ s ∈ Icc (0 : ℝ) 1, φ s = Real.pi / 2)
    (hφ2 : ∀ s ∈ Icc (0 : ℝ) 1, φ' s = 0)
    {S A M M₁ M₂ K : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d)}
    (hS : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t x, S (s, t) (Complex.I • x) = Complex.I • S (s, t) x)
    (hA : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t x, A (s, t) (Complex.I • x) = Complex.I • A (s, t) x)
    (h₁ : ∀ s t, HasDerivAt (fun s => M (s, t)) (M₁ (s, t)) s)
    (h₂ : ∀ s t, HasDerivAt (fun t => M (s, t)) (M₂ (s, t)) t)
    (hMI : ∀ p x, M p (Complex.I • x) = Complex.I • M p x)
    (hM : ∀ s ∉ Ioo (0 : ℝ) 1, ∀ t, M (s, t) = 1)
    (hK : ∀ p x, K p x = M₂ p x - Complex.I • M₁ p x)
    (hSA : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t x,
      K (s, t) x + S (s, t) (M (s, t) x) = M (s, t) (A (s, t) x))
    {θ : SquarePaths (IntervalFunctions d 0 1) →L[ℝ] F} {J : F →L[ℝ] F}
    (hJ : ∀ y, J (J y) = -y) (hθ : ∀ u, θ (Complex.I • u) = J (θ u))
    (hi : (clockOperator (timeGreen (intervalInverse α β)) (pageStripTerm α β S)
      (θ ∘L (changeInterval α β 0 1).compLpL 2 volume)).IsInvertible)
    (hi' : (greenOperator (timeGreen (intervalInverse α β)) (pageStripTerm α β A)).IsInvertible)
    (h : ∀ f g, greenOperator (timeGreen (intervalInverse α β)) (pageStripTerm α β A) f =
      fibreMul volume 2 (.const ℝ (speedTerm α β φ')) g → θ (fibreMul volume 2 (sliceTerm 0 1 M)
        ((changeInterval α β 0 1).compLpL 2 volume (timeGreen (intervalInverse α β) f))) = 0) :
    let U := constTurn (phaseTurn (d := d) (α := α) (β := β) (fun _ => 1) φ)
    BecomesLinearBeside (timeGreen (intervalInverse α β))
      (fibreMul volume 2 ((1 / 2 : ℝ) • (U.1 - U⁻¹.1)))
      (fibreMul volume 2 ((1 / 2 : ℝ) • (U.1 + U⁻¹.1)))
      (greenOperator (timeGreen (intervalInverse α β)) (pageStripTerm α β A))
      (greenOperator (timeGreen (intervalInverse α β)) (pageStripTerm α β S))
      (θ ∘L (changeInterval α β 0 1).compLpL 2 volume) J := by
  have hlin {S : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d)}
      (hS : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t x, S (s, t) (Complex.I • x) = Complex.I • S (s, t) x)
      (t : ℝ) (x : IntervalFunctions d 0 1) :
      sliceTerm 0 1 S t (Complex.I • x) = Complex.I • sliceTerm 0 1 S t x := by
    refine Lp.ext ?_
    filter_upwards [coeFn_stripTerm S t (Complex.I • x), Lp.coeFn_smul Complex.I x,
      Lp.coeFn_smul Complex.I (sliceTerm 0 1 S t x), coeFn_stripTerm S t x,
      ae_restrict_mem measurableSet_Icc] with s h1 h2 h3 h4 hs
    rw [h1, h2, h3, Pi.smul_apply, Pi.smul_apply, h4, hS s hs]
  have hM' (s : ℝ) (hs : s ∉ Icc (0 : ℝ) 1) (t : ℝ) : M (s, t) = 1 :=
    hM s (fun h => hs (Ioo_subset_Icc_self h)) t
  have hK' (s : ℝ) (hs : s ∉ Icc (0 : ℝ) 1) (t : ℝ) : K (s, t) = 0 := by
    have e1 : M₁ (s, t) = 0 := (h₁ s t).unique ((hasDerivAt_const s 1).congr_of_eventuallyEq (by
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hs] with s hs using hM' s hs t))
    have e2 : M₂ (s, t) = 0 := (h₂ s t).unique ((hasDerivAt_const t 1).congr_of_eventuallyEq
      (.of_forall fun t => hM' s hs t))
    refine ContinuousLinearMap.ext fun x => ?_
    rw [hK, e1, e2, zero_apply, smul_zero, sub_zero]
  have hα0 : α ∉ Ioo (0 : ℝ) 1 := fun h => by linarith [(hI (left_mem_Icc.2 zero_le_one)).1, h.1]
  have hβ1 : β ∉ Ioo (0 : ℝ) 1 := fun h => by linarith [(hI (right_mem_Icc.2 zero_le_one)).2, h.2]
  refine becomesLinearBeside_onPage hαβ hI hφ hα hβ hφ1 hφ2 (b := sliceTerm 0 1 S)
    (b' := sliceTerm 0 1 A) (m := sliceTerm 0 1 M) (k := sliceTerm 0 1 K) (hlin hS) (hlin hA) ?_
    (stripTerm_add_mul hSA) hJ hθ hi hi' h
  rw [← stripTerm_eq_one_add hI hM', ← stripTerm_eq_onPage hI hK']
  exact commutesUpTo_stripTerm hαβ h₁ h₂ hMI (fun t v hv => (by rw [hM α hα0]; exact hv))
    (fun t v hv => (by rw [hM β hβ1]; exact hv)) hK

end FloerAnalysis.Orientation

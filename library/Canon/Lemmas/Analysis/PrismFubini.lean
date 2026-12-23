/-
The integral over the product of an interval with the simplex of dimension three.
-/
import Canon.Lemmas.Analysis.AffineSimplex
import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Fubini's theorem on the prism `[0, 1] × Δ³`

The prism over the simplex of dimension three is covered by the images of the simplex of
dimension four under four linear maps of determinant `±1`, one for each way to repeat a vertex.
On the prism this gives the integral over the interval first.

## Main definitions and results

* `AffineSimplex.prismMap`: the linear maps of the four simplices of the prism.
* `AffineSimplex.sum_setIntegral_prismMap`: the integrals over the four simplices add up to the
  iterated integral.
-/

open MeasureTheory Set

noncomputable section

namespace AffineSimplex

/-- The matrices of the four simplices of the prism `[0, 1] × Δ³`: the first row gives the point
of the interval. -/
def prismMatrix : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ :=
  ![!![1, 1, 1, 1; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1],
    !![0, 1, 1, 1; 1, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1],
    !![0, 0, 1, 1; 1, 0, 0, 0; 0, 1, 1, 0; 0, 0, 0, 1],
    !![0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 1]]

/-- The linear maps of the four simplices of the prism `[0, 1] × Δ³`, in affine coordinates. -/
def prismMap (j : Fin 4) : (Fin 4 → ℝ) →L[ℝ] Fin 4 → ℝ :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' (prismMatrix j))

theorem prismMap_zero (x : Fin 4 → ℝ) :
    prismMap 0 x = ![x 0 + x 1 + x 2 + x 3, x 1, x 2, x 3] := by
  funext i
  fin_cases i <;>
    simp [prismMap, prismMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

theorem prismMap_one (x : Fin 4 → ℝ) :
    prismMap 1 x = ![x 1 + x 2 + x 3, x 0 + x 1, x 2, x 3] := by
  funext i
  fin_cases i <;>
    simp [prismMap, prismMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

theorem prismMap_two (x : Fin 4 → ℝ) :
    prismMap 2 x = ![x 2 + x 3, x 0, x 1 + x 2, x 3] := by
  funext i
  fin_cases i <;>
    simp [prismMap, prismMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

theorem prismMap_three (x : Fin 4 → ℝ) :
    prismMap 3 x = ![x 3, x 0, x 1, x 2 + x 3] := by
  funext i
  fin_cases i <;>
    simp [prismMap, prismMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- The simplices of the prism have determinants of alternating sign and modulus one. -/
theorem det_prismMap (j : Fin 4) :
    LinearMap.det (prismMap j : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ) = (-1) ^ (j : ℕ) := by
  rw [prismMap, LinearMap.coe_toContinuousLinearMap, LinearMap.det_toLin']
  fin_cases j <;> simp [prismMatrix, Matrix.det_succ_row_zero, Fin.sum_univ_succ,
    Fin.succAbove, pow_succ]

/-- The lower end of the interval over a point in the simplex number `j` of the prism. -/
def prismLower (j : Fin 4) (a : Fin 3 → ℝ) : ℝ :=
  ![a 0 + a 1 + a 2, a 1 + a 2, a 2, 0] j

/-- The upper end of the interval over a point in the simplex number `j` of the prism. -/
def prismUpper (j : Fin 4) (a : Fin 3 → ℝ) : ℝ :=
  ![1, a 0 + a 1 + a 2, a 1 + a 2, a 2] j

/-- The set of the simplex number `j` of the prism. -/
def prismCell (j : Fin 4) : Set (Fin 4 → ℝ) :=
  prismMap j '' {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}

theorem isCompact_prismCell (j : Fin 4) : IsCompact (prismCell j) :=
  (isCompact 4).image (prismMap j).continuous

/-- A point lies in the simplex number `j` of the prism when it is over a point of the simplex
and between the two ends. -/
theorem mem_prismCell_iff (j : Fin 4) (t : ℝ) (a : Fin 3 → ℝ) :
    (Fin.cons t a : Fin 4 → ℝ) ∈ prismCell j ↔
      ((∀ i, 0 ≤ a i) ∧ ∑ i, a i ≤ 1) ∧ t ∈ Icc (prismLower j a) (prismUpper j a) := by
  constructor
  · rintro ⟨x, ⟨hx, hs⟩, h⟩
    have h0 : t = prismMap j x 0 := (congrFun h 0).symm
    have ha : ∀ i : Fin 3, a i = prismMap j x i.succ := fun i => (congrFun h i.succ).symm
    have := hx 0
    have := hx 1
    have := hx 2
    have := hx 3
    rw [Fin.sum_univ_four] at hs
    obtain rfl | rfl | rfl | rfl :=
      (show ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by decide) j
    all_goals
      simp [prismLower, prismUpper, Fin.sum_univ_three, Fin.forall_fin_succ, ha, h0,
        prismMap_zero, prismMap_one, prismMap_two, prismMap_three]
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> first | (constructor <;> linarith) | linarith
  · rintro ⟨⟨ha, hs⟩, hl, hu⟩
    have := ha 0
    have := ha 1
    have := ha 2
    rw [Fin.sum_univ_three] at hs
    fin_cases j <;> simp [prismLower, prismUpper] at hl hu
    · refine ⟨![t - (a 0 + a 1 + a 2), a 0, a 1, a 2], ⟨fun i => ?_, ?_⟩, ?_⟩
      · fin_cases i <;> simp <;> linarith
      · simp [Fin.sum_univ_four]; linarith
      · funext i
        fin_cases i <;> simp [prismMap_zero] <;> first | ring | rfl
    · refine ⟨![a 0 + a 1 + a 2 - t, t - (a 1 + a 2), a 1, a 2], ⟨fun i => ?_, ?_⟩, ?_⟩
      · fin_cases i <;> simp <;> linarith
      · simp [Fin.sum_univ_four]; linarith
      · funext i
        fin_cases i <;> simp [prismMap_one] <;> first | ring | rfl
    · refine ⟨![a 0, a 1 + a 2 - t, t - a 2, a 2], ⟨fun i => ?_, ?_⟩, ?_⟩
      · fin_cases i <;> simp <;> linarith
      · simp [Fin.sum_univ_four]; linarith
      · funext i
        fin_cases i <;> simp [prismMap_two] <;> first | ring | rfl
    · refine ⟨![a 0, a 1, a 2 - t, t], ⟨fun i => ?_, ?_⟩, ?_⟩
      · fin_cases i <;> simp <;> linarith
      · simp [Fin.sum_univ_four]; linarith
      · funext i
        fin_cases i <;> simp [prismMap_three] <;> first | ring | rfl

theorem prismLower_le_prismUpper (j : Fin 4) {a : Fin 3 → ℝ}
    (ha : (∀ i, 0 ≤ a i) ∧ ∑ i, a i ≤ 1) : prismLower j a ≤ prismUpper j a := by
  obtain ⟨h, hs⟩ := ha
  have := h 0
  have := h 1
  have := h 2
  rw [Fin.sum_univ_three] at hs
  fin_cases j <;> simp [prismLower, prismUpper] <;> linarith

/-- The integral over one simplex of the prism, the interval first. -/
theorem setIntegral_prismCell (j : Fin 4) {G : (Fin 4 → ℝ) → ℝ}
    (hG : ContinuousOn G (prismCell j)) :
    ∫ y in prismCell j, G y =
      ∫ a in {a : Fin 3 → ℝ | (∀ i, 0 ≤ a i) ∧ ∑ i, a i ≤ 1},
        ∫ t in prismLower j a..prismUpper j a, G (Fin.cons t a) := by
  have hS := (isCompact_prismCell j).isClosed.measurableSet
  have hint : Integrable ((prismCell j).indicator G) :=
    (hG.integrableOn_compact (isCompact_prismCell j)).integrable_indicator hS
  have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).symm
  have hint' : Integrable (fun q : ℝ × (Fin 3 → ℝ) =>
      (prismCell j).indicator G ((0 : Fin 4).insertNth q.1 q.2)) (volume.prod volume) :=
    hmp.integrable_comp_of_integrable hint
  have h0 : ∫ y, (prismCell j).indicator G y =
      ∫ q : ℝ × (Fin 3 → ℝ), (prismCell j).indicator G ((0 : Fin 4).insertNth q.1 q.2) :=
    (hmp.integral_comp' (fun y => (prismCell j).indicator G y)).symm
  rw [← integral_indicator hS, h0]
  rw [Measure.volume_eq_prod, integral_prod_symm _ hint',
    ← integral_indicator (isClosed 3).measurableSet]
  refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
  simp only [Fin.insertNth_zero']
  by_cases ha : (∀ i, 0 ≤ a i) ∧ ∑ i, a i ≤ 1
  · have e : (fun t => (prismCell j).indicator G (Fin.cons t a)) =
        (Icc (prismLower j a) (prismUpper j a)).indicator fun t => G (Fin.cons t a) := by
      funext t
      by_cases ht : t ∈ Icc (prismLower j a) (prismUpper j a)
      · rw [indicator_of_mem ht, indicator_of_mem ((mem_prismCell_iff j t a).2 ⟨ha, ht⟩)]
      · rw [indicator_of_notMem ht,
          indicator_of_notMem fun h => ht ((mem_prismCell_iff j t a).1 h).2]
    rw [indicator_of_mem (show a ∈ {a : Fin 3 → ℝ | (∀ i, 0 ≤ a i) ∧ ∑ i, a i ≤ 1} from ha), e,
      integral_indicator measurableSet_Icc,
      intervalIntegral.integral_of_le (prismLower_le_prismUpper j ha),
      integral_Icc_eq_integral_Ioc]
  · rw [indicator_of_notMem
      (show a ∉ {a : Fin 3 → ℝ | (∀ i, 0 ≤ a i) ∧ ∑ i, a i ≤ 1} from ha)]
    refine (integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)).trans (integral_zero _ _)
    exact indicator_of_notMem (fun h => ha ((mem_prismCell_iff j t a).1 h).1) _

/-- A point over the simplex with first coordinate in the unit interval lies in one of the
simplices of the prism when the first coordinate lies between its two ends. -/
theorem cons_mem_prismCell {j : Fin 4} {t : ℝ} {a : Fin 3 → ℝ}
    (ha : (∀ i, 0 ≤ a i) ∧ ∑ i, a i ≤ 1) (ht : t ∈ Icc (prismLower j a) (prismUpper j a)) :
    (Fin.cons t a : Fin 4 → ℝ) ∈ prismCell j :=
  (mem_prismCell_iff j t a).2 ⟨ha, ht⟩

/-- **Fubini's theorem on the prism**: the integrals over the four simplices add up to the
integral over the interval followed by the integral over the simplex of dimension three. -/
theorem sum_setIntegral_prismMap {G : (Fin 4 → ℝ) → ℝ} {V : Set (Fin 4 → ℝ)}
    (hsub : ∀ j, prismCell j ⊆ V) (hG : ContinuousOn G V) :
    ∑ j : Fin 4, ∫ x in {x : Fin 4 → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}, G (prismMap j x) =
      ∫ a in {a : Fin 3 → ℝ | (∀ i, 0 ≤ a i) ∧ ∑ i, a i ≤ 1},
        ∫ t in (0 : ℝ)..1, G (Fin.cons t a) := by
  have hinj : ∀ j, Function.Injective (prismMap j) := fun j =>
    (LinearMap.isUnit_iff_isUnit_det _).2 (by
      rw [det_prismMap]; exact (isUnit_neg_one).pow _) |> fun h =>
        ((Module.End.isUnit_iff _).1 h).1
  have hcell : ∀ j : Fin 4,
      ∫ x in {x : Fin 4 → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}, G (prismMap j x) =
        ∫ a in {a : Fin 3 → ℝ | (∀ i, 0 ≤ a i) ∧ ∑ i, a i ≤ 1},
          ∫ t in prismLower j a..prismUpper j a, G (Fin.cons t a) := by
    intro j
    rw [← setIntegral_prismCell j (hG.mono (hsub j))]
    have h := integral_image_eq_integral_abs_det_fderiv_smul volume (isClosed 4).measurableSet
      (fun x _ => (prismMap j).hasFDerivAt.hasFDerivWithinAt) (hinj j).injOn G
    simp only [ContinuousLinearMap.det, det_prismMap, abs_pow, abs_neg, abs_one, one_pow,
      one_smul] at h
    exact h.symm
  have hcont : ∀ j : Fin 4, ∀ a : Fin 3 → ℝ, (∀ i, 0 ≤ a i) ∧ ∑ i, a i ≤ 1 →
      IntervalIntegrable (fun t => G (Fin.cons t a)) volume (prismLower j a) (prismUpper j a) := by
    intro j a ha
    refine (ContinuousOn.intervalIntegrable ?_)
    rw [uIcc_of_le (prismLower_le_prismUpper j ha)]
    exact (hG.mono (hsub j)).comp (Continuous.finCons (A := fun _ : Fin 4 => ℝ)
      (f := fun t : ℝ => t) (g := fun _ => a)
      continuous_id continuous_const).continuousOn
      fun t ht => cons_mem_prismCell ha ht
  have hint : ∀ j : Fin 4, IntegrableOn
      (fun a => ∫ t in prismLower j a..prismUpper j a, G (Fin.cons t a))
      {a : Fin 3 → ℝ | (∀ i, 0 ≤ a i) ∧ ∑ i, a i ≤ 1} := by
    intro j
    have hS := (isCompact_prismCell j).isClosed.measurableSet
    have hint : Integrable ((prismCell j).indicator G) :=
      ((hG.mono (hsub j)).integrableOn_compact (isCompact_prismCell j)).integrable_indicator hS
    have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).symm
    have hint' : Integrable (fun q : ℝ × (Fin 3 → ℝ) =>
        (prismCell j).indicator G ((0 : Fin 4).insertNth q.1 q.2)) (volume.prod volume) :=
      hmp.integrable_comp_of_integrable hint
    refine (hint'.integral_prod_right.integrableOn).congr_fun (fun a ha => ?_)
      (isClosed 3).measurableSet
    simp only [Fin.insertNth_zero']
    have e : (fun t => (prismCell j).indicator G (Fin.cons t a)) =
        (Icc (prismLower j a) (prismUpper j a)).indicator fun t => G (Fin.cons t a) := by
      funext t
      by_cases ht : t ∈ Icc (prismLower j a) (prismUpper j a)
      · rw [indicator_of_mem ht, indicator_of_mem ((mem_prismCell_iff j t a).2 ⟨ha, ht⟩)]
      · rw [indicator_of_notMem ht,
          indicator_of_notMem fun h => ht ((mem_prismCell_iff j t a).1 h).2]
    rw [e, integral_indicator measurableSet_Icc,
      intervalIntegral.integral_of_le (prismLower_le_prismUpper j ha),
      integral_Icc_eq_integral_Ioc]
  simp only [hcell]
  rw [← integral_finsetSum _ fun j _ => hint j]
  refine setIntegral_congr_fun (isClosed 3).measurableSet fun a ha => ?_
  simp only [Fin.sum_univ_four]
  have h3 := hcont 3 a ha
  have h2 := hcont 2 a ha
  have h1 := hcont 1 a ha
  have h0 := hcont 0 a ha
  simp only [prismLower, prismUpper, Matrix.cons_val] at h0 h1 h2 h3 ⊢
  rw [← intervalIntegral.integral_add_adjacent_intervals (h3.trans (h2.trans h1)) h0,
    ← intervalIntegral.integral_add_adjacent_intervals (h3.trans h2) h1,
    ← intervalIntegral.integral_add_adjacent_intervals h3 h2]
  ring

end AffineSimplex

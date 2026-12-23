/-
The boundary of the middle square as a loop.
-/
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FunProp
import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

/-!
# The loop around the middle square

The boundary of the horizontal middle square of the unit cube is run through by a loop of period
four that is affine on unit intervals; it starts on the side where the middle coordinate is one,
with increasing first coordinate, and so runs clockwise seen from above. It is given on `[0, 5]`,
which holds a period from every point of the first side.

## Main results

* `DefectTQFT.squareLoop_eq_lineMap`: the loop is affine between integers.
* `DefectTQFT.image_squareLoop`: one period is the boundary of the square.
* `DefectTQFT.squareLoop_injOn`.
* `DefectTQFT.sub_eq_smul_of_affine`: the direction of a straight segment of the loop.
-/

open Set

noncomputable section

namespace DefectTQFT

/-- The loop around the middle square. -/
def squareLoop (s : ℝ) : Fin 3 → ℝ :=
  ![max 0 (max (s - 4) (min 1 (min s (3 - s)))), max 0 (min 1 (max (2 - s) (s - 3))), 1 / 2]

/-- The five sides. -/
theorem squareLoop_side {s : ℝ} {b : ℕ} (hb : b < 5) (h : (b : ℝ) ≤ s) (h' : s ≤ b + 1) :
    squareLoop s = match b with
      | 0 => ![s, 1, 1 / 2]
      | 1 => ![1, 2 - s, 1 / 2]
      | 2 => ![3 - s, 0, 1 / 2]
      | 3 => ![0, s - 3, 1 / 2]
      | _ => ![s - 4, 1, 1 / 2] := by
  funext j
  interval_cases b <;> norm_num at h h' <;> fin_cases j <;>
    simp only [squareLoop, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] <;>
    grind

/-- Between integers the loop is affine. -/
theorem squareLoop_eq_lineMap {s : ℝ} {b : ℕ} (hb : b < 5) (h : (b : ℝ) ≤ s) (h' : s ≤ b + 1) :
    squareLoop s = AffineMap.lineMap (squareLoop b) (squareLoop (b + 1)) (s - b) := by
  rw [squareLoop_side hb h h', squareLoop_side hb le_rfl (by linarith),
    squareLoop_side hb (by linarith) le_rfl]
  funext j
  interval_cases b <;> fin_cases j <;> simp [AffineMap.lineMap_apply_module] <;> ring

/-- The sides have length one. -/
theorem sum_side_mul_side {b : ℕ} (hb : b < 5) :
    ∑ j, (squareLoop (b + 1) j - squareLoop b j) * (squareLoop (b + 1) j - squareLoop b j) = 1 := by
  rw [squareLoop_side hb le_rfl (by linarith), squareLoop_side hb (by linarith) le_rfl]
  rw [Fin.sum_univ_three]
  interval_cases b <;> simp

/-- The parameter of a point of a side as an affine function of it. -/
def squareParam (b : ℕ) : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ :=
  AffineMap.const ℝ _ ((b : ℝ) - ∑ j, squareLoop b j * (squareLoop (b + 1) j - squareLoop b j)) +
    (∑ j, (squareLoop (b + 1) j - squareLoop b j) •
      (LinearMap.proj j : (Fin 3 → ℝ) →ₗ[ℝ] ℝ)).toAffineMap

theorem squareParam_squareLoop {s : ℝ} {b : ℕ} (hb : b < 5) (h : (b : ℝ) ≤ s) (h' : s ≤ b + 1) :
    squareParam b (squareLoop s) = s := by
  have h1 := sum_side_mul_side hb
  have h2 := fun j => congrFun (squareLoop_eq_lineMap hb h h') j
  simp only [AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h2
  simp only [Fin.sum_univ_three] at h1
  simp only [squareParam, Fin.sum_univ_three, AffineMap.coe_add, AffineMap.const_apply,
    Pi.add_apply, LinearMap.coe_toAffineMap, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.proj_apply, smul_eq_mul, h2]
  linear_combination (s - b) * h1

/-- The parameter of a point is the integer below it or an interval above it. -/
theorem exists_nat_le {s : ℝ} (h : 0 ≤ s) (h' : s < 5) :
    ∃ b : ℕ, b < 5 ∧ (b : ℝ) ≤ s ∧ s < b + 1 := by
  rcases lt_or_ge s 1 with h1 | h1
  · exact ⟨0, by norm_num, by simpa using h, by simpa using h1⟩
  rcases lt_or_ge s 2 with h2 | h2
  · exact ⟨1, by norm_num, by simpa using h1, by norm_num; linarith⟩
  rcases lt_or_ge s 3 with h3 | h3
  · exact ⟨2, by norm_num, by simpa using h2, by norm_num; linarith⟩
  rcases lt_or_ge s 4 with h4 | h4
  · exact ⟨3, by norm_num, by simpa using h3, by norm_num; linarith⟩
  · exact ⟨4, by norm_num, by simpa using h4, by norm_num; linarith⟩

theorem squareLoop_add_four {s : ℝ} (h : 0 ≤ s) (h' : s ≤ 1) :
    squareLoop (s + 4) = squareLoop s := by
  rw [squareLoop_side (b := 4) (by norm_num) (by norm_num; linarith) (by norm_num; linarith),
    squareLoop_side (b := 0) (by norm_num) (by simpa using h) (by simpa using h')]
  simp

theorem continuous_squareLoop : Continuous squareLoop := by
  unfold squareLoop
  fun_prop

/-- The loop meets every point once in a period. -/
theorem squareLoop_injOn {c : ℝ} (hc : 0 ≤ c) (hc' : c < 1) :
    InjOn squareLoop (Ico c (c + 4)) := by
  intro s hs s' hs' h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  obtain ⟨b, hb, hbs, hbs'⟩ := exists_nat_le (hc.trans hs.1) (by linarith [hs.2])
  obtain ⟨b', hb', hbt, hbt'⟩ := exists_nat_le (hc.trans hs'.1) (by linarith [hs'.2])
  rw [squareLoop_side hb hbs hbs'.le, squareLoop_side hb' hbt hbt'.le] at h0 h1
  have := hs.1
  have := hs.2
  have := hs'.1
  have := hs'.2
  interval_cases b <;> interval_cases b' <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1 <;>
    norm_num at hbs hbs' hbt hbt' <;> linarith

/-- One period is the boundary of the middle square. -/
theorem image_squareLoop {c : ℝ} (hc : 0 ≤ c) (hc' : c < 1) :
    squareLoop '' Ico c (c + 4) = {q | q 2 = 1 / 2 ∧ (∀ i, q i ∈ Icc 0 1) ∧
      (q 0 = 0 ∨ q 0 = 1 ∨ q 1 = 0 ∨ q 1 = 1)} := by
  ext q
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨b, hb, hbs, hbs'⟩ := exists_nat_le (hc.trans hs.1) (by linarith [hs.2])
    rw [Set.mem_ofPred_eq, squareLoop_side hb hbs hbs'.le]
    interval_cases b <;> norm_num at hbs hbs' <;>
      refine ⟨by simp, fun i => ?_, by simp⟩ <;> fin_cases i <;>
      simp only [Set.mem_Icc] <;> refine ⟨?_, ?_⟩ <;> norm_num <;> linarith
  · rintro ⟨h2, hI, hside⟩
    obtain ⟨h00, h01⟩ := hI 0
    obtain ⟨h10, h11⟩ := hI 1
    have mk : ∀ (b : ℕ) (s : ℝ), b < 5 → (b : ℝ) ≤ s → s ≤ b + 1 → s ∈ Ico c (c + 4) →
        squareLoop s = q → q ∈ squareLoop '' Ico c (c + 4) := fun b s _ _ _ hs hq => ⟨s, hs, hq⟩
    have e : ∀ a b : ℝ, q 0 = a → q 1 = b → (![a, b, 1 / 2] : Fin 3 → ℝ) = q := fun a b ha hb => by
      funext i
      fin_cases i <;> simp [ha, hb, h2]
    by_cases hy1 : q 1 = 1
    · rcases lt_or_ge (q 0) c with hx | hx
      · refine mk 4 (q 0 + 4) (by norm_num) (by norm_num; linarith) (by norm_num; linarith)
          ⟨by linarith, by linarith⟩ ?_
        rw [squareLoop_side (b := 4) (by norm_num) (by norm_num; linarith) (by norm_num; linarith)]
        exact e _ _ (by ring) hy1
      · refine mk 0 (q 0) (by norm_num) (by simpa using h00) (by simpa using h01)
          ⟨hx, by linarith⟩ ?_
        rw [squareLoop_side (b := 0) (by norm_num) (by simpa using h00) (by simpa using h01)]
        exact e _ _ rfl hy1
    have h11' : q 1 < 1 := lt_of_le_of_ne h11 hy1
    by_cases hx1 : q 0 = 1
    · refine mk 1 (2 - q 1) (by norm_num) (by norm_num; linarith) (by norm_num; linarith)
        ⟨by linarith, by linarith⟩ ?_
      rw [squareLoop_side (b := 1) (by norm_num) (by norm_num; linarith) (by norm_num; linarith)]
      exact e _ _ hx1 (by ring)
    by_cases hy0 : q 1 = 0
    · refine mk 2 (3 - q 0) (by norm_num) (by norm_num; linarith) (by norm_num; linarith)
        ⟨by linarith, by linarith⟩ ?_
      rw [squareLoop_side (b := 2) (by norm_num) (by norm_num; linarith) (by norm_num; linarith)]
      exact e _ _ (by ring) hy0
    have hx0 : q 0 = 0 := by tauto
    refine mk 3 (3 + q 1) (by norm_num) (by norm_num; linarith) (by norm_num; linarith)
      ⟨by linarith, by linarith⟩ ?_
    rw [squareLoop_side (b := 3) (by norm_num) (by norm_num; linarith) (by norm_num; linarith)]
    exact e _ _ hx0 (by ring)

/-- On a segment on which the loop is affine, the direction is that of the side which starts
at or before its middle. -/
theorem sub_eq_smul_of_affine {s₀ s₁ : ℝ} (hne : s₀ ≠ s₁)
    (haff : ∀ t ∈ Icc (0 : ℝ) 1, squareLoop ((1 - t) * s₀ + t * s₁) =
      AffineMap.lineMap (squareLoop s₀) (squareLoop s₁) t) {b : ℕ} (hb : b < 5)
    (hbm : (b : ℝ) ≤ (s₀ + s₁) / 2) (hbm' : (s₀ + s₁) / 2 < b + 1) :
    squareLoop s₁ - squareLoop s₀ = (s₁ - s₀) • (squareLoop (b + 1) - squareLoop b) := by
  have hd : 0 < |s₁ - s₀| := abs_pos.2 (sub_ne_zero.2 hne.symm)
  set δ := min ((b : ℝ) + 1 - (s₀ + s₁) / 2) (|s₁ - s₀| / 2) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by linarith)
  have hδ1 : δ ≤ |s₁ - s₀| / 2 := min_le_right _ _
  have hη : |δ / (s₁ - s₀)| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hδ0, div_le_iff₀ hd]
    linarith
  obtain ⟨hη0, hη1⟩ := abs_le.1 hη
  have e0 := haff (1 / 2) ⟨by norm_num, by norm_num⟩
  have e1 := haff (1 / 2 + δ / (s₁ - s₀)) ⟨by linarith, by linarith⟩
  rw [show (1 - 1 / 2 : ℝ) * s₀ + 1 / 2 * s₁ = (s₀ + s₁) / 2 by ring,
    squareLoop_eq_lineMap hb hbm hbm'.le] at e0
  have hs : (1 - (1 / 2 + δ / (s₁ - s₀))) * s₀ + (1 / 2 + δ / (s₁ - s₀)) * s₁ =
      (s₀ + s₁) / 2 + δ := by
    have : s₁ - s₀ ≠ 0 := sub_ne_zero.2 hne.symm
    field_simp
    ring
  rw [hs, squareLoop_eq_lineMap hb (by linarith)
    (by linarith [min_le_left ((b : ℝ) + 1 - (s₀ + s₁) / 2) (|s₁ - s₀| / 2)])] at e1
  funext j
  have e0j := congrFun e0 j
  have e1j := congrFun e1 j
  simp only [AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
    smul_eq_mul] at e0j e1j ⊢
  have hη2 : δ / (s₁ - s₀) * (s₁ - s₀) = δ := div_mul_cancel₀ _ (sub_ne_zero.2 hne.symm)
  refine mul_left_cancel₀ hδ0.ne' ?_
  linear_combination (s₁ - s₀) * e0j - (s₁ - s₀) * e1j -
    (squareLoop s₁ j - squareLoop s₀ j) * hη2

end DefectTQFT

end

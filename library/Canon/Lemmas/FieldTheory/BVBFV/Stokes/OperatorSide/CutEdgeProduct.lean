/-
The algebra of a propagator cut into two residual fields.
-/
import Canon.FieldTheory.BVBFV.GaugeFixing
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.DataSign

/-!
# Two neighbouring factors as one

* `BVBFV.wedgeValue_merge`: two neighbouring factors multiplied to one.
* `BVBFV.wedgeValue_sum`: additivity over a finite sum in one factor.
* `BVBFV.dataSign_raise_none`: a form degree raised where there is no parameter.
* `BVBFV.crossValue_comp`: the kernel of two forms pulled back along two maps.

This file contains lemmas and auxiliary definitions only.
-/

open Manifold

noncomputable section

namespace BVBFV

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Two neighbouring factors may be multiplied first. -/
theorem wedgeValue_merge (pre post : List (HomForm V)) (a b : HomForm V) {Q : ℕ}
    (hQ : a.1 + b.1 = Q) {N : ℕ} (w : Fin N → V) :
    wedgeValue (pre ++ a :: b :: post) w =
      wedgeValue (pre ++ ⟨Q, wedgeForm Q [a, b]⟩ :: post) w := by
  subst hQ
  induction pre generalizing N with
  | nil =>
    have hab : degreeSum [a, b] = a.1 + b.1 := by simp [degreeSum]
    by_cases hN : a.1 + b.1 + degreeSum post = N
    · subst hN
      rw [List.nil_append, List.nil_append,
        wedgeValue_cons_wedgeForm (⟨a.1 + b.1, wedgeForm (a.1 + b.1) [a, b]⟩ : HomForm V) post rfl
          rfl w, ← wedgeForm_append [a, b] post hab rfl, wedgeForm_apply]
      rfl
    · rw [List.nil_append, List.nil_append,
        wedgeValue_of_degreeSum_ne (l := a :: b :: post) (by simpa [degreeSum, add_assoc] using hN),
        wedgeValue_of_degreeSum_ne (by simpa [degreeSum] using hN)]
  | cons c pre ih =>
    simp only [List.cons_append]
    refine (wedgeValue_cons_congr c ?_ (c := 1) (fun M v => by rw [one_mul]; exact ih v) w).trans
      (one_mul _)
    simp [degreeSum_append, degreeSum, add_assoc]

/-- Additivity over a finite sum in one factor. -/
theorem wedgeValue_sum {J : Type*} (s : Finset J) (pre post : List (HomForm V)) {q : ℕ}
    (a : J → V [⋀^Fin q]→L[ℝ] ℝ) {N : ℕ} (w : Fin N → V) :
    wedgeValue (pre ++ ⟨q, ∑ j ∈ s, a j⟩ :: post) w =
      ∑ j ∈ s, wedgeValue (pre ++ ⟨q, a j⟩ :: post) w := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact wedgeValue_eq_zero_of_mem (q := q) (List.mem_append_right _ List.mem_cons_self) w
  | @insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, wedgeValue_add, ih]

/-- A form degree raised where there is no parameter costs the parameters after it. -/
theorem dataSign_raise_none (dim : ℤ) (pre post : List (ℤ × Option (ℤ × ℕ))) (q : ℤ) :
    dataSign dim (pre ++ (q + 1, none) :: post) =
      (degreeTotal (dataItems post)).negOnePow * dataSign dim (pre ++ (q, none) :: post) := by
  induction pre with
  | nil =>
    simp only [List.nil_append, dataSign]
    rw [← mul_assoc, ← Int.negOnePow_add]
    congr 1
    refine (Int.negOnePow_eq_iff _ _).mpr ⟨0, ?_⟩
    simp [degreeTotal, crossParity]
    ring
  | cons d pre ih =>
    simp only [List.cons_append, dataSign, ih, dataItems_append, dataItems_cons]
    rw [mul_left_comm]

/-- The kernel of two forms, pulled back along two maps. -/
theorem crossValue_comp {n p q : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (a : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin p]→L[ℝ] ℝ)
    (b : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin q]→L[ℝ] ℝ)
    (A B : W →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) {N : ℕ} (w : Fin N → W) :
    crossValue a b (A.prod B ∘ w) =
      wedgeValue [HomForm.comp ⟨p, a⟩ A, HomForm.comp ⟨q, b⟩ B] w := by
  rw [crossValue, ← wedgeValue_map_comp]
  rfl

end BVBFV

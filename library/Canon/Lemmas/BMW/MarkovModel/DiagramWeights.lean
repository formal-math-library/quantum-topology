import Canon.Lemmas.BMW.MarkovModel.DiagramGraph
import Canon.Lemmas.BMW.MarkovModel.Dimension

/-!
# Weights on walk graphs of diagrams from shifted rows

If at every diagram the generating function of the weights plus the shift is a fixed function
times the product of the row factors of the shifted rows, the recursion of
`BMW.WalkGraph` holds along every step that moves one shifted row by two, or none.

## Main results

* `BMW.DiagramRule.recursion_of_rowsProd`.
* `BMW.zpow_eq_phase`: the powers of `q = exp (π i / l)` as phases.
-/

open Filter Topology Finset

namespace BMW

open Residues

/-- The powers of `q = exp (π i / l)` are phases. -/
theorem zpow_eq_phase {l : ℕ} {q : ℂˣ}
    (hq : (q : ℂ) = Complex.exp ((Real.pi / l : ℝ) * Complex.I)) (c : ℤ) :
    (q : ℂ) ^ c = phase (Real.pi / l) c := by
  rw [zpow_eq_exp hq, phase]

/-- `exp (-2 π i / l)` is `q⁻²`. -/
theorem phase_neg_two {l : ℕ} {q : ℂˣ}
    (hq : (q : ℂ) = Complex.exp ((Real.pi / l : ℝ) * Complex.I)) :
    phase (Real.pi / l) (-2) = ((q : ℂ) ^ 2)⁻¹ := by
  rw [← zpow_natCast, ← zpow_neg, zpow_eq_phase hq]
  norm_num

/-- The sine as a difference of opposite phases. -/
theorem phase_sub_phase_neg (θ x : ℝ) :
    phase θ x - phase θ (-x) = 2 * Complex.I * (Real.sin (θ * x) : ℂ) := by
  rw [phase, phase, Complex.ofReal_sin, Complex.sin]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Adding a box keeps a diagram a diagram when the rows above are longer. -/
theorem antitone_addBox {N : ℕ} {f : Fin N → ℕ} (hf : Antitone f) {i : Fin N}
    (h : ∀ u, u < i → f i < f u) : Antitone (addBox f i) := by
  intro u v huv
  rcases eq_or_ne v i with rfl | hv
  · rcases eq_or_ne u v with rfl | hu
    · exact le_rfl
    · rw [addBox_same, addBox_of_ne f hu]
      exact h u (lt_of_le_of_ne huv hu)
  · rw [addBox_of_ne f hv]
    rcases eq_or_ne u i with rfl | hu
    · rw [addBox_same]
      exact (hf huv).trans (Nat.le_succ _)
    · rw [addBox_of_ne f hu]
      exact hf huv

/-- Removing a box keeps a diagram a diagram when the rows below are shorter. -/
theorem antitone_removeBox {N : ℕ} {f : Fin N → ℕ} (hf : Antitone f) {i : Fin N}
    (h : ∀ v, i < v → f v < f i) : Antitone (DiagramRule.removeBox f i) := by
  intro u v huv
  unfold DiagramRule.removeBox
  rcases eq_or_ne u i with rfl | hu
  · rcases eq_or_ne v u with rfl | hv
    · exact le_rfl
    · rw [Function.update_self, Function.update_of_ne hv]
      have := h v (lt_of_le_of_ne huv hv.symm)
      omega
  · rw [Function.update_of_ne hu]
    rcases eq_or_ne v i with rfl | hv
    · rw [Function.update_self]
      exact (Nat.sub_le _ _).trans (hf huv)
    · rw [Function.update_of_ne hv]
      exact hf huv

/-- A diagram other than the empty one has a last row. -/
theorem exists_last_row {N : ℕ} {f : Fin N → ℕ} (h : f ≠ 0) :
    ∃ i, 0 < f i ∧ ∀ j, i < j → f j = 0 := by
  classical
  have hne : (univ.filter fun i => 0 < f i).Nonempty := by
    by_contra hcon
    refine h (funext fun i => ?_)
    by_contra hi
    exact hcon ⟨i, mem_filter.2 ⟨mem_univ i, Nat.pos_of_ne_zero hi⟩⟩
  refine ⟨_, (mem_filter.1 (max'_mem _ hne)).2, fun j hj => ?_⟩
  by_contra hj0
  exact (le_max' _ j (mem_filter.2 ⟨mem_univ j, Nat.pos_of_ne_zero hj0⟩)).not_gt hj

namespace DiagramRule

variable {N l k : ℕ} (R : DiagramRule N l) {r q : ℂˣ} {θ : ℝ} {v : ℂ}

/-- **The recursion of the generating functions** from their product form. -/
theorem recursion_of_rowsProd (hv : (r : ℂ) ^ 2 * v ^ 2 = (q : ℂ) ^ 2)
    (hp : phase θ (-2) = ((q : ℂ) ^ 2)⁻¹) (D : R.Vertex → ℝ) (rows : R.Vertex → Fin k → ℝ)
    (K : ℂ → ℂ)
    (hgen : ∀ a, ∀ᶠ u : ℂ in cofinite,
      BWMAlgebra.loopValue (r : ℂ) q / (‖BWMAlgebra.loopValue (r : ℂ) q‖ * D a) *
          (∑ c ∈ R.nbr a, (D c : ℂ) / (u - R.val r q a c)) + murphyShift r q u =
        K u * rowsProd θ (rows a) (u / v))
    (hstep : ∀ {a b}, b ∈ R.nbr a →
      (rows b = rows a ∧ ∀ᶠ u : ℂ in cofinite, murphyFactor r q (R.val r q a b) u = 1) ∨
        ∃ (i : Fin k) (x z : ℝ), rows b = Function.update (rows a) i z ∧
          (x = rows a i ∧ z = x + 2 ∨ x = -rows a i ∧ z = -(x + 2)) ∧
          R.val r q a b = v * phase θ x)
    {a b : R.Vertex} (hab : b ∈ R.nbr a) : ∀ᶠ u : ℂ in cofinite,
      BWMAlgebra.loopValue (r : ℂ) q / (‖BWMAlgebra.loopValue (r : ℂ) q‖ * D b) *
          (∑ c ∈ R.nbr b, (D c : ℂ) / (u - R.val r q b c)) + murphyShift r q u =
        (BWMAlgebra.loopValue (r : ℂ) q / (‖BWMAlgebra.loopValue (r : ℂ) q‖ * D a) *
            (∑ c ∈ R.nbr a, (D c : ℂ) / (u - R.val r q a c)) + murphyShift r q u) *
          murphyFactor r q (R.val r q a b) u := by
  classical
  have hv0 : v ≠ 0 := fun h0 => pow_ne_zero 2 q.ne_zero (by rw [← hv, h0]; ring)
  rcases hstep hab with ⟨hrows, hone⟩ | ⟨i, x, z, hrows, hxz, hval⟩
  · filter_upwards [hgen a, hgen b, hone] with u h1 h2 h3
    rw [h1, h2, h3, hrows, mul_one]
  · filter_upwards [hgen a, hgen b, eventually_div_ne v hv0
      (({0, 2, -2} : Finset ℝ).image (fun e => phase θ (x + e)) ∪
        ({0, 2, -2} : Finset ℝ).image fun e => phase θ (-x + e))] with u h1 h2 hu
    rw [h1, h2, hrows, rowsProd_update r q hv hp (rows a) i hxz fun e he =>
      ⟨hu _ (mem_union_left _ (mem_image_of_mem (fun e => phase θ (x + e)) he)),
        hu _ (mem_union_right _ (mem_image_of_mem (fun e => phase θ (-x + e)) he))⟩, hval,
      mul_div_cancel₀ u hv0, mul_assoc]

end DiagramRule

end BMW

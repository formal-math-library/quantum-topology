import Canon.Lemmas.CobordismLow.CircleLiftGlue

/-!
# Lifts along columns

A circle-valued map on a product with the line that is `1` outside a bounded interval of the line
has a real lift that starts at zero in each column. Its value at the top of a column is the lift
change along the column; where the column is constant the lift vanishes.
-/

open Set Function Topology unitInterval

noncomputable section

namespace CobordismLow

variable {X : Type*} [TopologicalSpace X]

/-- A map on `ℝ × X` that is `1` for parameters outside `(a, b)` has a continuous lift which is
zero below `a`, constant in the parameter above `b` and zero on each column where the map is
constant. -/
theorem exists_circleLift_column (θ : C(ℝ × X, Circle)) {a b : ℝ} (hab : a < b)
    (hθ : ∀ s x, s ∉ Ioo a b → θ (s, x) = 1) :
    ∃ φ : C(ℝ × X, ℝ), (∀ p, Circle.exp (φ p) = θ p) ∧ (∀ s x, s ≤ a → φ (s, x) = 0) ∧
      (∀ s x, b ≤ s → φ (s, x) = φ (b, x)) ∧
        ∀ x, (∀ s, θ (s, x) = 1) → ∀ s, φ (s, x) = 0 := by
  let G : C(I × X, Circle) := ⟨fun p ↦ θ (a + (b - a) * p.1, p.2), by fun_prop⟩
  have hz : ∀ x, G (0, x) = Circle.exp ((ContinuousMap.const X (0 : ℝ)) x) := fun x ↦ by
    simp [G, hθ a x (by simp)]
  let Q := Circle.isCoveringMap_exp.liftHomotopy G (ContinuousMap.const X (0 : ℝ)) hz
  have hQ : ∀ p, Circle.exp (Q p) = G p :=
    congr_fun (Circle.isCoveringMap_exp.liftHomotopy_lifts G _ hz)
  have hQ0 : ∀ x, Q (0, x) = 0 := fun x ↦
    Circle.isCoveringMap_exp.liftHomotopy_zero G _ hz x
  let j : ℝ → I := fun s ↦ projIcc 0 1 zero_le_one ((s - a) / (b - a))
  have hj : Continuous j := continuous_projIcc.comp (by fun_prop)
  have hlo : ∀ s, s ≤ a → j s = 0 := fun s hs ↦
    projIcc_of_le_left _ (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have hhi : ∀ s, b ≤ s → j s = 1 := fun s hs ↦
    projIcc_of_right_le _ ((one_le_div (by linarith)).2 (by linarith))
  let φ : C(ℝ × X, ℝ) := ⟨fun p ↦ Q (j p.1, p.2), by fun_prop⟩
  have hexp : ∀ p, Circle.exp (φ p) = θ p := by
    rintro ⟨s, x⟩
    change Circle.exp (Q (j s, x)) = _
    rw [hQ]
    rcases le_or_gt s a with hs | hs
    · rw [hlo s hs, hθ s x fun h ↦ not_lt.2 hs h.1]
      simp [G, hθ a x (by simp)]
    rcases le_or_gt b s with hs' | hs'
    · rw [hhi s hs', hθ s x fun h ↦ not_lt.2 hs' h.2]
      simp [G, hθ b x (by simp)]
    · have hm : ((s - a) / (b - a)) ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
      have : (b - a) * ((s - a) / (b - a)) = s - a := mul_div_cancel₀ _ (by linarith)
      simp [G, j, projIcc_of_mem _ hm, this]
  refine ⟨φ, hexp, fun s x hs ↦ ?_, fun s x hs ↦ ?_, fun x hx s ↦ ?_⟩
  · change Q (j s, x) = 0
    rw [hlo s hs, hQ0]
  · change Q (j s, x) = Q (j b, x)
    rw [hhi s hs, hhi b le_rfl]
  · have h0 : φ (a, x) = 0 := by
      change Q (j a, x) = 0
      rw [hlo a le_rfl, hQ0]
    exact circleLift_eqOn (φ := fun s ↦ φ (s, x)) (φ' := fun _ ↦ 0) isPreconnected_univ
      (Continuous.continuousOn (by fun_prop)) continuousOn_const
      (fun s _ ↦ by rw [hexp, hx, Circle.exp_zero]) (mem_univ a) h0 (mem_univ s)

end CobordismLow

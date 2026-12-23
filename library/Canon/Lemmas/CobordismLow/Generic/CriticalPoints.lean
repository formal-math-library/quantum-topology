import Canon.Lemmas.CobordismLow.Generic.JetTaylor

/-!
# Critical points and minors of jets

A point is critical exactly when both partial derivatives vanish there, and in a family whose
mixed derivatives are continuous the minors of the jets are continuous.

## Main results

* `CobordismLow.fderiv_eq_zero_iff_planePartial`: critical points by partial derivatives.
* `CobordismLow.continuous_jetMinor_jetAt`: continuity of the minors.
-/

open Filter Topology
open scoped ContDiff Nat

noncomputable section

namespace CobordismLow

variable {P : Type*} [TopologicalSpace P]

/-- A linear form on the plane vanishes exactly when it vanishes on the unit vectors. -/
theorem fderiv_eq_zero_iff_planePartial (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    fderiv ℝ f x = 0 ↔ ∀ b, planePartial b f x = 0 := by
  refine ⟨fun h b => by simp [planePartial, h], fun h => norm_le_zero_iff.1 ?_⟩
  refine (norm_le_planeVector _).trans (le_of_eq ?_)
  have h1 := h false
  have h2 := h true
  simp only [planePartial] at h1 h2
  simp [h1, h2]

/-- The minors of the jets depend continuously on the mixed derivatives. -/
theorem continuous_jetMinor_jetAt {f : P → ℝ × ℝ → ℝ}
    (hf : ∀ i j, Continuous fun q : P × (ℝ × ℝ) => mixedPartial i j (f q.1) q.2) (K : ℕ)
    (s : Fin (finiteRank K) → Bool × JetIndex K) :
    Continuous fun q : P × (ℝ × ℝ) => jetMinor K (jetAt (f q.1) q.2) s := by
  have hjet : ∀ e, Continuous fun q : P × (ℝ × ℝ) => jetAt (f q.1) q.2 e := fun e =>
    (hf e.1 e.2).div_const _
  have hcol : ∀ a, Continuous fun q : P × (ℝ × ℝ) => jetColumn K (jetAt (f q.1) q.2) a := by
    intro a
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun β => ?_)
    split_ifs
    · cases a.1 <;> simp only [gradCoeff] <;> exact continuous_const.mul (hjet _)
    · exact continuous_const
  exact Continuous.matrix_det (continuous_matrix fun i j => (hcol _).inner (hcol _))

end CobordismLow

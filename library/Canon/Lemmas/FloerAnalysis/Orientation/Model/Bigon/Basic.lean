/-
The exponential `e^{-π w / 2}`.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Model.Coefficients
import Canon.Lemmas.FloerAnalysis.Orientation.Model.EndDecay
import Canon.Lemmas.FloerAnalysis.Orientation.Model.ScalarOperator

/-!
# The exponential `e^{-π w / 2}`

## Main results

* `FloerAnalysis.Orientation.halfExp`: the exponential `e^{-π w / 2}`.
* `FloerAnalysis.Orientation.bigonVelocity`: the velocity of translation in the frame.
-/

open Set Filter HeegaardFloer
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FloerAnalysis.Orientation

/-- The exponential `e^{-π w / 2}`. -/
def halfExp (w : ℂ) : ℂ := Complex.exp (-(π / 2) * w)

/-- The velocity of translation in the frame: `1 / cosh (π t / 2)`. -/
def bigonVelocity : ℝ × ℝ → Fin 1 → ℂ :=
  toSection fun p => (((Real.cosh (π / 2 * p.2))⁻¹ : ℝ) : ℂ)

theorem bigonVelocity_mem : bigonVelocity ∈ stripSections 1 := by
  have hc : ContDiff ℝ ∞ fun p : ℝ × ℝ => single (((Real.cosh (π / 2 * p.2))⁻¹ : ℝ) : ℂ) :=
    single.contDiff.comp (Complex.ofRealCLM.contDiff.comp
      ((Real.contDiff_cosh.comp (contDiff_const.mul contDiff_snd)).inv
        fun p => (Real.cosh_pos _).ne'))
  have hv : ∀ p ∈ HeegaardFloer.strip,
      bigonVelocity p = single (((Real.cosh (π / 2 * p.2))⁻¹ : ℝ) : ℂ) := fun p hp => by
    simp [bigonVelocity, toSection, hp]
  refine ⟨mem_stripTargets_of_ends (fun p hp => by simp [bigonVelocity, toSection, hp])
    (hc.contDiffOn.congr hv) fun σ => ?_, fun t => ⟨fun k => ?_, fun k => ?_⟩⟩
  · refine convergesAtEnd_of_eq_comp Real.pi_div_two_pos isOpen_univ (subset_univ _)
      (G := fun q : ℝ × ℝ => single ((2 * q.2 / (1 + q.2 ^ 2) : ℝ) : ℂ))
      (single.contDiff.comp (Complex.ofRealCLM.contDiff.comp
        ((contDiff_const.mul contDiff_snd).div (contDiff_const.add (contDiff_snd.pow 2))
          fun q => by positivity))).contDiffOn (fun p hp => ?_) fun s _ => ?_
    · rw [hv p hp]
      congr 2
      have := Real.exp_pos (π / 2 * p.2)
      rcases Int.units_eq_one_or σ with rfl | rfl <;>
      · simp [expCoords, Real.cosh_eq, Real.exp_neg]
        field_simp
        try ring
    · funext k
      simp
  · rw [hv _ (mem_strip ⟨le_rfl, zero_le_one⟩)]
    exact Complex.ofReal_im _
  · rw [hv _ (mem_strip ⟨zero_le_one, le_rfl⟩)]
    exact Complex.ofReal_im _

end FloerAnalysis.Orientation

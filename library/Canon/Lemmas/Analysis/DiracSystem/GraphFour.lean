/-
The graph norm of an operator of Dirac type in dimension four bounds the norm of `L⁴`.
-/
import Canon.Lemmas.Analysis.DiracBootstrap.Embedding
import Canon.Lemmas.Analysis.DiracSystem.Readings

/-!
# The graph norm controls `L⁴` in dimension four

A reading of a section cut off inside its chart has first derivatives bounded in square mean by
the graph norm of an operator of Dirac type, so in dimension four its fourth powers are bounded
by the fourth power of that norm.

## Main result

* `DiracSystem.Readings.exists_setIntegral_pow_four_le`
-/

open MeasureTheory Set Module
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace DiracSystem.Readings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  {κ : Type*} [Fintype κ] {ι : Type*} [Fintype ι]
  {X : Readings F S κ μ} {T : End ℝ S} {a : κ → ι → E → F →L[ℝ] F} {b : κ → E → F →L[ℝ] F}

/-- In dimension four the fourth powers of a reading on a compact subset of its chart are bounded
by the fourth power of the graph norm of the operator. -/
theorem exists_setIntegral_pow_four_le {v : Basis ι ℝ E} (h : X.IsDirac v T a b)
    (hE : finrank ℝ E = 4) (c : κ) {K : Set E} (hK : IsCompact K) (hKU : K ⊆ X.domain c) :
    ∃ C, 0 ≤ C ∧ ∀ p, ∫ x in K, ‖X.read c p x‖ ^ 4 ∂μ ≤ C * (‖p‖ ^ 2 + ‖T p‖ ^ 2) ^ 2 := by
  obtain ⟨χ, hχ, hχs, hχU, -, W, -, hKW, hW1⟩ := exists_cutoff hK (X.isOpen_domain c) hKU
  obtain ⟨C₁, hC₁, hle⟩ := exists_bound_cutoff h c hχ hχs hχU
  obtain ⟨S₁, hS₁, hfour⟩ := exists_integral_pow_four_le (F := F) μ v hE
  refine ⟨S₁ * C₁ ^ 2, by positivity, fun p => ?_⟩
  have hsm : ContDiff ℝ ∞ fun x => χ x • X.read c p x :=
    contDiff_smul_of_contDiffOn (X.isOpen_domain c) hχ hχU (X.contDiffOn_read c p)
  have hss : HasCompactSupport fun x => χ x • X.read c p x := hχs.smul_right
  have h4 : HasCompactSupport fun x => ‖χ x • X.read c p x‖ ^ 4 :=
    hss.comp_left (g := fun z : F => ‖z‖ ^ 4) (by simp)
  calc ∫ x in K, ‖X.read c p x‖ ^ 4 ∂μ = ∫ x in K, ‖χ x • X.read c p x‖ ^ 4 ∂μ :=
        setIntegral_congr_fun hK.measurableSet fun x hx => by simp [hW1 x (hKW hx)]
    _ ≤ ∫ x, ‖χ x • X.read c p x‖ ^ 4 ∂μ :=
        setIntegral_le_integral ((hsm.continuous.norm.pow 4).integrable_of_hasCompactSupport h4)
          (ae_of_all _ fun x => by positivity)
    _ ≤ S₁ * (∑ i, ∫ x, ‖fderiv ℝ (fun y => χ y • X.read c p y) x (v i)‖ ^ 2 ∂μ) ^ 2 :=
        hfour _ (hsm.of_le (by simp)) hss
    _ ≤ S₁ * (C₁ * (‖p‖ ^ 2 + ‖T p‖ ^ 2)) ^ 2 := by
        gcongr
        exact (hle p).2
    _ = S₁ * C₁ ^ 2 * (‖p‖ ^ 2 + ‖T p‖ ^ 2) ^ 2 := by ring

end DiracSystem.Readings

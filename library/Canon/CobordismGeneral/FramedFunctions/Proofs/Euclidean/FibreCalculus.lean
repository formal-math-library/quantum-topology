import Canon.CobordismLow.DimensionTwo.Proofs.Generic.FibreDeriv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Derivatives along fibres of sums and of families with small support

The derivatives along fibres of a sum are the sums of those of the summands, the second one is
symmetric, and those of a family vanishing off a closed set vanish there.

## Main results

* `CobordismGeneral.FramedFunctions.fibreDeriv_add_eqOn`, `fibreDeriv_two_add_eqOn`,
  `fibreDeriv_three_add_eqOn`: derivatives of sums.
* `CobordismGeneral.FramedFunctions.fibreDeriv_fibreDeriv_comm`: symmetry.
* `CobordismGeneral.FramedFunctions.fibreDeriv_eq_zero_off`, `exists_norm_le_of_support`: families
  vanishing off a set.
-/

open Set Filter Canon.Bordism
open scoped Topology ContDiff

noncomputable section

namespace CobordismGeneral.FramedFunctions

/-- Derivatives along the fibres of a sum, on an open set. -/
theorem fibreDeriv_add_eqOn {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {P : Type*} [TopologicalSpace P]
    {f g : E × P → F} {U : Set (E × P)} (hf : IsSmoothAlongFibres f U)
    (hg : IsSmoothAlongFibres g U) :
    EqOn (fibreDeriv fun q ↦ f q + g q) (fun q ↦ fibreDeriv f q + fibreDeriv g q) U :=
  fun _ hq ↦ ((hf.hasFDerivAt hq).add (hg.hasFDerivAt hq)).fderiv

/-- Second derivatives along the fibres of a sum, on an open set. -/
theorem fibreDeriv_two_add_eqOn {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {P : Type*} [TopologicalSpace P]
    {f g : E × P → F} {U : Set (E × P)} (hU : IsOpen U) (hf : IsSmoothAlongFibres f U)
    (hg : IsSmoothAlongFibres g U) :
    EqOn (fibreDeriv (fibreDeriv fun q ↦ f q + g q))
      (fun q ↦ fibreDeriv (fibreDeriv f) q + fibreDeriv (fibreDeriv g) q) U :=
  (eqOn_fibreDeriv hU (fibreDeriv_add_eqOn hf hg)).trans
    (fibreDeriv_add_eqOn (hf.fibreDeriv hU) (hg.fibreDeriv hU))

/-- Third derivatives along the fibres of a sum, on an open set. -/
theorem fibreDeriv_three_add_eqOn {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {P : Type*} [TopologicalSpace P]
    {f g : E × P → F} {U : Set (E × P)} (hU : IsOpen U) (hf : IsSmoothAlongFibres f U)
    (hg : IsSmoothAlongFibres g U) :
    EqOn (fibreDeriv (fibreDeriv (fibreDeriv fun q ↦ f q + g q)))
      (fun q ↦ fibreDeriv (fibreDeriv (fibreDeriv f)) q +
        fibreDeriv (fibreDeriv (fibreDeriv g)) q) U :=
  (eqOn_fibreDeriv hU (fibreDeriv_two_add_eqOn hU hf hg)).trans
    (fibreDeriv_add_eqOn ((hf.fibreDeriv hU).fibreDeriv hU) ((hg.fibreDeriv hU).fibreDeriv hU))

/-- The second derivative along fibres of a smooth family is symmetric. -/
theorem fibreDeriv_fibreDeriv_comm {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {P : Type*} [TopologicalSpace P]
    {f : E × P → F} {U : Set (E × P)} (hf : IsSmoothAlongFibres f U) {q : E × P} (hq : q ∈ U)
    (v w : E) : fibreDeriv (fibreDeriv f) q v w = fibreDeriv (fibreDeriv f) q w v :=
  (((hf.1 q hq).of_le (m := 2) (WithTop.coe_le_coe.2 le_top)).isSymmSndFDerivAt
    (by simp)).eq v w

/-- A continuous family with values in a normed group which vanishes off a compact set is
bounded. -/
theorem exists_norm_le_of_support {E F : Type*} [TopologicalSpace E] [NormedAddCommGroup F]
    {P : Type*} [TopologicalSpace P] {g : E × P → F} (hg : ContinuousOn g univ)
    {S : Set (E × P)} (hS : IsCompact S) (h0 : ∀ q ∉ S, g q = 0) :
    ∃ B, 0 ≤ B ∧ ∀ q, ‖g q‖ ≤ B := by
  obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn (hg.mono (subset_univ S))
  refine ⟨max B 0, le_max_right _ _, fun q ↦ ?_⟩
  by_cases hq : q ∈ S
  · exact (hB q hq).trans (le_max_left _ _)
  · simp [h0 q hq]

/-- The derivative along fibres vanishes off a closed set off which the family does. -/
theorem fibreDeriv_eq_zero_off {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {P : Type*} [TopologicalSpace P] {g : E × P → F}
      {S : Set (E × P)}
    (hS : IsClosed S)
    (h0 : ∀ q ∉ S, g q = 0) : ∀ q ∉ S, fibreDeriv g q = 0 := fun _ hq ↦
  (eqOn_fibreDeriv hS.isOpen_compl (g := fun _ ↦ (0 : F)) h0 hq).trans
    (fderiv_const_apply (0 : F))

end CobordismGeneral.FramedFunctions

/-
The holomorphic theta functions inside the square-integrable sections of the theta line bundle.
-/
import Canon.AlgebraicTopology.TQFT.ChernSimons.Torus.Holomorphic
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Holomorphic theta functions are square-integrable sections

A holomorphic section of the theta line bundle over the torus of flat bundles is continuous, hence
square-integrable.
-/

noncomputable section

universe w

open ChernSimons TwistedSkyscraper MeasureTheory

namespace ComplementaryLemmas.ChernSimons

variable {V : Type w} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
  [FiniteDimensional ℝ V] {L : Submodule ℤ V} [DiscreteTopology L] [IsZLattice ℝ L]
  (τ : Twisting L) {g : ℕ} (J : PositiveComplexStructure τ g)
  (μ : Measure (Fin g × Fin 2 → V)) [μ.IsAddHaarMeasure]

theorem holomorphicSections_le : holomorphicSections J ≤ thetaSections τ μ := by
  intro f hf
  refine ⟨hf.1, fun K hK => ?_⟩
  have hc : Continuous f := hf.2.1.continuous
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  have _ : IsFiniteMeasure (μ.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hK.measure_lt_top⟩
  exact MemLp.of_bound hc.aestronglyMeasurable C
    ((ae_restrict_iff' hK.measurableSet).2 (Filter.Eventually.of_forall hC))

end ComplementaryLemmas.ChernSimons

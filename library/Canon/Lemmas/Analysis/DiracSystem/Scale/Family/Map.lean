/-
Linear maps bounded on the scale keep families with jointly smooth readings.
-/
import Canon.Lemmas.Analysis.DiracSystem.Scale.Family.Smooth
import Canon.Lemmas.SpectralFlow.RegularScale.PartialInverse

/-!
# Operators on smooth families

A linear map of sections that is bounded into every order from some order sends families with
jointly smooth readings to such families. This applies to the inverse of a Dirac operator off
its kernel, which is how the equation `T u = f` is solved in families.

## Main results

* `DiracSystem.Readings.IsDirac.contDiffOn_read_map`: the image of a smooth family.
* `DiracSystem.Readings.IsDirac.exists_linearMap_contDiffOn_read`: the inverse off the kernel.
-/

open MeasureTheory Module Set UniformSpace
open scoped RealInnerProductSpace ContDiff Topology

noncomputable section

namespace DiracSystem.Readings.IsDirac

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {κ : Type*} [Fintype κ]
  {ι : Type*} [Fintype ι] {X : Readings F S κ μ} {T : End ℝ S}
  {a : κ → ι → E → F →L[ℝ] F} {b : κ → E → F →L[ℝ] F} {bas : Basis ι ℝ E}
  (h : X.IsDirac bas T a b) {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] {V : Set P}

include h

/-- **A map bounded on the scale keeps jointly smooth families.** -/
theorem contDiffOn_read_map {R : S →ₗ[ℝ] S}
    (hR : ∀ m, ∃ n, h.solvableOperator.IsScaleBounded n m R) (hV : IsOpen V) {σ : P → S}
    (hσ : ∀ c, ContDiffOn ℝ ∞ (fun z : P × E => X.read c (σ z.1) z.2) (V ×ˢ X.domain c)) (c : κ) :
    ContDiffOn ℝ ∞ (fun z : P × E => X.read c (R (σ z.1)) z.2) (V ×ˢ X.domain c) := by
  refine h.contDiffOn_read_of_embed (σ := fun p => R (σ p)) (fun m => ?_) c
  obtain ⟨n, hn⟩ := hR m
  exact ((SpectralFlow.SolvableOperator.scaleMap hn).contDiff.comp_contDiffOn
    (h.contDiffOn_embed_of_read hV hσ n)).congr fun p _ =>
    (SpectralFlow.SolvableOperator.scaleMap_embed hn (σ p)).symm

/-- **The equation `T u = f` is solved in families**: the inverse off the kernel is linear and
keeps jointly smooth families. -/
theorem exists_linearMap_contDiffOn_read : ∃ R : S →ₗ[ℝ] S,
    (∀ u, ∀ z, T z = 0 → ⟪R u, z⟫ = 0) ∧ (∀ u, (∀ z, T z = 0 → ⟪u, z⟫ = 0) → T (R u) = u) ∧
      (∀ z, T z = 0 → R z = 0) ∧ ∀ {V : Set P}, IsOpen V → ∀ {σ : P → S},
        (∀ c, ContDiffOn ℝ ∞ (fun z : P × E => X.read c (σ z.1) z.2) (V ×ˢ X.domain c)) →
        ∀ c, ContDiffOn ℝ ∞ (fun z : P × E => X.read c (R (σ z.1)) z.2) (V ×ˢ X.domain c) := by
  obtain ⟨R, h1, h2, h3, h4⟩ := h.solvableOperator.exists_partialInverse
  refine ⟨R, h1, h2, h3, fun hV _ hσ => h.contDiffOn_read_map (fun m => ⟨m, ?_⟩) hV hσ⟩
  exact (SpectralFlow.SolvableOperator.isScaleBounded_id m.le_succ).comp (h4 m)

end DiracSystem.Readings.IsDirac

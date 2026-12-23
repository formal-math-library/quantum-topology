/-
Families of sections that are smooth in every order of the scale have jointly smooth readings.
-/
import Canon.Lemmas.Analysis.DiracSystem.Scale.Evaluation
import Canon.Lemmas.Analysis.OperatorFamily

/-!
# Smooth families on the scale read as smooth functions of parameter and point

The value of a reading at a point is a bounded operator on every high enough order of the scale,
of class `C^k` in the point if the order exceeds `k` by more than the dimension. So a family of
sections that is smooth into every order has readings that are jointly smooth in the parameter
and the point.

## Main results

* `DiracSystem.Readings.IsDirac.exists_contDiffOn_evaluation`: the evaluation operators.
* `DiracSystem.Readings.IsDirac.contDiffOn_read_of_embed`: joint smoothness of the readings.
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

include h

/-- The values of a reading are operators of class `C^k` on the order `m` if
`k + 1 + dim ≤ m`. -/
theorem exists_contDiffOn_evaluation {k m : ℕ} (hkm : k + 1 + Fintype.card ι ≤ m) (c : κ) :
    ∃ L : E → Completion S →L[ℝ] F, ContDiffOn ℝ k L (X.domain c) ∧
      ∀ x ∈ X.domain c, ∀ p, L x (h.solvableOperator.embed m p) = X.read c p x := by
  have := FiniteDimensional.complete ℝ F
  refine ContinuousLinearMap.exists_contDiffOn_extension k (X.isOpen_domain c)
    (h.solvableOperator.denseRange_embed m) (X.read c) (X.contDiffOn_read c)
    fun j hj K hK hKU => ?_
  obtain ⟨C, -, hC⟩ := h.exists_norm_iteratedFDeriv_read_le (j := j) (m := m) (by omega) c hK hKU
  exact ⟨C, fun u x hx => by simpa only [h.solvableOperator.norm_embed] using hC u x hx⟩

/-- **A family of sections that is smooth into every order has jointly smooth readings.** -/
theorem contDiffOn_read_of_embed {V : Set P} {σ : P → S}
    (hσ : ∀ m, ContDiffOn ℝ ∞ (fun p => h.solvableOperator.embed m (σ p)) V) (c : κ) :
    ContDiffOn ℝ ∞ (fun z : P × E => X.read c (σ z.1) z.2) (V ×ˢ X.domain c) := by
  refine contDiffOn_infty.mpr fun k => ?_
  obtain ⟨L, hL, hLe⟩ :=
    h.exists_contDiffOn_evaluation (k := k) (m := k + 1 + Fintype.card ι) le_rfl c
  exact ((hL.comp contDiffOn_snd fun z hz => hz.2).clm_apply
    ((((hσ _).of_le (mod_cast le_top)).comp contDiffOn_fst fun z hz => hz.1))).congr
    fun z hz => (hLe z.2 hz.2 (σ z.1)).symm

end DiracSystem.Readings.IsDirac

/-
First lemmas: the Morse lemma in the plane.
-/
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-!
# The Morse lemma in the plane: first lemmas

## Main results

* `MorseLemma.exists_openPartialHomeomorph`: the inverse function theorem, packaged as an open
  partial homeomorphism that is smooth on its source with smooth inverse on its target.
-/

open scoped Topology ContDiff
open Filter Set MeasureTheory

namespace MorseLemma

section Chart

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [CompleteSpace E]

/-- The inverse function theorem as a smooth chart: a map that is smooth on an open set `U`
and has an invertible differential at a point `x` of `U` restricts to an open partial
homeomorphism whose source contains `x` and lies in `U`, smooth with smooth inverse. -/
theorem exists_openPartialHomeomorph {Φ : E → F} {U : Set E} {x : E} (hU : IsOpen U)
    (hx : x ∈ U) (hΦ : ContDiffOn ℝ ∞ Φ U) {e : E ≃L[ℝ] F}
    (he : HasFDerivAt Φ (e : E →L[ℝ] F) x) :
    ∃ φ : OpenPartialHomeomorph E F, x ∈ φ.source ∧ φ.source ⊆ U ∧ (∀ y, φ y = Φ y) ∧
      ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target := by
  have hΦx : ContDiffAt ℝ ∞ Φ x := hΦ.contDiffAt (hU.mem_nhds hx)
  have hcont : ContinuousOn (fderiv ℝ Φ) U := hΦ.continuousOn_fderiv_of_isOpen hU (by simp)
  have hS : IsOpen (U ∩ fderiv ℝ Φ ⁻¹' range ((↑) : (E ≃L[ℝ] F) → E →L[ℝ] F)) :=
    hcont.isOpen_inter_preimage hU ContinuousLinearEquiv.isOpen
  refine ⟨(hΦx.toOpenPartialHomeomorph Φ he (by simp)).restrOpen _ hS, ?_, ?_, fun y => rfl,
    ?_, ?_⟩
  · exact ⟨hΦx.mem_toOpenPartialHomeomorph_source he (by simp), hx, e, he.fderiv.symm⟩
  · intro y hy
    exact hy.2.1
  · exact hΦ.mono fun y hy => hy.2.1
  · intro q hq
    have hmem := OpenPartialHomeomorph.map_target _ hq
    obtain ⟨-, hyU, e', he'⟩ := hmem
    refine ContDiffAt.contDiffWithinAt ?_
    have hd : DifferentiableAt ℝ Φ
        (((hΦx.toOpenPartialHomeomorph Φ he (by simp)).restrOpen _ hS).symm q) :=
      (hΦ.contDiffAt (hU.mem_nhds hyU)).differentiableAt (by simp)
    refine OpenPartialHomeomorph.contDiffAt_symm _ hq (f₀' := e') ?_ ?_
    · rw [he']
      exact hd.hasFDerivAt
    · exact hΦ.contDiffAt (hU.mem_nhds hyU)

end Chart

end MorseLemma

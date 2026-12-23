/-
Local charts from the inverse function theorem.
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Local charts of class `C^r`

The inverse function theorem of Mathlib gives a local inverse of class `C^r` at one point.  After
the source is cut down to the open set on which the derivative is invertible, the inverse is of
class `C^r` on the whole target, for every `r ≠ 0`, also `∞` and `ω`.

## Main result

* `FloerAnalysis.exists_localChart`
-/

open Set Topology
open scoped ContDiff

namespace FloerAnalysis

variable {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- A map of class `C^r` on an open set whose derivative at a point is invertible is, near the
point, a chart of class `C^r` with inverse of class `C^r`; its derivative is invertible on the
source of the chart. -/
theorem exists_localChart {r : WithTop ℕ∞} (hr : r ≠ 0) {U : Set X} (hU : IsOpen U) {Ψ : X → Z}
    (hΨ : ContDiffOn ℝ r Ψ U) {a : X} (ha : a ∈ U) {e : X ≃L[ℝ] Z}
    (he : HasFDerivAt Ψ (e : X →L[ℝ] Z) a) :
    ∃ Φ : OpenPartialHomeomorph X Z, a ∈ Φ.source ∧ Φ.source ⊆ U ∧ (∀ x, Φ x = Ψ x) ∧
      ContDiffOn ℝ r Φ Φ.source ∧ ContDiffOn ℝ r Φ.symm Φ.target ∧
      ∀ x ∈ Φ.source, ∃ e' : X ≃L[ℝ] Z, HasFDerivAt Ψ (e' : X →L[ℝ] Z) x := by
  have hcd : ∀ x ∈ U, ContDiffAt ℝ r Ψ x := fun x hx => hΨ.contDiffAt (hU.mem_nhds hx)
  let V : Set X :=
    {x | x ∈ U ∧ fderiv ℝ Ψ x ∈ range ((↑) : (X ≃L[ℝ] Z) → X →L[ℝ] Z)}
  have hcont : ContinuousOn (fderiv ℝ Ψ) U := fun x hx =>
    ((hcd x hx).continuousAt_fderiv hr).continuousWithinAt
  have hV : IsOpen V := hcont.isOpen_inter_preimage hU ContinuousLinearEquiv.isOpen
  let Φ := ((hcd a ha).toOpenPartialHomeomorph Ψ he hr).restrOpen V hV
  have hd : ∀ x ∈ Φ.source, ∃ e' : X ≃L[ℝ] Z, HasFDerivAt Ψ (e' : X →L[ℝ] Z) x := by
    intro x hx
    obtain ⟨e', he'⟩ := hx.2.2
    exact ⟨e', he' ▸ ((hcd x hx.2.1).differentiableAt hr).hasFDerivAt⟩
  refine ⟨Φ, ⟨(hcd a ha).mem_toOpenPartialHomeomorph_source he hr, ha, e, he.fderiv.symm⟩,
    fun x hx => hx.2.1, fun x => rfl, fun x hx => (hcd x hx.2.1).contDiffWithinAt, ?_, hd⟩
  intro b hb
  obtain ⟨e', he'⟩ := hd _ (Φ.map_target hb)
  exact (Φ.contDiffAt_symm hb (f₀' := e') he' (hcd _ (Φ.map_target hb).2.1)).contDiffWithinAt

end FloerAnalysis

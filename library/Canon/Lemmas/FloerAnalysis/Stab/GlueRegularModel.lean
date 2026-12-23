/-
The linearised operator of a constant crossing of two lines.
-/
import Canon.Lemmas.FloerAnalysis.CR.ConstantBound
import Canon.Lemmas.FloerAnalysis.CR.EquicontinuousReps
import Canon.Lemmas.FloerAnalysis.CR.ModelIndex
import Canon.Lemmas.FloerAnalysis.LP.StripComplete

/-!
# The operator of a constant crossing

A constant disc at a crossing of two straight lines, read in the turning chart that makes both
lines real, has the linearisation `∂/∂s + i ∂/∂t + i c` with real boundary values and `c` not a
multiple of `π`.  This operator is onto: it is bounded below and has index zero.

## Main result

* `FloerAnalysis.Stab.surjective_crOperator_const`.
-/

open MeasureTheory Set
open scoped ENNReal ContDiff

noncomputable section

namespace FloerAnalysis.Stab

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The model operator with constant angles outside `π ℤ` is onto `L^p`. -/
theorem surjective_crOperator_const (hp : 2 < p) (hp' : p ≠ ⊤) (c : Fin d → ℝ)
    (hc : ∀ k, ∀ n : ℤ, c k ≠ n * Real.pi) :
    Function.Surjective (CR.crOperator (F₀ := fun _ => CR.realSubspace d)
      (F₁ := fun _ => CR.realSubspace d) (p := p) (CR.diagTerm fun k _ => c k)) := by
  have := completeSpace_stripBoundarySpace (V := Fin d → ℂ) hp hp' (fun _ => CR.realSubspace d)
    (fun _ => CR.realSubspace d)
  set D := CR.crOperator (F₀ := fun _ => CR.realSubspace d)
    (F₁ := fun _ => CR.realSubspace d) (p := p) (CR.diagTerm fun k _ => c k)
  obtain ⟨C, hC⟩ := CR.exists_norm_le_crOperator_const (d := d) hp hp' c hc
  have hanti : AntilipschitzWith C.toNNReal D :=
    D.antilipschitz_of_bound fun ξ => (hC ξ).trans
      (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal C) (norm_nonneg _))
  have hclosed : IsClosed ((D.range : Submodule ℝ _) : Set (Lp (Fin d → ℂ) p
      (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))))) :=
    D.coe_range ▸ hanti.isClosed_range D.uniformContinuous
  obtain ⟨hF, hind⟩ := CR.isFredholm_index_diagTerm_of_isClosed_range hp'
    (CR.hasEquicontinuousReps hp hp' _ _) (κ := fun k _ => c k) (a := c) (b := c) (T := 0)
    (fun k => contDiff_const)
    (fun k => ⟨continuous_const, le_rfl, fun _ _ => rfl, fun _ _ => rfl⟩) hc hc hclosed
  rw [sub_self, LinearMap.index_eq_finrank_sub] at hind
  change (Module.finrank ℝ D.toLinearMap.ker : ℤ) -
    Module.finrank ℝ (_ ⧸ D.toLinearMap.range) = 0 at hind
  have hker : D.toLinearMap.ker = ⊥ := LinearMap.ker_eq_bot (f := D.toLinearMap).2 hanti.injective
  have := hF.finite_coker
  have hq : Module.finrank ℝ (_ ⧸ D.toLinearMap.range) = 0 := by
    have hk : Module.finrank ℝ D.toLinearMap.ker = 0 := by rw [hker, finrank_bot]
    omega
  have hsub := Module.finrank_zero_iff.1 hq
  exact LinearMap.range_eq_top.1 (Submodule.Quotient.subsingleton_iff.1 hsub)

end FloerAnalysis.Stab

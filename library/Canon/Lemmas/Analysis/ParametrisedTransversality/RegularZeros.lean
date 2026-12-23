/-
The zero set of an equation at its regular zeros.
-/
import Canon.FloerAnalysis.BanachSubmanifold
import Canon.Lemmas.FloerAnalysis.SS.RegularLevel
import Canon.Lemmas.FloerAnalysis.TR.RegularOpen
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.LocallyConvex.HahnBanach

/-!
# Regular zeros

A zero set at all points of which the derivative is onto with a kernel of dimension `n` is a
submanifold of dimension `n`.  The singular zeros form a relatively closed set.

## Main results

* `ParametrisedTransversality.isBanachSubmanifold_zeros`: the submanifold.
* `ParametrisedTransversality.eventually_surjective_inl`: regularity persists nearby.
-/

open Set Filter Topology Module Function
open scoped ContDiff

namespace ParametrisedTransversality

variable {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]

/-- **Regular zero sets.**  If at each zero in the open set `U` the derivative is onto with
`n`-dimensional kernel, the zeros in `U` form an `n`-dimensional submanifold. -/
theorem isBanachSubmanifold_zeros {r : WithTop ℕ∞} (hr : r ≠ 0) {U : Set X} (hU : IsOpen U)
    {F : X → Z} (hF : ContDiffOn ℝ r F U) {n : ℕ}
    (hsurj : ∀ x ∈ U, F x = 0 → Surjective (fderiv ℝ F x))
    (hfin : ∀ x ∈ U, F x = 0 → FiniteDimensional ℝ (fderiv ℝ F x).ker)
    (hker : ∀ x ∈ U, F x = 0 → finrank ℝ (fderiv ℝ F x).ker = n) :
    FloerAnalysis.IsBanachSubmanifold r (EuclideanSpace ℝ (Fin n)) {x | x ∈ U ∧ F x = 0} := by
  rintro a ⟨ha, ha0⟩
  have := hfin a ha ha0
  obtain ⟨Φ, haΦ, hΦU, -, hΦ, hΦs, -, -, himg⟩ := FloerAnalysis.exists_levelChart hr hU hF ha
    (hsurj a ha ha0) (Submodule.ClosedComplemented.of_finiteDimensional _)
  refine ⟨Φ, (fderiv ℝ F a).ker, haΦ, .of_finiteDimensional _, ⟨ContinuousLinearEquiv.ofFinrankEq
    (by rw [finrank_euclideanSpace_fin]; exact hker a ha ha0)⟩, hΦ, hΦs, ?_⟩
  rw [← himg, ha0]
  congr 1
  ext x
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hΦU h.1, h.2⟩⟩

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Near a point at which the part of the derivative along `X` is onto and Fredholm it is onto. -/
theorem eventually_surjective_inl {r : WithTop ℕ∞} (hr : r ≠ 0) {U : Set (X × P)} (hU : IsOpen U)
    {F : X × P → Z} (hF : ContDiffOn ℝ r F U) {z₀ : X × P} (hz₀ : z₀ ∈ U)
    (hsurj : Surjective ((fderiv ℝ F z₀).comp (.inl ℝ X P)))
    (hD : ((fderiv ℝ F z₀).comp (.inl ℝ X P)).IsFredholm) :
    ∀ᶠ z in 𝓝 z₀, Surjective ((fderiv ℝ F z).comp (.inl ℝ X P)) := by
  have hc : ContinuousAt (fun z => (fderiv ℝ F z).comp (.inl ℝ X P)) z₀ :=
    (((ContinuousLinearMap.compL ℝ X (X × P) Z).flip (.inl ℝ X P)).continuous).continuousAt.comp
      ((hF.continuousOn_fderiv_of_isOpen hU (ENat.one_le_iff_ne_zero_withTop.mpr hr)).continuousAt
        (hU.mem_nhds hz₀))
  exact hc.eventually
    (FloerAnalysis.eventually_surjective_of_closedComplemented hsurj hD.closedComplemented_ker)

end ParametrisedTransversality

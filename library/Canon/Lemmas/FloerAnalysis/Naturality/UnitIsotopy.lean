/-
Isotopies of based three-manifolds over the unit interval.
-/
import Canon.Lemmas.FloerAnalysis.Naturality.BasedDiffeomorphism
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# Isotopies over the unit interval

## Main results

* `FloerAnalysis.BasedDiffeomorphism.areIsotopic_iff`: the smooth families over `[0, 1]`.
-/

open scoped Manifold ContDiff unitInterval

namespace FloerAnalysis.BasedDiffeomorphism

/-- Two diffeomorphisms of based three-manifolds are isotopic exactly when a family of such
diffeomorphisms over the unit interval, smooth in time and point together, joins one to the
other. -/
theorem areIsotopic_iff {X X' : BasedThreeManifold} {d d' : BasedDiffeomorphism X X'} :
    d.AreIsotopic d' ↔ ∃ Ψ : I → BasedDiffeomorphism X X',
      ContMDiff ((𝓡∂ 1).prod (𝓡 3)) (𝓡 3) ∞ (fun p : I × X.carrier => Ψ p.1 p.2) ∧
        Ψ 0 = d ∧ Ψ 1 = d' := by
  constructor
  · rintro ⟨Ψ, hΨ, h0, h1⟩
    exact ⟨fun t => Ψ t, hΨ.comp ((contMDiff_subtypeVal_Icc.comp contMDiff_fst).prodMk
      contMDiff_snd), ext h0, ext h1⟩
  · rintro ⟨Ψ, hΨ, rfl, rfl⟩
    have hτ : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ fun t : ℝ =>
        Set.projIcc (0 : ℝ) 1 zero_le_one (Real.smoothTransition t) :=
      contMDiffOn_projIcc.comp_contMDiff Real.smoothTransition.contDiff.contMDiff fun t =>
        ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
    exact ⟨fun t => Ψ (Set.projIcc 0 1 zero_le_one (Real.smoothTransition t)),
      hΨ.comp ((hτ.comp contMDiff_fst).prodMk contMDiff_snd), fun x => by simp, fun x => by simp⟩

end FloerAnalysis.BasedDiffeomorphism

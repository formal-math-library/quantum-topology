/-
The flat connections of the link of z₀² + z₁³ + z₂⁵: vanishing cohomology and non-degeneracy.
-/
import Canon.InstantonFloer.Closed.Proofs.Poincare.Classes
import Canon.InstantonFloer.Closed.Proofs.Poincare.Nondegenerate
import Canon.InstantonFloer.Closed.Proofs.Poincare.TwistedCohomology

/-!
# The flat connections of the link of `z₀² + z₁³ + z₂⁵`

All of them have vanishing first twisted cohomology, and the unperturbed functional is
non-degenerate at every irreducible one.

## Main results

* `InstantonFloer.Closed.Poincare.subsingleton_twistedCohomology_one_link`: the cohomology.
* `InstantonFloer.Closed.Poincare.isNondegenerate_zero_link`: non-degeneracy.
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator
open Matrix (specialUnitaryGroup)
open FarTopology.InstantonClosed.Poincare (exists_covDeriv_eq
  isNondegenerate_zero_of_isPresentation)

set_option maxSynthPendingDepth 3

noncomputable section

namespace InstantonFloer.Closed.Poincare

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o o' : Manifold.Orientation (𝓡 3) M}

/-- **The first twisted cohomology of every flat connection of the link vanishes.** -/
theorem subsingleton_twistedCohomology_one_link
    (h : Manifold3.IsBrieskornManifold ![2, 3, 5] M o)
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) (e : OrientedFrame o')
    (C : Gauge.Connection (𝓡 3) M (specialUnitaryGroup (Fin 2) ℂ)) (hC : C.IsFlat) :
    Subsingleton (C.twistedCohomology 1) := by
  obtain ⟨-, α, a, b, B, x₀, t, x, hP, -⟩ := exists_presentedBlocks h
  exact subsingleton_twistedCohomology_one e hM (fun A hA hflat hirr u hu hcl =>
    exists_covDeriv_eq hP.relation hP.prod_eq_one hP.closure_eq_top
      (fun i => by fin_cases i <;> simp) hA hflat hirr hu hcl) C hC

/-- **The unperturbed functional of the link is non-degenerate** at its irreducible critical
points. -/
theorem isNondegenerate_zero_link [MeasurableSpace M] [BorelSpace M]
    (h : Manifold3.IsBrieskornManifold ![2, 3, 5] M o) {e : OrientedFrame o'}
    (P : PerturbationFamily e) {A : Form M} (hA : A ∈ criticalSet P P.zero)
    (hirr : IsIrreducible e A) : IsNondegenerate P P.zero A := by
  obtain ⟨-, α, a, b, B, x₀, t, x, hP, -⟩ := exists_presentedBlocks h
  exact isNondegenerate_zero_of_isPresentation hP (fun i => by fin_cases i <;> simp) P hA hirr

end InstantonFloer.Closed.Poincare

end

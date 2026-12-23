/-
Proof of the convergence of the configuration space integrals of knots.
-/
import Canon.Jacobi.KnotCorrectedSeries.Statements
import Canon.Lemmas.Jacobi.Convergence.Integrable

/-!
# Convergence of configuration space integrals: the proof

* `Jacobi.integrableOn_knotConfigurationDensity_proved`: the pulled-back product of area forms is
  absolutely integrable on the configurations of a smooth knot.
-/

open MeasureTheory
open scoped Manifold ContDiff

namespace Jacobi

/-- **Convergence of configuration space integrals** (Bott and Taubes): the density of a graph
without small loop is absolutely integrable on the configurations of a smooth knot.

Route: departs from the published proof, which extends the directions of the edges to the
compactification of Fulton and MacPherson of the configurations: neither the compactification nor
the extension is used.  Here finitely many sectors cover the configurations
(`Jacobi.Convergence.exists_sector`, by `Jacobi.Convergence.exists_closestPair_order`); each has
monomial coordinates with values in a bounded set
(`Jacobi.Convergence.Sector.exists_coordinates_bound`); in them every difference of two points is
a scale times a continuously differentiable factor bounded away from zero
(`Jacobi.Convergence.Sector.exists_factor`, by `Jacobi.Convergence.exists_chord_bounds`), so the
density times the Jacobian is bounded (`Jacobi.Convergence.pairForm_comp`,
`Jacobi.Convergence.solidAngleForm_rescale`) and the density is integrable
(`Jacobi.Convergence.integrableOn_density`).  A graph without legs has vanishing density
(`Jacobi.Convergence.density_eq_zero_of_no_legs`). -/
theorem integrableOn_knotConfigurationDensity_proved
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) {t s : ℕ}
    (D : Diagram (Fin t) (Fin s)) (hD : D.IsLoopFree)
    (T : Finset ((Fin t × Fin 3) ⊕ Fin s)) (hT : D.IsEdgeDirection T) :
    IntegrableOn (D.knotConfigurationDensity T (K 0)) (D.knotConfigurationDomain (K 0)) := by
  have hγ : ContDiff ℝ ∞ (K 0) := contMDiff_iff_contDiff.1 (K.contMDiff' 0)
  refine Convergence.integrableOn_density hγ (K.periodic 0) (fun u hu => ?_)
    (fun u v h => (K.injective' 0 0 u v h).2) D hD hT
  refine K.mfderiv_ne_zero' 0 u ?_
  rw [mfderiv_eq_fderiv]
  exact ContinuousLinearMap.ext_ring (by rw [fderiv_apply_one_eq_deriv, hu]; rfl)

end Jacobi

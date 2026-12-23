/-
Finitely many orbits of discs of index one avoid the basepoints.
-/
import Canon.Lemmas.FloerApplications.Signs.Balanced.Proofs.BasedBalance
import Canon.Sutured.Basic

/-!
# Orbits of index one

## Main results

* `FarFloer.Signs.finite_hatOrbit`: finitely many orbits at a regular path of an admissible diagram.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric HeegaardFloer FloerAnalysis Sutured SymmetricProductSpace
open FarFloer.Based

namespace FarFloer.Signs

/-- Finitely many orbits of index one avoid the basepoints at a regular path of an admissible
diagram. -/
theorem finite_hatOrbit {B : BasedDiagram} (A : Based.AnalyticData B) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 2 < p) (hp' : p ≠ ⊤) (hB : B.IsAdmissible)
    {J : EndomorphismPath 𝓘(ℝ, Fin B.d → ℂ) (SymmetricProductSpace B.Surface B.d)}
    (hJ : A.IsPath J) (hr : B.IsHatRegular p J) (x y : B.Generator) : Finite (HatOrbit J x y) :=
  finite_sigma_of_classes ((A.finite_classes_of_isPath hJ hB x y 1).subset
      fun _ hφ => ⟨hφ.1.1, hφ.1.2, hφ.2⟩)
    fun _ hφ => A.finite_unparametrizedModuli_of_isHatRegular hp hp' hJ hr hφ.1 hφ.2

end FarFloer.Signs

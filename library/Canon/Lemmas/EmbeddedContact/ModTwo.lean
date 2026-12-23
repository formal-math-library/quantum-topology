/-
The numbers of currents modulo two.
-/
import Canon.FloerApplications.TaubesIsomorphism.Homology
import Canon.Lemmas.MonopoleFloer.ModTwo.Matrix

/-!
# The numbers of currents modulo two

Each current of index one has one sign. So the matrix of embedded contact homology modulo two is
that of the signed counts.

## Main result

* `FarFloer.Taubes.HasSigns.intCast_integralCount`
-/

universe u

open scoped Manifold ContDiff
open EmbeddedContact MonopoleFloer

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {Γ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)}

/-- The signed count of currents modulo two. -/
theorem HasSigns.intCast_integralCount {d : OrientationData α J} (h : HasSigns d Γ)
    (p m : Generator α Γ) : (integralCount d Γ p m : ZMod 2) = countModTwo α J Γ p m :=
  intCast_signedCount (h p m) fun _ _ _ ⟨_, _, h⟩ => h.1.1

end FarFloer.Taubes

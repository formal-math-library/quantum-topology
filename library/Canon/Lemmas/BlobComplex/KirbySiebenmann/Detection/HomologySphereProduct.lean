/-
The product of a homology sphere with the line has no rational cohomology in degree two.
-/
import Canon.Lemmas.BlobComplex.KirbySiebenmann.Detection.HomologySphere
import Canon.Lemmas.Checks.Manifold3.HomologySphere

/-!
# The product of a homology sphere with the line

The second homology of an integral homology sphere of dimension three vanishes, hence so does the
second rational cohomology of its product with the line.

## Main results

* `KirbySiebenmann.cocyclesOn_two_le`: every rational cocycle of degree two on the product is a
  coboundary.
-/

open AlgebraicTopology CategoryTheory Set
open scoped Manifold

namespace KirbySiebenmann

/-- **The product of a homology sphere with the line has no rational cohomology in degree two.** -/
theorem cocyclesOn_two_le {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    {X : Type} [TopologicalSpace X] (e : X ≃ₜ M × ℝ) :
    cocyclesOn (univ : Set X) 2 ≤ coboundariesOn (univ : Set X) 2 := by
  obtain ⟨c⟩ := ContractibleSpace.hequiv_unit ℝ
  have h := @Function.Injective.subsingleton _ _ _
    (Checks.HomologySphere.hasHomologyOfSphere hM 2).some.injective
    (subsingleton_singularHomology_sphere (M := ModuleCat.of ℤ (ULift.{0} ℤ)) two_ne_zero
      (by norm_num))
  exact cocyclesOn_le_coboundariesOn_of_subsingleton ((Homeomorph.Set.univ X).trans e) 1
    (@Function.Injective.subsingleton _ _ _ (singularHomologyLinearEquivOfHomotopyEquiv _ 2
      (((ContinuousMap.HomotopyEquiv.refl M).prodCongr c).trans
        (Homeomorph.prodPUnit M).toHomotopyEquiv)).injective h)

end KirbySiebenmann

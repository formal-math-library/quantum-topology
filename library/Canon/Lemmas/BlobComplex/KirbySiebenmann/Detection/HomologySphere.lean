/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.AlgebraicTopology.ChainPush
import Canon.Lemmas.Duality.DualityDirected
import Canon.Lemmas.Manifold.SphereFundamentalCycleUnique
import Canon.Manifold3.HomologySphere

/-!
# Rational cocycles on a subset without integral homology

## Main results

* `KirbySiebenmann.cocyclesOn_le_coboundariesOn_of_subsingleton`: if a subset has no integral
  homology in a positive degree, every rational cocycle on it of this degree is a coboundary.
* `KirbySiebenmann.cocyclesOn_one_le`: this holds in degree one for a homology sphere.
-/

open Set Topology AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace KirbySiebenmann

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {D : Set X}

/-- On a subset without integral homology in a positive degree every rational cocycle of this degree
is a coboundary. -/
theorem cocyclesOn_le_coboundariesOn_of_subsingleton (e : D ≃ₜ Y) (n : ℕ)
    (h : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 1)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y))) :
    cocyclesOn D (n + 1) ≤ coboundariesOn D (n + 1) := by
  have hD : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 1)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of D)) :=
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 1)).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).mapIso
      (TopCat.isoOfHomeo (X := .of D) (Y := .of Y) e)).toLinearEquiv.toEquiv.subsingleton
  intro φ hφ
  refine mem_coboundariesOn_of_forall_linearCombination_eq_zero fun z hz hbz => ?_
  obtain ⟨v, rfl⟩ := hz
  let j : C(D, X) := (ContinuousMap.id X).restrict D
  change singularChainBoundary X (n + 1) (singularChainPush (n + 1) j v) = 0 at hbz
  have hv : singularChainBoundary D (n + 1) v = 0 := by
    rw [singularChainBoundary_singularChainPush] at hbz
    exact singularChainPush_injective n Subtype.val_injective (hbz.trans (map_zero _).symm)
  obtain ⟨w, rfl⟩ := exists_boundary_eq_of_subsingleton_homology n hD hv
  exact (congrArg (Finsupp.linearCombination ℤ φ)
    (singularChainBoundary_singularChainPush (n + 2) j w)).symm.trans
      ((linearCombination_singularCoboundary_eq (R := ℚ) (n + 1) φ _).symm.trans
        ((mem_cocyclesOn.1 hφ).linearCombination_eq_zero ⟨w, rfl⟩))

/-- **A homology sphere has no rational cohomology in degree one.** -/
theorem cocyclesOn_one_le {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (e : D ≃ₜ M) : cocyclesOn D 1 ≤ coboundariesOn D 1 :=
  cocyclesOn_le_coboundariesOn_of_subsingleton e 0 hM.2.2.2.2.2

end KirbySiebenmann

end

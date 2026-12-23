/-
The loop class after a map.
-/
import Canon.Bridge.Proofs.Spin.ClosedCurve
import Canon.Other.Proofs.Lemmas.Topology.GluedCohomology

/-!
# The loop class after a map

## Main results

* `Canon.loopClassHom_map_of_homotopic`
-/

noncomputable section

open Module Set
open scoped Manifold ContDiff Topology

namespace Canon

/-- The loop class after a map is the class of the image loop, also along a homotopic map. -/
theorem loopClassHom_map_of_homotopic {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X, Y)} (h : f.Homotopic g) (x : X) (p : FundamentalGroup X x) :
    loopClassHom (f x) (Additive.ofMul (FundamentalGroup.map f x p)) =
      singularHomologyMap 1 g (loopClassHom x (Additive.ofMul p)) := by
  rw [← Canon.Manifold.CollarGluing.singularHomologyMap_eq_of_homotopic h]
  exact (_root_.Hurewicz.loopClass_map (A₀ := ModuleCat.of ℤ ℤ) (LinearEquiv.refl ℤ ℤ) f x _).symm

end Canon

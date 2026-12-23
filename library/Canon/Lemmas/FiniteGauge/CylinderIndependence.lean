/-
Independence of the Dijkgraaf–Witten state sum of a cylinder from its triangulation.
-/
import Canon.Lemmas.FiniteGauge.CylinderCount

/-!
# The state sum of a cylinder does not depend on its triangulation

The Dijkgraaf–Witten state sum of a triangulated cylinder over a triangulated surface is the
operator of the cylinder over this surface: however the interior of the cylinder is triangulated and
oriented, the operator is the same.

## Main results

* `TriangulationB.Cylinder.stateSum_eq_stateSum`: two cylinders over one surface have one state sum.
-/

open FiniteGauge

namespace TriangulationB.Cylinder

universe u v

/-- **The state sum of a cylinder does not depend on the triangulation of its interior**, if the
weights come from a `3`-cocycle. -/
theorem stateSum_eq_stateSum {G : Type v} [Group G] [Finite G] {X : Type u} [TopologicalSpace X]
    {T : TriangulationB X} {o : T.Orientation 2} (hT : ∀ s ∈ T.faces, s.card ≤ 3)
    {ω : G → G → G → Circle} (hω : groupCohomology.IsMulCocycle₃B ω) (C : T.Cylinder)
    (ε : C.Orientation o) (C' : T.Cylinder) (ε' : C'.Orientation o) :
    C.stateSum ε ω = C'.stateSum ε' ω := by
  refine LinearMap.ext fun f => funext fun γ => ?_
  obtain ⟨P, t, rfl⟩ := PrincipalBundleB.exists_colouring_eq T γ
  exact (C.stateSum_apply_colouring hT ε hω f P t).trans
    (C'.stateSum_apply_colouring hT ε' hω f P t).symm

end TriangulationB.Cylinder

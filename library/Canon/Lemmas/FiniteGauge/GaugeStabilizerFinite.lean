/-
A path transport on a compact locally path-connected space is fixed by finitely many gauge
transformations.
-/
import Canon.Lemmas.Covering.GaugeGroup
import Mathlib.Topology.Connected.LocallyPathConnected

/-!
# The gauge transformations that fix a path transport

A gauge transformation `k` that fixes a path transport `ρ` is determined on every path component
by its value at one point: along a path `γ` from `x` to `y` one has
`k y = (ρ γ)⁻¹ * k x * ρ γ`.  A compact locally path-connected space has finitely many path
components, so a path transport with values in a finite group is fixed by finitely many gauge
transformations.

## Main result

* `FiniteGauge.finite_gauge_stabilizer`: on a compact locally path-connected space, the gauge
  transformations with values in a finite group that fix a path transport, and are trivial on
  a given set, are finite in number.
-/

namespace FiniteGauge

variable {G : Type*} [Group G]

/-- A gauge transformation that fixes a path transport is determined at the end of a path by
its value at the beginning: `k y = (ρ γ)⁻¹ * k x * ρ γ` for a path `γ` from `x` to `y`. -/
theorem gauge_apply_eq_of_gauge_eq {X : Type*} [TopologicalSpace X] {ρ : PathTransport X G}
    {k : X → G} (hk : ρ.gauge k = ρ) {x y : X} (γ : Path x y) :
    k y = (ρ.toFun γ)⁻¹ * k x * ρ.toFun γ := by
  have h := congrArg (fun τ : PathTransport X G => τ.toFun γ) hk
  simp only [PathTransport.gauge_toFun] at h
  calc k y = ((k x)⁻¹ * ρ.toFun γ)⁻¹ * ((k x)⁻¹ * ρ.toFun γ * k y) := by group
    _ = ((k x)⁻¹ * ρ.toFun γ)⁻¹ * ρ.toFun γ := by rw [h]
    _ = (ρ.toFun γ)⁻¹ * k x * ρ.toFun γ := by group

/-- On a compact locally path-connected space, a path transport with values in a finite group
is fixed by finitely many gauge transformations; a fortiori by finitely many of those that are
trivial on a set `B`. -/
theorem finite_gauge_stabilizer {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [LocallyPathConnectedSpace X] [Finite G] (B : Set X) (ρ : PathTransport X G) :
    Finite {k : X → G // (∀ x ∈ B, k x = 1) ∧ ρ.gauge k = ρ} := by
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x : X => pathComponent x)
    (fun x => IsOpen.pathComponent x)
    (fun y _ => Set.mem_iUnion.2 ⟨y, mem_pathComponent_self y⟩)
  refine Finite.of_injective
    (fun (k : {k : X → G // (∀ x ∈ B, k x = 1) ∧ ρ.gauge k = ρ}) (x : t) => k.1 x) ?_
  rintro ⟨k, _, hk⟩ ⟨k', _, hk'⟩ h
  refine Subtype.ext (funext fun y => ?_)
  obtain ⟨x, hx, hy⟩ : ∃ x ∈ t, y ∈ pathComponent x := by
    simpa only [Set.mem_iUnion, exists_prop] using ht (Set.mem_univ y)
  obtain ⟨γ⟩ : Joined x y := hy
  have e : k x = k' x := congrFun h ⟨x, hx⟩
  exact (gauge_apply_eq_of_gauge_eq hk γ).trans
    ((congrArg (fun g => (ρ.toFun γ)⁻¹ * g * ρ.toFun γ) e).trans
      (gauge_apply_eq_of_gauge_eq hk' γ).symm)

end FiniteGauge

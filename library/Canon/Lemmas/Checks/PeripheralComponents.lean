/-
The peripheral structure is given by the fundamental groups of the components of the boundary.
-/
import Canon.Lemmas.FundamentalGroup.Peripheral
import Canon.Lemmas.TopManifold.Basic

/-!
# The subgroups of the components of the boundary

A component of the boundary of a connected manifold has a fundamental group of its own. Its images
along all paths to the base point, from all points of the component, are one conjugacy class of
subgroups, and the peripheral structure is the set of these classes, one for every component.

## Main results

* `Checks.PeripheralComponents.peripheralStructure_eq`: the peripheral structure, component by
  component.
-/

open FundamentalGroup TopManifold

namespace Checks.PeripheralComponents

variable {X : Type*} [TopologicalSpace X]

/-- A loop of a subset stays in the component of its base point, so the component carries the same
subgroup as the subset. -/
theorem peripheralSubgroup_component (A : Set X) {a x : X} (b : connectedComponentIn A a)
    (γ : Path (b : X) x) :
    peripheralSubgroupB (connectedComponentIn A a) b γ =
      peripheralSubgroupB A ⟨b, connectedComponentIn_subset A a b.2⟩ γ := by
  refine le_antisymm (peripheralSubgroup_mono (connectedComponentIn_subset A a) b γ) fun g hg => ?_
  obtain ⟨l, rfl⟩ := (mem_peripheralSubgroup_iff_exists_loop _ _ _ _).1 hg
  have h : ∀ t, (l t : X) ∈ connectedComponentIn A a := fun t =>
    (connectedComponentIn_eq b.2).ge <|
      (isPreconnected_range (continuous_subtype_val.comp l.continuous)).subset_connectedComponentIn
        ⟨0, congrArg Subtype.val l.source⟩ (Set.range_subset_iff.2 fun t => (l t).2) ⟨t, rfl⟩
  exact (mem_peripheralSubgroup_iff_exists_loop _ _ _ _).2
    ⟨{ toFun := fun t => ⟨l t, h t⟩
       continuous_toFun := (continuous_subtype_val.comp l.continuous).subtype_mk _
       source' := Subtype.ext (show (l 0 : X) = b from congrArg Subtype.val l.source)
       target' := Subtype.ext (show (l 1 : X) = b from congrArg Subtype.val l.target) }, rfl⟩

/-- **The peripheral structure of a connected manifold.**  Its members are given by the components
`C` of the boundary: that of `C` consists of the images of the fundamental groups `π₁(C, b)` in
`π₁(X, x)`, for all points `b` of `C` and all paths from `b` to `x`. -/
theorem peripheralStructure_eq [PathConnectedSpace X] (n : ℕ) (x : X) :
    peripheralStructureB (n + 1) X x = Set.range fun a : boundary (n + 1) X =>
      {K | ∃ (b : connectedComponentIn (boundary (n + 1) X) (a : X)) (γ : Path (b : X) x),
        K = (FundamentalGroup.map ⟨((↑) : connectedComponentIn _ _ → X), continuous_subtype_val⟩
          b).range.map (fundamentalGroupMulEquivOfPath γ).toMonoidHom} := by
  choose e he using fun a : boundary (n + 1) X => exists_chart_boundary a
  let : ChartedSpace (EuclideanSpace ℝ (Fin n)) (boundary (n + 1) X) :=
    { atlas := Set.range e, chartAt := e, mem_chart_source := he,
      chart_mem_atlas := Set.mem_range_self }
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin n)) (boundary (n + 1) X)
  ext S
  refine mem_peripheralClasses_iff.trans (exists_congr fun a => ?_)
  rw [and_iff_right ⟨PathConnectedSpace.somePath _ _⟩, eq_comm]
  refine Eq.congr_left (Set.ext fun K => ⟨?_, ?_⟩)
  · rintro ⟨γ, rfl⟩
    exact ⟨⟨a, mem_connectedComponentIn a.2⟩, γ,
      (peripheralSubgroup_component (boundary (n + 1) X) ⟨a, mem_connectedComponentIn a.2⟩ γ).symm⟩
  · rintro ⟨b, γ, rfl⟩
    have hb : (⟨b, connectedComponentIn_subset _ _ b.2⟩ : boundary (n + 1) X) ∈
        pathComponent a := by
      obtain ⟨c, hc, h⟩ := (connectedComponentIn_eq_image a.2).le b.2
      rw [pathComponent_eq_connectedComponent]
      exact (Subtype.ext h : c = ⟨b, _⟩) ▸ hc
    exact ⟨_, (peripheralSubgroup_component _ b γ).trans
      (peripheralSubgroup_path_in _ hb.some γ).symm⟩

end Checks.PeripheralComponents

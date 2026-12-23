/-
Local cocycles with trivial holonomy have a potential.
-/
import Canon.Lemmas.Covering.LocalCocycle

/-!
# The potential of a local cocycle

The covering of a local cocycle with trivial holonomy has a section, whose values are a potential.

## Main results

* `IsLocalCocycle.exists_potential`: a cocycle with trivial holonomy has a potential.
-/

open Filter
open scoped Topology

/-- A local cocycle with trivial holonomy is, near each point, the quotient of the values of
one function. -/
theorem IsLocalCocycle.exists_potential {X : Type*} [TopologicalSpace X] [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] {G : Type*} [Group G] {φ : X → X → G} (hφ : IsLocalCocycle φ)
    (x₀ : X) (h : hφ.holonomy x₀ = 1) :
    ∃ g : X → G, ∀ x, ∀ᶠ y in 𝓝 x, g y = g x * φ x y := by
  have hcov := hφ.isCoveringMap
  have hmon : ∀ p : FundamentalGroup X x₀,
      (hcov.monodromy p ⟨⟨x₀, 1⟩, rfl⟩).1 = (⟨x₀, 1⟩ : IsLocalCocycle.Total φ) := fun p => by
    have hval : (hcov.monodromy p ⟨⟨x₀, 1⟩, rfl⟩).1.value = 1 :=
      inv_eq_one.1 (DFunLike.congr_fun h p)
    exact IsLocalCocycle.Total.ext (hcov.monodromy p ⟨⟨x₀, 1⟩, rfl⟩).2 hval
  obtain ⟨s, ⟨-, hs⟩, -⟩ := hcov.existsUnique_continuousMap_lifts_of_range_le
    (f := ContinuousMap.id X) (a₀ := x₀) (e₀ := (⟨x₀, 1⟩ : IsLocalCocycle.Total φ)) rfl (by
      rintro p -
      induction p using Path.Homotopic.Quotient.ind with | mk γ =>
      let Γ := hcov.liftPath γ.toContinuousMap ⟨x₀, 1⟩ γ.source
      refine ⟨Path.Homotopic.Quotient.mk
        ⟨Γ, hcov.liftPath_zero .., hmon (Path.Homotopic.Quotient.mk γ)⟩, ?_⟩
      refine (FundamentalGroup.mapOfEq_apply ..).trans
        (congrArg Path.Homotopic.Quotient.mk (Path.ext ?_))
      exact hcov.liftPath_lifts γ.toContinuousMap ⟨x₀, 1⟩ γ.source)
  have hsp : ∀ x, (s x).point = x := fun x => congrFun hs x
  refine ⟨fun x => (s x).value, fun x => ?_⟩
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 (hφ.trans x)
  have hO : IsOpen {e : IsLocalCocycle.Total φ |
      e.point ∈ U ∧ e.value = (s x).value * φ x e.point} := by
    rintro ⟨y, k⟩ ⟨hy : y ∈ U, rfl : k = (s x).value * φ x y⟩
    filter_upwards [hUo.mem_nhds hy, hU y hy] with z hz hz'
    exact ⟨hz, by simp only [hz', mul_assoc]⟩
  have hmem : s x ∈ {e : IsLocalCocycle.Total φ |
      e.point ∈ U ∧ e.value = (s x).value * φ x e.point} := by
    refine ⟨?_, ?_⟩ <;> rw [hsp]
    · exact hxU
    · rw [hφ.self, mul_one]
  filter_upwards [s.continuous.continuousAt.preimage_mem_nhds (hO.mem_nhds hmem)] with y hy
  have := hy.2
  rwa [hsp] at this

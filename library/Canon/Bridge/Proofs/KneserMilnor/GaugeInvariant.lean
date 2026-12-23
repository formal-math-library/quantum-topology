/-
A finite invariant separating transports up to gauge.
-/
import Canon.Lemmas.Covering.GaugeClassesFinite

/-!
# A finite invariant of path transports

On a compact, locally path-connected, semilocally simply connected space the values of a path
transport on finitely many paths determine it up to a gauge transformation.

* `KneserMilnor.exists_gaugeInvariant`.
-/

open Set

noncomputable section

universe u v

namespace KneserMilnor

/-- Finitely many values of a path transport with values in a finite group determine it up to a
gauge transformation. -/
theorem exists_gaugeInvariant {X : Type u} [TopologicalSpace X] [CompactSpace X] [R1Space X]
    [LocallyPathConnectedSpace X] (hX : SemilocallySimplyConnected X) (G : Type v) [Group G]
    [Finite G] :
    ∃ (κ : Type (max u v)) (_ : Finite κ) (T : PathTransport X G → κ),
      ∀ τ τ', T τ = T τ' → ∃ h, τ' = τ.gauge h := by
  classical
  obtain ⟨t, V, hVo, hpc, hc, ht, hV⟩ := hX.exists_finite_cover
  let r : ∀ (c x : X), x ∈ V c → Path c x := RelSimplyConnectedCover.refPath hpc hc
  refine ⟨(t × t → G), inferInstance, fun ρ p =>
    if hne : (V p.1 ∩ V p.2).Nonempty then
      ρ.toFun ((r p.1 hne.some hne.some_mem.1).trans (r p.2 hne.some hne.some_mem.2).symm)
    else 1, fun τ τ' he => ?_⟩
  have hcov : ∀ x, ∃ c ∈ (t : Set X), x ∈ V c := fun x => by
    have hx : x ∈ ⋃ c ∈ t, V c := ht ▸ mem_univ x
    obtain ⟨c, hct, hxc⟩ := mem_iUnion₂.mp hx
    exact ⟨c, hct, hxc⟩
  obtain ⟨h, -, hh⟩ := PathTransport.exists_eq_gauge_of_cover hVo hpc hc hcov hV τ τ' (by
    intro j hj k hk hne γ hγ
    have hγ' : γ.Homotopic
        ((r j hne.some hne.some_mem.1).trans (r k hne.some hne.some_mem.2).symm) :=
      hV j k hne _ _ hγ fun u => by
        have hu : ((r j hne.some hne.some_mem.1).trans (r k hne.some hne.some_mem.2).symm) u ∈
            range ((r j hne.some hne.some_mem.1).trans (r k hne.some hne.some_mem.2).symm) :=
          mem_range_self u
        rw [Path.trans_range, Path.symm_range] at hu
        rcases hu with ⟨u', hu'⟩ | ⟨u', hu'⟩
        · exact Or.inl (hu' ▸ RelSimplyConnectedCover.refPath_mem hpc hc _ _ _ u')
        · exact Or.inr (hu' ▸ RelSimplyConnectedCover.refPath_mem hpc hc _ _ _ u')
    have e := congrFun he (⟨j, hj⟩, ⟨k, hk⟩)
    rw [τ.map_homotopic hγ', τ'.map_homotopic hγ']
    simpa only [dif_pos hne] using e)
  exact ⟨h, hh⟩

end KneserMilnor

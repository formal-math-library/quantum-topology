/-
The kernel of the top map of a Lagrangian cobordism with an empty bottom surface.
-/
import Canon.Lemmas.FiniteTypeFoundations.Examples.NotLagrangian
import Canon.Lemmas.FiniteTypeFoundations.Topology.LagrangianTangle

/-!
# The kernel of the top map

The meridians of the components of a bottom-top tangle in a homology cube are independent, and in
a Lagrangian cobordism from `F_g` to `F_0` the classes of `A_g` die. So what dies from the top of
such a cobordism lies in `A_g`.

## Main results

* `FiniteTypeFoundations.Cobordism.IsLagrangian.comap_top_le`.
-/

noncomputable section

namespace FiniteTypeFoundations

/-- **The kernel of the top map** of a Lagrangian cobordism to `F_0` lies in the Lagrangian of the
top surface. -/
theorem Cobordism.IsLagrangian.comap_top_le {g : ℕ} {N : Cobordism g 0} (hN : N.IsLagrangian) :
    ((surfaceLagrangian 0).map (firstHomologyMap N.bottom)).comap (firstHomologyMap N.top) ≤
      surfaceLagrangian g := by
  intro z hz
  have := subsingleton_firstHomology_surface_zero
  have hbot : ∀ u ∈ (surfaceLagrangian 0).map (firstHomologyMap N.bottom), u = 0 := by
    rintro _ ⟨a, -, rfl⟩
    rw [Subsingleton.elim a 0, map_zero]
  have hc := add_sum_betaLoop_mem z
  have h0 : ∑ i, Windings.winding (Windings.alongMap i) z • N.meridianClass (.inl i) = 0 := by
    have := hbot _ (hN.2 (Submodule.mem_map_of_mem hc))
    rw [map_add, hbot _ hz, zero_add, map_sum] at this
    rw [← this]
    exact Finset.sum_congr rfl fun i _ => (map_zsmul ..).symm
  obtain ⟨T, hT, hTN⟩ := hN.exists_presents_isHomologyCube
  have h := hTN.meridianClass_independent hT
    (Sum.elim (fun i => Windings.winding (Windings.alongMap i) z) fun j => j.elim0)
    (by simpa [Fintype.sum_sum_type] using h0)
  simp only [Sum.forall, Sum.elim_inl] at h
  simpa [h.1] using hc

end FiniteTypeFoundations

end

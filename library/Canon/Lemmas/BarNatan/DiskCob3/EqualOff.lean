/-
Surfaces that agree with a cobordism near the boundary of the cylinder.
-/
import Canon.BarNatan.Bracket.DiskCob3

/-!
# Surfaces that agree with a cobordism near the boundary

## Main results

* `BarNatan.DiskCob3.IsCobordism.of_eq_off`: a surface that agrees with a cobordism outside a
  compact set inside the cylinder is a cobordism if it is locally flat.
-/

open Set Metric Topology Filter TopManifold

namespace BarNatan.DiskCob3

open CylinderCobordism (solidCylinder)

variable {B : Set ℂ} {S S' : DiskCob3 B} {C C' : Set (ℂ × ℝ)}

/-- A closed set that agrees with a cobordism outside a compact set inside the cylinder, and that is
locally flat at its points in this compact set, is a cobordism. -/
theorem IsCobordism.of_eq_off (hC : IsCobordism S S' C) {L : Set (ℂ × ℝ)} (hL : IsCompact L)
    (hLi : L ⊆ interior solidCylinder) (h : ∀ p ∉ L, (p ∈ C' ↔ p ∈ C)) (hc : IsClosed C')
    (hflat : ∀ p ∈ C', p ∈ L → HasFlatChartAt 3 2 C' p) : IsCobordism S S' C' := by
  have hsub : C' ⊆ solidCylinder := fun p hp => by
    by_cases hpL : p ∈ L
    · exact interior_subset (hLi hpL)
    · exact hC.subset_solidCylinder ((h p hpL).1 hp)
  have hK : IsCompact solidCylinder := (isCompact_closedBall _ _).prod isCompact_Icc
  have hoff : ∀ f : ℂ × ℝ → ℝ, Continuous f → ∀ a, (∀ p ∈ L, f p ≠ a) → ∀ᶠ t in 𝓝 a,
      ∀ p, f p = t → p ∉ L := fun f hf a ha => by
    have : IsOpen (f '' L)ᶜ := (hL.image hf).isClosed.isOpen_compl
    filter_upwards [this.mem_nhds fun ⟨p, hp, hpa⟩ => ha p hp hpa] with t ht p hpt hp
    exact ht ⟨p, hp, hpt⟩
  refine ⟨hK.of_isClosed_subset hc hsub, hsub, fun p hp hpi => ?_, ?_, ?_, ?_⟩
  · by_cases hpL : p ∈ L
    · exact hflat p hp hpL
    · refine (hC.isFlat p ((h p hpL).1 hp) hpi).of_inter_eq hL.isClosed.isOpen_compl hpL ?_
      ext q
      exact and_congr_left fun hq => (h q hq).symm
  · filter_upwards [hC.top, nhdsWithin_le_nhds (hoff Prod.snd continuous_snd 1 fun p hp =>
      (mem_interior_solidCylinder.1 (hLi hp)).2.2.ne)] with t ht ht' z
    rw [h _ (ht' (z, t) rfl), ht]
  · filter_upwards [hC.bottom, nhdsWithin_le_nhds (hoff Prod.snd continuous_snd 0 fun p hp =>
      (mem_interior_solidCylinder.1 (hLi hp)).2.1.ne')] with t ht ht' z
    rw [h _ (ht' (z, t) rfl), ht]
  · have h0 : ∀ᶠ r : ℝ in 𝓝 1, 0 < r := lt_mem_nhds one_pos
    filter_upwards [hC.wall, nhdsWithin_le_nhds h0, nhdsWithin_le_nhds
      (hoff (fun p => ‖p.1‖) (by fun_prop) 1 fun p hp =>
        (mem_interior_solidCylinder.1 (hLi hp)).1.ne)] with r hr hr0 hr' b hb t ht
    rw [h _ (hr' (r • b, t) ?_), hr b hb t ht]
    rw [norm_smul, mem_sphere_zero_iff_norm.1 hb, mul_one, Real.norm_of_nonneg hr0.le]

end BarNatan.DiskCob3

/-
A net that cuts a circle cleanly leaves the disc.
-/
import Canon.Lemmas.DefectTQFT.FRS.Net.Move

/-!
# The outer side of a clean cut

* `DefectTQFT.Net.CutsCleanly.frequently_notMem_carrier`: at each of its points on the circle the
  net has points outside the disc, as near as wished.
-/

open Set Metric Topology Filter
open scoped Manifold ContDiff RealInnerProductSpace

namespace DefectTQFT.Net

noncomputable section

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]

/-- **Clean cuts leave the disc**: near each point of the circle in `G` are points of `G` outside
the disc. -/
theorem CutsCleanly.frequently_notMem_carrier {M G : Set X} {D : Disc X}
    (h : CutsCleanly M G D) {p : X} (hp : p ∈ G ∩ D.rim) :
    ∃ᶠ y in 𝓝 p, y ∈ G ∧ y ∉ D.carrier := by
  obtain ⟨E, θ, hEc, hEp, hstar, hout, -⟩ := h.crossing p hp
  set u := D.coord p - D.centre with hu
  have hcd : ∀ y, E.coord y = D.coord y := fun y => by rw [Disc.coord, hEc]; rfl
  have hcen : E.centre = D.centre + u := by
    have := E.coord_centrePt
    rw [hEp, hcd] at this
    rw [← this, hu, add_sub_cancel]
  set γ : ℝ → Plane := fun ρ => polar E.centre ρ (θ 0 ρ) with hγ
  have hmem : ∀ ρ ∈ Icc 0 E.radius, γ ρ ∈ closedBall E.centre E.radius ∩ upper := fun ρ hρ => by
    have hr : γ ρ ∈ rays E.centre θ E.radius :=
      Or.inr (mem_iUnion.2 ⟨0, mem_image_of_mem _ hρ⟩)
    exact ⟨rays_subset_closedBall _ _ E.radius_pos.le hr, hstar.rays_subset_upper hr⟩
  have htend : Tendsto (fun ρ => E.coord.symm (γ ρ)) (𝓝[>] 0) (𝓝 p) := by
    have hc : ContinuousOn (fun ρ => E.coord.symm (γ ρ)) (Icc 0 E.radius) :=
      E.continuousOn_coord_symm.comp
        (continuous_polar _ continuous_id (hstar.continuous 0)).continuousOn hmem
    have h0 := (hc 0 (left_mem_Icc.2 E.radius_pos.le)).tendsto
    have hval : E.coord.symm (γ 0) = p := by
      rw [hγ]
      simp only [polar_zero]
      exact hEp
    rw [hval] at h0
    exact h0.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsGT E.radius_pos))
  refine htend.frequently (Eventually.frequently ?_)
  have hpos : ∀ᶠ ρ in 𝓝 (0 : ℝ), 0 < ρ + 2 * ⟪dir (θ 0 ρ), u⟫ := by
    refine (continuous_id.add (continuous_const.mul
      ((continuous_dir.comp (hstar.continuous 0)).inner continuous_const))).continuousAt.preimage_mem_nhds
      (Ioi_mem_nhds ?_)
    simpa using hout
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hpos,
    Ioc_mem_nhdsGT E.radius_pos] with ρ hρ0 hρp hρE
  have hρI : ρ ∈ Icc 0 E.radius := Ioc_subset_Icc_self hρE
  have hy : E.coord.symm (γ ρ) ∈ E.carrier := by
    rw [E.carrier_eq_image]
    exact mem_image_of_mem _ (hmem ρ hρI)
  have hcy : E.coord (E.coord.symm (γ ρ)) = γ ρ :=
    E.coord.right_inv (E.mem_target (hmem ρ hρI).1 (hmem ρ hρI).2)
  refine ⟨(hstar.mem_iff hy).2 (hcy.symm ▸ Or.inr (mem_iUnion.2 ⟨0, mem_image_of_mem _ hρI⟩)),
    fun hD => ?_⟩
  have h1 : dist (γ ρ) D.centre ≤ dist (D.coord p) D.centre := by
    rw [mem_sphere.1 hp.2.2, ← hcy, hcd]
    exact mem_closedBall.1 hD.2
  rw [dist_eq_norm, dist_eq_norm, ← hu, hγ] at h1
  simp only [polar, hcen, add_assoc, add_sub_cancel_left] at h1
  have h2 : ‖u + ρ • dir (θ 0 ρ)‖ ^ 2 ≤ ‖u‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [norm_add_sq_real, norm_smul, norm_dir, mul_one, Real.norm_eq_abs, sq_abs,
    real_inner_smul_right, real_inner_comm] at h2
  nlinarith [show (0 : ℝ) < ρ from hρ0]

end

end DefectTQFT.Net

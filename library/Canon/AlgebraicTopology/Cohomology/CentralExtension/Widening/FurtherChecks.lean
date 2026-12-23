import Canon.AlgebraicTopology.Cohomology.CentralExtension


open scoped Manifold ContDiff

namespace LoopGroup.CentralExtension

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] {HG : Type*}
  [TopologicalSpace HG] {I : ModelWithCorners ℝ EG HG} {G : Type*} [TopologicalSpace G]
  [ChartedSpace HG G] [Group G] [LieGroup I ∞ G]
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {l : ℕ} (L : LoopGroup.CentralExtension I G l E)
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

theorem energyEigenspace_twist (ρ ρ' : L.EnergyExtension →* (V →L[ℂ] V))
    (h : ∀ w : Circle,
      ρ' (L.energyCircle w) = (w : ℂ) • ρ (L.energyCircle w))
    (n : ℤ) : L.energyEigenspace ρ' (n + 1) = L.energyEigenspace ρ n := by
  have key : ∀ (w : Circle) (v : V),
      ρ' (L.energyCircle w) v = ((w : ℂ) ^ (n + 1)) • v ↔
        ρ (L.energyCircle w) v = ((w : ℂ) ^ n) • v := by
    intro w v
    rw [h w, smul_apply, zpow_add_one₀ (Circle.coe_ne_zero w),
      mul_comm ((w : ℂ) ^ n), mul_smul]
    exact smul_right_inj (Circle.coe_ne_zero w)
  ext v
  simp only [energyEigenspace, Submodule.mem_iInf, LinearMap.mem_ker,
    ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.toLinearMap_smul,
    ContinuousLinearMap.coe_id, LinearMap.sub_apply, ContinuousLinearMap.coe_coe,
    LinearMap.smul_apply, LinearMap.id_coe, id_eq, sub_eq_zero]
  exact forall_congr' fun w => key w v

theorem energyEigenspace_shift (ρ ρ' : L.EnergyExtension →* (V →L[ℂ] V))
    (h : ∀ g, ρ' g = ((g.right : Circle) : ℂ) • ρ g)
    (n : ℤ) : L.energyEigenspace ρ' (n + 1) = L.energyEigenspace ρ n :=
  L.energyEigenspace_twist ρ ρ' (fun w => h (L.energyCircle w)) n

end LoopGroup.CentralExtension

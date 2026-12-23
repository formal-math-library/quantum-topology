import Canon.AlgebraicTopology.Operad.LittleCubes.Widening.FurtherChecks

namespace Operad.LittleCube

variable {n : ℕ}

/-- The map `toFun c : t ↦ (hi - lo) * t + lo` of a little cube is continuous on `ℝⁿ`.
Catalogue: ht-def-little-cube-little-cubes-operad. -/
theorem continuous_toFun (c : LittleCube n) : Continuous c.toFun :=
  continuous_pi fun i ↦ (continuous_const.mul (continuous_apply i)).add continuous_const

/-- The restriction `Jⁿ → Jⁿ` of `toFun c` to the open unit cube `Jⁿ = (0, 1)ⁿ`, followed by the
inclusion `Jⁿ ⊆ ℝⁿ`, is the restriction of `toFun c` to `Jⁿ` with values in `ℝⁿ`, the map of
`LittleCube.range_restrict_toFun`.
Catalogue: ht-def-little-cube-little-cubes-operad. -/
theorem val_comp_restrict_toFun (c : LittleCube n) :
    Subtype.val ∘ Set.MapsTo.restrict c.toFun _ _ c.toFun_mapsTo_openCube =
      (Set.univ.pi fun _ : Fin n ↦ Set.Ioo (0 : ℝ) 1).domRestrict c.toFun :=
  rfl

/-- For every `n`, the topology on the little `n`-cubes induced by the corners `(lo, hi)` equals
the topology induced by the map that sends a little cube `c` to the restriction of `toFun c` to
the open unit cube `Jⁿ = (0, 1)ⁿ`, regarded as a continuous map `Jⁿ → Jⁿ`, when the continuous
maps `Jⁿ → Jⁿ` carry the compact-open topology.
Catalogue: ht-def-little-cube-little-cubes-operad. -/
theorem topology_eq_induced_compactOpen (n : ℕ) :
    (inferInstance : TopologicalSpace (LittleCube n)) =
      TopologicalSpace.induced
        (fun c : LittleCube n ↦ (⟨Set.MapsTo.restrict c.toFun _ _ c.toFun_mapsTo_openCube,
          Continuous.restrict c.toFun_mapsTo_openCube c.continuous_toFun⟩ :
            C(Set.univ.pi fun _ : Fin n ↦ Set.Ioo (0 : ℝ) 1,
              Set.univ.pi fun _ : Fin n ↦ Set.Ioo (0 : ℝ) 1)))
        ContinuousMap.compactOpen := by
  have hmem : ∀ s : ℝ, 0 < s → s < 1 →
      (fun _ : Fin n ↦ s) ∈ Set.univ.pi fun _ : Fin n ↦ Set.Ioo (0 : ℝ) 1 :=
    fun s h0 h1 ↦ Set.mem_univ_pi.2 fun _ ↦ ⟨h0, h1⟩
  have hc : Continuous fun c : LittleCube n ↦ (c.lo, c.hi) := continuous_induced_dom
  have hlo : Continuous fun c : LittleCube n ↦ c.lo := continuous_fst.comp hc
  have hhi : Continuous fun c : LittleCube n ↦ c.hi := continuous_snd.comp hc
  have hev : ∀ (s : ℝ) (h0 : 0 < s) (h1 : s < 1),
      Continuous fun f : C(Set.univ.pi fun _ : Fin n ↦ Set.Ioo (0 : ℝ) 1,
          Set.univ.pi fun _ : Fin n ↦ Set.Ioo (0 : ℝ) 1) ↦
        ((f ⟨_, hmem s h0 h1⟩ : Set.univ.pi fun _ : Fin n ↦ Set.Ioo (0 : ℝ) 1) : Fin n → ℝ) :=
    fun s h0 h1 ↦ continuous_subtype_val.comp (continuous_eval_const _)
  have hp := hev (1 / 4) (by norm_num) (by norm_num)
  have hq := hev (3 / 4) (by norm_num) (by norm_num)
  refine Topology.IsInducing.eq_induced ?_
  refine Topology.IsInducing.of_comp ?_ (g := fun f ↦
    (fun i ↦ (3 * (f ⟨_, hmem (1 / 4) (by norm_num) (by norm_num)⟩ :
        Set.univ.pi fun _ : Fin n ↦ Set.Ioo (0 : ℝ) 1).1 i -
      (f ⟨_, hmem (3 / 4) (by norm_num) (by norm_num)⟩ :
        Set.univ.pi fun _ : Fin n ↦ Set.Ioo (0 : ℝ) 1).1 i) / 2,
     fun i ↦ (3 * (f ⟨_, hmem (3 / 4) (by norm_num) (by norm_num)⟩ :
        Set.univ.pi fun _ : Fin n ↦ Set.Ioo (0 : ℝ) 1).1 i -
      (f ⟨_, hmem (1 / 4) (by norm_num) (by norm_num)⟩ :
        Set.univ.pi fun _ : Fin n ↦ Set.Ioo (0 : ℝ) 1).1 i) / 2)) ?_ ?_
  ·
    refine ContinuousMap.continuous_of_continuous_uncurry _ (continuous_induced_rng.2 ?_)
    refine continuous_pi fun i ↦ ?_
    exact ((((continuous_apply i).comp hhi).comp continuous_fst).sub
      (((continuous_apply i).comp hlo).comp continuous_fst)).mul
      ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)) |>.add
      (((continuous_apply i).comp hlo).comp continuous_fst)
  · exact .prodMk
      (continuous_pi fun i ↦ ((((continuous_apply i).comp hp).const_mul 3).sub
        ((continuous_apply i).comp hq)).div_const 2)
      (continuous_pi fun i ↦ ((((continuous_apply i).comp hq).const_mul 3).sub
        ((continuous_apply i).comp hp)).div_const 2)
  · convert Topology.IsInducing.induced fun c : LittleCube n ↦ (c.lo, c.hi) using 1
    · rfl
    funext c
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;>
      simp only [Function.comp_apply, ContinuousMap.coe_mk, Set.MapsTo.val_restrict_apply,
        toFun] <;> ring

end Operad.LittleCube

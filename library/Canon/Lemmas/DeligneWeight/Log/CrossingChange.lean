/-
The vector fields of the branches of a normal crossings divisor in two crossing charts.
-/
import Canon.Lemmas.DeligneWeight.Log.Local

/-!
# Change of crossing charts

Let `G` be a holomorphic change of coordinates that takes the coordinate hyperplane `j` to the
coordinate hyperplane `j'`.  On this hyperplane it takes the vector field `z_j ∂/∂z_j` to the vector
field `z_j' ∂/∂z_j'`, as a logarithmic vector field.

## Main results

* `FurtherNotions.DeligneWeight.logMap_single`
-/

open Topology Filter Set

noncomputable section

namespace FurtherNotions.DeligneWeight

variable {d : ℕ} {T T' : Finset (Fin d)} {G : OpenPartialHomeomorph (Fin d → ℂ) (Fin d → ℂ)}
  {A : (Fin d → ℂ) → (Fin d → ℂ) →L[ℂ] Fin d → ℂ} {j j' : Fin d} {z : Fin d → ℂ}

/-- The coordinates of the logarithmic derivative of a change of coordinates. -/
theorem logMap_apply (hA : ∀ v, anchor T' (G z) (A z v) = fderiv ℂ G z (anchor T z v)) (hj : j ∈ T)
    (k : Fin d) : (if k ∈ T' then G z k else 1) * A z (Pi.single j 1) k =
      z j * fderiv ℂ G z (Pi.single j 1) k := by
  have h1 : anchor T z (Pi.single j 1) = z j • Pi.single j 1 := by
    ext i
    rw [anchor_apply]
    by_cases hi : i = j
    · subst hi
      simp [hj]
    · simp [hi]
  have h := congrFun (hA (Pi.single j 1)) k
  rw [anchor_apply, h1, map_smul] at h
  exact h

/-- The derivative of the coordinate `j'` in the direction of the coordinate `j` is not zero on the
hyperplane. -/
theorem fderiv_single_ne_zero (hz : z ∈ G.source) (hG : DifferentiableAt ℂ G z)
    (hG' : DifferentiableAt ℂ G.symm (G z)) (hzj : z j = 0)
    (h : ∀ᶠ y in 𝓝 z, y j = 0 → G y j' = 0) : fderiv ℂ G z (Pi.single j 1) j' ≠ 0 := by
  intro h0
  -- the derivative of the coordinate `j'` is zero on the hyperplane, so it is zero
  have h1 : ∀ v : Fin d → ℂ, fderiv ℂ G z v j' = 0 := fun v => by
    have h2 : v = v j • Pi.single j 1 + (v - v j • Pi.single j 1) := by abel
    set u := v - v j • Pi.single j 1 with hu
    have huj : u j = 0 := by simp [hu]
    have hl : HasDerivAt (fun t : ℂ => z + t • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const u).const_add z
    have hGz : HasFDerivAt (fun y => G y j') ((ContinuousLinearMap.proj j').comp (fderiv ℂ G z))
        (z + (0 : ℂ) • u) := by
      rw [zero_smul, add_zero]
      exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) j').hasFDerivAt.comp z
        hG.hasFDerivAt
    have hc : Tendsto (fun t : ℂ => z + t • u) (𝓝 0) (𝓝 z) := by
      simpa using hl.continuousAt.tendsto
    have h4 : (fun t : ℂ => G (z + t • u) j') =ᶠ[𝓝 0] fun _ => 0 :=
      (hc.eventually h).mono fun t ht => ht (by simp [hzj, huj])
    have h5 : HasDerivAt (fun t : ℂ => G (z + t • u) j') (fderiv ℂ G z u j') 0 :=
      HasFDerivAt.comp_hasDerivAt (l := fun y => G y j') (f := fun t : ℂ => z + t • u) 0 hGz hl
    have h3 := h5.unique ((hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq h4)
    rw [h2, map_add, map_smul, Pi.add_apply, Pi.smul_apply, h0, h3, smul_zero, add_zero]
  have hG'' : HasFDerivAt G (fderiv ℂ G z) (G.symm (G z)) := by
    rw [G.left_inv hz]
    exact hG.hasFDerivAt
  have h2 := (hG''.comp (G z) hG'.hasFDerivAt).unique
    ((hasFDerivAt_id (𝕜 := ℂ) (G z)).congr_of_eventuallyEq
      (eventually_of_mem (G.open_target.mem_nhds (G.map_source hz)) fun y hy => G.right_inv hy))
  have h3 := congrFun (DFunLike.congr_fun h2 (Pi.single j' 1)) j'
  rw [ContinuousLinearMap.comp_apply, h1] at h3
  simp at h3

/-- **A change of crossing charts respects the vector fields of the branches**: on a branch it takes
the vector field of this branch in one chart to that in the other one. -/
theorem logMap_single (hG : DifferentiableOn ℂ G G.source)
    (hG' : DifferentiableOn ℂ G.symm G.target) (hz : z ∈ G.source)
    (hA : ∀ᶠ y in 𝓝 z, ContinuousAt A y ∧
      ∀ v, anchor T' (G y) (A y v) = fderiv ℂ G y (anchor T y v)) (hj : j ∈ T) (hj' : j' ∈ T')
    (hzj : z j = 0) (h : ∀ᶠ y in 𝓝 z, y j = 0 ↔ G y j' = 0) :
    A z (Pi.single j 1) = Pi.single j' 1 := by
  have hGz : DifferentiableAt ℂ G z := hG.differentiableAt (G.open_source.mem_nhds hz)
  have hGz' : DifferentiableAt ℂ G.symm (G z) :=
    hG'.differentiableAt (G.open_target.mem_nhds (G.map_source hz))
  have hAk : ∀ k, ContinuousAt (fun y => A y (Pi.single j 1) k) z := fun k =>
    (continuous_apply k).continuousAt.comp (hA.self_of_nhds.1.clm_apply continuousAt_const)
  funext k
  by_cases hk : k = j'
  · subst hk
    rw [Pi.single_eq_same]
    let c : ℂ → Fin d → ℂ := fun t => z + t • Pi.single j 1
    have hc : HasDerivAt c (Pi.single j 1) 0 := by
      have := ((hasDerivAt_id (0 : ℂ)).smul_const (Pi.single j (1 : ℂ) : Fin d → ℂ)).const_add z
      rwa [one_smul] at this
    have hc0 : c 0 = z := by simp [c]
    have hct : Tendsto c (𝓝 0) (𝓝 z) := by
      have := hc.continuousAt.tendsto
      rwa [hc0] at this
    set D := fderiv ℂ G z (Pi.single j 1) k with hD
    have hD0 : D ≠ 0 := fderiv_single_ne_zero hz hGz hGz' hzj (h.mono fun y hy => hy.1)
    -- the quotient of the coordinate by the parameter
    have h1 : HasDerivAt (fun t => G (c t) k) D 0 := by
      have h2 : HasFDerivAt (fun y => G y k) ((ContinuousLinearMap.proj k).comp (fderiv ℂ G z))
          (c 0) := by
        rw [hc0]
        exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) k).hasFDerivAt.comp z
          hGz.hasFDerivAt
      exact h2.comp_hasDerivAt (0 : ℂ) hc
    have h0 : G (c 0) k = 0 := by
      rw [hc0]
      exact h.self_of_nhds.1 hzj
    have h2 : Tendsto (fun t => t⁻¹ * G (c t) k) (𝓝[≠] 0) (𝓝 D) := by
      have h3 := hasDerivAt_iff_tendsto_slope.1 h1
      refine h3.congr fun t => ?_
      rw [slope_def_field, h0, sub_zero, sub_zero, div_eq_inv_mul]
    have h3 : Tendsto (fun t => A (c t) (Pi.single j 1) k * (t⁻¹ * G (c t) k)) (𝓝[≠] 0)
        (𝓝 (A z (Pi.single j 1) k * D)) :=
      (((hAk k).tendsto.comp hct).mono_left nhdsWithin_le_nhds).mul h2
    have h4 : Tendsto (fun t => fderiv ℂ G (c t) (Pi.single j 1) k) (𝓝[≠] 0) (𝓝 D) := by
      have h5 : ContinuousAt (fderiv ℂ G) z :=
        ((StableMappingClass.Moduli.differentiableOn_fderiv G.open_source hG).differentiableAt
          (G.open_source.mem_nhds hz)).continuousAt
      have h6 : ContinuousAt (fun y => fderiv ℂ G y (Pi.single j 1) k) z :=
        (continuous_apply k).continuousAt.comp (h5.clm_apply continuousAt_const)
      exact (h6.tendsto.comp hct).mono_left nhdsWithin_le_nhds
    have h5 : A z (Pi.single j 1) k * D = D := by
      refine tendsto_nhds_unique h3 (h4.congr' ?_)
      filter_upwards [self_mem_nhdsWithin, (hct.eventually hA).filter_mono nhdsWithin_le_nhds]
        with t ht htA
      have h6 := logMap_apply htA.2 hj k
      rw [if_pos hj', show c t j = t by simp [c, hzj]] at h6
      have ht' : t ≠ 0 := ht
      field_simp
      linear_combination -h6
    exact mul_right_cancel₀ hD0 (h5.trans (one_mul D).symm)
  · rw [Pi.single_eq_of_ne hk]
    by_cases hkT : k ∈ T'
    · -- points of the branch where the coordinate `k` is not zero
      let w : ℂ → Fin d → ℂ := fun s => G z + s • Pi.single k 1
      have hw : Continuous w := by fun_prop
      have hw0 : w 0 = G z := by simp [w]
      have hwt : Tendsto w (𝓝 0) (𝓝 (G z)) := by
        have := hw.tendsto 0
        rwa [hw0] at this
      have hy : Tendsto (fun s => G.symm (w s)) (𝓝 0) (𝓝 z) := by
        have := (G.continuousAt_symm (G.map_source hz)).tendsto.comp hwt
        rwa [G.left_inv hz] at this
      refine tendsto_nhds_unique (((hAk k).tendsto.comp hy).mono_left
        (nhdsWithin_le_nhds (s := {0}ᶜ))) (tendsto_const_nhds.congr' ?_)
      have hne : ∀ᶠ s in 𝓝[≠] (0 : ℂ), G z k + s ≠ 0 := by
        by_cases hk0 : G z k = 0
        · filter_upwards [self_mem_nhdsWithin] with s hs
          rwa [hk0, zero_add]
        · have hc : ContinuousAt (fun s : ℂ => G z k + s) 0 := by fun_prop
          exact (hc.eventually_ne (by simpa using hk0)).filter_mono nhdsWithin_le_nhds
      filter_upwards [hne, ((hy.eventually (hA.and h)).and
        (hwt.eventually (G.open_target.eventually_mem (G.map_source hz)))).filter_mono
          nhdsWithin_le_nhds] with s hs ⟨⟨hsA, hsj⟩, hsG⟩
      have hGs : G (G.symm (w s)) = w s := G.right_inv hsG
      have h1 : G.symm (w s) j = 0 := hsj.2 (by
        rw [hGs]
        simp [w, Ne.symm hk, h.self_of_nhds.1 hzj])
      have h2 := logMap_apply hsA.2 hj k
      rw [if_pos hkT, h1, zero_mul, hGs, show w s k = G z k + s by simp [w]] at h2
      exact ((mul_eq_zero.1 h2).resolve_left hs).symm
    · have h1 := logMap_apply hA.self_of_nhds.2 hj k
      rwa [if_neg hkT, one_mul, hzj, zero_mul] at h1

end FurtherNotions.DeligneWeight

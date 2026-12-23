/-
Regular equations of the boundary exist and are unique up to positive factors.
-/
import Canon.DefectTQFT.FRS.Double
import Canon.Lemmas.DefectTQFT.Manifold.BoundaryRatio
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Regular equations of the boundary

Every second countable Hausdorff manifold with boundary is the region `0 ≤ h` of a smooth function
that vanishes exactly on the boundary, regularly: on the domain of a chart the first coordinate is
one, and a partition of unity adds them up. For surfaces these functions are those of
`DefectTQFT.FRS.IsBoundaryDefining`, and all of them arise from one by multiplication with positive
smooth functions.

* `Manifold.HalfSpace.exists_regular_equation`: existence, in every dimension.
* `DefectTQFT.FRS.exists_isBoundaryDefining`: existence on surfaces.
* `DefectTQFT.FRS.isBoundaryDefining_iff_exists_mul`: uniqueness up to a positive factor.
-/

open Set Filter
open scoped ContDiff Manifold Topology

namespace Manifold.HalfSpace

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]

/-- A smooth function that vanishes at the boundary point `x` and is, near `x`, at least a positive
multiple of the first coordinate of a chart has a nonzero differential there. -/
theorem mfderiv_ne_zero_of_coord_le {h ρ : M → ℝ} {x i : M} (hx : x ∈ (𝓡∂ n).boundary M)
    (hi : x ∈ (extChartAt (𝓡∂ n) i).source) (hh : ContMDiff (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ h) (h0 : h x = 0)
    (hρ : ContinuousAt ρ x) (hρ0 : 0 < ρ x)
    (hle : ∀ y, ρ y * extChartAt (𝓡∂ n) i y 0 ≤ h y) : mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) h x ≠ 0 := by
  intro hd
  set φ := extChartAt (𝓡∂ n) i with hφ
  have hx0 : φ x 0 = 0 :=
    (isBoundaryPoint_iff_extChartAt_apply_zero (by rwa [extChartAt_source] at hi)).1 hx
  -- the line into the manifold that is orthogonal to the boundary in the chart
  let l : ℝ → EuclideanSpace ℝ (Fin n) := fun t => φ x + t • EuclideanSpace.single 0 1
  have hl0 : l 0 = φ x := by simp [l]
  have hl1 (t : ℝ) : l t 0 = t := by simp [l, hx0]
  have hls : ContDiff ℝ ∞ l := by fun_prop
  have hlr : MapsTo l (Ici 0) (range (𝓡∂ n)) := fun t ht => by
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact (mem_Ici.1 ht).trans (hl1 t).ge
  have ht : ∀ᶠ t in 𝓝[Ici 0] (0 : ℝ), l t ∈ φ.target := by
    have := extChartAt_target_mem_nhdsWithin' (I := 𝓡∂ n) hi
    rw [← hφ, ← hl0] at this
    exact (hls.continuous.continuousWithinAt.tendsto_nhdsWithin hlr).eventually this
  have hc : ContMDiffWithinAt 𝓘(ℝ, ℝ) (𝓡∂ n) ∞ (φ.symm ∘ l) (Ici 0) 0 :=
    (hl0 ▸ contMDiffWithinAt_extChartAt_symm_range i (φ.map_source hi)).comp 0
      hls.contMDiff.contMDiffAt.contMDiffWithinAt hlr
  have hcx : (φ.symm ∘ l) 0 = x := by simp [hl0, φ.left_inv hi]
  have hm : HasMFDerivAt (𝓡∂ n) 𝓘(ℝ, ℝ) h ((φ.symm ∘ l) 0) 0 := by
    rw [hcx, ← hd]
    exact (hh.mdifferentiableAt (by simp)).hasMFDerivAt
  have hz : HasFDerivWithinAt (h ∘ φ.symm ∘ l) (0 : ℝ →L[ℝ] ℝ) (Ici 0) 0 :=
    (hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 (hm.comp_hasMFDerivWithinAt 0
      (hc.mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt)).congr_fderiv
      (ContinuousLinearMap.zero_comp _)
  have hρc : Tendsto (fun t => ρ (φ.symm (l t))) (𝓝[Ici 0 \ {0}] 0) (𝓝 (ρ x)) :=
    hρ.tendsto.comp (show Tendsto (φ.symm ∘ l) _ (𝓝 x) from
      hcx ▸ hc.continuousWithinAt.mono_left (nhdsWithin_mono _ sdiff_subset))
  have : (𝓝[Ici (0 : ℝ) \ {0}] 0).NeBot := by
    rw [Ici_sdiff_left]
    infer_instance
  refine hρ0.not_ge (le_of_tendsto_of_tendsto hρc
    (hasDerivWithinAt_iff_tendsto_slope.1 hz.hasDerivWithinAt) ?_)
  filter_upwards [nhdsWithin_mono _ sdiff_subset ht, self_mem_nhdsWithin] with t h1 h2
  have h3 := hle (φ.symm (l t))
  rw [φ.right_inv h1, hl1] at h3
  rwa [slope_def_field, Function.comp_apply (x := (0 : ℝ)), hcx, h0, sub_zero, sub_zero,
    le_div_iff₀ (lt_of_le_of_ne h2.1 (Ne.symm h2.2))]

variable (n M) in
/-- **Regular equations of the boundary exist.** -/
theorem exists_regular_equation [T2Space M] [SigmaCompactSpace M] :
    ∃ h : M → ℝ, ContMDiff (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ h ∧ (∀ y, 0 ≤ h y) ∧
      (∀ y, h y = 0 ↔ y ∈ (𝓡∂ n).boundary M) ∧
      ∀ y ∈ (𝓡∂ n).boundary M, mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) h y ≠ 0 := by
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source (𝓡∂ n) M
  have hs (i y) (hy : y ∈ tsupport (ρ i)) : y ∈ (chartAt (EuclideanHalfSpace n) i).source :=
    hρ i hy
  have h0 (i y : M) : 0 ≤ extChartAt (𝓡∂ n) i y 0 := by
    have h : extChartAt (𝓡∂ n) i y ∈ range (𝓡∂ n) := mem_range_self _
    rwa [range_modelWithCornersEuclideanHalfSpace] at h
  have hn (i y) : 0 ≤ ρ i y • extChartAt (𝓡∂ n) i y 0 := mul_nonneg (ρ.nonneg i y) (h0 i y)
  have hle (i y) : ρ i y • extChartAt (𝓡∂ n) i y 0 ≤ ∑ᶠ i, ρ i y • extChartAt (𝓡∂ n) i y 0 :=
    single_le_finsum i ((ρ.locallyFinite.point_finite y).subset fun i hi =>
      left_ne_zero_of_mul hi) fun i => hn i y
  have hb (y) (hy : y ∈ (𝓡∂ n).boundary M) : ∑ᶠ i, ρ i y • extChartAt (𝓡∂ n) i y 0 = 0 :=
    finsum_eq_zero_of_forall_eq_zero fun i => by
      by_cases hi : ρ i y = 0
      · rw [hi, zero_smul]
      · rw [(isBoundaryPoint_iff_extChartAt_apply_zero (hs i y (subset_tsupport _ hi))).1 hy,
          smul_zero]
  have hc : ContMDiff (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ fun y => ∑ᶠ i, ρ i y • extChartAt (𝓡∂ n) i y 0 :=
    ρ.contMDiff_finsum_smul fun i y hy =>
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)).contDiff.contMDiff.contMDiffAt.comp y
        (contMDiffAt_extChartAt' (hs i y hy))
  refine ⟨_, hc, fun y => finsum_nonneg fun i => hn i y, fun y => ⟨fun h => ?_, hb y⟩,
    fun y hy => ?_⟩ <;> obtain ⟨i, hi⟩ := ρ.exists_pos_of_mem (mem_univ y) <;>
    have hi' := hs i y (subset_tsupport _ hi.ne')
  · exact (isBoundaryPoint_iff_extChartAt_apply_zero hi').2
      ((nonpos_of_mul_nonpos_right ((hle i y).trans h.le) hi).antisymm (h0 i y))
  · exact mfderiv_ne_zero_of_coord_le hy (by rwa [extChartAt_source]) hc (hb y hy)
      (ρ i).contMDiff.continuous.continuousAt hi (hle i)

end Manifold.HalfSpace

namespace DefectTQFT.FRS

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [IsManifold (𝓡∂ 2) ∞ X]

variable (X) in
/-- **Every surface has a regular equation of its boundary.** -/
theorem exists_isBoundaryDefining [T2Space X] [SigmaCompactSpace X] :
    ∃ h : X → ℝ, IsBoundaryDefining h := by
  obtain ⟨h, hs, hn, hz, hd⟩ := Manifold.HalfSpace.exists_regular_equation 2 X
  exact ⟨h, hs, hn, hz, hd⟩

/-- **The regular equations of the boundary are the products of one of them with the positive smooth
functions.** -/
theorem isBoundaryDefining_iff_exists_mul {h h' : X → ℝ} (hh : IsBoundaryDefining h) :
    IsBoundaryDefining h' ↔ ∃ q : X → ℝ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ q ∧ (∀ x, 0 < q x) ∧
      ∀ x, h' x = q x * h x := by
  refine ⟨fun hh' => Manifold.HalfSpace.exists_contMDiff_pos_eq_mul hh.contMDiff hh.nonneg
    hh.eq_zero_iff hh.mfderiv_ne_zero hh'.contMDiff hh'.nonneg hh'.eq_zero_iff
    hh'.mfderiv_ne_zero, ?_⟩
  rintro ⟨q, hq, hq0, he⟩
  obtain rfl : h' = q * h := funext he
  refine ⟨hq.mul hh.contMDiff, fun x => mul_nonneg (hq0 x).le (hh.nonneg x), fun x => ?_,
    fun x hx h0 => hh.mfderiv_ne_zero x hx ?_⟩
  · rw [he, mul_eq_zero_iff_left (hq0 x).ne', hh.eq_zero_iff]
  · let dh : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) h x
    let dq : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) q x
    have h1 : (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) = q x • dh + h x • dq :=
      h0.symm.trans ((hq.mdifferentiableAt (by simp)).hasMFDerivAt.mul
        (hh.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    rw [(hh.eq_zero_iff x).2 hx, zero_smul, add_zero, eq_comm, smul_eq_zero] at h1
    exact h1.resolve_left (hq0 x).ne'

end DefectTQFT.FRS

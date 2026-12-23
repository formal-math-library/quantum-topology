import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.TangentCone.Prod

/-!
# Maps of the half-plane with a left inverse are transverse to the boundary

Let `f (u, ·)` and `g (u, ·)` be families of maps of the closed half-plane `{(x, y) | 0 ≤ x}`,
smooth up to the boundary jointly with the parameter `u`, such that `g (u, ·)` sends the
boundary line to the boundary line and undoes `f (u, ·)` along the ray `y = 0`.  Then the first
coordinate of `f (u, (σ, 0))` increases with `σ` at a definite rate near `σ = 0`, uniformly in
the parameter: the image of the ray leaves the boundary transversally.  The proof uses only that
`g` is Lipschitz: its first coordinate vanishes on the boundary line, so it is at most a constant
times the distance from that line, and therefore `σ ≤ L * (f (u, (σ, 0))).1`.

## Main result

* `BoundaryTransverse.exists_forall_le_deriv_fst`: the lower bound for the derivative of the
  first coordinate along the ray.
-/

open Set Filter
open scoped ContDiff Topology

namespace BoundaryTransverse

/-- The box `[-1, 2] × [0, r] × [-r, r]` of parameters and points of the half-plane. -/
def box (r : ℝ) : Set (ℝ × ℝ × ℝ) :=
  Icc (-1 : ℝ) 2 ×ˢ Icc (0 : ℝ) r ×ˢ Icc (-r) r

/-- The box is convex. -/
theorem convex_box (r : ℝ) : Convex ℝ (box r) :=
  (convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))

/-- The box is compact. -/
theorem isCompact_box (r : ℝ) : IsCompact (box r) :=
  isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

/-- In the box differentiation is unique. -/
theorem uniqueDiffOn_box {r : ℝ} (hr : 0 < r) : UniqueDiffOn ℝ (box r) := by
  have h1 : UniqueDiffOn ℝ (Icc (-1 : ℝ) 2) := uniqueDiffOn_Icc (by norm_num)
  have h2 : UniqueDiffOn ℝ (Icc (0 : ℝ) r) := uniqueDiffOn_Icc hr
  have h3 : UniqueDiffOn ℝ (Icc (-r) r) := uniqueDiffOn_Icc (by linarith)
  exact h1.prod (h2.prod h3)

/-- The points of the box off its faces are interior points. -/
theorem box_mem_nhds {r u σ : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 2) (hσ : σ ∈ Ioo 0 r) (hr : 0 < r) :
    box r ∈ 𝓝 ((u, σ, 0) : ℝ × ℝ × ℝ) :=
  prod_mem_nhds (Icc_mem_nhds hu.1 hu.2)
    (prod_mem_nhds (Icc_mem_nhds hσ.1 hσ.2) (Icc_mem_nhds (by linarith) hr))

/-- The ray `σ ↦ (u, σ, 0)` has the velocity `(0, 1, 0)`. -/
theorem hasDerivAt_ray (u σ : ℝ) :
    HasDerivAt (fun τ : ℝ => ((u, τ, 0) : ℝ × ℝ × ℝ)) ((0, 1, 0) : ℝ × ℝ × ℝ) σ :=
  (hasDerivAt_const σ u).prodMk ((hasDerivAt_id σ).prodMk (hasDerivAt_const σ (0 : ℝ)))

/-- **Transversality from a left inverse.**  Let `f` and `g` be smooth on the box
`[-1, 2] × [0, r] × [-r, r]` of parameters `u` and points `(x, y)` of the half-plane.  Suppose
that the first coordinate of `g` vanishes on the boundary line `x = 0`, that the first
coordinate of `f (u, 0, 0)` vanishes, and that for `u` in `[0, 1]` and `0 ≤ σ ≤ σ₀` the point
`f (u, σ, 0)` lies in the box and the first coordinate of `g (u, f (u, σ, 0))` is `σ`.  Then
there are `σ₁` in `(0, σ₀]` and `c > 0` such that the derivative of `σ ↦ (f (u, σ, 0)).1` is at
least `c` for all `u` in `[0, 1]` and all `σ` in `(0, σ₁)`. -/
theorem exists_forall_le_deriv_fst {f g : ℝ × ℝ × ℝ → ℝ × ℝ} {r σ₀ : ℝ} (hr : 0 < r)
    (hσ₀ : 0 < σ₀) (hσr : σ₀ ≤ r) (hf : ContDiffOn ℝ ∞ f (box r)) (hg : ContDiffOn ℝ ∞ g (box r))
    (hg0 : ∀ u ∈ Icc (-1 : ℝ) 2, ∀ y ∈ Icc (-r) r, (g (u, 0, y)).1 = 0)
    (hf0 : ∀ u ∈ Icc (0 : ℝ) 1, (f (u, 0, 0)).1 = 0)
    (hfB : ∀ u ∈ Icc (0 : ℝ) 1, ∀ σ ∈ Icc 0 σ₀, f (u, σ, 0) ∈ Icc (0 : ℝ) r ×ˢ Icc (-r) r)
    (hgf : ∀ u ∈ Icc (0 : ℝ) 1, ∀ σ ∈ Icc 0 σ₀, (g (u, f (u, σ, 0))).1 = σ) :
    ∃ σ₁ ∈ Ioc 0 σ₀, ∃ c > 0, ∀ u ∈ Icc (0 : ℝ) 1, ∀ σ ∈ Ioo 0 σ₁,
      c ≤ deriv (fun τ => (f (u, τ, 0)).1) σ := by
  have hUD := uniqueDiffOn_box hr
  have hu01 : ∀ u ∈ Icc (0 : ℝ) 1, u ∈ Icc (-1 : ℝ) 2 := fun u hu =>
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  -- the first coordinates
  have hg₁ : ContDiffOn ℝ ∞ (fun q => (g q).1) (box r) := contDiff_fst.comp_contDiffOn hg
  have hf₁ : ContDiffOn ℝ ∞ (fun q => (f q).1) (box r) := contDiff_fst.comp_contDiffOn hf
  -- the first coordinate of `g` is at most a constant times the first coordinate of the point
  obtain ⟨L, hL⟩ := (isCompact_box r).exists_bound_of_continuousOn
    (hg₁.continuousOn_fderivWithin hUD (by simp))
  have hLip : ∀ q ∈ box r, (g q).1 ≤ max L 1 * q.2.1 := by
    rintro ⟨u, x, y⟩ hq
    have hq0 : ((u, 0, y) : ℝ × ℝ × ℝ) ∈ box r := ⟨hq.1, ⟨le_rfl, hr.le⟩, hq.2.2⟩
    have h1 := (convex_box r).norm_image_sub_le_of_norm_fderivWithin_le
      (f := fun q => (g q).1) (fun z hz => hg₁.differentiableOn (by simp) z hz)
      (fun z hz => (hL z hz).trans (le_max_left L 1)) hq0 hq
    have h2 : ((u, x, y) : ℝ × ℝ × ℝ) - (u, 0, y) = (0, x, 0) := by simp
    have h3 : ‖((0, x, 0) : ℝ × ℝ × ℝ)‖ = x := by
      have hx : 0 ≤ x := hq.2.1.1
      simp [Prod.norm_def, abs_of_nonneg hx, hx]
    rw [hg0 u hq.1 y hq.2.2, sub_zero, h2, h3] at h1
    exact (le_abs_self _).trans (by simpa using h1)
  set L' : ℝ := max L 1 with hL'
  have hL'0 : 0 < L' := lt_of_lt_of_le one_pos (le_max_right L 1)
  have hlow : ∀ u ∈ Icc (0 : ℝ) 1, ∀ σ ∈ Icc 0 σ₀, σ ≤ L' * (f (u, σ, 0)).1 := by
    intro u hu σ hσ
    have h1 := hLip (u, f (u, σ, 0)) ⟨hu01 u hu, hfB u hu σ hσ⟩
    rwa [hgf u hu σ hσ] at h1
  -- the derivative of the first coordinate of `f` along the rays, up to the boundary
  set D : ℝ × ℝ × ℝ → ℝ := fun q => fderivWithin ℝ (fun q => (f q).1) (box r) q (0, 1, 0)
    with hD
  have hDc : ContinuousOn D (box r) :=
    (hf₁.continuousOn_fderivWithin hUD (by simp)).clm_apply continuousOn_const
  have hray : ∀ u ∈ Icc (-1 : ℝ) 2, ∀ σ ∈ Icc 0 σ₀, ((u, σ, 0) : ℝ × ℝ × ℝ) ∈ box r :=
    fun u hu σ hσ => ⟨hu, ⟨hσ.1, hσ.2.trans hσr⟩, by constructor <;> linarith⟩
  -- at the boundary the derivative is at least `1 / L'`
  have hD0 : ∀ u ∈ Icc (0 : ℝ) 1, 1 / L' ≤ D (u, 0, 0) := by
    intro u hu
    have h0 : ((u, 0, 0) : ℝ × ℝ × ℝ) ∈ box r := hray u (hu01 u hu) 0 ⟨le_rfl, hσ₀.le⟩
    have h1 : HasFDerivWithinAt (fun q => (f q).1)
        (fderivWithin ℝ (fun q => (f q).1) (box r) (u, 0, 0)) (box r) (u, 0, 0) :=
      (hf₁.differentiableOn (by simp) _ h0).hasFDerivWithinAt
    have h2 : HasDerivWithinAt (fun τ : ℝ => (f (u, τ, 0)).1) (D (u, 0, 0)) (Icc 0 σ₀) 0 :=
      HasFDerivWithinAt.comp_hasDerivWithinAt (f := fun τ : ℝ => ((u, τ, 0) : ℝ × ℝ × ℝ)) 0 h1
        (hasDerivAt_ray u 0).hasDerivWithinAt fun σ hσ => hray u (hu01 u hu) σ hσ
    have h3 : HasDerivWithinAt (fun τ : ℝ => (f (u, τ, 0)).1 - τ / L') (D (u, 0, 0) - 1 / L')
        (Icc 0 σ₀) 0 := by
      have h4 : HasDerivWithinAt (fun τ : ℝ => τ / L') (1 / L') (Icc 0 σ₀) 0 :=
        ((hasDerivAt_id (0 : ℝ)).div_const L').hasDerivWithinAt
      exact h2.sub h4
    have hIcc : Icc 0 σ₀ ∈ 𝓝[>] (0 : ℝ) := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hσ₀), self_mem_nhdsWithin]
        with σ hσ1 hσ2
      exact ⟨(hσ2 : 0 < σ).le, (hσ1 : σ < σ₀).le⟩
    have h5 : HasDerivWithinAt (fun τ : ℝ => (f (u, τ, 0)).1 - τ / L') (D (u, 0, 0) - 1 / L')
        (Ioi 0) 0 := h3.mono_of_mem_nhdsWithin hIcc
    have h6 := (hasDerivWithinAt_iff_tendsto_slope' (by simp)).1 h5
    have h7 : ∀ᶠ σ in 𝓝[>] (0 : ℝ), 0 ≤ slope (fun τ : ℝ => (f (u, τ, 0)).1 - τ / L') 0 σ := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hσ₀), self_mem_nhdsWithin]
        with σ hσ1 hσ2
      have hσ : σ ∈ Icc 0 σ₀ := ⟨(hσ2 : 0 < σ).le, (hσ1 : σ < σ₀).le⟩
      have h8 := hlow u hu σ hσ
      have h9 : σ / L' ≤ (f (u, σ, 0)).1 := by
        rw [div_le_iff₀ hL'0]
        linarith
      rw [slope_def_field]
      have h10 : (f (u, 0, 0)).1 - 0 / L' = 0 := by rw [hf0 u hu]; simp
      rw [h10, sub_zero, sub_zero]
      exact div_nonneg (by linarith) (hσ2 : 0 < σ).le
    linarith [ge_of_tendsto h6 h7]
  -- by compactness it stays above `1 / (2 L')` near the boundary
  have hev : ∀ᶠ σ in 𝓝 (0 : ℝ), ∀ u ∈ Icc (0 : ℝ) 1,
      σ ∈ Icc 0 σ₀ → 1 / (2 * L') < D (u, σ, 0) := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun u hu => ?_
    have hmem : ((u, 0, 0) : ℝ × ℝ × ℝ) ∈ box r := hray u (hu01 u hu) 0 ⟨le_rfl, hσ₀.le⟩
    have hc : ContinuousWithinAt (fun z : ℝ × ℝ => D (z.2, z.1, 0))
        {z : ℝ × ℝ | z.1 ∈ Icc 0 σ₀ ∧ z.2 ∈ Icc (-1 : ℝ) 2} (0, u) := by
      have hcomp : ContinuousWithinAt (fun z : ℝ × ℝ => ((z.2, z.1, 0) : ℝ × ℝ × ℝ))
          {z : ℝ × ℝ | z.1 ∈ Icc 0 σ₀ ∧ z.2 ∈ Icc (-1 : ℝ) 2} (0, u) :=
        (continuous_snd.prodMk (continuous_fst.prodMk continuous_const)).continuousWithinAt
      exact ContinuousWithinAt.comp (g := D) (f := fun z : ℝ × ℝ => ((z.2, z.1, 0) : ℝ × ℝ × ℝ))
        (x := (0, u)) (hDc _ hmem) hcomp fun z hz => hray z.2 hz.2 z.1 hz.1
    have hlt : 1 / (2 * L') < D (u, 0, 0) := by
      have h1 : 1 / (2 * L') < 1 / L' := by
        rw [div_lt_div_iff₀ (by positivity) hL'0]
        linarith
      exact h1.trans_le (hD0 u hu)
    have h2 := hc.eventually_const_lt hlt
    rw [eventually_nhdsWithin_iff] at h2
    have h3 : ∀ᶠ z : ℝ × ℝ in 𝓝 ((0, u) : ℝ × ℝ), z.2 ∈ Icc (-1 : ℝ) 2 :=
      continuous_snd.continuousAt.eventually
        (Icc_mem_nhds (by linarith [hu.1] : (-1 : ℝ) < u) (by linarith [hu.2] : u < 2))
    filter_upwards [h2, h3] with z hz1 hz2 hz3
    exact hz1 ⟨hz3, hz2⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨min σ₀ (ε / 2), ⟨lt_min hσ₀ (by positivity), min_le_left _ _⟩, 1 / (2 * L'),
    by positivity, fun u hu σ hσ => ?_⟩
  have hσ1 : σ < σ₀ := hσ.2.trans_le (min_le_left _ _)
  have hσ2 : σ < ε := by
    have := hσ.2.trans_le (min_le_right σ₀ (ε / 2))
    linarith
  have h1 : 1 / (2 * L') < D (u, σ, 0) :=
    hball (by rw [Real.dist_eq, sub_zero, abs_of_pos hσ.1]; exact hσ2) u hu ⟨hσ.1.le, hσ1.le⟩
  have hmem : ((u, σ, 0) : ℝ × ℝ × ℝ) ∈ box r := hray u (hu01 u hu) σ ⟨hσ.1.le, hσ1.le⟩
  have hnhds : box r ∈ 𝓝 ((u, σ, 0) : ℝ × ℝ × ℝ) :=
    box_mem_nhds ⟨by linarith [hu.1], by linarith [hu.2]⟩ ⟨hσ.1, by linarith⟩ hr
  have hfd : HasFDerivAt (fun q => (f q).1)
      (fderivWithin ℝ (fun q => (f q).1) (box r) (u, σ, 0)) (u, σ, 0) :=
    ((hf₁.differentiableOn (by simp) _ hmem).hasFDerivWithinAt).hasFDerivAt hnhds
  have hd : HasDerivAt (fun τ : ℝ => (f (u, τ, 0)).1) (D (u, σ, 0)) σ :=
    HasFDerivAt.comp_hasDerivAt (f := fun τ : ℝ => ((u, τ, 0) : ℝ × ℝ × ℝ)) σ hfd
      (hasDerivAt_ray u σ)
  rw [hd.deriv]
  exact h1.le

end BoundaryTransverse

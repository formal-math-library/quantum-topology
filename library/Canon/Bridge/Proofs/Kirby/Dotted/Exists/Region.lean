/-
Hollow balls in the low part of a flow.
-/
import Canon.Kirby.Dotted
import Canon.Lemmas.Kirby.DottedBasic
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Topology.Order.IntermediateValue

/-!
# Hollow balls in the low part of a flow

For `η > 0` let the squeezed hollow ball be the image of the hollow ball under
`(z, w) ↦ (η z, w)`: it is cut out by `|z|² / η² + |w|² ≤ 1` and `ε ≤ |w - c i|`.  A low region of
a flow is an embedding of a neighbourhood of the hollow ball below a level through whose images
the orbits leave every squeezed hollow ball transversally, and which contains, in the open one,
a backward time of every point up to the level.

## Main definitions

* `Kirby.stretchSq`, `Kirby.squeezedHollow`, `Kirby.openSqueezedHollow`, `Kirby.IsLowRegion`.

## Main results

* `Kirby.interior_squeezedHollow`.
* `Kirby.IsLowRegion.flow_mem_open`: backwards the orbits enter the open squeezed hollow balls.
-/

open Set Filter Metric Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Kirby

/-- Four-dimensional Euclidean space. -/
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {k : ℕ} {c : Fin k → ℂ} {ε η : ℝ} {p : E4}

/-- The square of the norm after dividing the first complex coordinate by `η`. -/
def stretchSq (η : ℝ) (p : E4) : ℝ := (p 0 ^ 2 + p 1 ^ 2) / η ^ 2 + ‖secondCoord p‖ ^ 2

/-- The hollow ball with its first complex coordinate multiplied by `η`. -/
def squeezedHollow (c : Fin k → ℂ) (ε η : ℝ) : Set E4 :=
  {p | stretchSq η p ≤ 1 ∧ ∀ i, ε ≤ ‖secondCoord p - c i‖}

/-- The squeezed hollow ball without its boundary. -/
def openSqueezedHollow (c : Fin k → ℂ) (ε η : ℝ) : Set E4 :=
  {p | stretchSq η p < 1 ∧ ∀ i, ε < ‖secondCoord p - c i‖}

/-- The square of the norm is the sum of the squares of the norms of the two coordinates. -/
theorem norm_sq_eq_add (p : E4) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + ‖secondCoord p‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, Complex.sq_norm, Complex.normSq_apply]
  simp only [secondCoord]
  ring

/-- The second coordinate is homogeneous. -/
theorem secondCoord_smul (r : ℝ) (p : E4) : secondCoord (r • p) = r • secondCoord p := by
  apply Complex.ext <;> simp [secondCoord]

/-- The stretched square is continuous. -/
theorem continuous_stretchSq (η : ℝ) : Continuous (stretchSq η) := by
  unfold stretchSq
  have := continuous_secondCoord
  fun_prop

/-- The stretched square is homogeneous of degree two. -/
theorem stretchSq_smul (η r : ℝ) (p : E4) : stretchSq η (r • p) = r ^ 2 * stretchSq η p := by
  rw [stretchSq, stretchSq, secondCoord_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  simp only [PiLp.smul_apply, smul_eq_mul]
  ring

/-- A squeezed hollow ball is the hollow ball for `η = 1`. -/
theorem squeezedHollow_one : squeezedHollow c ε 1 = hollowBall (range c) ε := by
  ext p
  simp only [squeezedHollow, hollowBall, stretchSq, mem_ofPred_eq, forall_mem_range, one_pow,
    div_one, ← norm_sq_eq_add, sq_le_one_iff₀ (norm_nonneg p)]

/-- The squeezed hollow balls grow with `η`. -/
theorem squeezedHollow_mono {η' : ℝ} (h0 : 0 < η) (hle : η ≤ η') :
    squeezedHollow c ε η ⊆ squeezedHollow c ε η' := fun _ hp =>
  ⟨le_trans (add_le_add (div_le_div_of_nonneg_left (add_nonneg (sq_nonneg _) (sq_nonneg _))
    (pow_pos h0 2) (pow_le_pow_left₀ h0.le hle 2)) le_rfl) hp.1, hp.2⟩

/-- The open squeezed hollow ball lies in the closed one. -/
theorem openSqueezedHollow_subset : openSqueezedHollow c ε η ⊆ squeezedHollow c ε η :=
  fun _ hp => ⟨hp.1.le, fun i => (hp.2 i).le⟩

/-- The open squeezed hollow ball is open. -/
theorem isOpen_openSqueezedHollow : IsOpen (openSqueezedHollow c ε η) := by
  have h : openSqueezedHollow c ε η =
      {p | stretchSq η p < 1} ∩ ⋂ i, {p | ε < ‖secondCoord p - c i‖} := by
    ext p
    simp [openSqueezedHollow]
  rw [h]
  exact (isOpen_lt (continuous_stretchSq η) continuous_const).inter (isOpen_iInter_of_finite
    fun i => isOpen_lt continuous_const ((continuous_secondCoord.sub continuous_const).norm))

/-- A squeezed hollow ball is compact. -/
theorem isCompact_squeezedHollow (h0 : 0 < η) (h1 : η ≤ 1) :
    IsCompact (squeezedHollow c ε η) := by
  have h : squeezedHollow c ε η =
      {p | stretchSq η p ≤ 1} ∩ ⋂ i, {p | ε ≤ ‖secondCoord p - c i‖} := by
    ext p
    simp [squeezedHollow]
  refine (isCompact_hollowBall (range c) ε).of_isClosed_subset ?_
    (squeezedHollow_one ▸ squeezedHollow_mono h0 h1)
  rw [h]
  exact (isClosed_le (continuous_stretchSq η) continuous_const).inter (isClosed_iInter
    fun i => isClosed_le continuous_const ((continuous_secondCoord.sub continuous_const).norm))

/-- The interior of a squeezed hollow ball is the open one. -/
theorem interior_squeezedHollow (hε : 0 < ε) :
    interior (squeezedHollow c ε η) = openSqueezedHollow c ε η := by
  refine subset_antisymm (fun p hp => ?_)
    (interior_maximal openSqueezedHollow_subset isOpen_openSqueezedHollow)
  obtain ⟨h1, h2⟩ := interior_subset hp
  have hnhds := mem_interior_iff_mem_nhds.1 hp
  refine ⟨h1.lt_of_ne fun he => ?_, fun i => (h2 i).lt_of_ne fun he => ?_⟩
  · have hc : Tendsto (fun r : ℝ => r • p) (𝓝[>] 1) (𝓝 p) := by
      have : Tendsto (fun r : ℝ => r • p) (𝓝 1) (𝓝 ((1 : ℝ) • p)) :=
        (continuous_id.smul continuous_const).tendsto 1
      rw [one_smul] at this
      exact this.mono_left nhdsWithin_le_nhds
    obtain ⟨r, hr, hr1⟩ := ((hc.eventually hnhds).and self_mem_nhdsWithin).exists
    have := hr.1
    rw [stretchSq_smul, he, mul_one] at this
    nlinarith [show (1 : ℝ) < r from hr1]
  · set v : E4 := !₂[0, 0, (c i - secondCoord p).re, (c i - secondCoord p).im]
    have hv : ∀ r : ℝ, secondCoord (p + r • v) - c i = (1 - r) • (secondCoord p - c i) := by
      intro r
      apply Complex.ext <;> simp [secondCoord, v] <;> ring
    have hc : Tendsto (fun r : ℝ => p + r • v) (𝓝[>] 0) (𝓝 p) := by
      have : Tendsto (fun r : ℝ => p + r • v) (𝓝 0) (𝓝 (p + (0 : ℝ) • v)) :=
        (continuous_const.add (continuous_id.smul continuous_const)).tendsto 0
      rw [zero_smul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    obtain ⟨r, hr, hr1⟩ := ((hc.eventually hnhds).and
      (Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1))).exists
    have := hr.2 i
    rw [hv, norm_smul, ← he, Real.norm_of_nonneg (by linarith [hr1.2])] at this
    nlinarith [hr1.1]

variable {W : Type*} [TopologicalSpace W] [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]

/-- The map `Φ`, on the neighbourhood `U` of the hollow ball of the centres `c` and the radius
`ε`, is a low region of the flow `φ` below the level `a` of `f`. -/
structure IsLowRegion (o : Manifold.Orientation (𝓡 4) W) (f : W → ℝ) (φ : ℝ → W → W) (a : ℝ)
    (c : Fin k → ℂ) (ε : ℝ) (Φ : E4 → W) (U : Set E4) : Prop where
  /-- The discs form a configuration. -/
  config : IsDotConfiguration (range c) ε
  /-- Their centres are different. -/
  injective : Injective c
  /-- The domain is open. -/
  isOpen : IsOpen U
  /-- It contains the hollow ball. -/
  hollow_subset : squeezedHollow c ε 1 ⊆ U
  /-- The map is injective on it. -/
  injOn : InjOn Φ U
  /-- It is a local diffeomorphism there. -/
  localDiffeo : ∀ p ∈ U, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ Φ p
  /-- It preserves orientations. -/
  oriented : ∀ p ∈ U, (Manifold.Orientation.euclidean 4).PreservesAt o Φ p
  /-- The image is below the level. -/
  below : ∀ p ∈ U, f (Φ p) < a
  /-- The orbits leave the stretched spheres outwards. -/
  outward : ∀ η ∈ Ioc (0 : ℝ) 1, ∀ p ∈ squeezedHollow c ε η, stretchSq η p = 1 → ∃ d > 0,
    HasDerivAt (fun t => stretchSq η (invFunOn Φ U (φ t (Φ p)))) d 0
  /-- They run into the holes. -/
  inward : ∀ p ∈ squeezedHollow c ε 1, ∀ i, ‖secondCoord p - c i‖ = ε → ∃ d < 0,
    HasDerivAt (fun t => ‖secondCoord (invFunOn Φ U (φ t (Φ p))) - c i‖ ^ 2) d 0
  /-- Every point up to the level was in each open squeezed hollow ball. -/
  backward : ∀ η ∈ Ioc (0 : ℝ) 1, ∀ x, f x ≤ a →
    ∃ t ≤ 0, φ t x ∈ Φ '' openSqueezedHollow c ε η

namespace IsLowRegion

variable {o : Manifold.Orientation (𝓡 4) W} {f : W → ℝ} {φ : ℝ → W → W} {a : ℝ}
  {Φ : E4 → W} {U : Set E4} (h : IsLowRegion o f φ a c ε Φ U)
include h

/-- The squeezed hollow balls lie in the domain. -/
theorem squeezed_subset (hη : η ∈ Ioc (0 : ℝ) 1) : squeezedHollow c ε η ⊆ U :=
  (squeezedHollow_mono hη.1 hη.2).trans h.hollow_subset

/-- The map is continuous on its domain. -/
theorem continuousOn : ContinuousOn Φ U := fun p hp =>
  (h.localDiffeo p hp).contMDiffAt.continuousAt.continuousWithinAt

/-- The image of a squeezed hollow ball is compact. -/
theorem isCompact_image (hη : η ∈ Ioc (0 : ℝ) 1) :
    IsCompact (Φ '' squeezedHollow c ε η) :=
  (isCompact_squeezedHollow hη.1 hη.2).image_of_continuousOn
    (h.continuousOn.mono (h.squeezed_subset hη))

/-- The inverse is continuous at the images. -/
theorem tendsto_invFunOn (hp : p ∈ U) : Tendsto (invFunOn Φ U) (𝓝 (Φ p)) (𝓝 p) := by
  obtain ⟨L, hL, he⟩ := h.localDiffeo p hp
  have hmap : map Φ (𝓝 p) = 𝓝 (Φ p) := by
    rw [Filter.map_congr (mem_of_superset (L.open_source.mem_nhds hL) fun q hq => he hq),
      he hL]
    exact L.toOpenPartialHomeomorph.map_nhds_eq hL
  rw [← hmap, tendsto_map'_iff]
  refine tendsto_id.congr' ?_
  filter_upwards [h.isOpen.mem_nhds hp] with q hq using (h.injOn.leftInvOn_invFunOn hq).symm

variable (hc : Continuous fun q : ℝ × W => φ q.1 q.2) (h0 : ∀ x, φ 0 x = x)
  (hadd : ∀ s t x, φ (s + t) x = φ s (φ t x))

include hc h0 in
/-- Just before reaching a point of a squeezed hollow ball the orbit is in the open one, and just
after it is out of the ball if the point is on the boundary. -/
theorem eventually_left_right (hη : η ∈ Ioc (0 : ℝ) 1) (hp : p ∈ squeezedHollow c ε η) :
    (∀ᶠ t in 𝓝[<] (0 : ℝ), φ t (Φ p) ∈ Φ '' openSqueezedHollow c ε η) ∧
      (p ∉ openSqueezedHollow c ε η →
        ∀ᶠ t in 𝓝[>] (0 : ℝ), φ t (Φ p) ∉ Φ '' squeezedHollow c ε η) := by
  have hpU := h.squeezed_subset hη hp
  set q : ℝ → E4 := fun t => invFunOn Φ U (φ t (Φ p))
  have hflow : Tendsto (fun t : ℝ => φ t (Φ p)) (𝓝 0) (𝓝 (Φ p)) := by
    simpa [h0] using (show Continuous fun t : ℝ => φ t (Φ p) from
      hc.comp (continuous_id.prodMk continuous_const)).tendsto 0
  have hq : Tendsto q (𝓝 0) (𝓝 p) := (h.tendsto_invFunOn hpU).comp hflow
  have hq0 : q 0 = p := by simp only [q, h0]; exact h.injOn.leftInvOn_invFunOn hpU
  obtain ⟨L, hL, he⟩ := h.localDiffeo p hpU
  have himg : ∀ᶠ t in 𝓝 (0 : ℝ), φ t (Φ p) ∈ Φ '' U := by
    refine hflow.eventually (mem_of_superset
      ((L.toOpenPartialHomeomorph.isOpen_image_of_subset_source
        (L.open_source.inter h.isOpen) inter_subset_left).mem_nhds ⟨p, ⟨hL, hpU⟩, (he hL).symm⟩) ?_)
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨y, hy.2, he hy.1⟩
  have hΦq : ∀ᶠ t in 𝓝 (0 : ℝ), q t ∈ U ∧ Φ (q t) = φ t (Φ p) :=
    himg.mono fun t ht => invFunOn_pos ht
  -- a function with positive derivative changes sign
  have hsign : ∀ {g : ℝ → ℝ} {d : ℝ}, HasDerivAt g d 0 → 0 < d →
      (∀ᶠ t in 𝓝[<] (0 : ℝ), g t < g 0) ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), g 0 < g t := by
    intro g d hg hd
    have hev := hg.tendsto_slope.eventually (eventually_gt_nhds hd)
    constructor
    · filter_upwards [hev.filter_mono (nhdsLT_le_nhdsNE 0), self_mem_nhdsWithin] with t h1
        (h2 : t < 0)
      rw [slope_def_field, sub_zero] at h1
      rcases div_pos_iff.1 h1 with h3 | h3 <;> linarith [h3.1, h3.2]
    · filter_upwards [hev.filter_mono (nhdsGT_le_nhdsNE 0), self_mem_nhdsWithin] with t h1
        (h2 : 0 < t)
      rw [slope_def_field, sub_zero] at h1
      rcases div_pos_iff.1 h1 with h3 | h3 <;> linarith [h3.1, h3.2]
  constructor
  · have h1 : ∀ᶠ t in 𝓝[<] (0 : ℝ), stretchSq η (q t) < 1 := by
      rcases hp.1.lt_or_eq with hlt | he'
      · exact (((continuous_stretchSq η).tendsto p).comp hq).eventually (eventually_lt_nhds hlt)
          |>.filter_mono nhdsWithin_le_nhds
      · obtain ⟨d, hd, hder⟩ := h.outward η hη p hp he'
        filter_upwards [(hsign hder hd).1] with t ht
        simp only [h0, h.injOn.leftInvOn_invFunOn hpU, he'] at ht
        exact ht
    have h2 : ∀ i, ∀ᶠ t in 𝓝[<] (0 : ℝ), ε < ‖secondCoord (q t) - c i‖ := by
      intro i
      rcases (hp.2 i).lt_or_eq with hlt | he'
      · exact ((((continuous_secondCoord.sub continuous_const).norm).tendsto p).comp hq).eventually
          (eventually_gt_nhds hlt) |>.filter_mono nhdsWithin_le_nhds
      · obtain ⟨d, hd, hder⟩ := h.inward p (squeezedHollow_mono hη.1 hη.2 hp) i he'.symm
        filter_upwards [(hsign hder.neg (neg_pos.2 hd)).1] with t ht
        simp only [Pi.neg_apply, h0, h.injOn.leftInvOn_invFunOn hpU, ← he'] at ht
        nlinarith [norm_nonneg (secondCoord (q t) - c i), h.config.2.1]
    filter_upwards [h1, eventually_all.2 h2, hΦq.filter_mono nhdsWithin_le_nhds] with t ht1 ht2 ht3
    exact ⟨q t, ⟨ht1, ht2⟩, ht3.2⟩
  intro hnot
  have hout : ∀ᶠ t in 𝓝[>] (0 : ℝ), q t ∉ squeezedHollow c ε η := by
    by_cases he' : stretchSq η p = 1
    · obtain ⟨d, hd, hder⟩ := h.outward η hη p hp he'
      filter_upwards [(hsign hder hd).2] with t ht hmem
      simp only [h0, h.injOn.leftInvOn_invFunOn hpU, he'] at ht
      exact absurd hmem.1 (not_le.2 ht)
    · obtain ⟨i, hi⟩ : ∃ i, ‖secondCoord p - c i‖ = ε := by
        by_contra hno
        push Not at hno
        exact hnot ⟨hp.1.lt_of_ne he', fun i => (hp.2 i).lt_of_ne (hno i).symm⟩
      obtain ⟨d, hd, hder⟩ := h.inward p (squeezedHollow_mono hη.1 hη.2 hp) i hi
      filter_upwards [(hsign hder.neg (neg_pos.2 hd)).2] with t ht hmem
      simp only [Pi.neg_apply, h0, h.injOn.leftInvOn_invFunOn hpU, hi] at ht
      nlinarith [hmem.2 i, norm_nonneg (secondCoord (q t) - c i), h.config.2.1]
  filter_upwards [hout, hΦq.filter_mono nhdsWithin_le_nhds] with t ht1 ht2
  rintro ⟨y, hy, hyt⟩
  exact ht1 (h.injOn (h.squeezed_subset hη hy) ht2.1 (hyt.trans ht2.2.symm) ▸ hy)

include hc h0 hadd in
/-- Negative times carry a squeezed hollow ball into the open one. -/
theorem flow_mem_open [T2Space W] (hη : η ∈ Ioc (0 : ℝ) 1) {x : W}
    (hx : x ∈ Φ '' squeezedHollow c ε η) {t : ℝ} (ht : t < 0) :
    φ t x ∈ Φ '' openSqueezedHollow c ε η := by
  set P := Φ '' squeezedHollow c ε η
  have hcont : Continuous fun s : ℝ => φ (-s) x :=
    hc.comp (continuous_neg.prodMk continuous_const)
  have hall : Icc 0 (-t) ⊆ (fun s : ℝ => φ (-s) x) ⁻¹' P := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin
      (((h.isCompact_image hη).isClosed.preimage hcont).inter isClosed_Icc)
      (by simpa [h0] using hx) fun s hs => ?_
    obtain ⟨p, hp, hps⟩ := hs.1
    have hev := (h.eventually_left_right hc h0 hη hp).1
    have hmap : Tendsto (fun u : ℝ => s - u) (𝓝[>] s) (𝓝[<] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have hsub : Continuous fun u : ℝ => s - u := continuous_const.sub continuous_id
        simpa using (hsub.tendsto s).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with u (hu : s < u)
        exact sub_neg.2 hu
    filter_upwards [hmap.eventually hev] with u hu
    rw [hps, ← hadd, show s - u + -s = -u by ring] at hu
    exact image_mono openSqueezedHollow_subset hu
  obtain ⟨q, hq, hqe⟩ : φ t x ∈ P := by
    simpa using hall (show -t ∈ Icc 0 (-t) from ⟨by linarith, le_rfl⟩)
  by_contra hno
  have hbd : q ∉ openSqueezedHollow c ε η := fun h' => hno ⟨q, h', hqe⟩
  obtain ⟨u, hu, hu'⟩ := (((h.eventually_left_right hc h0 hη hq).2 hbd).and
    (Ioo_mem_nhdsGT (neg_pos.2 ht))).exists
  refine hu ?_
  rw [hqe, ← hadd]
  have := hall (show -(u + t) ∈ Icc 0 (-t) from ⟨by linarith [hu'.2], by linarith [hu'.1]⟩)
  rw [mem_preimage, neg_neg] at this
  exact this

end IsLowRegion

end Kirby

end

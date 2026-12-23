import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Homotopy.Basic

/-!
# Small closed curves around a curve

Closed curves that miss a set `B` and are homotopic in its complement, for the small circles of a
disc that crosses a curve of space.

* `Checks.RibbonGraph.HomotopicOff`: two closed curves are freely homotopic off a set.
* `Checks.RibbonGraph.homotopicOff_germ`: small circles of a smooth disc are homotopic to circles of
  its tangent plane.
* `Checks.RibbonGraph.homotopicOff_lift`: if `B` leaves the disc on one side along the curve only,
  small circles of the disc can be moved along the curve.
-/

open Set Filter Metric
open scoped Topology

noncomputable section

namespace Checks.RibbonGraph

section

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The closed curves `f` and `g` are freely homotopic off the set `B`: both are continuous and miss
`B`, and they are homotopic in its complement. -/
def HomotopicOff (B : Set X) (f g : Circle → X) : Prop :=
  ∃ F G : C(Circle, ↥Bᶜ), (∀ z, (F z : X) = f z) ∧ (∀ z, (G z : X) = g z) ∧ F.Homotopic G

namespace HomotopicOff

variable {B : Set X} {f g h : Circle → X}

/-- Free homotopy off a set is symmetric. -/
theorem symm (hfg : HomotopicOff B f g) : HomotopicOff B g f := by
  obtain ⟨F, G, hF, hG, hH⟩ := hfg
  exact ⟨G, F, hG, hF, hH.symm⟩

/-- Free homotopy off a set is transitive. -/
theorem trans (hfg : HomotopicOff B f g) (hgh : HomotopicOff B g h) : HomotopicOff B f h := by
  obtain ⟨F, G, hF, hG, hH⟩ := hfg
  obtain ⟨G', K, hG', hK, hH'⟩ := hgh
  obtain rfl : G = G' := ContinuousMap.ext fun z => Subtype.ext ((hG z).trans (hG' z).symm)
  exact ⟨F, K, hF, hK, hH.trans hH'⟩

/-- A continuous family of closed curves that all miss a set is a homotopy off the set. -/
theorem of_family {H : unitInterval → Circle → X}
    (hc : Continuous fun p : unitInterval × Circle => H p.1 p.2) (hB : ∀ s z, H s z ∉ B) :
    HomotopicOff B (H 0) (H 1) := by
  let K : C(unitInterval × Circle, ↥Bᶜ) := ⟨_, hc.subtype_mk fun p => hB p.1 p.2⟩
  exact ⟨K.comp ⟨fun z => (0, z), by fun_prop⟩, K.comp ⟨fun z => (1, z), by fun_prop⟩,
    fun z => rfl, fun z => rfl, ⟨⟨K, fun z => rfl, fun z => rfl⟩⟩⟩

/-- A map that is continuous off a set and carries its complement into that of another set carries
homotopic curves to homotopic curves. -/
theorem map {B' : Set Y} {φ : X → Y} (hφ : ContinuousOn φ Bᶜ) (hB : MapsTo φ Bᶜ B'ᶜ)
    (hfg : HomotopicOff B f g) : HomotopicOff B' (φ ∘ f) (φ ∘ g) := by
  obtain ⟨F, G, hF, hG, hH⟩ := hfg
  let Φ : C(↥Bᶜ, ↥B'ᶜ) := ⟨hB.restrict, hφ.mapsToRestrict hB⟩
  exact ⟨Φ.comp F, Φ.comp G, fun z => congrArg φ (hF z), fun z => congrArg φ (hG z),
    (ContinuousMap.Homotopic.refl Φ).comp hH⟩

end HomotopicOff

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {γ : ℝ → E} {v : E}
  {s : ℝ} {B : Set E}

/-- A compact set that misses a line stays away from it by a positive distance. -/
theorem exists_pos_le_norm_sub {K : Set E} (hK : IsCompact K) (hKv : ∀ a : ℝ, a • v ∉ K) :
    ∃ δ > 0, ∀ k ∈ K, ∀ a : ℝ, δ ≤ ‖k - a • v‖ := by
  have hL : IsClosed ((ℝ ∙ v : Submodule ℝ E) : Set E) := Submodule.closed_of_finiteDimensional _
  have hd : Disjoint K ((ℝ ∙ v : Submodule ℝ E) : Set E) := by
    rw [Set.disjoint_left]
    intro k hk hkv
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hkv
    exact hKv a hk
  obtain ⟨δ, hδ, h⟩ := hd.exists_thickenings hK hL
  refine ⟨δ, hδ, fun k hk a => not_lt.1 fun hlt => ?_⟩
  refine Set.disjoint_left.1 h (mem_thickening_iff.2 ⟨k, hk, ?_⟩)
    (self_subset_thickening hδ _ (Submodule.mem_span_singleton.2 ⟨a, rfl⟩))
  rwa [dist_comm, dist_eq_norm]

/-- Let the points of the set `B` near `γ s` be points of the curve `γ` near the parameter `s`.
Then small copies at `γ s` of a compact set that misses the tangent of the curve miss `B`. -/
theorem eventually_notMem (hγ : HasDerivAt γ v s) (hv : v ≠ 0)
    (hB : ∀ V ∈ 𝓝 s, ∀ᶠ p in 𝓝 (γ s), p ∈ B → p ∈ γ '' V) {K : Set E} (hK : IsCompact K)
    (hKv : ∀ a : ℝ, a • v ∉ K) : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ k ∈ K, γ s + r • k ∉ B := by
  obtain ⟨δ, hδ, hdist⟩ := exists_pos_le_norm_sub hK hKv
  obtain ⟨c, hc⟩ := hK.isBounded.exists_norm_le
  set C := |c| + 1 with hC
  have hCpos : 0 < C := by positivity
  have hCk : ∀ k ∈ K, ‖k‖ < C := fun k hk => by linarith [hc k hk, le_abs_self c]
  have hvpos : 0 < ‖v‖ := norm_pos_iff.2 hv
  set ε := min (‖v‖ / 2) (δ * ‖v‖ / (4 * C)) with hε
  have hεpos : 0 < ε := lt_min (by positivity) (by positivity)
  have hV : {t | ‖γ t - γ s - (t - s) • v‖ ≤ ε * ‖t - s‖} ∈ 𝓝 s :=
    (hasDerivAt_iff_isLittleO.1 hγ).def hεpos
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 (hB _ hV)
  filter_upwards [Ioo_mem_nhdsGT (div_pos hη hCpos)] with r hr k hk hmem
  have hrC : r * C < η := (lt_div_iff₀ hCpos).1 hr.2
  obtain ⟨t, ht, hkt⟩ : γ s + r • k ∈ γ '' {t | ‖γ t - γ s - (t - s) • v‖ ≤ ε * ‖t - s‖} := by
    refine hball ?_ hmem
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.1.le]
    exact (mul_le_mul_of_nonneg_left (hCk k hk).le hr.1.le).trans_lt hrC
  have h1 : ‖r • k - (t - s) • v‖ ≤ ε * |t - s| := by
    have : r • k = γ t - γ s := by rw [hkt, add_sub_cancel_left]
    rw [this]
    exact ht
  have h2 : |t - s| * ‖v‖ ≤ 2 * (r * C) := by
    have h3 : ‖(t - s) • v‖ ≤ ‖r • k‖ + ‖r • k - (t - s) • v‖ := by
      have := norm_sub_le (r • k) (r • k - (t - s) • v)
      rwa [sub_sub_cancel] at this
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg hr.1.le] at h3
    have h4 : ε * |t - s| ≤ ‖v‖ / 2 * |t - s| :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)
    have h5 : r * ‖k‖ ≤ r * C := mul_le_mul_of_nonneg_left (hCk k hk).le hr.1.le
    linarith
  have h6 : r * ‖k - ((t - s) / r) • v‖ ≤ r * (δ / 2) := by
    have h7 : r • (k - ((t - s) / r) • v) = r • k - (t - s) • v := by
      rw [smul_sub, smul_smul, mul_div_cancel₀ _ hr.1.ne']
    rw [← Real.norm_of_nonneg hr.1.le, ← norm_smul, Real.norm_of_nonneg hr.1.le, h7]
    refine h1.trans ?_
    have h8 : ε * |t - s| ≤ δ * ‖v‖ / (4 * C) * |t - s| :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)
    refine h8.trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have h9 := hdist k hk ((t - s) / r)
  have h10 := le_of_mul_le_mul_left h6 hr.1
  linarith

/-- A small circle around a point of a curve, in a smooth disc that crosses the curve, is homotopic
to the small circle in the tangent plane of the disc, off a set that is the curve near the point. -/
theorem homotopicOff_germ [FiniteDimensional ℝ E] (hγ : HasDerivAt γ v s) (hv : v ≠ 0)
    (hB : ∀ V ∈ 𝓝 s, ∀ᶠ p in 𝓝 (γ s), p ∈ B → p ∈ γ '' V) {g : ℂ → E} {A : ℂ →L[ℝ] E}
    (hg : HasFDerivAt g A 0) (hgc : ∀ᶠ ζ in 𝓝 0, ContinuousAt g ζ) (h0 : g 0 = γ s)
    (hA : ∀ (z : Circle) (a : ℝ), A z ≠ a • v) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, HomotopicOff B (fun z => g (r * z)) fun z => γ s + r • A z := by
  have hK₀ : IsCompact (range fun z : Circle => A z) := isCompact_range (by fun_prop)
  obtain ⟨δ, hδ, hdist⟩ := exists_pos_le_norm_sub hK₀ (v := v) (by
    rintro a ⟨z, hz⟩
    exact hA z a hz)
  have hK : IsCompact (cthickening (δ / 2) (range fun z : Circle => A z)) := hK₀.cthickening
  have hKv : ∀ a : ℝ, a • v ∉ cthickening (δ / 2) (range fun z : Circle => A z) := by
    intro a ha
    rw [hK₀.cthickening_eq_biUnion_closedBall (by positivity)] at ha
    obtain ⟨k, hk, hka⟩ := mem_iUnion₂.1 ha
    have h1 := hdist k hk a
    rw [mem_closedBall, dist_comm, dist_eq_norm] at hka
    linarith
  have hlin : {ζ : ℂ | ‖g ζ - g 0 - A (ζ - 0)‖ ≤ δ / 2 * ‖ζ - 0‖} ∈ 𝓝 0 :=
    (hasFDerivAt_iff_isLittleO.1 hg).def (by positivity)
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem hlin hgc)
  filter_upwards [eventually_notMem hγ hv hB hK hKv, Ioo_mem_nhdsGT hη] with r hr hrη
  have hz : ∀ z : Circle, (r * z : ℂ) ∈ ball (0 : ℂ) η := by
    intro z
    rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hrη.1.le]
    exact hrη.2
  have key := HomotopicOff.of_family (B := B)
    (H := fun t z => (1 - (t : ℝ)) • g (r * z) + (t : ℝ) • (γ s + r • A z)) ?_ ?_
  · simpa using key
  · have h1 : Continuous fun z : Circle => g (r * z) := continuous_iff_continuousAt.2 fun z =>
      (hball (hz z)).2.comp (f := fun z : Circle => (r * z : ℂ)) (by fun_prop)
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (h1.comp continuous_snd)).add ((continuous_subtype_val.comp continuous_fst).smul
        (by fun_prop))
  · intro t z
    set e := g (r * z) - g 0 - A (r * z) with he
    have h2 : ‖e‖ ≤ δ / 2 * r := by
      have := (hball (hz z)).1
      simpa [he, Circle.norm_coe, abs_of_pos hrη.1] using this
    have h3 : (1 - (t : ℝ)) • g (r * z) + (t : ℝ) • (γ s + r • A z) =
        γ s + r • (A z + ((1 - (t : ℝ)) / r) • e) := by
      have h4 : A (r * z) = r • A z := by
        rw [← map_smul, Complex.real_smul]
      have h5 : g (r * z) = e + γ s + r • A z := by
        rw [he, h0, h4]
        abel
      rw [h5, smul_add r, smul_smul, mul_div_cancel₀ _ hrη.1.ne']
      module
    rw [h3]
    refine hr _ (mem_cthickening_of_dist_le _ (A z) _ _ ⟨z, rfl⟩ ?_)
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (sub_nonneg.2 t.2.2) hrη.1.le), div_mul_eq_mul_div,
      div_le_iff₀ hrη.1]
    exact (mul_le_of_le_one_left (norm_nonneg e) (by linarith [t.2.1])).trans h2

end

/-- The horizontal plane of space, as the complex plane. -/
def plane (ζ : ℂ) : ℝ × ℝ × ℝ :=
  (ζ.re, ζ.im, 0)

/-- A complex number is at most twice as long as its point of the plane. -/
theorem norm_coe_le_plane (ζ : ℂ) : ‖ζ‖ ≤ 2 * ‖plane ζ‖ := by
  have h1 : |ζ.re| ≤ ‖plane ζ‖ := norm_fst_le (plane ζ)
  have h2 : |ζ.im| ≤ ‖plane ζ‖ := (norm_fst_le (plane ζ).2).trans (norm_snd_le (plane ζ))
  have h3 := Complex.norm_le_abs_re_add_abs_im ζ
  linarith

/-- The point of the plane is at most as long as the complex number. -/
theorem norm_plane_le (ζ : ℂ) : ‖plane ζ‖ ≤ ‖ζ‖ := by
  have h1 := Complex.abs_re_le_norm ζ
  have h2 := Complex.abs_im_le_norm ζ
  refine max_le h1 (max_le h2 ?_)
  simp [plane]

/-- Let a set `B` near the origin consist, on one side of the horizontal plane, of points of a curve
that crosses the plane in the origin.  Then the small circles of the plane around the origin are
homotopic, off `B`, to smaller circles parallel to the plane around points of the curve on that side
that are close to the origin. -/
theorem homotopicOff_lift {B : Set (ℝ × ℝ × ℝ)} {c : ℝ → ℝ × ℝ × ℝ} {c' : ℝ × ℝ × ℝ} {t σ : ℝ}
    (hc : HasStrictDerivAt c c' t) (hc0 : c t = 0) (hc' : c'.2.2 ≠ 0)
    (hB : ∀ V ∈ 𝓝 t, ∀ᶠ q in 𝓝 0, 0 ≤ σ * q.2.2 → q ∈ B → q ∈ c '' V) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ᶠ y in 𝓝 t, 0 ≤ σ * (c y).2.2 → ∀ᶠ δ : ℝ in 𝓝[>] 0,
      HomotopicOff B (fun z => plane (r * z)) fun z => c y + plane (δ * z) := by
  set ε := |c'.2.2| / 2 with hε
  have hεpos : 0 < ε := by positivity
  -- close parameters of the curve are controlled by the heights of their points
  obtain ⟨V, hV, hVV⟩ : ∃ V ∈ 𝓝 t, ∀ x ∈ V, ∀ y ∈ V,
      ‖c x - c y - (x - y) • c'‖ ≤ ε * |x - y| := by
    obtain ⟨V, hV, h1⟩ :=
      hc.hasStrictFDerivAt.approximates_deriv_on_nhds (c := ⟨ε, hεpos.le⟩) (Or.inr hεpos)
    exact ⟨V, hV, fun x hx y hy => h1 x hx y hy⟩
  have hheight : ∀ x ∈ V, ∀ y ∈ V, ε * |x - y| ≤ |(c x).2.2 - (c y).2.2| := by
    intro x hx y hy
    have h1 : |(c x).2.2 - (c y).2.2 - (x - y) * c'.2.2| ≤ ε * |x - y| :=
      ((norm_snd_le (c x - c y - (x - y) • c').2).trans (norm_snd_le _)).trans (hVV x hx y hy)
    have h2 : |(x - y) * c'.2.2| = 2 * ε * |x - y| := by
      rw [abs_mul, hε]
      ring
    have h3 := abs_sub_abs_le_abs_sub ((x - y) * c'.2.2) ((c x).2.2 - (c y).2.2)
    rw [abs_sub_comm ((x - y) * c'.2.2)] at h3
    linarith
  have hdist : ∀ x ∈ V, ∀ y ∈ V, ‖c x - c y‖ ≤ (‖c'‖ / ε + 1) * |(c x).2.2 - (c y).2.2| := by
    intro x hx y hy
    have h1 : ‖c x - c y‖ ≤ (‖c'‖ + ε) * |x - y| := by
      have h2 := norm_add_le (c x - c y - (x - y) • c') ((x - y) • c')
      rw [sub_add_cancel, norm_smul, Real.norm_eq_abs] at h2
      linarith [hVV x hx y hy]
    refine h1.trans ?_
    have h2 : (‖c'‖ + ε) * |x - y| = (‖c'‖ / ε + 1) * (ε * |x - y|) := by
      field_simp
    rw [h2]
    exact mul_le_mul_of_nonneg_left (hheight x hx y hy) (by positivity)
  set K := ‖c'‖ / ε + 1 with hK
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 (hB V hV)
  filter_upwards [Ioo_mem_nhdsGT (half_pos hη)] with r hr
  have hcy : ∀ᶠ y in 𝓝 t, ‖c y‖ < min (η / 2) (r / (2 * (K + 1))) := by
    have h1 := hc.hasDerivAt.continuousAt.norm
    rw [ContinuousAt, hc0, norm_zero] at h1
    exact h1.eventually_lt_const (lt_min (half_pos hη) (div_pos hr.1 (by positivity)))
  filter_upwards [hcy, hV] with y hy hyV hσ
  filter_upwards [Ioo_mem_nhdsGT hr.1] with δ hδ
  have key := HomotopicOff.of_family (B := B)
    (H := fun τ z => (τ : ℝ) • c y + plane (((1 - (τ : ℝ)) * r + τ * δ : ℝ) * z)) ?_ ?_
  · simpa using key
  · unfold plane
    fun_prop
  · intro τ z hmem
    set ρ := (1 - (τ : ℝ)) * r + τ * δ with hρ
    have h0 : 0 ≤ (τ : ℝ) * δ := mul_nonneg τ.2.1 hδ.1.le
    have h1 : 0 ≤ 1 - (τ : ℝ) := sub_nonneg.2 τ.2.2
    have hρ0 : 0 ≤ ρ := add_nonneg (mul_nonneg h1 hr.1.le) h0
    have hρr : ρ ≤ r := by nlinarith [τ.2.1, hδ.2]
    have hn : ‖(ρ * z : ℂ)‖ = ρ := by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hρ0]
    have hyη := hy.trans_le (min_le_left _ _)
    have hyr := hy.trans_le (min_le_right _ _)
    have hh : ((τ : ℝ) • c y + plane (ρ * z)).2.2 = τ * (c y).2.2 := by simp [plane]
    obtain ⟨x, hxV, hx⟩ := hball (by
      rw [dist_zero_right]
      refine (norm_add_le _ _).trans_lt ?_
      have h2 := norm_plane_le (ρ * z)
      rw [norm_smul, Real.norm_of_nonneg τ.2.1]
      have h3 : (τ : ℝ) * ‖c y‖ ≤ ‖c y‖ := mul_le_of_le_one_left (norm_nonneg _) τ.2.2
      linarith [hr.2]) (by
        rw [hh, mul_left_comm]
        exact mul_nonneg τ.2.1 hσ) hmem
    have h2 : (c y).2.2 - (c x).2.2 = (1 - τ) * (c y).2.2 := by
      rw [hx, hh]
      ring
    have h3 := hdist y hyV x hxV
    rw [h2, abs_mul, abs_of_nonneg h1] at h3
    have h4 : |(c y).2.2| ≤ ‖c y‖ := (norm_snd_le (c y).2).trans (norm_snd_le _)
    have h5 : plane (ρ * z) = (1 - (τ : ℝ)) • c y - (c y - c x) := by
      rw [hx]
      module
    have h6 : ρ ≤ (1 - τ) * (2 * (K + 1) * ‖c y‖) := by
      have h7 := norm_coe_le_plane (ρ * z)
      have h8 := norm_sub_le ((1 - (τ : ℝ)) • c y) (c y - c x)
      rw [norm_smul, Real.norm_of_nonneg h1] at h8
      rw [hn, h5] at h7
      have h9 : K * ((1 - τ) * |(c y).2.2|) ≤ K * ((1 - τ) * ‖c y‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 h1) (by positivity)
      linarith
    have h7 : 2 * (K + 1) * ‖c y‖ < r := by
      rwa [lt_div_iff₀' (by positivity)] at hyr
    rcases h1.eq_or_lt with h8 | h8
    · rw [← h8, zero_mul] at h6
      have h9 : (τ : ℝ) = 1 := by linarith
      rw [hρ, h9] at h6
      linarith [hδ.1]
    · have := mul_lt_mul_of_pos_left h7 h8
      linarith

end Checks.RibbonGraph

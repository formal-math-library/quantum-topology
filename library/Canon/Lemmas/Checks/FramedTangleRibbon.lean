/-
Framed tangles are tangles of oriented ribbons.
-/
import Canon.Tangle.Framed
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Framed tangles as tangles of ribbons

The framed tangles of the category of framed tangles have oriented ribbons in place of intervals
and circles: bands and annuli, embedded and disjoint, that meet the faces of the box in standard
segments, so that those of stacked tangles fit together.  The direction of the ribbons along their
cores is a framing in the sense of `FramedTangleB`, and this gives every framed tangle whose arcs
are not tangent to the faces.

## Main definition

* `Checks.FramedTangleRibbon.IsRibbon T δ A B`: the bands `A` and the annuli `B` are ribbons of
  width `δ` at the faces along the tangle `T`.

## Main results

* `Checks.FramedTangleRibbon.existsUnique_framedTangle`: ribbons determine a framed tangle.
* `Checks.FramedTangleRibbon.eventually_isRibbon`: the narrow bands along the framing are ribbons.
-/

open Set Filter Topology
open scoped ContDiff

namespace Checks.FramedTangleRibbon

variable {a c : ℕ}

/-- The band that the field `ν` sweeps out along the curve `γ`. -/
def band (γ ν : ℝ → ℝ × ℝ × ℝ) (p : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  γ p.1 + p.2 • ν p.1

/-- The band of a smooth field along a smooth curve is smooth. -/
theorem contDiff_band {γ ν : ℝ → ℝ × ℝ × ℝ} (hγ : ContDiff ℝ ∞ γ) (hν : ContDiff ℝ ∞ ν) :
    ContDiff ℝ ∞ (band γ ν) :=
  (hγ.comp contDiff_fst).add (contDiff_snd.smul (hν.comp contDiff_fst))

/-- The derivative of a band. -/
theorem fderiv_band_apply {γ ν : ℝ → ℝ × ℝ × ℝ} (hγ : ContDiff ℝ ∞ γ) (hν : ContDiff ℝ ∞ ν)
    (p v : ℝ × ℝ) : fderiv ℝ (band γ ν) p v =
      v.1 • (deriv γ p.1 + p.2 • deriv ν p.1) + v.2 • ν p.1 := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => γ q.1) _ p :=
    ((hγ.differentiable (by simp)) p.1).hasDerivAt.hasFDerivAt.comp p hasFDerivAt_fst
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => ν q.1) _ p :=
    ((hν.differentiable (by simp)) p.1).hasDerivAt.hasFDerivAt.comp p hasFDerivAt_fst
  have h4 : fderiv ℝ (band γ ν) p = _ := (h1.add (hasFDerivAt_snd.smul h2)).fderiv
  rw [h4]
  simp
  module

/-- A smooth map with injective derivative at a point is injective near it. -/
theorem eventually_injective {f : ℝ × ℝ → ℝ × ℝ × ℝ} (hf : ContDiff ℝ ∞ f) {p : ℝ × ℝ}
    (h : Function.Injective (fderiv ℝ f p)) :
    ∀ᶠ q : (ℝ × ℝ) × (ℝ × ℝ) in 𝓝 (p, p), f q.1 = f q.2 → q.1 = q.2 := by
  obtain ⟨K, hK0, hK⟩ := (fderiv ℝ f p).toLinearMap.exists_antilipschitzWith
    (LinearMap.ker_eq_bot.2 h)
  have h1 := (hf.contDiffAt.hasStrictFDerivAt (x := p) (by simp)).isLittleO.def
    (c := (2 * K : ℝ)⁻¹) (by positivity)
  filter_upwards [h1] with q hq he
  have h2 := hK.le_mul_dist q.1 q.2
  rw [dist_eq_norm, dist_eq_norm] at h2
  rw [he, sub_self, zero_sub, norm_neg] at hq
  have h3 : ‖(fderiv ℝ f p) q.1 - (fderiv ℝ f p) q.2‖ ≤ (2 * K : ℝ)⁻¹ * ‖q.1 - q.2‖ := by
    rwa [← map_sub]
  have h4 : ‖q.1 - q.2‖ ≤ K * ((2 * K : ℝ)⁻¹ * ‖q.1 - q.2‖) :=
    h2.trans (mul_le_mul_of_nonneg_left h3 K.coe_nonneg)
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast hK0.ne'
  have h5 : K * ((2 * K : ℝ)⁻¹ * ‖q.1 - q.2‖) = ‖q.1 - q.2‖ / 2 := by
    field_simp
  rw [h5] at h4
  have h6 : ‖q.1 - q.2‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
  exact sub_eq_zero.1 (norm_eq_zero.1 h6)

/-- The derivative of a band is injective on the core if the field is nowhere tangent. -/
theorem injective_fderiv_band {γ ν : ℝ → ℝ × ℝ × ℝ} (hγ : ContDiff ℝ ∞ γ) (hν : ContDiff ℝ ∞ ν)
    {t : ℝ} (hder : deriv γ t ≠ 0) (htan : ∀ r : ℝ, ν t ≠ r • deriv γ t) :
    Function.Injective (fderiv ℝ (band γ ν) (t, 0)) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  rw [fderiv_band_apply hγ hν] at hv
  simp only [zero_smul, add_zero] at hv
  have h2 : v.2 = 0 := by
    by_contra h2
    refine htan (-(v.2⁻¹ * v.1)) ?_
    have h3 : v.2 • ν t = -(v.1 • deriv γ t) := eq_neg_of_add_eq_zero_right hv
    rw [← inv_smul_smul₀ h2 (ν t), h3, smul_neg, smul_smul, neg_smul]
  rw [h2, zero_smul, add_zero] at hv
  exact Prod.ext ((smul_eq_zero.1 hv).resolve_right hder) h2

/-- Narrow bands along disjoint curves are disjoint. -/
theorem eventually_band_ne {γ ν γ' ν' : ℝ → ℝ × ℝ × ℝ} (hγ : Continuous γ) (hν : Continuous ν)
    (hγ' : Continuous γ') (hν' : Continuous ν') {K K' : Set ℝ} (hK : IsCompact K)
    (hK' : IsCompact K') (h : ∀ t ∈ K, ∀ t' ∈ K', γ t ≠ γ' t') :
    ∀ᶠ q in 𝓝 (0 : ℝ × ℝ), ∀ x ∈ K ×ˢ K', band γ ν (x.1, q.1) ≠ band γ' ν' (x.2, q.2) := by
  refine (hK.prod hK').eventually_forall_of_forall_eventually fun x hx => ?_
  have h1 : Continuous fun z : (ℝ × ℝ) × (ℝ × ℝ) => band γ ν (z.2.1, z.1.1) := by
    unfold band; fun_prop
  have h2 : Continuous fun z : (ℝ × ℝ) × (ℝ × ℝ) => band γ' ν' (z.2.2, z.1.2) := by
    unfold band; fun_prop
  refine (isOpen_ne_fun h1 h2).mem_nhds ?_
  simpa [band] using h x.1 hx.1 x.2 hx.2

/-- A narrow band along an embedded curve is embedded.  Here `R` is the set of the periods of the
curve: `{0}` for an arc and the integers for a closed curve. -/
theorem eventually_band_injective {γ ν : ℝ → ℝ × ℝ × ℝ} (hγ : ContDiff ℝ ∞ γ)
    (hν : ContDiff ℝ ∞ ν) {K R : Set ℝ} (hK : IsCompact K) (hγR : ∀ r ∈ R, ∀ t, γ (t - r) = γ t)
    (hνR : ∀ r ∈ R, ∀ t, ν (t - r) = ν t) (hder : ∀ t ∈ K, deriv γ t ≠ 0)
    (htan : ∀ t ∈ K, ∀ r : ℝ, ν t ≠ r • deriv γ t)
    (hinj : ∀ t ∈ K, ∀ t' ∈ K, γ t = γ t' → t' - t ∈ R) :
    ∀ᶠ q in 𝓝 (0 : ℝ × ℝ), ∀ x ∈ K ×ˢ K,
      band γ ν (x.1, q.1) = band γ ν (x.2, q.2) → x.2 - x.1 ∈ R ∧ q.1 = q.2 := by
  refine (hK.prod hK).eventually_forall_of_forall_eventually fun x hx => ?_
  by_cases h : γ x.1 = γ x.2
  · have hr := hinj x.1 hx.1 x.2 hx.2 h
    set r := x.2 - x.1 with hrdef
    have h1 := eventually_injective (contDiff_band hγ hν)
      (injective_fderiv_band hγ hν (hder x.1 hx.1) (htan x.1 hx.1))
    have h2 : Tendsto (fun z : (ℝ × ℝ) × (ℝ × ℝ) => ((z.2.1, z.1.1), (z.2.2 - r, z.1.2)))
        (𝓝 (0, x)) (𝓝 ((x.1, 0), (x.1, 0))) := by
      have h3 : Continuous fun z : (ℝ × ℝ) × (ℝ × ℝ) =>
          ((z.2.1, z.1.1), (z.2.2 - r, z.1.2)) := by fun_prop
      convert h3.tendsto (0, x) using 2
      simp [hrdef]
    filter_upwards [h2.eventually h1] with z hz he
    have h4 : band γ ν (z.2.2 - r, z.1.2) = band γ ν (z.2.2, z.1.2) := by
      simp only [band, hγR r hr, hνR r hr]
    have h5 := hz (he.trans h4.symm)
    have h6 : z.2.1 = z.2.2 - r := congrArg Prod.fst h5
    exact ⟨by rw [h6, sub_sub_cancel]; exact hr, congrArg Prod.snd h5⟩
  · have h1 : Continuous fun z : (ℝ × ℝ) × (ℝ × ℝ) => band γ ν (z.2.1, z.1.1) :=
      (contDiff_band hγ hν).continuous.comp (by fun_prop)
    have h2 : Continuous fun z : (ℝ × ℝ) × (ℝ × ℝ) => band γ ν (z.2.2, z.1.2) :=
      (contDiff_band hγ hν).continuous.comp (by fun_prop)
    have h3 := (isOpen_ne_fun h1 h2).mem_nhds (x := (0, x)) (by simpa [band] using h)
    filter_upwards [h3] with z hz he
    exact absurd he hz

/-- A property of all small pairs holds for the multiples of all pairs in the unit square by a
small number. -/
theorem eventually_scale {P : ℝ × ℝ → Prop} (h : ∀ᶠ q in 𝓝 (0 : ℝ × ℝ), P q) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, P (δ * s, δ * s') := by
  obtain ⟨r, hr, h1⟩ := Metric.eventually_nhds_iff.1 h
  filter_upwards [Ioo_mem_nhdsGT hr] with δ hδ s hs s' hs'
  refine h1 ?_
  have h2 : ∀ s ∈ Icc (0 : ℝ) 1, |δ * s| < r := fun s hs => by
    rw [abs_of_nonneg (mul_nonneg hδ.1.le hs.1)]
    exact (mul_le_of_le_one_right hδ.1.le hs.2).trans_lt hδ.2
  rw [dist_zero_right, Prod.norm_def]
  exact max_lt (h2 s hs) (h2 s' hs')

/-- A function that is positive on the open unit interval, and vanishes at the ends to first order
only if at all, stays positive when a small multiple of a function is added that vanishes where it
does. -/
theorem eventually_pos {g k : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hk : ContDiff ℝ ∞ k)
    (hpos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < g t)
    (h0 : 0 < g 0 ∨ g 0 = 0 ∧ k 0 = 0 ∧ deriv g 0 ≠ 0)
    (h1 : 0 < g 1 ∨ g 1 = 0 ∧ k 1 = 0 ∧ deriv g 1 ≠ 0) :
    ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, t ∈ Ioo (0 : ℝ) 1 → 0 < g t + s * k t := by
  have hc : Continuous fun z : ℝ × ℝ => g z.2 + z.1 * k z.2 :=
    (hg.continuous.comp continuous_snd).add
      (continuous_fst.mul (hk.continuous.comp continuous_snd))
  have hin : ∀ t, 0 < g t → ∀ᶠ z : ℝ × ℝ in 𝓝 (0, t), 0 < g z.2 + z.1 * k z.2 := fun t ht =>
    (isOpen_lt continuous_const hc).mem_nhds (by simpa using ht)
  -- the quotients by the distance to a common zero are continuous there
  have hend : ∀ e, g e = 0 → k e = 0 → ∀ z : ℝ × ℝ,
      g z.2 + z.1 * k z.2 = (z.2 - e) * (dslope g e z.2 + z.1 * dslope k e z.2) := by
    intro e hge hke z
    have h2 := sub_smul_dslope g e z.2
    have h3 := sub_smul_dslope k e z.2
    rw [hge, sub_zero, smul_eq_mul] at h2
    rw [hke, sub_zero, smul_eq_mul] at h3
    rw [← h2, ← h3]
    ring
  have hcont : ∀ e, ContinuousAt (fun z : ℝ × ℝ => dslope g e z.2 + z.1 * dslope k e z.2)
      (0, e) := by
    intro e
    have h2 : ContinuousAt (dslope g e) e :=
      continuousAt_dslope_same.2 (hg.differentiable (by simp) e)
    have h3 : ContinuousAt (dslope k e) e :=
      continuousAt_dslope_same.2 (hk.differentiable (by simp) e)
    exact (ContinuousAt.comp (x := ((0, e) : ℝ × ℝ)) (f := Prod.snd) h2 continuousAt_snd).add
      (continuousAt_fst.mul
        (ContinuousAt.comp (x := ((0, e) : ℝ × ℝ)) (f := Prod.snd) h3 continuousAt_snd))
  refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
  rcases ht.1.eq_or_lt with rfl | ht0
  · rcases h0 with h0 | ⟨hg0, hk0, hd0⟩
    · exact (hin 0 h0).mono fun z hz _ => hz
    · have hd : 0 < deriv g 0 := by
        refine lt_of_le_of_ne ?_ hd0.symm
        have h2 := (hg.differentiable (by simp) 0).hasDerivAt.tendsto_slope_zero_right
        refine ge_of_tendsto h2 ?_
        filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with x hx
        rw [zero_add, hg0, sub_zero, smul_eq_mul]
        exact mul_nonneg (inv_nonneg.2 hx.1.le) (hpos x hx).le
      have h2 := Tendsto.eventually_const_lt (u := (0 : ℝ)) (by simpa using hd) (hcont 0)
      filter_upwards [h2] with z hz hz2
      rw [hend 0 hg0 hk0]
      exact mul_pos (by simpa using hz2.1) hz
  rcases ht.2.eq_or_lt with rfl | ht1
  · rcases h1 with h1 | ⟨hg1, hk1, hd1⟩
    · exact (hin 1 h1).mono fun z hz _ => hz
    · have hd : deriv g 1 < 0 := by
        refine lt_of_le_of_ne ?_ hd1
        have h2 := (hg.differentiable (by simp) 1).hasDerivAt.tendsto_slope_zero_left
        refine le_of_tendsto h2 ?_
        filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.2 (zero_lt_one' ℝ))] with x hx
        rw [hg1, sub_zero, smul_eq_mul]
        exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.2 hx.2.le)
          (hpos (1 + x) ⟨by linarith [hx.1], by linarith [hx.2]⟩).le
      have h2 := Tendsto.eventually_lt_const (u := (0 : ℝ)) (by simpa using hd) (hcont 1)
      filter_upwards [h2] with z hz hz2
      rw [hend 1 hg1 hk1]
      exact mul_pos_of_neg_of_neg (by linarith [hz2.2]) hz
  · exact (hin t (hpos t ⟨ht0, ht1⟩)).mono fun z hz _ => hz

/-- **Ribbons along a tangle.**  The intervals and the circles of the tangle `T` are replaced by
ribbons: bands `A i` on the unit square and annuli `B j`, periodic in the first parameter, on
which the tangle is the edge where the second parameter is `0`.  The ribbons are embedded and
disjoint, lie in the open box but for the ends of the bands, and these are standard segments of
length `δ` in the faces, all on the same side, so that the ribbons of stacked tangles can be glued
with their orientations. -/
structure IsRibbon (T : TangleB a c) (δ : ℝ) (A : Fin a → ℝ × ℝ → ℝ × ℝ × ℝ)
    (B : Fin c → ℝ × ℝ → ℝ × ℝ × ℝ) : Prop where
  pos : 0 < δ
  contDiff_band : ∀ i, ContDiff ℝ ∞ (A i)
  contDiff_annulus : ∀ j, ContDiff ℝ ∞ (B j)
  band_core : ∀ i t, A i (t, 0) = T.arc i t
  annulus_core : ∀ j t, B j (t, 0) = T.circle j t
  annulus_periodic : ∀ j t s, B j (t + 1, s) = B j (t, s)
  band_immersed : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
    Function.Injective (fderiv ℝ (A i) (t, s))
  annulus_immersed : ∀ j t, ∀ s ∈ Icc (0 : ℝ) 1, Function.Injective (fderiv ℝ (B j) (t, s))
  band_injective : ∀ i i', ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
    ∀ s' ∈ Icc (0 : ℝ) 1, A i (t, s) = A i' (t', s') → i = i' ∧ t = t' ∧ s = s'
  annulus_injective : ∀ j j', ∀ t ∈ Ico (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Ico (0 : ℝ) 1,
    ∀ s' ∈ Icc (0 : ℝ) 1, B j (t, s) = B j' (t', s') → j = j' ∧ t = t' ∧ s = s'
  band_ne_annulus : ∀ i j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t', ∀ s' ∈ Icc (0 : ℝ) 1,
    A i (t, s) ≠ B j (t', s')
  band_mem : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
    A i (t, s) ∈ TangleB.openBox T.width T.height
  annulus_mem : ∀ j t, ∀ s ∈ Icc (0 : ℝ) 1, B j (t, s) ∈ TangleB.openBox T.width T.height
  band_zero : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, A i (0, s) = T.arc i 0 + s • (0, -δ, 0)
  band_one : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, A i (1, s) = T.arc i 1 + s • (0, -δ, 0)

/-- The derivative across a ribbon at its ends. -/
theorem deriv_eq_of_segment {f : ℝ → ℝ × ℝ × ℝ} (hf : DifferentiableAt ℝ f 0) {p v : ℝ × ℝ × ℝ}
    (h : ∀ s ∈ Icc (0 : ℝ) 1, f s = p + s • v) : deriv f 0 = v := by
  have h1 : HasDerivWithinAt f (deriv f 0) (Icc 0 1) 0 := hf.hasDerivAt.hasDerivWithinAt
  have h2 : HasDerivWithinAt (fun s : ℝ => p + s • v) v (Icc 0 1) 0 := by
    have h3 := ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
    rw [one_smul] at h3
    exact h3.hasDerivWithinAt
  exact ((uniqueDiffOn_Icc_zero_one 0 (by simp)).eq_deriv _ h1
    (h2.congr (fun s hs => h s hs) (h 0 (by simp))))

/-- The derivative of a map of two parameters in the second one. -/
theorem deriv_snd {f : ℝ × ℝ → ℝ × ℝ × ℝ} (hf : ContDiff ℝ ∞ f) (t : ℝ) :
    deriv (fun s => f (t, s)) 0 = fderiv ℝ f (t, 0) (0, 1) := by
  have h1 : HasDerivAt (fun s : ℝ => (t, s)) ((0, 1) : ℝ × ℝ) 0 :=
    (hasDerivAt_const (0 : ℝ) t).prodMk (hasDerivAt_id 0)
  exact ((hf.differentiable (by simp) (t, 0)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1).deriv

/-- The derivative of a map of two parameters in the first one. -/
theorem deriv_fst {f : ℝ × ℝ → ℝ × ℝ × ℝ} (hf : ContDiff ℝ ∞ f) (t : ℝ) :
    deriv (fun t => f (t, 0)) t = fderiv ℝ f (t, 0) (1, 0) := by
  have h1 : HasDerivAt (fun t : ℝ => (t, (0 : ℝ))) ((1, 0) : ℝ × ℝ) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℝ))
  exact ((hf.differentiable (by simp) (t, 0)).hasFDerivAt.comp_hasDerivAt t h1).deriv

/-- The direction of an immersed ribbon is nowhere tangent to its core. -/
theorem deriv_snd_ne {f : ℝ × ℝ → ℝ × ℝ × ℝ} (hf : ContDiff ℝ ∞ f) {t : ℝ}
    (h : Function.Injective (fderiv ℝ f (t, 0))) (r : ℝ) :
    deriv (fun s => f (t, s)) 0 ≠ r • deriv (fun t => f (t, 0)) t := by
  rw [deriv_snd hf, deriv_fst hf, ← map_smul]
  intro h1
  have h2 := congrArg Prod.snd (h h1)
  simp at h2

/-- The direction of a smooth ribbon is smooth along the core. -/
theorem contDiff_deriv_snd {f : ℝ × ℝ → ℝ × ℝ × ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ fun t => deriv (fun s => f (t, s)) 0 := by
  simp_rw [deriv_snd hf]
  exact ((hf.fderiv_right (m := ∞) (by simp)).comp (contDiff_id.prodMk contDiff_const)).clm_apply
    contDiff_const

/-- **Ribbons determine a framed tangle**: the framing is the direction of the ribbons along their
cores, in units of their width at the faces. -/
theorem existsUnique_framedTangle {T : TangleB a c} {δ : ℝ} {A : Fin a → ℝ × ℝ → ℝ × ℝ × ℝ}
    {B : Fin c → ℝ × ℝ → ℝ × ℝ × ℝ} (h : IsRibbon T δ A B) :
    ∃! F : FramedTangleB a c, F.toTangleB = T ∧
      (∀ i t, δ • F.arcFrame i t = deriv (fun s => A i (t, s)) 0) ∧
      ∀ j t, δ • F.circleFrame j t = deriv (fun s => B j (t, s)) 0 := by
  have hδ := h.pos.ne'
  have hA : ∀ i, (fun t => A i (t, 0)) = T.arc i := fun i => funext (h.band_core i)
  have hB : ∀ j, (fun t => B j (t, 0)) = T.circle j := fun j => funext (h.annulus_core j)
  have hsm : ∀ (u w : ℝ × ℝ × ℝ) (r : ℝ), u ≠ (δ * r) • w → δ⁻¹ • u ≠ r • w := by
    intro u w r hu hr
    refine hu ?_
    rw [mul_smul, ← hr, smul_inv_smul₀ hδ]
  have hend : ∀ i (e : ℝ), (∀ s ∈ Icc (0 : ℝ) 1, A i (e, s) = T.arc i e + s • (0, -δ, 0)) →
      δ⁻¹ • deriv (fun s => A i (e, s)) 0 = (0, -1, 0) := by
    intro i e he
    have h1 : DifferentiableAt ℝ (fun s => A i (e, s)) 0 :=
      ((h.contDiff_band i).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) 0
    rw [deriv_eq_of_segment h1 he]
    simp [hδ]
  refine ⟨{ T with
    arcFrame := fun i t => δ⁻¹ • deriv (fun s => A i (t, s)) 0
    circleFrame := fun j t => δ⁻¹ • deriv (fun s => B j (t, s)) 0
    arcFrame_not_tangent := fun i t ht r => hsm _ _ _ ?_
    arcFrame_zero := fun i => hend i 0 (h.band_zero i)
    arcFrame_one := fun i => hend i 1 (h.band_one i)
    arcFrame_contDiff := fun i => (contDiff_deriv_snd (h.contDiff_band i)).const_smul _
    circleFrame_not_tangent := fun j t r => hsm _ _ _ ?_
    circleFrame_periodic := fun j t => by simp_rw [h.annulus_periodic]
    circleFrame_contDiff := fun j => (contDiff_deriv_snd (h.contDiff_annulus j)).const_smul _ },
    ⟨rfl, fun i t => smul_inv_smul₀ hδ _, fun j t => smul_inv_smul₀ hδ _⟩, ?_⟩
  · rw [← hA]
    exact deriv_snd_ne (h.contDiff_band i) (h.band_immersed i t ht 0 (by simp)) _
  · rw [← hB]
    exact deriv_snd_ne (h.contDiff_annulus j) (h.annulus_immersed j t 0 (by simp)) _
  · rintro ⟨T', f, g, _, _, _, _, _, _, _⟩ ⟨rfl, hf, hg⟩
    congr 1
    · exact funext fun i => funext fun t => by rw [← hf, inv_smul_smul₀ hδ]
    · exact funext fun j => funext fun t => by rw [← hg, inv_smul_smul₀ hδ]

/-- The one-parameter form of `eventually_scale`. -/
theorem eventually_scale_one {P : ℝ → Prop} (h : ∀ᶠ s in 𝓝 (0 : ℝ), P s) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1, P (δ * s) := by
  have h1 : ∀ᶠ q in 𝓝 (0 : ℝ × ℝ), P q.1 := (continuous_fst.tendsto (0 : ℝ × ℝ)).eventually h
  exact (eventually_scale h1).mono fun δ hδ s hs => hδ s hs s hs

/-- Narrow bands along an immersed curve are immersed. -/
theorem eventually_immersed {γ ν : ℝ → ℝ × ℝ × ℝ} (hγ : ContDiff ℝ ∞ γ) (hν : ContDiff ℝ ∞ ν)
    (hder : ∀ t ∈ Icc (0 : ℝ) 1, deriv γ t ≠ 0)
    (htan : ∀ t ∈ Icc (0 : ℝ) 1, ∀ r : ℝ, ν t ≠ r • deriv γ t) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      Function.Injective (fderiv ℝ (fun p : ℝ × ℝ => band γ ν (p.1, δ * p.2)) (t, s)) := by
  have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1,
      Function.Injective (fderiv ℝ (band γ ν) (t, s)) := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
    have h2 : Continuous fun z : ℝ × ℝ => fderiv ℝ (band γ ν) (z.2, z.1) :=
      ((contDiff_band hγ hν).continuous_fderiv (by simp)).comp continuous_swap
    exact (ContinuousLinearMap.isOpen_injective.preimage h2).mem_nhds
      (injective_fderiv_band hγ hν (hder t ht) (htan t ht))
  filter_upwards [eventually_scale_one h1, self_mem_nhdsWithin] with δ hδ hδ0 t ht s hs
  have h3 : HasFDerivAt (fun p : ℝ × ℝ => (p.1, δ * p.2))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (δ • ContinuousLinearMap.snd ℝ ℝ ℝ)) (t, s) :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_snd.const_mul δ)
  have h4 : HasFDerivAt (band γ ν) (fderiv ℝ (band γ ν) (t, δ * s)) (t, δ * s) :=
    ((contDiff_band hγ hν).differentiable (by simp) (t, δ * s)).hasFDerivAt
  have h7 : fderiv ℝ (fun p : ℝ × ℝ => band γ ν (p.1, δ * p.2)) (t, s) = _ :=
    (HasFDerivAt.comp (g := band γ ν) (f := fun p : ℝ × ℝ => (p.1, δ * p.2)) (t, s) h4 h3).fderiv
  rw [h7]
  refine (hδ s hs t ht).comp fun v w (hvw : (v.1, δ * v.2) = (w.1, δ * w.2)) => ?_
  obtain ⟨h5, h6⟩ := Prod.mk.inj hvw
  exact Prod.ext h5 (mul_left_cancel₀ (ne_of_gt hδ0) h6)

/-- The open box is open. -/
theorem isOpen_openBox (w h : ℝ) : IsOpen (TangleB.openBox w h) := by
  simp only [TangleB.openBox, ofPred_and]
  repeat' apply IsOpen.inter
  all_goals exact isOpen_lt (by fun_prop) (by fun_prop)

/-- A narrow band along an arc that is not tangent to the faces lies in the open box but for its
ends. -/
theorem eventually_band_mem (F : FramedTangleB a c) (i : Fin a)
    (h0 : (deriv (F.arc i) 0).2.2 ≠ 0) (h1 : (deriv (F.arc i) 1).2.2 ≠ 0) :
    ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, t ∈ Ioo (0 : ℝ) 1 →
      band (F.arc i) (F.arcFrame i) (t, s) ∈ TangleB.openBox F.width F.height := by
  have hγ := F.arc_contDiff i
  have hν := F.arcFrame_contDiff i
  have hd : ∀ t, HasDerivAt (F.arc i) (deriv (F.arc i) t) t := fun t =>
    (hγ.differentiable (by simp) t).hasDerivAt
  have hz1 : ∀ t, HasDerivAt (fun t => (F.arc i t).2.2) (deriv (F.arc i) t).2.2 t := fun t => by
    simpa using (show HasFDerivAt _ _ t from (hd t).snd.snd).hasDerivAt
  have hz : ∀ t, deriv (fun t => (F.arc i t).2.2) t = (deriv (F.arc i) t).2.2 := fun t =>
    (hz1 t).deriv
  have hz' : ∀ t, deriv (fun t => F.height - (F.arc i t).2.2) t = -(deriv (F.arc i) t).2.2 :=
    fun t => ((hz1 t).const_sub F.height).deriv
  obtain ⟨a1, a2, a3, a4⟩ := F.arc_zero_mem i
  obtain ⟨b1, b2, b3, b4⟩ := F.arc_one_mem i
  have f0 := F.arcFrame_zero i
  have f1 := F.arcFrame_one i
  have hm := F.arc_mem_openBox i
  have e1 := eventually_pos (g := fun t => (F.arc i t).1) (k := fun t => (F.arcFrame i t).1)
    hγ.fst hν.fst (fun t ht => (hm t ht).1) (Or.inl a1) (Or.inl b1)
  have e2 := eventually_pos (g := fun t => F.width - (F.arc i t).1)
    (k := fun t => -(F.arcFrame i t).1) (contDiff_const.sub hγ.fst) hν.fst.neg
    (fun t ht => sub_pos.2 (hm t ht).2.1) (Or.inl (sub_pos.2 a2)) (Or.inl (sub_pos.2 b2))
  have e3 := eventually_pos (g := fun t => 1 + (F.arc i t).2.1) (k := fun t => (F.arcFrame i t).2.1)
    (contDiff_const.add hγ.snd.fst) hν.snd.fst (fun t ht => by linarith [(hm t ht).2.2.1])
    (Or.inl (by rw [a3]; norm_num)) (Or.inl (by rw [b3]; norm_num))
  have e4 := eventually_pos (g := fun t => 1 - (F.arc i t).2.1)
    (k := fun t => -(F.arcFrame i t).2.1) (contDiff_const.sub hγ.snd.fst) hν.snd.fst.neg
    (fun t ht => by linarith [(hm t ht).2.2.2.1]) (Or.inl (by rw [a3]; norm_num))
    (Or.inl (by rw [b3]; norm_num))
  have e5 := eventually_pos (g := fun t => (F.arc i t).2.2) (k := fun t => (F.arcFrame i t).2.2)
    hγ.snd.snd hν.snd.snd (fun t ht => (hm t ht).2.2.2.2.1)
    (a4.symm.imp (fun h => by rw [h]; exact F.height_pos)
      fun h => ⟨h, by simp [f0], by rwa [hz]⟩)
    (b4.symm.imp (fun h => by rw [h]; exact F.height_pos)
      fun h => ⟨h, by simp [f1], by rwa [hz]⟩)
  have e6 := eventually_pos (g := fun t => F.height - (F.arc i t).2.2)
    (k := fun t => -(F.arcFrame i t).2.2) (contDiff_const.sub hγ.snd.snd) hν.snd.snd.neg
    (fun t ht => sub_pos.2 (hm t ht).2.2.2.2.2)
    (a4.imp (fun h => by rw [h, sub_zero]; exact F.height_pos)
      fun h => ⟨by rw [h, sub_self], by simp [f0], by rw [hz']; exact neg_ne_zero.2 h0⟩)
    (b4.imp (fun h => by rw [h, sub_zero]; exact F.height_pos)
      fun h => ⟨by rw [h, sub_self], by simp [f1], by rw [hz']; exact neg_ne_zero.2 h1⟩)
  filter_upwards [e1, e2, e3, e4, e5, e6] with s k1 k2 k3 k4 k5 k6 t ht ht'
  have k1 := k1 t ht ht'
  have k2 := k2 t ht ht'
  have k3 := k3 t ht ht'
  have k4 := k4 t ht ht'
  have k5 := k5 t ht ht'
  have k6 := k6 t ht ht'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [band, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
    linarith

/-- A narrow annulus lies in the open box. -/
theorem eventually_annulus_mem (F : FramedTangleB a c) (j : Fin c) :
    ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1,
      band (F.circle j) (F.circleFrame j) (t, s) ∈ TangleB.openBox F.width F.height := by
  refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
  have h1 : Continuous fun z : ℝ × ℝ => band (F.circle j) (F.circleFrame j) (z.2, z.1) :=
    (contDiff_band (F.circle_contDiff j) (F.circleFrame_contDiff j)).continuous.comp
      continuous_swap
  refine ((isOpen_openBox F.width F.height).preimage h1).mem_nhds ?_
  simpa [band] using F.circle_mem_openBox j t

/-- **Every framed tangle is a tangle of ribbons.**  If no arc is tangent to the faces, the narrow
bands along the framing are ribbons, and their direction is the framing. -/
theorem eventually_isRibbon (F : FramedTangleB a c)
    (hF : ∀ i, (deriv (F.arc i) 0).2.2 ≠ 0 ∧ (deriv (F.arc i) 1).2.2 ≠ 0) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), IsRibbon F.toTangleB δ
      (fun i p => band (F.arc i) (F.arcFrame i) (p.1, δ * p.2))
      (fun j p => band (F.circle j) (F.circleFrame j) (p.1, δ * p.2)) := by
  have hγn : ∀ j (n : ℤ) t, F.circle j (t - n) = F.circle j t := fun j n t => by
    simpa using (F.circle_periodic j).sub_int_mul_eq (x := t) n
  have hνn : ∀ j (n : ℤ) t, F.circleFrame j (t - n) = F.circleFrame j t := fun j n t => by
    simpa using (F.circleFrame_periodic j).sub_int_mul_eq (x := t) n
  have hbn : ∀ j (n : ℤ) t s, band (F.circle j) (F.circleFrame j) (t - n, s) =
      band (F.circle j) (F.circleFrame j) (t, s) := fun j n t s => by
    simp only [band, hγn, hνn]
  have hfr : ∀ t : ℝ, t - ⌊t⌋ ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  have e1 := eventually_all.2 fun i => eventually_immersed (F.arc_contDiff i)
    (F.arcFrame_contDiff i) (F.arc_deriv_ne_zero i) (F.arcFrame_not_tangent i)
  have e2 := eventually_all.2 fun j => eventually_immersed (F.circle_contDiff j)
    (F.circleFrame_contDiff j) (fun t _ => F.circle_deriv_ne_zero j t)
    (fun t _ => F.circleFrame_not_tangent j t)
  have e3 := eventually_all.2 fun i => eventually_scale (eventually_band_injective (R := {0})
    (F.arc_contDiff i) (F.arcFrame_contDiff i) isCompact_Icc (by simp) (by simp)
    (F.arc_deriv_ne_zero i) (F.arcFrame_not_tangent i)
    fun t ht t' ht' h => by simp [(F.arc_injective i i t ht t' ht' h).2])
  have e4 := eventually_all.2 fun i => eventually_all.2 fun i' => eventually_all.2
    fun hi : i ≠ i' => eventually_scale (eventually_band_ne (F.arc_contDiff i).continuous
      (F.arcFrame_contDiff i).continuous (F.arc_contDiff i').continuous
      (F.arcFrame_contDiff i').continuous isCompact_Icc isCompact_Icc
      fun t ht t' ht' h => hi (F.arc_injective i i' t ht t' ht' h).1)
  have hcirc : ∀ j j', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      F.circle j t = F.circle j' t' → j = j' ∧ t' - t ∈ range ((↑) : ℤ → ℝ) := by
    intro j j' t _ t' _ h
    rw [← hγn j ⌊t⌋, ← hγn j' ⌊t'⌋] at h
    obtain ⟨h1, h2⟩ := F.circle_injective j j' _ ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩ _
      ⟨Int.fract_nonneg t', Int.fract_lt_one t'⟩ h
    have h3 : t - ⌊t⌋ = t' - ⌊t'⌋ := h2
    exact ⟨h1, ⌊t'⌋ - ⌊t⌋, by push_cast; linarith⟩
  have e5 := eventually_all.2 fun j => eventually_scale (eventually_band_injective
    (R := range ((↑) : ℤ → ℝ)) (F.circle_contDiff j) (F.circleFrame_contDiff j)
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)) (by rintro _ ⟨n, rfl⟩ t; exact hγn j n t)
    (by rintro _ ⟨n, rfl⟩ t; exact hνn j n t) (fun t _ => F.circle_deriv_ne_zero j t)
    (fun t _ => F.circleFrame_not_tangent j t) fun t ht t' ht' h => (hcirc j j t ht t' ht' h).2)
  have e6 := eventually_all.2 fun j => eventually_all.2 fun j' => eventually_all.2
    fun hj : j ≠ j' => eventually_scale (eventually_band_ne (F.circle_contDiff j).continuous
      (F.circleFrame_contDiff j).continuous (F.circle_contDiff j').continuous
      (F.circleFrame_contDiff j').continuous (isCompact_Icc (a := (0 : ℝ)) (b := 1))
      (isCompact_Icc (a := (0 : ℝ)) (b := 1))
      fun t ht t' ht' h => hj (hcirc j j' t ht t' ht' h).1)
  have e7 := eventually_all.2 fun i => eventually_all.2 fun j => eventually_scale
    (eventually_band_ne (F.arc_contDiff i).continuous (F.arcFrame_contDiff i).continuous
      (F.circle_contDiff j).continuous (F.circleFrame_contDiff j).continuous isCompact_Icc
      (isCompact_Icc (a := (0 : ℝ)) (b := 1)) fun t ht t' _ => F.arc_ne_circle i j t ht t')
  have e8 := eventually_all.2 fun i =>
    eventually_scale_one (eventually_band_mem F i (hF i).1 (hF i).2)
  have e9 := eventually_all.2 fun j => eventually_scale_one (eventually_annulus_mem F j)
  filter_upwards [e1, e2, e3, e4, e5, e6, e7, e8, e9, self_mem_nhdsWithin] with
    δ h1 h2 h3 h4 h5 h6 h7 h8 h9 hδ
  have hsm : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1, δ * p.2) :=
    contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)
  have hinj : ∀ {s s' : ℝ}, δ * s = δ * s' → s = s' := fun h => mul_left_cancel₀ (ne_of_gt hδ) h
  exact
    { pos := hδ
      contDiff_band := fun i => (contDiff_band (F.arc_contDiff i) (F.arcFrame_contDiff i)).comp hsm
      contDiff_annulus := fun j =>
        (contDiff_band (F.circle_contDiff j) (F.circleFrame_contDiff j)).comp hsm
      band_core := fun i t => by simp [band]
      annulus_core := fun j t => by simp [band]
      annulus_periodic := fun j t s => by
        simp only [band, F.circle_periodic j t, F.circleFrame_periodic j t]
      band_immersed := h1
      annulus_immersed := fun j t s hs => by
        have h10 := h2 j (t - ⌊t⌋) (hfr t) s hs
        have h11 := fderiv_comp_sub (𝕜 := ℝ) (x := (t, s))
          (f := fun p : ℝ × ℝ => band (F.circle j) (F.circleFrame j) (p.1, δ * p.2)) (⌊t⌋, 0)
        simp only [Prod.fst_sub, Prod.snd_sub, sub_zero, hbn, Prod.mk_sub_mk] at h11
        rwa [h11]
      band_injective := fun i i' t ht s hs t' ht' s' hs' h => by
        by_cases hi : i = i'
        · subst hi
          obtain ⟨h10, h11⟩ := h3 i s hs s' hs' (t, t') ⟨ht, ht'⟩ h
          exact ⟨rfl, (sub_eq_zero.1 h10).symm, hinj h11⟩
        · exact absurd h (h4 i i' hi s hs s' hs' (t, t') ⟨ht, ht'⟩)
      annulus_injective := fun j j' t ht s hs t' ht' s' hs' h => by
        have hm : (t, t') ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
          ⟨Ico_subset_Icc_self ht, Ico_subset_Icc_self ht'⟩
        by_cases hj : j = j'
        · subst hj
          obtain ⟨⟨n, hn⟩, h11⟩ := h5 j s hs s' hs' (t, t') hm h
          have hn1 : (n : ℝ) < 1 := by linarith [ht'.2, ht.1]
          have hn2 : (-1 : ℝ) < n := by linarith [ht'.1, ht.2]
          have hn3 : n < 1 := by exact_mod_cast hn1
          have hn4 : -1 < n := by exact_mod_cast hn2
          obtain rfl : n = 0 := by omega
          exact ⟨rfl, by simpa [eq_comm, sub_eq_zero] using hn, hinj h11⟩
        · exact absurd h (h6 j j' hj s hs s' hs' (t, t') hm)
      band_ne_annulus := fun i j t ht s hs t' s' hs' h => by
        refine h7 i j s hs s' hs' (t, t' - ⌊t'⌋) ⟨ht, hfr t'⟩ ?_
        rw [hbn]
        exact h
      band_mem := fun i t ht s hs => h8 i s hs t (Ioo_subset_Icc_self ht) ht
      annulus_mem := fun j t s hs => by
        have h10 := h9 j s hs (t - ⌊t⌋) (hfr t)
        rwa [hbn] at h10
      band_zero := fun i s _ => by simp [band, F.arcFrame_zero i, mul_comm]
      band_one := fun i s _ => by simp [band, F.arcFrame_one i, mul_comm] }

end Checks.FramedTangleRibbon

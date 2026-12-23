/-
The level between the edges of a thin cut as a level for flat zeros.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Between.Film
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Between.Forced
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Between.Height
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Between.Product

/-!
# The level between the edges of a thin cut

For a thin cut and a narrow slab the middle part `|τ| < 3` of the slab lies outside the cut, and
the level is a level between the two edges off it.  Next to the edge of the cut the level is the
sign of the cut over the gauge, so it increases along every field that crosses that edge as the
flow of the cut does, where it vanishes in a neighbourhood of the edge.

## Main definitions

* `Canon.Sutured.BetweenData.middle`

## Main results

* `Canon.Sutured.BetweenData.mem_middle_of_arg`
* `Canon.Sutured.BetweenData.exists_nhds_level`
* `Canon.Sutured.BetweenData.exists_isLevelBetween`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff
open Sutured

namespace Canon.Sutured

/-- The angle at the opposite slope is the opposite one. -/
theorem slabAngle_neg (r τ : ℝ) : slabAngle r (-τ) = -slabAngle r τ := by
  rw [slabAngle, slabAngle, mul_neg, neg_div, Real.arctan_neg, mul_neg]

namespace BetweenData

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {h s : N → ℝ} {φ : N → ℂ} (B : BetweenData h s φ)

/-- The middle part of the slab of width `r`. -/
def middle (_B : BetweenData h s φ) (r : ℝ) : Set N :=
  {x | 0 < (φ x).re ∧ |SlabAngle.slope r (φ x)| < 3}

/-- The middle part is open. -/
theorem isOpen_middle {r : ℝ} (hr : r ≠ 0) : IsOpen (B.middle r) := by
  have hc : ContinuousOn (fun w => |SlabAngle.slope r w|) {w : ℂ | 0 < w.re} :=
    fun w (hw : 0 < w.re) => ((SlabAngle.contDiffAt_slope hr (by linarith)).continuousAt.abs
      ).continuousWithinAt
  exact (hc.isOpen_inter_preimage (isOpen_lt continuous_const Complex.continuous_re)
    (isOpen_Iio (a := (3 : ℝ)))).preimage B.contMDiff_map.continuous

/-- On the closure of the middle part the gauge is small. -/
theorem gauge_le_of_mem_closure_middle {r : ℝ} (hr : 0 < r) {x : N}
    (hx : x ∈ closure (B.middle r)) (hh : 0 ≤ h x) :
    Complex.normSq (φ x - 1) ≤ 9 * r ^ 2 := by
  have hsub : closure (B.middle r) ⊆
      φ ⁻¹' {w : ℂ | 0 ≤ w.re ∧ 2 * |w.im| ≤ 3 * (r * (1 + w.re))} := by
    refine closure_minimal (fun y hy => ⟨hy.1.le, ?_⟩) ?_
    · have hp : 0 < r * (1 + (φ y).re) := mul_pos hr (by linarith [hy.1])
      have := hy.2
      rw [SlabAngle.slope, abs_div, abs_of_pos hp, div_lt_iff₀ hp, abs_mul, abs_two] at this
      exact this.le
    · exact ((isClosed_le continuous_const Complex.continuous_re).inter
        (isClosed_le (continuous_const.mul Complex.continuous_im.abs)
          (continuous_const.mul (continuous_const.mul
            (continuous_const.add Complex.continuous_re))))).preimage B.contMDiff_map.continuous
  obtain ⟨h0, h1⟩ := hsub hx
  have hcirc := (B.re_sq_add_im_sq hh).self_of_nhds
  have hre : (φ x).re ≤ 1 := (abs_le.1 (B.abs_re_le hh).1).2
  have h2 := pow_le_pow_left₀ (by positivity) h1 2
  rw [mul_pow 2 |(φ x).im|, sq_abs, show (φ x).im ^ 2 = 1 - (φ x).re ^ 2 by linarith] at h2
  rw [B.gauge_eq hh]
  by_contra hlt
  nlinarith [mul_lt_mul_of_pos_right (not_le.1 hlt) (show 0 < 1 + (φ x).re by linarith),
    mul_nonneg (mul_nonneg (sq_nonneg r) (show 0 ≤ 1 + (φ x).re by linarith)) (sub_nonneg.2 hre)]

/-- In a narrow slab a point of the side with angle between those of the slopes `±3` is in the
middle part. -/
theorem mem_middle_of_arg {r : ℝ} (hr : 0 < r) (hr1 : r < 1 / 2) {x : N} (hx : 0 ≤ h x)
    (ha : (φ x).arg ∈ Ioo (slabAngle r (-3)) (slabAngle r 3)) : x ∈ B.middle r := by
  have h3 : slabAngle r 3 < Real.pi / 2 := by
    have : Real.arctan (r * 3 / 2) < Real.arctan 1 := Real.arctan_strictMono (by linarith)
    rw [Real.arctan_one] at this
    rw [slabAngle]; linarith
  have hn3 := slabAngle_neg r 3
  set b := (φ x).arg
  have hb : |b| < Real.pi / 2 := abs_lt.2 ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have hφ : φ x = Complex.exp (b * Complex.I) := by
    have := Complex.norm_mul_exp_arg_mul_I (φ x)
    rw [(B.norm_eq_one x hx).self_of_nhds, Complex.ofReal_one, one_mul] at this
    exact this.symm
  set τ := 2 * Real.tan (b / 2) / r
  have hτ : slabAngle r τ = b := by
    rw [slabAngle, show r * τ / 2 = Real.tan (b / 2) by simp only [τ]; field_simp,
      Real.arctan_tan
        (by linarith [(abs_lt.1 hb).1, Real.pi_pos])
        (by linarith [(abs_lt.1 hb).2, Real.pi_pos])]
    ring
  refine ⟨?_, ?_⟩
  · rw [hφ, Complex.exp_ofReal_mul_I_re]
    exact Real.cos_pos_of_mem_Ioo ⟨(abs_lt.1 hb).1, (abs_lt.1 hb).2⟩
  · rw [hφ, ← hτ, slope_exp τ hr.ne', abs_lt]
    exact ⟨(strictMono_slabAngle hr).lt_iff_lt.1 (hτ.symm ▸ ha.1),
      (strictMono_slabAngle hr).lt_iff_lt.1 (hτ.symm ▸ ha.2)⟩

/-- Off the slab at the edge of a cut the gauge times the level is the sign of the cut nearby. -/
theorem eventually_gauge_mul_level {r : ℝ} (hr : r ≠ 0) {x : N} (hx : 0 < h x)
    (h1 : (φ x).re ≠ 1)
    (ho : (φ x).re < 1 / 4 ∨ (φ x).re ≠ -1 ∧ 5 ≤ |SlabAngle.slope r (φ x)|) :
    (fun y => Complex.normSq (φ y - 1) * B.level r y) =ᶠ[𝓝 x]
      fun y => Complex.normSq (φ y - 1) * s y - h y * (φ y).im := by
  have hre : ∀ c : ℝ, (φ x).re < c → ∀ᶠ y in 𝓝 x, (φ y).re < c := fun c hc =>
    (isOpen_lt (Complex.continuous_re.comp B.contMDiff_map.continuous) continuous_const).mem_nhds hc
  have ho' : ∀ᶠ y in 𝓝 x, (φ y).re ≤ 1 / 4 ∨ 4 ≤ |SlabAngle.slope r (φ y)| := by
    rcases ho with h4 | ⟨hm, h5⟩
    · exact (hre _ h4).mono fun y hy => Or.inl hy.le
    · exact (((SlabAngle.contDiffAt_slope hr hm).continuousAt.abs.comp
        B.contMDiff_map.continuous.continuousAt).eventually
          (eventually_gt_nhds (show (4 : ℝ) < |SlabAngle.slope r (φ x)|
            by linarith))).mono fun y hy => Or.inr hy.le
  filter_upwards [B.contMDiff_height.continuous.continuousAt.eventually (eventually_gt_nhds hx),
    (Complex.continuous_re.comp B.contMDiff_map.continuous).continuousAt.eventually_ne h1, ho']
    with y hy h1' ho'
  exact B.gauge_mul_level hr (le_of_lt hy) h1' ho'

variable {ε r : ℝ} {f : N → ℝ} (hb : B.IsBetweenHeight ε r f) (hr : r ≠ 0) (hε : 0 < ε)
include hb hr hε

/-- On the edge of the cut the level has the sign of the cut, and a zero of it is increased along
a field as the sign of the cut is. -/
theorem level_cut {x : N} (hx : Complex.normSq (φ x - 1) * h x - ε = 0) :
    (0 < B.level r x ↔ 0 < Complex.normSq (φ x - 1) * s x - h x * (φ x).im) ∧
      (B.level r x = 0 ↔ Complex.normSq (φ x - 1) * s x - h x * (φ x).im = 0) ∧
      ∀ X : N → EuclideanSpace ℝ (Fin 3), B.level r x = 0 →
        0 < rateAlong X (fun y => Complex.normSq (φ y - 1) * s y - h y * (φ y).im) x →
        0 < rateAlong X (B.level r) x := by
  have hgh : 0 < Complex.normSq (φ x - 1) * h x := by linarith
  have hhx : 0 < h x := pos_of_mul_pos_right hgh (Complex.normSq_nonneg _)
  have hg : 0 < Complex.normSq (φ x - 1) := pos_of_mul_pos_left hgh hhx.le
  obtain ⟨h1, ho⟩ := hb.cut_off_slab x hx
  have hev := B.eventually_gauge_mul_level hr hhx h1 ho
  have heq : Complex.normSq (φ x - 1) * B.level r x =
      Complex.normSq (φ x - 1) * s x - h x * (φ x).im := hev.self_of_nhds
  rw [← heq]
  refine ⟨(mul_pos_iff_of_pos_left hg).symm, by simp [hg.ne'], fun X h0 hX => ?_⟩
  rw [rateAlong, ← hev.mfderiv_eq] at hX
  change 0 < rateAlong X (fun y => Complex.normSq (φ y - 1) * B.level r y) x at hX
  rw [rateAlong_mul X (B.contMDiff_gauge.mdifferentiable (by simp) x)
    ((B.contMDiff_level hr).mdifferentiable (by simp) x), h0, zero_mul, add_zero] at hX
  exact (mul_pos_iff_of_pos_left hg).1 hX

/-- In a neighbourhood of the edge of the cut the level increases where it vanishes along a field
that increases the sign of the cut at its zeros on that edge. -/
theorem exists_nhds_level {X : N → EuclideanSpace ℝ (Fin 3)}
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) N))
    (hXs : ∀ x, Complex.normSq (φ x - 1) * h x - ε = 0 →
      Complex.normSq (φ x - 1) * s x - h x * (φ x).im = 0 →
        0 < rateAlong X (fun y => Complex.normSq (φ y - 1) * s y - h y * (φ y).im) x) :
    ∃ U, IsOpen U ∧ (∀ x, Complex.normSq (φ x - 1) * h x - ε = 0 → x ∈ U) ∧
      ∀ x ∈ U, B.level r x = 0 → 0 < rateAlong X (B.level r) x := by
  refine ⟨{x | B.level r x ≠ 0} ∪ {x | 0 < rateAlong X (B.level r) x},
    (isOpen_ne_fun (B.contMDiff_level hr).continuous continuous_const).union
      (isOpen_lt continuous_const (contMDiff_rateAlong (B.contMDiff_level hr) hX).continuous),
    fun x hx => ?_, fun x hx h0 => hx.resolve_left fun hne => hne h0⟩
  obtain ⟨-, hz, hrate⟩ := B.level_cut hb hr hε hx
  by_cases h0 : B.level r x = 0
  · exact Or.inr (hrate X h0 (hXs x hx (hz.1 h0)))
  · exact Or.inl h0

omit hb hr hε

/-- **The level between the edges.**  For a thin cut and a narrow slab the middle part is outside
the cut and, for a side flow along which the level increases where it vanishes between the edges,
with the zeros of the slab off it and the middle discs in the middle part, the level is a level
between the edge of the side and that of the cut. -/
theorem exists_isLevelBetween (hK : IsCompact {x | 0 ≤ h x})
    (hsut : ∀ x, h x = 0 → s x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (h y, s y)) x)) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioc 0 ε₀, ∃ r₀ > 0, ∀ r ∈ Ioc 0 r₀,
      ∀ {o : Manifold.Orientation (𝓡 3) N} {d m : ℕ} {F : SideFlow o h s}
        {lo hi : SideFlow.SlabIndex d m ≃ Fin F.size} {f : N → ℝ}, B.IsBetweenHeight ε r f →
      (∀ x ∈ B.between ε, B.level r x = 0 → 0 < rateAlong F.field (B.level r) x) →
      (∀ i, 0 < Complex.normSq (φ (F.low (lo (.inl i))) - 1) * h (F.low (lo (.inl i))) - ε) →
      (∀ j, 0 < Complex.normSq (φ (F.high (hi (.inl j))) - 1) * h (F.high (hi (.inl j))) - ε) →
      (∀ k, F.low (lo (.inr k)) ∈ B.between ε ∧ f (F.low (lo (.inr k))) < 0) →
      (∀ k, F.high (hi (.inr k)) ∈ B.between ε ∧ 0 < f (F.high (hi (.inr k)))) →
      (∀ z, unstableIn h F.field (F.low (lo (SideFlow.mid z))) ⊆ B.middle r) →
      (∀ z, stableIn h F.field (F.high (hi (SideFlow.mid z))) ⊆ B.middle r) →
      SideFlow.IsLevelBetween F (fun y => Complex.normSq (φ y - 1) * h y - ε)
        (fun y => Complex.normSq (φ y - 1) * s y - h y * (φ y).im) (B.level r) (B.middle r)
        lo hi := by
  obtain ⟨ε₀, hε₀, r₁, hr₁, hfilm⟩ := B.exists_film_submersive hK hsut
  obtain ⟨H, hH⟩ := hK.bddAbove_image B.contMDiff_height.continuous.continuousOn
  refine ⟨ε₀, hε₀, fun ε hε => ?_⟩
  set H' := max H 1
  have hH' : 0 < H' := by positivity
  obtain ⟨hz1, hz2⟩ := B.zone_mem
  have hz : 0 < 1 - B.zone := by linarith
  refine ⟨min (min r₁ 1) (min (ε / (10 * H')) (Real.sqrt (1 - B.zone) / 4)),
    lt_min (lt_min hr₁ one_pos) (lt_min (by have := hε.1; positivity)
      (by have := Real.sqrt_pos.2 hz; positivity)), fun r hr => ?_⟩
  intro o d m F lo hi f hb hinc hlc hhc hls hhs hlm hhm
  have hr1 : r ≤ 1 := hr.2.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hrε : r * (10 * H') ≤ ε :=
    (le_div_iff₀ (by positivity)).1 (hr.2.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hrz : (4 * r) ^ 2 ≤ 1 - B.zone := by
    have h1 : r ≤ Real.sqrt (1 - B.zone) / 4 :=
      hr.2.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [← Real.sq_sqrt hz.le]
    exact pow_le_pow_left₀ (by linarith [hr.1]) (by linarith) 2
  have hside : ∀ x, 0 ≤ Complex.normSq (φ x - 1) * h x - ε → 0 < h x := fun x hx =>
    pos_of_mul_pos_right (by linarith [hε.1]) (Complex.normSq_nonneg _)
  refine
    { side := hside
      contMDiff_level := B.contMDiff_level hr.1.ne'
      level_edge := fun x hx => by rw [B.level_edge hx]; exact ⟨Iff.rfl, Iff.rfl⟩
      level_cut := fun x hx =>
        ⟨(B.level_cut hb hr.1.ne' hε.1 hx).1, (B.level_cut hb hr.1.ne' hε.1 hx).2.1⟩
      increases := fun x hx hx₀ => hinc x ⟨hx, by linarith⟩
      low_child := hlc
      high_child := hhc
      low_slab := fun k => ?_
      high_slab := fun k => ((hb.sign _ (hhs k).1).1).1 (hhs k).2
      isOpen_middle := B.isOpen_middle hr.1.ne'
      middle_outside := fun x hx hh => ?_
      low_mid := hlm
      high_mid := hhm
      transverse := fun x hx hx₀ hu hO => ?_ }
  · obtain ⟨h1, h2⟩ := hb.sign _ (hls k).1
    exact lt_of_le_of_ne (not_lt.1 fun hp => (hls k).2.not_gt (h1.2 hp))
      fun e => (hls k).2.ne (h2.2 e)
  · have hg := B.gauge_le_of_mem_closure_middle hr.1 hx hh
    have hhx : h x ≤ H' := (hH (mem_image_of_mem _ hh)).trans (le_max_left _ _)
    have h2 : Complex.normSq (φ x - 1) * h x ≤ 9 * r * H' := by
      calc Complex.normSq (φ x - 1) * h x ≤ (9 * r ^ 2) * H' :=
            mul_le_mul hg hhx hh (by positivity)
        _ ≤ 9 * r * H' := by gcongr; nlinarith [hr.1]
    linarith [mul_pos hr.1 hH']
  · have hx' : B.zone ≤ (φ x).re → 3 ≤ |SlabAngle.slope r (φ x)| := fun hz' =>
      not_lt.1 fun hlt => hO (subset_closure ⟨by linarith, hlt⟩)
    have hsurj := hfilm ε hε r ⟨hr.1, hr.2.trans ((min_le_left _ _).trans (min_le_left _ _))⟩ x hx
      (by linarith) hu hx'
    have hd : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
        (fun y => (B.level r y, Complex.normSq (φ y - 1) * h y - ε)) x
        (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
          (fun y => (B.level r y, Complex.normSq (φ y - 1) * h y)) x) := by
      have hp : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
          (fun y => (B.level r y, Complex.normSq (φ y - 1) * h y)) x :=
        ((B.contMDiff_level hr.1.ne').prodMk_space B.contMDiff_gauge_height).mdifferentiable
          (by simp) x
      have h1 := hp.hasMFDerivAt.sub
        (hasMFDerivAt_const (I := 𝓡 3) (I' := 𝓘(ℝ, ℝ × ℝ)) ((0 : ℝ), ε) x)
      refine (h1.congr_mfderiv (sub_zero _)).congr_of_eventuallyEq ?_
      exact Eventually.of_forall fun y => by simp
    rw [hd.mfderiv]
    exact hsurj

end BetweenData

end Canon.Sutured

end

/-
The wound graphs over a band along the longitude.
-/
import Canon.Lemmas.FloerAnalysis.SURG.TriangleCircles
import Canon.Lemmas.FloerAnalysis.SURG.WindingCurve
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Wound graphs over the band of the longitude

A band along the longitude runs through the band of the meridian along the radii next to that of
the longitude.  The twists of the winding curves carry its graphs to curves that, in the band of
the meridian, are again graphs over the height.  Two of these curves meet only where their heights
and their turns agree up to whole periods, and they are transverse where the derivatives differ.
These are the curves of the diagrams that move the winding by one turn.

## Main definitions

* `FloerAnalysis.Surgery.IsLongBand`: the band along the longitude.
* `FloerAnalysis.Surgery.windingGraph`: a graph of it, wound.
* `FloerAnalysis.Surgery.graphLevel`: its first coordinate in the band of the meridian.

## Main results

* `FloerAnalysis.Surgery.IsLongBand.windingGraph_eq_iff`: the common points of two of the curves.
* `FloerAnalysis.Surgery.IsLongBand.im_velocity_windingGraph_ne_zero`: transversality.
* `FloerAnalysis.Surgery.IsLongBand.windingGraph_zero`: height zero gives the winding curve.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter HeegaardFloer

noncomputable section

namespace FloerAnalysis.Surgery

open Isotopy (IsBand bandDeriv)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- `L` is a band along the closed curve `c` that runs through the band `G` as the radii next to
`s = s₀`: its second coordinate moves the radius down by the factor `κ`. -/
structure IsLongBand (G : ℝ × ℝ → S) (c : Circle → S) (s₀ κ : ℝ) (L : ℝ × ℝ → S) : Prop where
  /-- It is a band. -/
  isBand : IsBand L
  /-- The factor is positive. -/
  pos : 0 < κ
  /-- The factor is at most one. -/
  le_one : κ ≤ 1
  /-- Its core is the curve. -/
  core : ∀ θ, L (θ, 0) = c (Circle.exp θ)
  /-- Inside `G` it is a translation of radii. -/
  apply_eq : ∀ θ r, |θ| < 3 / 4 → |r| < 1 → L (θ, r) = G (s₀ - κ * r, θ)
  /-- It enters the middle half of `G` only there. -/
  eq_band : ∀ p q : ℝ × ℝ, |p.2| ≤ 1 / 2 → |q.2| < 1 → L q = G p →
    ∃ m : ℤ, |q.1 + m * (2 * π)| ≤ 1 / 2

/-- The graph of `h` over the band `L` of the longitude, twisted in the band `G`. -/
def windingGraph (G L : ℝ × ℝ → S) (a b : ℕ) (h : ℝ → ℝ) : Circle → S :=
  bandShift G (windingShift (1 / 2) (1 / 4) a b) ∘ graphCircle L h

/-- The first coordinate in `G` of the wound graph of `h` at height `θ`. -/
def graphLevel (s₀ κ : ℝ) (a b : ℕ) (h : ℝ → ℝ) (θ : ℝ) : ℝ :=
  s₀ - κ * h θ + windingShift (1 / 2) (1 / 4) a b θ

/-- Every angle has a representative within half a turn of `0`. -/
theorem exists_int_abs_le_pi (θ : ℝ) : ∃ m : ℤ, |θ + m * (2 * π)| ≤ π := by
  refine ⟨-toIcoDiv Real.two_pi_pos (-π) θ, ?_⟩
  have h := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos (-π) θ
  have hm := toIcoMod_mem_Ico Real.two_pi_pos (-π) θ
  rw [zsmul_eq_mul] at h
  push_cast
  rw [abs_le]
  constructor <;> linarith [hm.1, hm.2]

namespace IsLongBand

variable {G L : ℝ × ℝ → S} {c : Circle → S} {s₀ κ : ℝ} (hL : IsLongBand G c s₀ κ L) (hG : IsBand G)
  {a b a' b' : ℕ} {h h' : ℝ → ℝ}

include hL

/-- A point of `L` in the middle half of `G` has its height as angle. -/
theorem eq_height {p : ℝ × ℝ} {θ r : ℝ} (hp : |p.2| ≤ 1 / 2) (hθ : |θ| ≤ π) (hr : |r| < 1)
    (hG : IsBand G) (he : L (θ, r) = G p) : θ = p.2 := by
  obtain ⟨m, hm⟩ := hL.eq_band p (θ, r) hp hr he
  simp only at hm
  have hπ := Real.pi_gt_three
  obtain ⟨h1, h2⟩ := abs_le.1 hm
  obtain ⟨h3, h4⟩ := abs_le.1 hθ
  have hm0 : m = 0 := by
    have h5 : (-1 : ℝ) < m := by nlinarith
    have h6 : (m : ℝ) < 1 := by nlinarith
    have : (-1 : ℤ) < m := by exact_mod_cast h5
    have : m < 1 := by exact_mod_cast h6
    omega
  rw [hm0, Int.cast_zero, zero_mul, add_zero] at hm
  rw [hL.apply_eq θ r (hm.trans_lt (by norm_num)) hr] at he
  exact (hG.injective _ p (hm.trans_lt (by norm_num)) (hp.trans_lt (by norm_num)) he).1

/-- Near the meridian the wound graph is a graph in its band. -/
theorem windingGraph_exp (hG : IsBand G) (hper : Periodic h (2 * π)) (hsmall : ∀ θ, |h θ| < 1)
    {θ : ℝ} (hθ : |θ| < 3 / 4) :
    windingGraph G L a b h (Circle.exp θ) = G (graphLevel s₀ κ a b h θ, θ) := by
  rw [windingGraph, comp_apply, graphCircle,
    Manifold.circleDescent_exp (hL.isBand.periodic_graph hper), hL.apply_eq θ _ hθ (hsmall θ),
    hG.bandShift_apply _ (p := (s₀ - κ * h θ, θ)) (hθ.trans (by norm_num))]
  rfl

/-- Outside the middle half of the band of the meridian it is the graph. -/
theorem windingGraph_eq (hG : IsBand G) (hper : Periodic h (2 * π)) (hsmall : ∀ θ, |h θ| < 1)
    {θ : ℝ} (hθ : 1 / 2 ≤ |θ|) (hθ' : |θ| ≤ π) :
    windingGraph G L a b h (Circle.exp θ) = L (θ, h θ) := by
  rw [windingGraph, comp_apply, graphCircle,
    Manifold.circleDescent_exp (hL.isBand.periodic_graph hper)]
  refine hG.bandShift_eq_self (IsMiddle.isShift ⟨by norm_num, by norm_num⟩ (by norm_num) a b)
    fun p hp he => ?_
  have := hL.eq_height hp.le hθ' (hsmall θ) hG he.symm
  rw [this] at hθ
  exact hθ.not_gt hp

/-- A common point of two wound graphs has one angle on both. -/
theorem exp_eq_of_windingGraph_eq (hG : IsBand G) (hper : Periodic h (2 * π))
    (hper' : Periodic h' (2 * π)) (hsmall : ∀ θ, |h θ| < 1) (hsmall' : ∀ θ, |h' θ| < 1) {u v : Circle}
    (he : windingGraph G L a b h u = windingGraph G L a' b' h' v) : u = v := by
  obtain ⟨θ, hθ, rfl⟩ : ∃ θ, |θ| ≤ π ∧ Circle.exp θ = u :=
    ⟨_, Complex.abs_arg_le_pi _, Circle.exp_arg u⟩
  obtain ⟨φ, hφ, rfl⟩ : ∃ φ, |φ| ≤ π ∧ Circle.exp φ = v :=
    ⟨_, Complex.abs_arg_le_pi _, Circle.exp_arg v⟩
  rcases lt_or_ge |θ| (1 / 2) with h1 | h1 <;> rcases lt_or_ge |φ| (1 / 2) with h2 | h2
  · rw [hL.windingGraph_exp hG hper hsmall (h1.trans (by norm_num)),
      hL.windingGraph_exp hG hper' hsmall' (h2.trans (by norm_num))] at he
    rw [show θ = φ from (hG.injective (_, θ) (_, φ) (h1.trans (by norm_num))
      (h2.trans (by norm_num)) he).1]
  · rw [hL.windingGraph_exp hG hper hsmall (h1.trans (by norm_num)),
      hL.windingGraph_eq hG hper' hsmall' h2 hφ] at he
    rw [hL.eq_height (p := (_, θ)) h1.le hφ (hsmall' φ) hG he.symm]
  · rw [hL.windingGraph_eq hG hper hsmall h1 hθ,
      hL.windingGraph_exp hG hper' hsmall' (h2.trans (by norm_num))] at he
    rw [hL.eq_height (p := (_, φ)) h2.le hθ (hsmall θ) hG he]
  · rw [hL.windingGraph_eq hG hper hsmall h1 hθ, hL.windingGraph_eq hG hper' hsmall' h2 hφ] at he
    obtain ⟨-, k, hk⟩ := hL.isBand.injective (θ, h θ) (φ, h' φ) (hsmall θ) (hsmall' φ) he
    exact Circle.exp_eq_exp.2 ⟨k, by simp only at hk; linarith⟩

/-- **The common points of two wound graphs**: those angles at which the levels differ by whole
periods. -/
theorem windingGraph_eq_iff (hG : IsBand G) (hper : Periodic h (2 * π))
    (hper' : Periodic h' (2 * π)) (hsmall : ∀ θ, |h θ| < 1) (hsmall' : ∀ θ, |h' θ| < 1) {θ : ℝ}
    (hθ : |θ| ≤ π) :
    windingGraph G L a b h (Circle.exp θ) = windingGraph G L a' b' h' (Circle.exp θ) ↔
      ∃ k : ℤ, graphLevel s₀ κ a b h θ - graphLevel s₀ κ a' b' h' θ = k * (2 * π) := by
  rcases lt_or_ge |θ| (3 / 4) with h1 | h1
  · rw [hL.windingGraph_exp hG hper hsmall h1, hL.windingGraph_exp hG hper' hsmall' h1]
    refine ⟨fun he => ?_, fun ⟨k, hk⟩ => ?_⟩
    · exact (hG.injective (_, θ) (_, θ) (h1.trans (by norm_num)) (h1.trans (by norm_num)) he).2
    · rw [show graphLevel s₀ κ a b h θ = graphLevel s₀ κ a' b' h' θ + k * (2 * π) by linarith,
        hG.periodic_int]
  have h2 : 1 / 2 ≤ |θ| := le_trans (by norm_num) h1
  have hsh := fun a b => (IsMiddle.isShift (δ := 1 / 2) (ε := 1 / 4) ⟨by norm_num, by norm_num⟩
    (by norm_num) a b).period θ h2
  obtain ⟨n, hn⟩ := hsh a b
  obtain ⟨n', hn'⟩ := hsh a' b'
  rw [hL.windingGraph_eq hG hper hsmall h2 hθ, hL.windingGraph_eq hG hper' hsmall' h2 hθ]
  simp only [graphLevel, hn, hn']
  refine ⟨fun he => ⟨n - n', ?_⟩, fun ⟨k, hk⟩ => ?_⟩
  · rw [show h θ = h' θ from (hL.isBand.injective (θ, _) (θ, _) (hsmall θ) (hsmall' θ) he).1]
    push_cast
    ring
  · have hlt : |κ * (h' θ - h θ)| < 2 := by
      rw [abs_mul, abs_of_pos hL.pos]
      calc κ * |h' θ - h θ| ≤ 1 * |h' θ - h θ| :=
            mul_le_mul_of_nonneg_right hL.le_one (abs_nonneg _)
        _ ≤ |h' θ| + |h θ| := by rw [one_mul]; exact abs_sub _ _
        _ < 2 := by linarith [hsmall θ, hsmall' θ]
    have hk' : κ * (h' θ - h θ) = ((k - n + n' : ℤ) : ℝ) * (2 * π) := by push_cast; linarith
    have h0 : k - n + n' = 0 := by
      rw [hk', abs_mul, abs_of_pos Real.two_pi_pos] at hlt
      have h3 : |((k - n + n' : ℤ) : ℝ)| < 1 := by nlinarith [Real.pi_gt_three]
      rw [← Int.cast_abs] at h3
      have : |k - n + n'| < 1 := by exact_mod_cast h3
      simpa using abs_nonneg (k - n + n') |>.antisymm (by omega) |>.symm
    rw [h0, Int.cast_zero, zero_mul, mul_eq_zero] at hk'
    rw [show h θ = h' θ by linarith [hk'.resolve_left hL.pos.ne']]

/-- The wound graph is smoothly embedded. -/
theorem isSmoothEmbedding_windingGraph [RiemannSurface S] (hG : IsBand G) (hh : ContDiff ℝ ∞ h)
    (hper : Periodic h (2 * π)) (hsmall : ∀ θ, |h θ| < 1) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (windingGraph G L a b h) := by
  obtain ⟨h1, h2, h3⟩ := (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).1
    (show Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (graphCircle L h) from
      hL.isBand.isSmoothEmbedding_graph hh hper hsmall)
  set e := hG.shiftDiffeomorph (IsMiddle.isShift (δ := 1 / 2) (ε := 1 / 4)
    ⟨by norm_num, by norm_num⟩ (by norm_num) a b)
  refine (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).2
    ⟨e.contMDiff.comp h1, e.injective.comp h2, fun x => ?_⟩
  rw [show windingGraph G L a b h = e ∘ graphCircle L h from rfl,
    mfderiv_comp x (e.contMDiff.mdifferentiable (by simp) _) (h1.mdifferentiable (by simp) _)]
  refine Injective.comp (g := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (graphCircle L h x)) ?_ (h3 x)
  rw [← e.mfderivToContinuousLinearEquiv_coe (by simp)]
  exact (e.mfderivToContinuousLinearEquiv (by simp) _).injective

/-- Near the meridian its velocity has second band coordinate one. -/
theorem velocity_windingGraph [RiemannSurface S] (hG : IsBand G) (hh : ContDiff ℝ ∞ h)
    (hper : Periodic h (2 * π)) (hsmall : ∀ θ, |h θ| < 1) {θ : ℝ} (hθ : |θ| < 3 / 4) :
    velocity (windingGraph G L a b h) (Circle.exp θ) =
      bandDeriv G (graphLevel s₀ κ a b h θ, θ) (deriv (graphLevel s₀ κ a b h) θ, 1) := by
  have hd : Differentiable ℝ (graphLevel s₀ κ a b h) :=
    ((differentiable_const s₀).sub ((hh.differentiable (by simp)).const_mul κ)).add
      (((IsMiddle.isShift (δ := 1 / 2) (ε := 1 / 4) ⟨by norm_num, by norm_num⟩ (by norm_num) a
        b).contDiff).differentiable (by simp))
  refine hG.velocity_eq (((hL.isSmoothEmbedding_windingGraph hG hh hper hsmall).contMDiff.comp
    contMDiff_circleExp).of_le (by simp)) (q := fun φ : ℝ => (graphLevel s₀ κ a b h φ, φ))
    ((hd θ).hasDerivAt.prodMk (hasDerivAt_id θ)) ?_
  filter_upwards [continuous_abs.continuousAt.preimage_mem_nhds (Iio_mem_nhds hθ)] with φ hφ
  exact hL.windingGraph_exp hG hper hsmall hφ

/-- **Transversality**: near the meridian two wound graphs are transverse at a common point where
their levels have different derivatives. -/
theorem im_velocity_windingGraph_ne_zero [RiemannSurface S] (hG : IsBand G)
    (hh : ContDiff ℝ ∞ h) (hh' : ContDiff ℝ ∞ h') (hper : Periodic h (2 * π))
    (hper' : Periodic h' (2 * π)) (hsmall : ∀ θ, |h θ| < 1) (hsmall' : ∀ θ, |h' θ| < 1) {θ : ℝ}
    (hθ : |θ| < 3 / 4) {k : ℤ}
    (hk : graphLevel s₀ κ a b h θ - graphLevel s₀ κ a' b' h' θ = k * (2 * π))
    (hd : deriv (graphLevel s₀ κ a b h) θ ≠ deriv (graphLevel s₀ κ a' b' h') θ) :
    ((starRingEnd ℂ) (velocity (windingGraph G L a b h) (Circle.exp θ)) *
      velocity (windingGraph G L a' b' h') (Circle.exp θ)).im ≠ 0 := by
  rw [hL.velocity_windingGraph hG hh hper hsmall hθ,
    hL.velocity_windingGraph hG hh' hper' hsmall' hθ,
    show graphLevel s₀ κ a b h θ = graphLevel s₀ κ a' b' h' θ + k * (2 * π) from le_antisymm
        (sub_le_iff_le_add'.1 hk.le) (le_sub_iff_add_le'.1 hk.ge)]
  rw [hG.bandDeriv_periodic_int k _ θ]
  exact hG.im_conj_mul_ne_zero (hθ.trans (by norm_num)) (by simpa [sub_ne_zero] using hd)

/-- Outside the middle half the velocity is that of the graph. -/
theorem velocity_windingGraph_of_le [RiemannSurface S] (hG : IsBand G) (hh : ContDiff ℝ ∞ h)
    (hper : Periodic h (2 * π)) (hsmall : ∀ θ, |h θ| < 1) {θ : ℝ} (hθ : 3 / 4 ≤ |θ|)
    (hθ' : |θ| ≤ π) :
    velocity (windingGraph G L a b h) (Circle.exp θ) = bandDeriv L (θ, h θ) (1, deriv h θ) := by
  refine hL.isBand.velocity_eq (((hL.isSmoothEmbedding_windingGraph hG hh hper hsmall).contMDiff.comp
    contMDiff_circleExp).of_le (by simp)) ((hasDerivAt_id θ).prodMk
    ((hh.differentiable (by simp)) θ).hasDerivAt) ?_
  filter_upwards [Ioo_mem_nhds (show θ - 1 / 4 < θ from sub_lt_self _ (by norm_num))
      (show θ < θ + 1 / 4 from
      lt_add_of_pos_right _ (by norm_num))]
    with φ hφ
  have hπ := Real.pi_gt_three
  have h1 : 1 / 2 ≤ |φ| := by
    rcases le_abs.1 hθ with h | h
    · exact le_abs.2 (Or.inl (by linarith [hφ.1]))
    · exact le_abs.2 (Or.inr (by linarith [hφ.2]))
  have h2 : |φ| ≤ π + 1 / 4 :=
    abs_le.2 ⟨by linarith [(abs_le.1 hθ').1, hφ.1], hφ.2.le.trans
        (add_le_add (abs_le.1 hθ').2 (by norm_num))⟩
  obtain ⟨m, hm⟩ := exists_int_abs_le_pi φ
  have he : Circle.exp φ = Circle.exp (φ + m * (2 * π)) := Circle.exp_eq_exp.2 ⟨-m, by simp⟩
  have h3 : 1 / 2 ≤ |φ + m * (2 * π)| := by
    rcases eq_or_ne m 0 with rfl | hm0
    · simpa using h1
    · have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by
        rw [← Int.cast_abs]
        exact_mod_cast Int.one_le_abs hm0
      have h4 : 2 * π ≤ |(m : ℝ) * (2 * π)| := by
        rw [abs_mul, abs_of_pos Real.two_pi_pos]
        exact le_mul_of_one_le_left Real.two_pi_pos.le hm1
      have := abs_sub_abs_le_abs_sub ((m : ℝ) * (2 * π)) (-φ)
      rw [abs_neg, sub_neg_eq_add, add_comm] at this
      linarith
  show windingGraph G L a b h (Circle.exp φ) = L (φ, h φ)
  rw [he, hL.windingGraph_eq hG hper hsmall h3 hm, (hper.int_mul m) φ, hL.isBand.periodic_int]

/-- **Transversality everywhere**: two wound graphs are transverse at a common point where their
levels have different derivatives. -/
theorem im_velocity_windingGraph_ne_zero' [RiemannSurface S] (hG : IsBand G)
    (hh : ContDiff ℝ ∞ h) (hh' : ContDiff ℝ ∞ h') (hper : Periodic h (2 * π))
    (hper' : Periodic h' (2 * π)) (hsmall : ∀ θ, |h θ| < 1) (hsmall' : ∀ θ, |h' θ| < 1) {θ : ℝ}
    (hθ : |θ| ≤ π) {k : ℤ}
    (hk : graphLevel s₀ κ a b h θ - graphLevel s₀ κ a' b' h' θ = k * (2 * π))
    (hd : deriv (graphLevel s₀ κ a b h) θ ≠ deriv (graphLevel s₀ κ a' b' h') θ) :
    ((starRingEnd ℂ) (velocity (windingGraph G L a b h) (Circle.exp θ)) *
      velocity (windingGraph G L a' b' h') (Circle.exp θ)).im ≠ 0 := by
  rcases lt_or_ge |θ| (3 / 4) with h1 | h1
  · exact hL.im_velocity_windingGraph_ne_zero hG hh hh' hper hper' hsmall hsmall' h1 hk hd
  have heq : h θ = h' θ := by
    have := (hL.windingGraph_eq_iff hG hper hper' hsmall hsmall' hθ).2 ⟨k, hk⟩
    rw [hL.windingGraph_eq hG hper hsmall (le_trans (by norm_num) h1) hθ,
      hL.windingGraph_eq hG hper' hsmall' (le_trans (by norm_num) h1) hθ] at this
    exact (hL.isBand.injective (θ, _) (θ, _) (hsmall θ) (hsmall' θ) this).1
  have hlev : ∀ a b : ℕ, deriv (windingShift (1 / 2) (1 / 4) a b) θ = 0 := by
    intro a b
    refine HasDerivAt.deriv ?_
    have hm : IsMiddle (1 / 2 : ℝ) (1 / 4) := ⟨by norm_num, by norm_num⟩
    rcases le_abs.1 h1 with h | h
    · refine (hasDerivAt_const θ (windingShift (1 / 2) (1 / 4) a b θ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds (show (1 / 2 : ℝ) < θ from lt_of_lt_of_le (by norm_num) h)] with
          φ hφ
      simp only [windingShift, hm.windingTurns_of_ge a b (le_of_lt hφ),
        hm.windingTurns_of_ge a b (show (1 / 2 : ℝ) ≤ θ by linarith)]
    · refine (hasDerivAt_const θ (windingShift (1 / 2) (1 / 4) a b θ)).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds (show θ < -(1 / 2 : ℝ) from lt_neg.2
          (lt_of_lt_of_le (by norm_num) h))] with φ hφ
      simp only [windingShift, hm.windingTurns_of_le a b (le_of_lt hφ),
        hm.windingTurns_of_le a b (show θ ≤ -(1 / 2 : ℝ) from le_neg.2 (le_trans (by norm_num) h))]
  have hs := fun a b => ((IsMiddle.isShift (δ := 1 / 2) (ε := 1 / 4) ⟨by norm_num, by norm_num⟩
    (by norm_num) a b).contDiff).differentiable (by simp) θ
  have hder : ∀ (a b : ℕ) {g : ℝ → ℝ}, ContDiff ℝ ∞ g →
      deriv (graphLevel s₀ κ a b g) θ = -(κ * deriv g θ) := fun a b g hg => by
    refine HasDerivAt.deriv ?_
    exact (((((hg.differentiable (by simp)) θ).hasDerivAt.const_mul κ).const_sub s₀).add
      (hs a b).hasDerivAt).congr_deriv (by rw [hlev a b, add_zero])
  rw [hL.velocity_windingGraph_of_le hG hh hper hsmall h1 hθ,
    hL.velocity_windingGraph_of_le hG hh' hper' hsmall' h1 hθ, ← heq]
  refine hL.isBand.im_conj_mul_ne_zero (hsmall θ) ?_
  simp only [one_mul, mul_one, sub_ne_zero]
  exact fun h => hd (by rw [hder a b hh, hder a' b' hh', h])

/-- With height zero it is the winding curve. -/
theorem windingGraph_zero : windingGraph G L a b (fun _ => 0) =
    windingCurve G c (1 / 2) (1 / 4) a b := by
  refine funext fun u => ?_
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
  rw [windingGraph, windingCurve, comp_apply, comp_apply, graphCircle,
    Manifold.circleDescent_exp (hL.isBand.periodic_graph fun _ => rfl), hL.core]

end IsLongBand

end FloerAnalysis.Surgery

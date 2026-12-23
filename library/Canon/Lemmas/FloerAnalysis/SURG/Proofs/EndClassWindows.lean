/-
The windows of the three top crossings of one step of the winding.
-/
import Canon.Lemmas.FloerAnalysis.SURG.EndClassStep
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.EndClassTest
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.EndClassJoined
import Canon.Lemmas.FloerAnalysis.SURG.WindingTheta

/-!
# The windows of a step

In the bands about the winding family with `a` and `b + 1` turns the family with one turn moved
across the middle is, near the middle, a graph again: the step adds a multiple of itself to the
height.  With a wave whose top is in the middle the three families form in every band a window of
three crossings.  The ends of the window of the wound longitude are seen from the basepoint `w`,
those of the others are outside closed strips whose complement is connected, so the non-negative
triangle domain at the tops that misses `w` is unique.

## Main definitions

* `FloerAnalysis.Surgery.stepHeight`: the height of the family one turn on.

## Main results

* `FloerAnalysis.Surgery.exists_strand_window`: a window from two zeros.
* `FloerAnalysis.Surgery.isPreconnected_compl_closed_strips`: outside closed strips.
* `FloerAnalysis.Surgery.WindingFrame.IsLongitudeBand.exists_topWindows`: the windows.
* `FloerAnalysis.Surgery.WindingFrame.IsLongitudeBand.exists_unique_topDomain`: uniqueness.
-/

noncomputable section

open Set Filter Topology Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3
open scoped Manifold ContDiff Real

namespace FloerAnalysis.Surgery

open Isotopy (IsBand IsStrand IsPositiveAt wave)

/-- The height, over the winding family with one turn less on the left, of the graph of `f`. -/
def stepHeight (κ : ℝ) (f : ℝ → ℝ) (θ : ℝ) : ℝ :=
  f θ + 2 * π * (stepTurns θ - 1) / κ

/-- It is smooth. -/
theorem contDiff_stepHeight (κ : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (stepHeight κ f) :=
  hf.add ((contDiff_const.mul (contDiff_stepTurns.sub contDiff_const)).div_const _)

/-- A number strictly between none and one turn is no whole number of turns. -/
theorem ne_int_mul_two_pi {x : ℝ} (h0 : 0 < x) (h1 : x < 2 * π) (n : ℤ) : x ≠ n * (2 * π) := by
  rintro rfl
  have h2 : (0 : ℝ) < n := pos_of_mul_pos_left h0 (by positivity)
  have h3 : (n : ℝ) < 1 := lt_of_mul_lt_mul_right (by linarith) (by positivity : (0 : ℝ) ≤ 2 * π)
  have h4 : (0 : ℤ) < n := by exact_mod_cast h2
  have h5 : n < 1 := by exact_mod_cast h3
  omega

/-- Where it is small the angle is in the band of the meridian. -/
theorem abs_lt_of_abs_stepHeight {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) {f : ℝ → ℝ} {θ : ℝ}
    (hf : |f θ| < 1) (h : |stepHeight κ f θ| < 1) : |θ| < 1 / 2 := by
  by_contra hθ
  rw [stepHeight, stepTurns_eq_zero (not_lt.1 hθ)] at h
  have e : 2 * π * (0 - 1) / κ ≤ -(2 * π) := by
    rw [div_le_iff₀ hκ]
    nlinarith [Real.pi_pos]
  linarith [(abs_lt.1 h).1, (abs_lt.1 hf).2, Real.pi_gt_three]

/-- **A window from two zeros.**  If `g` is positive between its zeros `u` and `v`, negative just
before `u`, and `h` rises at `q` between them, then `h` meets `g` after `q`, and there is a window
with the order of a triangle at both ends. -/
theorem exists_strand_window {g h : ℝ → ℝ} (hg : Continuous g) (hh : Continuous h)
    {u q v ρ lo : ℝ} (huq : u < q) (hqv : q < v) (hvu : v < u + 2 * π) (hρ : ρ < 1) (hlo : lo < u)
    (hu : g u = 0) (hv : g v = 0) (hpos : ∀ t ∈ Ioo u v, 0 < g t)
    (hneg : ∀ᶠ t in 𝓝[<] u, g t < 0) (hq : h q = 0) (hneg' : ∀ t ∈ Ico u q, h t < 0)
    (hv' : 0 < h v) (hb : ∀ t ∈ Icc u v, |g t| < ρ ∧ |h t| < ρ) :
    ∃ p φ₁ φ₂, lo < φ₁ ∧ φ₁ < u ∧ p < φ₂ ∧ φ₂ < v ∧ φ₂ < φ₁ + 2 * π ∧ IsStrand u q p g h ∧
      (-ρ < h φ₁ ∧ h φ₁ < g φ₁ ∧ g φ₁ < 0) ∧ (0 < g φ₂ ∧ g φ₂ < h φ₂ ∧ h φ₂ < ρ) ∧
        ∀ t ∈ Icc φ₁ φ₂, |g t| < ρ ∧ |h t| < ρ := by
  have huv : u < v := huq.trans hqv
  -- the left fibre
  have hhu : h u < g u := by rw [hu]; exact hneg' u ⟨le_rfl, huq⟩
  have hev : ∀ᶠ t in 𝓝[<] u, lo < t ∧ v - 2 * π < t ∧ g t < 0 ∧ h t < g t ∧
      |g t| < ρ ∧ |h t| < ρ := by
    filter_upwards [hneg, nhdsWithin_le_nhds (lt_mem_nhds hlo),
      nhdsWithin_le_nhds (lt_mem_nhds (show v - 2 * π < u by linarith)),
      nhdsWithin_le_nhds ((hh.tendsto u).eventually_lt (hg.tendsto u) hhu),
      nhdsWithin_le_nhds ((hg.abs.tendsto u).eventually_lt_const (hb u ⟨le_rfl, huv.le⟩).1),
      nhdsWithin_le_nhds ((hh.abs.tendsto u).eventually_lt_const (hb u ⟨le_rfl, huv.le⟩).2)]
      with t a1 a2 a3 a4 a5 a6 using ⟨a2, a3, a1, a4, a5, a6⟩
  obtain ⟨l, hl, hlsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hev
  obtain ⟨φ₁, hφ₁, hφ₁u⟩ := exists_between (mem_Iio.1 hl)
  obtain ⟨e1, e2, e3, e4, -, e5⟩ := hlsub ⟨hφ₁, hφ₁u⟩
  -- the right fibre
  obtain ⟨φ₂, hφ₂, hg₂, hgh₂⟩ : ∃ φ₂ ∈ Ioo q v, 0 < g φ₂ ∧ g φ₂ < h φ₂ := by
    have h1 : ∀ᶠ t in 𝓝[<] v, t ∈ Ioo q v ∧ 0 < g t ∧ g t < h t := by
      filter_upwards [Ioo_mem_nhdsLT hqv,
        nhdsWithin_le_nhds ((hg.tendsto v).eventually_lt (hh.tendsto v) (by rwa [hv]))]
        with t a1 a2 using ⟨a1, hpos t ⟨huq.trans a1.1, a1.2⟩, a2⟩
    obtain ⟨t, ht, h2⟩ := h1.exists
    exact ⟨t, ht, h2⟩
  -- the first crossing
  set s := {t ∈ Icc q φ₂ | g t ≤ h t} with hs
  have hsc : IsClosed s := isClosed_Icc.inter (isClosed_le hg hh)
  have hsne : s.Nonempty := ⟨φ₂, ⟨hφ₂.1.le, le_rfl⟩, hgh₂.le⟩
  have hsb : BddBelow s := ⟨q, fun t ht => ht.1.1⟩
  set p := sInf s
  have hp : p ∈ s := hsc.csInf_mem hsne hsb
  have hbefore : ∀ t ∈ Ico q p, h t < g t := fun t ht => by
    by_contra hc
    exact absurd (csInf_le hsb ⟨⟨ht.1, ht.2.le.trans hp.1.2⟩, not_lt.1 hc⟩) ht.2.not_ge
  have hgq : h q < g q := by rw [hq]; exact hpos q ⟨huq, hqv⟩
  have hqp : q < p := hp.1.1.lt_of_ne fun e => hgq.not_ge (e ▸ hp.2)
  have hgp : g p = h p := by
    refine hp.2.antisymm (not_lt.1 fun hlt => ?_)
    obtain ⟨t, ht, he⟩ := intermediate_value_Ioo' hqp.le (hg.sub hh).continuousOn
      (show (0 : ℝ) ∈ Ioo (g p - h p) (g q - h q) from ⟨by linarith, by linarith⟩)
    exact absurd (csInf_le hsb ⟨⟨ht.1.le, ht.2.le.trans hp.1.2⟩, by
      simp only [Pi.sub_apply] at he; linarith⟩) ht.2.not_ge
  have hpφ : p < φ₂ := hp.1.2.lt_of_ne fun e => hgh₂.ne (e ▸ hgp)
  have hball : ∀ t ∈ Icc φ₁ φ₂, |g t| < ρ ∧ |h t| < ρ := fun t ht => by
    rcases lt_or_ge t u with htu | htu
    · obtain ⟨-, -, -, -, a, b⟩ := hlsub ⟨hφ₁.trans_le ht.1, htu⟩
      exact ⟨a, b⟩
    · exact hb t ⟨htu, ht.2.trans hφ₂.2.le⟩
  refine ⟨p, φ₁, φ₂, e1, hφ₁u, hpφ, hφ₂.2, by linarith [hφ₂.2],
    ⟨huq, hqp, by linarith [hφ₂.2], hg.continuousOn, hh.continuousOn, fun t ht => ?_, hu, hq, hgp,
      fun t ht => hpos t ⟨ht.1, ht.2.trans_lt hqv⟩, hbefore, hneg'⟩,
    ⟨(abs_lt.1 e5).1, e4, e3⟩, ⟨hg₂, hgh₂, (abs_lt.1 (hb φ₂ ⟨by linarith [hφ₂.1], hφ₂.2.le⟩).2).2⟩,
    hball⟩
  obtain ⟨a, b⟩ := hb t ⟨ht.1, by linarith [ht.2, hφ₂.2]⟩
  exact ⟨a.trans hρ, b.trans hρ⟩

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- A band composed with a map of positive Jacobian at the origin is positive. -/
theorem isPositiveAt_of_eventuallyEq {G B : ℝ × ℝ → S} (hG : IsBand G) (hpos : IsPositiveAt G 0)
    {φ : ℝ × ℝ → ℝ × ℝ} {φ' : ℝ × ℝ →L[ℝ] ℝ × ℝ} (hφ : HasFDerivAt φ φ' (0, 0))
    (hB : B =ᶠ[𝓝 (0, 0)] G ∘ φ) (hs : |(φ (0, 0)).2| < 1)
    (hdet : 0 < (φ' (1, 0)).1 * (φ' (0, 1)).2 - (φ' (1, 0)).2 * (φ' (0, 1)).1) :
    IsPositiveAt B 0 := by
  have e : B (0, 0) = G (φ (0, 0)) := hB.self_of_nhds
  set Γ : ℝ × ℝ → ℂ := fun r => chartAt ℂ (G (φ (0, 0))) (G r)
  have hD : HasFDerivAt Γ (fderiv ℝ Γ (φ (0, 0))) (φ (0, 0)) :=
    ((HS.contDiffAt_chart_band hG (mem_chart_source ℂ _)).differentiableAt one_ne_zero).hasFDerivAt
  have h2 : (fun r => chartAt ℂ (G (φ (0, 0))) (B r)) =ᶠ[𝓝 (0, 0)] Γ ∘ φ := by
    filter_upwards [hB] with r hr
    simp [hr, Γ]
  rw [IsPositiveAt, HS.bandArea, e, ((hD.comp _ hφ).congr_of_eventuallyEq h2).fderiv]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    Isotopy.signedArea_map _ (φ' (1, 0)) (φ' (0, 1))]
  exact mul_pos hdet (hG.bandArea_pos hpos hs)

/-- **Outside closed strips.**  If the surface cut along the cores of disjoint bands is
preconnected, so is the surface cut along closed strips. -/
theorem isPreconnected_compl_closed_strips {d : ℕ} {G : Fin d → ℝ × ℝ → S}
    (hG : ∀ i, IsBand (G i))
    (hd : ∀ i j (p q : ℝ × ℝ), |p.2| < 1 → |q.2| < 1 → G i p = G j q → i = j) {r : ℝ}
    (hr : 0 ≤ r) (hr1 : r < 1) (hconn : IsPreconnected (⋃ i, range fun s => G i (s, 0))ᶜ) :
    IsPreconnected (⋃ i, G i '' (univ ×ˢ Icc (-r) r))ᶜ := by
  set K : ℝ → Set S := fun t => (⋃ i, G i '' {p | |p.2| < t})ᶜ
  have hK : (⋃ i, G i '' (univ ×ˢ Icc (-r) r))ᶜ = ⋃₀ (K '' Ioo r 1) := by
    ext x
    refine ⟨fun hx => ?_, fun hx hx' => ?_⟩
    · by_cases h : ∃ i p, |(p : ℝ × ℝ).2| < 1 ∧ G i p = x
      · obtain ⟨i, p, hp, rfl⟩ := h
        have hrp : r < |p.2| := not_le.1 fun hle =>
          hx (mem_iUnion.2 ⟨i, p, ⟨mem_univ _, abs_le.1 hle⟩, rfl⟩)
        refine ⟨_, mem_image_of_mem _ ⟨hrp, hp⟩, fun h' => ?_⟩
        obtain ⟨j, q, hq, he⟩ := mem_iUnion.1 h'
        obtain rfl := hd j i q p (hq.trans hp) hp he
        rw [mem_ofPred_eq, ((hG j).injective q p (hq.trans hp) hp he).1] at hq
        exact lt_irrefl _ hq
      · obtain ⟨t, ht⟩ := exists_between hr1
        refine ⟨_, mem_image_of_mem _ ht, fun h' => ?_⟩
        obtain ⟨j, q, hq, he⟩ := mem_iUnion.1 h'
        exact h ⟨j, q, hq.trans ht.2, he⟩
    · obtain ⟨_, ⟨t, ht, rfl⟩, hxt⟩ := hx
      obtain ⟨j, q, hq, he⟩ := mem_iUnion.1 hx'
      exact hxt (mem_iUnion.2 ⟨j, q, (abs_le.2 hq.2).trans_lt ht.1, he⟩)
  rw [hK]
  refine IsPreconnected.sUnion_directed ?_ ?_
  · rintro _ ⟨t, ht, rfl⟩ _ ⟨t', ht', rfl⟩
    exact ⟨K (min t t'), ⟨_, ⟨lt_min ht.1 ht'.1, (min_le_left _ _).trans_lt ht.2⟩, rfl⟩,
      compl_subset_compl.2 (iUnion_mono fun i => image_mono fun q (hq : |q.2| < min t t') =>
        hq.trans_le (min_le_left _ _)),
      compl_subset_compl.2 (iUnion_mono fun i => image_mono fun q (hq : |q.2| < min t t') =>
        hq.trans_le (min_le_right _ _))⟩
  · rintro _ ⟨t, ht, rfl⟩
    simpa [K] using isPreconnected_diff_strips hG hd (D := ∅) (fun _ _ _ => notMem_empty _)
      (hr.trans_lt ht.1) ht.2 (by simpa using hconn)

namespace WindingFrame

variable {d : ℕ} {F : WindingFrame S d}

namespace IsLongitudeBand

variable {κ : ℝ} {L : ℝ × ℝ → S} (hL : F.IsLongitudeBand κ L) {a b : ℕ}

include hL

omit [RiemannSurface S] in
/-- Near the meridian the band about the wound longitude is a shear of that of the meridian. -/
theorem windingBand_middle (a b : ℕ) {θ r : ℝ} (hθ : |θ| < 3 / 4) (hr : |r| < 1) :
    F.windingBand L a b F.μ (θ, r) =
      F.band F.μ (F.s₀ - κ * r + windingShift (1 / 2) (1 / 4) a b θ, θ) := by
  rw [windingBand_self, comp_apply, hL.apply_eq θ r hθ hr,
    (F.isBand F.μ).bandShift_apply _ (p := (F.s₀ - κ * r, θ)) (hθ.trans (by norm_num))]

/-- The bands about the winding families are positive. -/
theorem isPositiveAt_windingBand (a b : ℕ) (j : Fin d) :
    IsPositiveAt (F.windingBand L a b j) 0 := by
  rcases eq_or_ne j F.μ with rfl | hj
  · set W := windingShift (1 / 2) (1 / 4) a b
    have hW : DifferentiableAt ℝ W 0 :=
      ((isMiddle.isShift (by norm_num : (1 / 2 : ℝ) < 1) a b).contDiff.differentiable (by simp)) 0
    have hφ : HasFDerivAt (fun p : ℝ × ℝ => (F.s₀ - κ * p.2 + W p.1, p.1))
        ((-(κ • ContinuousLinearMap.snd ℝ ℝ ℝ) + deriv W 0 • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          (ContinuousLinearMap.fst ℝ ℝ ℝ)) (0, 0) :=
      (((hasFDerivAt_snd.const_mul κ).const_sub F.s₀).add
        (hW.hasDerivAt.comp_hasFDerivAt (f := fun p : ℝ × ℝ => p.1) (0, 0) hasFDerivAt_fst)).prodMk
          hasFDerivAt_fst
    refine isPositiveAt_of_eventuallyEq (F.isBand F.μ) (F.isPositiveAt_band F.μ) hφ ?_ (by norm_num)
      (by simpa using hL.pos)
    filter_upwards [(continuous_fst.abs.tendsto ((0 : ℝ), (0 : ℝ))).eventually_lt_const
      (show |((0 : ℝ), (0 : ℝ)).1| < 3 / 4 by norm_num),
      (continuous_snd.abs.tendsto ((0 : ℝ), (0 : ℝ))).eventually_lt_const
      (show |((0 : ℝ), (0 : ℝ)).2| < 1 by norm_num)] with p h1 h2
    exact hL.windingBand_middle a b h1 h2
  · have hT : DifferentiableAt ℝ translateHeight 0 :=
      (translateHeight_spec.1.differentiable (by simp)) 0
    have hφ : HasFDerivAt (fun p : ℝ × ℝ => (p.1, translateHeight p.1 + 1 / 4 * p.2))
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (deriv translateHeight 0 •
          ContinuousLinearMap.fst ℝ ℝ ℝ + (1 / 4 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)) (0, 0) :=
      hasFDerivAt_fst.prodMk ((hT.hasDerivAt.comp_hasFDerivAt (f := fun p : ℝ × ℝ => p.1) (0, 0)
        hasFDerivAt_fst).add (hasFDerivAt_snd.const_mul (1 / 4 : ℝ)))
    exact isPositiveAt_of_eventuallyEq (F.isBand j) (F.isPositiveAt_band j) hφ
      (Eventually.of_forall fun p => F.windingBand_of_ne L a b hj p)
      (by simp [translateHeight]) (by simp)

variable {f : Fin d → ℝ → ℝ} (hper : ∀ j, Periodic (f j) (2 * π)) (hsmall : ∀ j s, |f j s| < 1)

include hper hsmall

/-- In the strip of the meridian a graph has the level of its height. -/
theorem exists_level_of_band_mem {θ s : ℝ} (hθ : |θ| ≤ 1 / 2)
    (h : F.band F.μ (s, θ) ∈ circleSet (F.graphFamily L a b f)) :
    ∃ n : ℤ, s = graphLevel F.s₀ κ a b (f F.μ) θ + n * (2 * π) := by
  obtain ⟨j, x, hx⟩ := mem_iUnion.1 h
  obtain ⟨θ', hθ', rfl⟩ : ∃ θ', |θ'| ≤ π ∧ Circle.exp θ' = x :=
    ⟨_, Complex.abs_arg_le_pi _, Circle.exp_arg x⟩
  have hθ1 : |θ| < 1 := hθ.trans_lt (by norm_num)
  rcases eq_or_ne j F.μ with rfl | hj
  swap
  · rw [hL.graphFamily_exp hper, F.windingBand_of_ne L a b hj] at hx
    exact absurd (F.band_disjoint j F.μ (_, _) (s, θ)
      ((abs_translate_add_le _ (hsmall j θ')).trans_lt (by norm_num)) hθ1 hx) hj
  rw [graphFamily_self] at hx
  rcases lt_or_ge |θ'| (3 / 4) with h1 | h1
  · rw [hL.windingGraph_exp (F.isBand _) (hper _) (hsmall _) h1] at hx
    obtain ⟨h2, k, hk⟩ := (F.isBand F.μ).injective (_, θ') (s, θ) (h1.trans (by norm_num)) hθ1 hx
    obtain rfl : θ' = θ := h2
    exact ⟨-k, by simp only at hk; push_cast; linarith⟩
  · rw [hL.windingGraph_eq (F.isBand _) (hper _) (hsmall _) (le_trans (by norm_num) h1) hθ'] at hx
    rw [hL.eq_height (p := (s, θ)) hθ hθ' (hsmall _ _) (F.isBand _) hx] at h1
    linarith

/-- In a band a graph over the same winding family has its height. -/
theorem eq_of_windingBand_mem {j : Fin d} {z : ℝ × ℝ} (hz : |z.2| < 1)
    (h : F.windingBand L a b j z ∈ circleSet (F.graphFamily L a b f)) : z.2 = f j z.1 := by
  obtain ⟨i, x, hx⟩ := mem_iUnion.1 h
  obtain ⟨s, rfl⟩ := Circle.exp_surjective x
  rw [hL.graphFamily_exp hper] at hx
  obtain rfl := hL.windingBand_disjoint i j (_, _) z (hsmall i s) hz hx
  obtain ⟨h2, k, hk⟩ := (hL.isBand_windingBand i).injective (s, f i s) z (hsmall i s) hz hx
  simp only at hk h2
  rw [← h2, show s = z.1 + k * (2 * π) by linarith, (hper i).int_mul k z.1]

omit [RiemannSurface S] in
/-- **One turn on**, near the middle the graph of `f` is that of the step height. -/
theorem graphFamily_succ_exp {θ : ℝ} (h : |stepHeight κ (f F.μ) θ| < 1) :
    F.graphFamily L (a + 1) b f F.μ (Circle.exp θ) =
      F.windingBand L a (b + 1) F.μ (θ, stepHeight κ (f F.μ) θ) := by
  have hθ := abs_lt_of_abs_stepHeight hL.pos hL.le_one (hsmall F.μ θ) h
  rw [graphFamily_self,
    hL.windingGraph_exp (F.isBand _) (hper _) (hsmall _) (hθ.trans (by norm_num)),
    hL.windingBand_middle _ _ (hθ.trans (by norm_num)) h]
  conv_rhs => rw [← (F.isBand F.μ).periodic_int (-1)]
  congr 2
  have e : κ * stepHeight κ (f F.μ) θ = κ * f F.μ θ + 2 * π * (stepTurns θ - 1) := by
    rw [stepHeight, mul_add, mul_div_cancel₀ _ hL.pos.ne']
  simp only [graphLevel, windingShift_succ, Pi.add_apply, stepShift]
  push_cast
  linarith

/-- There the graph is the only one of its family. -/
theorem eq_stepHeight_of_mem {z : ℝ × ℝ} (hzπ : |z.1| ≤ π) (hz : |z.2| < 1)
    (hg : |stepHeight κ (f F.μ) z.1| < 1)
    (h : F.windingBand L a (b + 1) F.μ z ∈ circleSet (F.graphFamily L (a + 1) b f)) :
    z.2 = stepHeight κ (f F.μ) z.1 := by
  obtain ⟨i, x, hx⟩ := mem_iUnion.1 h
  have hc : F.graphFamily L a (b + 1) (fun _ _ => z.2) F.μ (Circle.exp z.1) =
      F.windingBand L a (b + 1) F.μ z := hL.graphFamily_exp (fun _ _ => rfl) _ _
  obtain ⟨rfl, rfl⟩ := hL.eq_of_graphFamily_eq (f' := fun _ _ => z.2) hper (fun _ _ => rfl) hsmall
    (fun _ _ => hz) (hx.trans hc.symm)
  rw [← hc, graphFamily_self, graphFamily_self] at hx
  obtain ⟨k, hk⟩ := (hL.windingGraph_eq_iff (F.isBand _) (hper _) (fun _ => rfl) (hsmall _)
    (fun _ => hz) hzπ).1 hx
  have e : κ * stepHeight κ (f F.μ) z.1 = κ * f F.μ z.1 + 2 * π * (stepTurns z.1 - 1) := by
    rw [stepHeight, mul_add, mul_div_cancel₀ _ hL.pos.ne']
  simp only [graphLevel, windingShift_succ, Pi.add_apply, stepShift] at hk
  have hk' : κ * (z.2 - stepHeight κ (f F.μ) z.1) = (k + 1 : ℤ) * (2 * π) := by
    push_cast; linarith
  have hlt : |κ * (z.2 - stepHeight κ (f F.μ) z.1)| < 2 := by
    rw [abs_mul, abs_of_pos hL.pos]
    calc κ * |z.2 - stepHeight κ (f F.μ) z.1| ≤ |z.2 - stepHeight κ (f F.μ) z.1| :=
          mul_le_of_le_one_left (abs_nonneg _) hL.le_one
      _ ≤ |z.2| + |stepHeight κ (f F.μ) z.1| := abs_sub _ _
      _ < 2 := by linarith
  obtain ⟨h1, h2⟩ := abs_lt.1 hlt
  rw [hk'] at h1 h2
  have h3 : k + 1 = 0 := by
    have hπ := Real.pi_gt_three
    have h4 : (-1 : ℝ) < ((k + 1 : ℤ) : ℝ) := by nlinarith
    have h5 : ((k + 1 : ℤ) : ℝ) < 1 := by nlinarith
    have : (-1 : ℤ) < k + 1 := by exact_mod_cast h4
    have : k + 1 < 1 := by exact_mod_cast h5
    omega
  rw [h3, Int.cast_zero, zero_mul, mul_eq_zero] at hk'
  exact sub_eq_zero.1 (hk'.resolve_left hL.pos.ne')

omit hper hsmall

/-- **The windows.**  With the middle family raised by `η` and a wave of amplitude `A` with top
`φ` in the middle, every band has a window of three crossings. -/
theorem exists_topWindows (a b : ℕ) {e ψ c η A φ ρ : ℝ} (he : |e| ≤ 1 / 128)
    (hc : c ∈ Ioc (0 : ℝ) 1) (hη : η ∈ Ioo 0 ρ) (hA : A ∈ Ioo 0 ρ) (hρ : ρ < 1) (hφ : |φ| < 1 / 4)
    (hψ : ψ + π / 2 < φ) (hψ' : φ < ψ + 3 * π / 2) (hηs : η ≤ 1 - stepTurns (-(11 / 32))) :
    ∃ (u p φ₁ φ₂ : Fin d → ℝ) (g : Fin d → ℝ → ℝ),
      (∀ k, IsTopWindow (F.windingBand L a (b + 1) k) (F.winding a (b + 1))
        (F.graphFamily L (a + 1) b (F.middleHeight e ψ c η))
        (F.graphFamily L a (b + 1) fun _ => wave (A * Real.cos φ, -(A * Real.sin φ))) k
        (u k) φ (p k) (φ₁ k) (φ₂ k) ρ (g k) (wave (A * Real.cos φ, -(A * Real.sin φ)))) ∧
      g F.μ = stepHeight κ (F.middleHeight e ψ c η F.μ) ∧
      (∀ t ∈ Icc (φ₁ F.μ) (φ₂ F.μ), |t| < 1 / 2 ∧ |g F.μ t| < ρ) ∧
      φ₁ F.μ < -(1 / 4) ∧ -(1 / 4) < φ₂ F.μ ∧
        ∀ k, (∀ t ∈ Icc (u k) (p k), |g k t| ≤ η) ∧
          ∀ t ∈ Ioc φ (p k), 0 < wave (A * Real.cos φ, -(A * Real.sin φ)) t := by
  obtain ⟨hφ0, hφ1⟩ := abs_lt.1 hφ
  have hπ := Real.pi_gt_three
  set v : ℝ × ℝ := (A * Real.cos φ, -(A * Real.sin φ))
  have hwave : ∀ t, wave v t = A * Real.sin (t - φ) := fun t => by
    simp only [wave, v, Real.sin_sub]; ring
  have hvA : ∀ t, |wave v t| ≤ A := fun t => by
    rw [hwave, abs_mul, abs_of_pos hA.1]
    exact mul_le_of_le_one_right hA.1.le (Real.abs_sin_le_one _)
  have hvρ : ∀ t, |wave v t| < ρ := fun t => (hvA t).trans_lt hA.2
  have hvneg : ∀ t, φ - π < t → t < φ → wave v t < 0 := fun t h1 h2 => by
    rw [hwave]
    exact mul_neg_of_pos_of_neg hA.1
      (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith))
  have hvpos : ∀ t, φ < t → t < φ + π → 0 < wave v t := fun t h1 h2 => by
    rw [hwave]
    exact mul_pos hA.1 (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
  have hc1 : |c| ≤ 1 := by rw [abs_of_pos hc.1]; exact hc.2
  have hη1 : |η| < 1 := by rw [abs_of_pos hη.1]; linarith [hη.2]
  obtain ⟨hms, hmp, hmb⟩ := F.middleHeight_spec (e := e) (ψ := ψ) hc1 hη1
  have hm1 : ∀ j s, |F.middleHeight e ψ c η j s| < 1 := fun j s => (hmb j s).2
  set f := F.middleHeight e ψ c η
  set g : Fin d → ℝ → ℝ := update f F.μ (stepHeight κ (f F.μ)) with hgdef
  -- along the wound longitude
  set G := stepHeight κ (f F.μ)
  have hfμ : ∀ θ, f F.μ θ = c * η * dipHeight e θ := fun θ => by
    simp only [f, middleHeight, update_self]
  have hcη : c * η ≤ η := mul_le_of_le_one_left hη.1.le hc.2
  have hGle : ∀ θ, G θ ≤ η := fun θ => by
    have h1 : 2 * π * (stepTurns θ - 1) / κ ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [(stepTurns_mem_Icc θ).2]))
      hL.pos.le
    have h2 : c * η * dipHeight e θ ≤ c * η := mul_le_of_le_one_right
      (mul_nonneg hc.1.le hη.1.le) (abs_le.1 (abs_dipHeight_le e θ)).2
    simp only [G, stepHeight, hfμ]
    linarith
  have hdip : ∀ θ, -(11 / 32) ≤ θ → θ ≤ 1 / 2 → G θ = c * η + 2 * π * (stepTurns θ - 1) / κ :=
    fun θ h1 h2 => by
      simp only [G, stepHeight, hfμ]
      rw [dipHeight_eq_one he (by linarith) (by linarith) (Or.inr h1), mul_one]
  have hmid : ∀ θ, -(1 / 4) ≤ θ → θ ≤ 1 / 4 → G θ = c * η := fun θ h1 h2 => by
    rw [hdip θ (by linarith) (by linarith), stepTurns_eq.2 h1,
      Real.smoothStep_of_le (by norm_num) h2]
    simp
  have hcη0 : 0 < c * η := mul_pos hc.1 hη.1
  have hmono : StrictMonoOn G (Icc (-(11 / 32)) (-(1 / 4))) := fun x hx y hy hxy => by
    rw [hdip x hx.1 (by linarith [hx.2]), hdip y hy.1 (by linarith [hy.2]),
      stepTurns_eq.1 (by linarith [hx.2]), stepTurns_eq.1 (by linarith [hy.2]), add_lt_add_iff_left,
      div_lt_div_iff_of_pos_right hL.pos, mul_lt_mul_iff_right₀ (by positivity), sub_lt_sub_iff_right]
    exact Real.strictMonoOn_smoothStep ⟨by linarith [hx.1], hx.2⟩ ⟨by linarith [hy.1], hy.2⟩ hxy
  have hanti : StrictAntiOn G (Icc (1 / 4) (1 / 2)) := fun x hx y hy hxy => by
    rw [hdip x (by linarith [hx.1]) hx.2, hdip y (by linarith [hy.1]) hy.2,
      (stepTurns_eq (θ := x)).2 (by linarith [hx.1]),
      (stepTurns_eq (θ := y)).2 (by linarith [hy.1]), add_lt_add_iff_left,
      div_lt_div_iff_of_pos_right hL.pos, mul_lt_mul_iff_right₀ (by positivity),
      sub_lt_sub_iff_right, sub_lt_sub_iff_left]
    exact Real.strictMonoOn_smoothStep hx hy hxy
  have hGc : Continuous G := (contDiff_stepHeight κ (hms F.μ)).continuous
  have hlow : G (-(11 / 32)) < 0 := by
    rw [hdip _ le_rfl (by norm_num)]
    have hpos : 0 < 1 - stepTurns (-(11 / 32)) := hη.1.trans_le hηs
    have : 2 * π * (stepTurns (-(11 / 32)) - 1) / κ < -(c * η) := by
      rw [div_lt_iff₀ hL.pos]
      nlinarith [mul_le_of_le_one_right hcη0.le hL.le_one]
    linarith
  have hhigh : G (1 / 2) < 0 := by
    rw [hdip _ (by norm_num) le_rfl, stepTurns_eq_zero (by norm_num)]
    have : 2 * π * ((0 : ℝ) - 1) / κ < -(c * η) := by
      rw [div_lt_iff₀ hL.pos]
      nlinarith [mul_le_of_le_one_right hcη0.le hL.le_one, hη.2]
    linarith
  obtain ⟨uμ, huμ, huμ0⟩ := intermediate_value_Ioo (show -(11 / 32) ≤ -(1 / 4 : ℝ) by norm_num)
    hGc.continuousOn ⟨hlow, by rw [hmid _ le_rfl (by norm_num)]; exact hcη0⟩
  obtain ⟨vμ, hvμ, hvμ0⟩ := intermediate_value_Ioo' (show (1 / 4 : ℝ) ≤ 1 / 2 by norm_num)
    hGc.continuousOn ⟨hhigh, by rw [hmid _ (by norm_num) le_rfl]; exact hcη0⟩
  have hGpos : ∀ t ∈ Ioo uμ vμ, 0 < G t := fun t ht => by
    rcases le_or_gt t (-(1 / 4)) with h | h
    · rw [← huμ0]
      exact hmono (Ioo_subset_Icc_self huμ) ⟨by linarith [huμ.1, ht.1], h⟩ ht.1
    rcases le_or_gt t (1 / 4) with h' | h'
    · rw [hmid t h.le h']; exact hcη0
    · rw [← hvμ0]
      exact hanti ⟨h'.le, by linarith [hvμ.2, ht.2]⟩ (Ioo_subset_Icc_self hvμ) ht.2
  have hGneg : ∀ᶠ t in 𝓝[<] uμ, G t < 0 := by
    filter_upwards [Ioo_mem_nhdsLT huμ.1] with t ht
    rw [← huμ0]
    exact hmono ⟨ht.1.le, by linarith [ht.2, huμ.2]⟩ (Ioo_subset_Icc_self huμ) ht.2
  have hGb : ∀ t ∈ Icc uμ vμ, |G t| ≤ η := fun t ht => by
    refine abs_le.2 ⟨le_trans (neg_nonpos.2 hη.1.le) ?_, hGle t⟩
    rcases eq_or_lt_of_le ht.1 with rfl | h1
    · exact huμ0.ge
    rcases eq_or_lt_of_le ht.2 with rfl | h2
    exacts [hvμ0.ge, (hGpos t ⟨h1, h2⟩).le]
  -- one band
  have key : ∀ k, ∃ u p φ₁ φ₂, IsTopWindow (F.windingBand L a (b + 1) k) (F.winding a (b + 1))
      (F.graphFamily L (a + 1) b f) (F.graphFamily L a (b + 1) fun _ => wave v) k u φ p φ₁ φ₂ ρ
      (g k) (wave v) ∧ ((∀ t ∈ Icc u p, |g k t| ≤ η) ∧ ∀ t ∈ Ioc φ p, 0 < wave v t) ∧ (k = F.μ →
        (∀ t ∈ Icc φ₁ φ₂, |t| < 1 / 2 ∧ |g k t| < ρ) ∧ φ₁ < -(1 / 4) ∧ -(1 / 4) < φ₂) := by
    intro k
    -- the parts that do not depend on the band
    have hA' : ∀ z : ℝ × ℝ, |z.2| < 1 →
        F.windingBand L a (b + 1) k z ∈ circleSet (F.winding a (b + 1)) → z.2 = 0 :=
      fun z hz h => by
        rw [← hL.graphFamily_zero] at h
        exact hL.eq_of_windingBand_mem (f := 0) (fun _ _ => rfl) (fun _ _ => by simp) hz h
    have hC' : ∀ z : ℝ × ℝ, |z.2| < 1 → F.windingBand L a (b + 1) k z ∈
        circleSet (F.graphFamily L a (b + 1) fun _ => wave v) → z.2 = wave v z.1 :=
      fun z hz h => hL.eq_of_windingBand_mem (f := fun _ => wave v)
        (fun _ => Isotopy.periodic_wave v) (fun _ t => (hvρ t).trans hρ) hz h
    have mkW : ∀ {u p φ₁ φ₂ : ℝ}, φ₁ < u → p < φ₂ → φ₂ < φ₁ + 2 * π →
        IsStrand u φ p (g k) (wave v) → (-ρ < wave v φ₁ ∧ wave v φ₁ < g k φ₁ ∧ g k φ₁ < 0) →
        (0 < g k φ₂ ∧ g k φ₂ < wave v φ₂ ∧ wave v φ₂ < ρ) → ContDiff ℝ 1 (g k) →
        (∀ t ∈ Icc φ₁ φ₂, |g k t| < ρ ∧ |wave v t| < ρ) →
        (∀ t, |g k t| < 1 → F.graphFamily L (a + 1) b f k (Circle.exp t) =
          F.windingBand L a (b + 1) k (t, g k t)) →
        (∀ z : ℝ × ℝ, z.1 ∈ Icc φ₁ φ₂ → |z.2| < 1 → F.windingBand L a (b + 1) k z ∈
          circleSet (F.graphFamily L (a + 1) b f) → z.2 = g k z.1) →
        IsTopWindow (F.windingBand L a (b + 1) k) (F.winding a (b + 1))
          (F.graphFamily L (a + 1) b f) (F.graphFamily L a (b + 1) fun _ => wave v) k u φ p φ₁ φ₂ ρ
          (g k) (wave v) := fun h1 h2 h3 hs hl hr hsm hb hpb heb =>
      { isBand := hL.isBand_windingBand k
        positive := hL.isPositiveAt_windingBand _ _ k
        strand := hs
        smooth_upper := hsm
        smooth_lower := (Isotopy.contDiff_wave v).of_le (by simp)
        lt_left := h1
        lt_right := h2
        turn := h3
        lt_one := hρ
        bound := fun t ht =>
          have h := hb t ⟨h1.le.trans ht.1, ht.2.trans h2.le⟩
          ⟨h.1.le, h.2.le⟩
        left := hl
        right := hr
        param_a := fun t => hL.winding_exp k t
        param_b := hpb
        param_c := fun t _ => hL.graphFamily_exp (fun _ => Isotopy.periodic_wave v) k t
        eq_a := fun z _ => hA' z
        eq_b := heb
        eq_c := fun z _ => hC' z }
    rcases eq_or_ne k F.μ with rfl | hk
    · have hgk : g F.μ = G := update_self _ _ _
      obtain ⟨p, φ₁, φ₂, hlo, h1, h2, h3, h4, hs, hl, hr, hb⟩ := exists_strand_window
        (h := wave v) hGc (Isotopy.contDiff_wave v).continuous (u := uμ) (q := φ) (v := vμ)
        (by linarith [huμ.2]) (by linarith [hvμ.1]) (by linarith [huμ.1, hvμ.2]) hρ huμ.1 huμ0
        hvμ0 hGpos hGneg (by rw [hwave, sub_self, Real.sin_zero, mul_zero])
        (fun t ht => hvneg t (by linarith [ht.1, huμ.1]) ht.2)
        (hvpos vμ (by linarith [hvμ.1]) (by linarith [hvμ.2]))
        fun t ht => ⟨(hGb t ht).trans_lt hη.2, hvρ t⟩
      have hin : ∀ t ∈ Icc φ₁ φ₂, |t| < 1 / 2 := fun t ht =>
        abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2, hvμ.2]⟩
      refine ⟨uμ, p, φ₁, φ₂, mkW h1 h2 h4 (hgk ▸ hs) (hgk ▸ hl) (hgk ▸ hr)
        (hgk ▸ (contDiff_stepHeight κ (hms F.μ)).of_le (by simp)) (hgk ▸ hb) ?_ ?_, ?_,
        fun _ => ⟨fun t ht => ⟨hin t ht, hgk ▸ (hb t ht).1⟩, by linarith [huμ.2],
          by linarith [hs.lt_right]⟩⟩
      · rw [hgk]
        exact fun t ht => hL.graphFamily_succ_exp hmp hm1 ht
      · rw [hgk]
        exact fun z hz hz1 h => hL.eq_stepHeight_of_mem hmp hm1
          ((hin _ hz).le.trans (by linarith)) hz1 ((hb _ hz).1.trans hρ) h
      · rw [hgk]
        exact ⟨fun t ht => hGb t ⟨ht.1, by linarith [ht.2]⟩,
          fun t ht => hvpos t ht.1 (by linarith [ht.2, hvμ.2])⟩
    · have hgk : g k = f k := update_of_ne hk _ _
      have hfk : ∀ t, f k t = -(η * Real.cos (t - ψ)) := fun t => by
        simp only [f, middleHeight, update_of_ne hk]
      have hfb : ∀ t, |f k t| ≤ η := fun t => (hmb k t).1.trans_eq (abs_of_pos hη.1)
      obtain ⟨p, φ₁, φ₂, hlo, h1, h2, h3, h4, hs, hl, hr, hb⟩ := exists_strand_window
        (h := wave v) (g := f k) (hms k).continuous (Isotopy.contDiff_wave v).continuous
        (u := ψ + π / 2) (q := φ) (v := ψ + 3 * π / 2) (lo := ψ) hψ hψ' (by linarith) hρ
        (by linarith)
        (by rw [hfk, show ψ + π / 2 - ψ = π / 2 by ring, Real.cos_pi_div_two]; simp)
        (by rw [hfk, show ψ + 3 * π / 2 - ψ = π / 2 + π by ring, Real.cos_add_pi,
          Real.cos_pi_div_two]; simp)
        (fun t ht => by
          rw [hfk]
          linarith [mul_neg_of_pos_of_neg hη.1 (Real.cos_neg_of_pi_div_two_lt_of_lt
            (x := t - ψ) (by linarith [ht.1]) (by linarith [ht.2]))])
        (by
          filter_upwards [Ioo_mem_nhdsLT (show ψ < ψ + π / 2 by linarith)] with t ht
          rw [hfk]
          linarith [mul_pos hη.1 (Real.cos_pos_of_mem_Ioo (x := t - ψ)
            ⟨by linarith [ht.1], by linarith [ht.2]⟩)])
        (by rw [hwave, sub_self, Real.sin_zero, mul_zero])
        (fun t ht => hvneg t (by linarith [ht.1]) ht.2)
        (hvpos _ hψ' (by linarith))
        fun t _ => ⟨(hfb t).trans_lt hη.2, hvρ t⟩
      have hB : F.windingBand L a (b + 1) k = F.windingBand L (a + 1) b k :=
        funext fun z => by rw [F.windingBand_of_ne L a (b + 1) hk, F.windingBand_of_ne L _ b hk]
      refine ⟨ψ + π / 2, p, φ₁, φ₂, mkW h1 h2 h4 (hgk ▸ hs) (hgk ▸ hl) (hgk ▸ hr)
        (hgk ▸ (hms k).of_le (by simp)) (hgk ▸ hb) ?_ ?_,
        ⟨fun t _ => hgk ▸ hfb t, fun t ht => hvpos t ht.1 (by linarith [ht.2])⟩,
        fun h => absurd h hk⟩
      · intro t _
        rw [hgk, hB]
        exact hL.graphFamily_exp hmp k t
      · intro z _ hz h
        rw [hgk]
        exact hL.eq_of_windingBand_mem hmp hm1 hz (hB ▸ h)
  choose u p φ₁ φ₂ hW hgb hμ using key
  obtain ⟨h1, h2, h3⟩ := hμ F.μ rfl
  exact ⟨u, p, φ₁, φ₂, g, hW, update_self _ _ _, h1, h2, h3, hgb⟩

/-- **The top domain is unique.**  A non-negative triangle domain of the step with vertices at the
tops that is zero at `w` is determined. -/
theorem exists_unique_topDomain (a b : ℕ) {e ψ c η A φ ρ : ℝ} (he : |e| ≤ 1 / 128)
    (hc : c ∈ Ioc (0 : ℝ) 1) (hη : η ∈ Ioo 0 ρ) (hA : A ∈ Ioo 0 ρ) (hρ : ρ < 1)
    (hρ₀ : ρ ≤ windingTurns (1 / 2) (1 / 4) 0 0 (-(1 / 4)))
    (hρ₁ : ρ ≤ 1 - windingTurns (1 / 2) (1 / 4) 0 0 (-(1 / 4)))
    (hφ : |φ| < 1 / 4) (hψ : ψ + π / 2 < φ) (hψ' : φ < ψ + 3 * π / 2)
    (hηs : η ≤ 1 - stepTurns (-(11 / 32)))
    (hAB : Crosses (F.winding a (b + 1))
      (F.graphFamily L (a + 1) b (F.middleHeight e ψ c η)))
    (hAC : Crosses (F.winding a (b + 1))
      (F.graphFamily L a (b + 1) fun _ => wave (A * Real.cos φ, -(A * Real.sin φ))))
    (hBC : Crosses (F.graphFamily L (a + 1) b (F.middleHeight e ψ c η))
      (F.graphFamily L a (b + 1) fun _ => wave (A * Real.cos φ, -(A * Real.sin φ)))) :
    ∃ (u p φ₁ φ₂ : Fin d → ℝ) (g : Fin d → ℝ → ℝ),
      (∀ k, IsTopWindow (F.windingBand L a (b + 1) k) (F.winding a (b + 1))
        (F.graphFamily L (a + 1) b (F.middleHeight e ψ c η))
        (F.graphFamily L a (b + 1) fun _ => wave (A * Real.cos φ, -(A * Real.sin φ))) k (u k) φ
        (p k) (φ₁ k) (φ₂ k) ρ (g k) (wave (A * Real.cos φ, -(A * Real.sin φ)))) ∧
      F.wPoint ∈ (univ \ (circleSet (F.winding a (b + 1)) ∪
        circleSet (F.graphFamily L (a + 1) b (F.middleHeight e ψ c η)))) \
          circleSet (F.graphFamily L a (b + 1) fun _ => wave (A * Real.cos φ, -(A * Real.sin φ))) ∧
      (∀ k z, |(z : ℝ × ℝ).2| ≤ max A η → F.windingBand L a (b + 1) k z ≠ F.wPoint) ∧
      (∀ k, (∀ t ∈ Icc (u k) (p k), |g k t| ≤ η) ∧
        ∀ t ∈ Ioc φ (p k), 0 < wave (A * Real.cos φ, -(A * Real.sin φ)) t) ∧
      ∀ {f f' : S → ℤ} {T : Set S}, T = (univ \ (circleSet (F.winding a (b + 1)) ∪
        circleSet (F.graphFamily L (a + 1) b (F.middleHeight e ψ c η)))) \
          circleSet (F.graphFamily L a (b + 1) fun _ => wave (A * Real.cos φ, -(A * Real.sin φ))) →
        HS.IsTriangleDomain (F.winding a (b + 1))
          (F.graphFamily L (a + 1) b (F.middleHeight e ψ c η))
          (F.graphFamily L a (b + 1) fun _ => wave (A * Real.cos φ, -(A * Real.sin φ)))
          (SymmetricProductSpace.mk fun k => F.winding a (b + 1) k (Circle.exp (u k)))
          (SymmetricProductSpace.mk fun k =>
            F.graphFamily L (a + 1) b (F.middleHeight e ψ c η) k (Circle.exp (p k)))
          (SymmetricProductSpace.mk fun k => F.winding a (b + 1) k (Circle.exp φ)) f →
        HS.IsTriangleDomain (F.winding a (b + 1))
          (F.graphFamily L (a + 1) b (F.middleHeight e ψ c η))
          (F.graphFamily L a (b + 1) fun _ => wave (A * Real.cos φ, -(A * Real.sin φ)))
          (SymmetricProductSpace.mk fun k => F.winding a (b + 1) k (Circle.exp (u k)))
          (SymmetricProductSpace.mk fun k =>
            F.graphFamily L (a + 1) b (F.middleHeight e ψ c η) k (Circle.exp (p k)))
          (SymmetricProductSpace.mk fun k => F.winding a (b + 1) k (Circle.exp φ)) f' →
        f F.wPoint = 0 → f' F.wPoint = 0 → (∀ x ∈ T, 0 ≤ f x) → (∀ x ∈ T, 0 ≤ f' x) →
        ∀ x ∈ T, f x = f' x := by
  set A₀ := F.winding a (b + 1)
  set B₀ := F.graphFamily L (a + 1) b (F.middleHeight e ψ c η)
  set v₀ := wave (A * Real.cos φ, -(A * Real.sin φ))
  set C₀ := F.graphFamily L a (b + 1) fun _ => v₀
  have : CompactSpace S := F.isOfType.compactSpace
  have : PreconnectedSpace S := F.isOfType.connectedSpace.toPreconnectedSpace
  obtain ⟨u, p, φ₁, φ₂, g, hW, hgμ, hin, hlo, hhi, hgb⟩ :=
    hL.exists_topWindows a b he hc hη hA hρ hφ hψ hψ' hηs
  obtain ⟨hms, hmp, hmb⟩ := F.middleHeight_spec (e := e) (ψ := ψ)
    (show |c| ≤ 1 by rw [abs_of_pos hc.1]; exact hc.2)
    (show |η| < 1 by rw [abs_of_pos hη.1]; linarith [hη.2])
  have hm1 : ∀ j s, |F.middleHeight e ψ c η j s| < 1 := fun j s => (hmb j s).2
  have hvA : ∀ t, |v₀ t| ≤ A := fun t => by
    have h : v₀ t = A * Real.sin (t - φ) := by simp only [v₀, wave, Real.sin_sub]; ring
    rw [h, abs_mul, abs_of_pos hA.1]
    exact mul_le_of_le_one_right hA.1.le (Real.abs_sin_le_one _)
  have hv1 : ∀ (j : Fin d) t, |v₀ t| < 1 := fun _ t => by linarith [hvA t, hA.2]
  -- levels in the strip of the meridian
  set W := windingShift (1 / 2) (1 / 4) a (b + 1)
  have off : ∀ θ σ, θ ∈ Icc (φ₁ F.μ) (φ₂ F.μ) → κ * ρ ≤ σ → σ ≤ 2 * π - κ * ρ →
      F.band F.μ (F.s₀ + W θ + σ, θ) ∈
        (univ \ (circleSet A₀ ∪ circleSet B₀)) \ circleSet C₀ := by
    intro θ σ hθ hσ hσ'
    obtain ⟨hθ2, hgθ⟩ := hin θ hθ
    have no : ∀ r, |r| < ρ → ∀ n : ℤ, σ + κ * r ≠ n * (2 * π) := fun r hr n => by
      obtain ⟨r1, r2⟩ := abs_lt.1 hr
      have := hL.pos
      exact ne_int_mul_two_pi (by nlinarith) (by nlinarith) n
    refine ⟨⟨trivial, ?_⟩, fun h => ?_⟩
    · rintro (h | h)
      · rw [show A₀ = _ from hL.graphFamily_zero.symm] at h
        obtain ⟨n, hn⟩ := hL.exists_level_of_band_mem (f := 0) (fun _ _ => rfl)
          (fun _ _ => by simp) hθ2.le h
        simp only [graphLevel, Pi.zero_apply, mul_zero, sub_zero] at hn
        exact no 0 (by simpa using hA.1.trans hA.2) n (by linarith)
      · obtain ⟨n, hn⟩ := hL.exists_level_of_band_mem hmp hm1 hθ2.le h
        have e : κ * g F.μ θ =
            κ * F.middleHeight e ψ c η F.μ θ + 2 * π * (stepTurns θ - 1) := by
          rw [hgμ, stepHeight, mul_add, mul_div_cancel₀ _ hL.pos.ne']
        simp only [graphLevel, windingShift_succ, Pi.add_apply, stepShift] at hn
        exact no _ hgθ (n - 1) (by push_cast; linarith)
    · obtain ⟨n, hn⟩ := hL.exists_level_of_band_mem (f := fun _ => v₀)
        (fun _ => Isotopy.periodic_wave _) hv1 hθ2.le h
      simp only [graphLevel] at hn
      exact no _ ((hvA θ).trans_lt hA.2) n (by linarith)
  -- the basepoint
  set τ := windingTurns (1 / 2) (1 / 4) 0 0 (-(1 / 4))
  have hWw : W (-(1 / 4)) = -(2 * π * (a + τ)) := by
    simp only [W, windingShift, windingTurns_middle a (b + 1)
      (show |(-(1 / 4) : ℝ)| ≤ 1 / 4 by norm_num), τ]
  have hw : F.band F.μ (F.s₀ + W (-(1 / 4)) + 2 * π * τ, -(1 / 4)) = F.wPoint := by
    rw [wPoint, ← (F.isBand F.μ).periodic_int (-(a : ℤ)) F.s₀ (-(1 / 4)), hWw]
    congr 2
    push_cast
    ring
  have hσ : κ * ρ ≤ 2 * π * τ ∧ 2 * π * τ ≤ 2 * π - κ * ρ := by
    have h1 : κ * ρ ≤ ρ := mul_le_of_le_one_left (hη.1.trans hη.2).le hL.le_one
    have hπ := Real.pi_gt_three
    have h0 : 0 ≤ ρ := (hη.1.trans hη.2).le
    constructor <;> nlinarith
  have hwT := hw ▸ off (-(1 / 4)) (2 * π * τ) ⟨hlo.le, hhi.le⟩ hσ.1 hσ.2
  -- the strips
  set m := max A η
  have hm0 : 0 ≤ m := hA.1.le.trans (le_max_left _ _)
  have hmρ : m < ρ := max_lt hA.2 hη.2
  set G := F.windingBand L a (b + 1)
  have hG : ∀ k, IsBand (G k) := fun k => hL.isBand_windingBand k
  set K := (⋃ i, G i '' (univ ×ˢ Icc (-m) m))ᶜ with hK
  have hwK : F.wPoint ∈ K := fun h => by
    obtain ⟨i, z, hz, he⟩ := mem_iUnion.1 h
    have hz1 : |z.2| ≤ m := abs_le.2 hz.2
    have hz2 : |z.2| < 1 := (hz1.trans_lt hmρ).trans hρ
    have hmem : F.band F.μ (F.s₀, -(1 / 4)) ∈
        circleSet (F.graphFamily L a (b + 1) fun _ _ => z.2) := by
      rw [← wPoint, ← he]
      exact mem_iUnion.2 ⟨i, Circle.exp z.1, hL.graphFamily_exp (fun _ _ => rfl) i z.1⟩
    obtain ⟨n, hn⟩ := hL.exists_level_of_band_mem (f := fun _ _ => z.2) (fun _ _ => rfl)
      (fun _ _ => hz2) (show |(-(1 / 4) : ℝ)| ≤ 1 / 2 by norm_num) hmem
    simp only [graphLevel] at hn
    rw [show windingShift (1 / 2) (1 / 4) a (b + 1) (-(1 / 4)) = _ from hWw] at hn
    obtain ⟨r1, r2⟩ := abs_lt.1 (hz1.trans_lt hmρ)
    have := hL.pos
    exact ne_int_mul_two_pi (x := 2 * π * τ + κ * z.2) (by nlinarith [hσ.1])
      (by nlinarith [hσ.2]) (n - a) (by push_cast; linarith)
  refine ⟨u, p, φ₁, φ₂, g, hW, hwT,
    fun k z hzm h => hwK (mem_iUnion.2 ⟨k, z, ⟨mem_univ _, abs_le.1 hzm⟩, h⟩), hgb,
    fun {f f' T} hT hf hf' h0 h0' hn hn' => ?_⟩
  subst hT
  -- the curves are in the strips
  have hthin : ∀ k z, |(z : ℝ × ℝ).2| ≤ m → G k z ∉ K := fun k z hz h =>
    h (mem_iUnion.2 ⟨k, z, ⟨mem_univ _, abs_le.1 hz⟩, rfl⟩)
  have hB : ∀ k ≠ F.μ, G k = F.windingBand L (a + 1) b k := fun k hk =>
    funext fun z => by simp only [G, F.windingBand_of_ne L _ _ hk]
  refine eq_of_topWindows (F.isCurveFamily_winding a (b + 1))
    (hL.isCurveFamily_graphFamily hms hmp hm1)
    (hL.isCurveFamily_graphFamily (fun _ => Isotopy.contDiff_wave _)
      (fun _ => Isotopy.periodic_wave _) hv1) hAB hAC hBC hW F.μ hwT ?_ (K := K)
    ?_ ?_ hwK ?_ ?_ ?_ ?_ ?_ hf hf' h0 h0' hn hn'
  · -- the ends of the wound longitude are seen from `w`
    set R := (fun z : ℝ × ℝ => F.band F.μ (F.s₀ + W z.1 + z.2, z.1)) ''
      (Icc (φ₁ F.μ) (φ₂ F.μ) ×ˢ Icc (κ * ρ) (2 * π - κ * ρ))
    have hR : IsPreconnected R := (isPreconnected_Icc.prod isPreconnected_Icc).image _
      ((F.isBand _).contMDiff.continuous.comp (((continuous_const.add
        ((isMiddle.isShift (by norm_num : (1 / 2 : ℝ) < 1) a (b + 1)).contDiff.continuous.comp
          continuous_fst)).add continuous_snd).prodMk continuous_fst)).continuousOn
    have hsub : R ⊆ (univ \ (circleSet A₀ ∪ circleSet B₀)) \ circleSet C₀ := by
      rintro _ ⟨z, hz, rfl⟩
      exact off z.1 z.2 hz.1 hz.2.1 hz.2.2
    have hwR : F.wPoint ∈ R := ⟨(_, _), ⟨⟨hlo.le, hhi.le⟩, hσ⟩, hw⟩
    have hfib : ∀ t r, t ∈ Icc (φ₁ F.μ) (φ₂ F.μ) → (r = ρ ∨ r = -ρ) → G F.μ (t, r) ∈ R := by
      intro t r ht hr
      have hκρ : 2 * (κ * ρ) ≤ 2 * π := by linarith [hσ.1, hσ.2]
      rw [show G F.μ = F.windingBand L a (b + 1) F.μ from rfl,
        hL.windingBand_middle a (b + 1) ((hin t ht).1.trans (by norm_num))
        (by rcases hr with rfl | rfl <;> simpa [abs_of_pos (hη.1.trans hη.2)] using hρ)]
      rcases hr with rfl | rfl
      · refine ⟨(t, 2 * π - κ * r), ⟨ht, by linarith, le_rfl⟩, ?_⟩
        rw [← (F.isBand F.μ).periodic_int 1 (F.s₀ - κ * r + _) t]
        exact congrArg (fun s => F.band F.μ (s, t)) (by push_cast; simp only [W]; ring)
      · exact ⟨(t, κ * ρ), ⟨ht, le_rfl, by linarith⟩,
          congrArg (fun s => F.band F.μ (s, t)) (by simp only [W]; ring)⟩
    refine (fun x hx => hR.subset_connectedComponentIn hwR hsub ?_)
    rcases hx with rfl | rfl | rfl | rfl
    exacts [hfib _ _ ⟨le_rfl, hlo.le.trans hhi.le⟩ (Or.inr rfl),
      hfib _ _ ⟨le_rfl, hlo.le.trans hhi.le⟩ (Or.inl rfl),
      hfib _ _ ⟨hlo.le.trans hhi.le, le_rfl⟩ (Or.inr rfl),
      hfib _ _ ⟨hlo.le.trans hhi.le, le_rfl⟩ (Or.inl rfl)]
  · exact (isClosed_iUnion_of_finite fun i => (hG i).isClosed_image_middle).isOpen_compl
  · refine isPreconnected_compl_closed_strips hG hL.windingBand_disjoint hm0 (hmρ.trans hρ) ?_
    convert F.isPreconnected_winding a (b + 1) using 1
    simp only [circleSet]
    refine congrArg _ (iUnion_congr fun j => ?_)
    rw [← Circle.exp_surjective.range_comp (F.winding a (b + 1) j)]
    exact congrArg range (funext fun s => (hL.winding_exp j s).symm)
  · intro k hk x hx hxK
    obtain ⟨j, z, hz, he⟩ := mem_iUnion.1 hxK
    have hz1 : |z.2| ≤ m := abs_le.2 hz.2
    have key : ∀ t r, |r| = ρ → G j z ≠ G k (t, r) := fun t r hr e => by
      obtain rfl := hL.windingBand_disjoint j k z (t, r) ((hz1.trans_lt hmρ).trans hρ)
        (hr.trans_lt hρ) e
      rw [((hG j).injective z (t, r) ((hz1.trans_lt hmρ).trans hρ) (hr.trans_lt hρ) e).1, hr]
        at hz1
      exact hmρ.not_ge hz1
    rcases hx with rfl | rfl | rfl | rfl
    exacts [key _ _ (by rw [abs_neg, abs_of_pos (hη.1.trans hη.2)]) he,
      key _ _ (abs_of_pos (hη.1.trans hη.2)) he,
      key _ _ (by rw [abs_neg, abs_of_pos (hη.1.trans hη.2)]) he,
      key _ _ (abs_of_pos (hη.1.trans hη.2)) he]
  · intro k s
    obtain ⟨t, rfl⟩ := Circle.exp_surjective s
    rw [hL.winding_exp]
    exact hthin k _ (by simpa using hm0)
  · intro k hk s
    obtain ⟨t, rfl⟩ := Circle.exp_surjective s
    rw [hL.graphFamily_exp hmp, ← hB k hk]
    exact hthin k _ ((hmb k t).1.trans ((abs_of_pos hη.1).le.trans (le_max_right _ _)))
  · intro t ht
    have h := (hgb F.μ).1 t ht
    rw [(hW F.μ).param_b t (by linarith [hη.2])]
    exact hthin _ _ (h.trans (le_max_right _ _))
  · intro k s
    obtain ⟨t, rfl⟩ := Circle.exp_surjective s
    rw [hL.graphFamily_exp fun _ => Isotopy.periodic_wave _]
    exact hthin k _ ((hvA t).trans (le_max_left _ _))

end IsLongitudeBand

end WindingFrame

end FloerAnalysis.Surgery

end

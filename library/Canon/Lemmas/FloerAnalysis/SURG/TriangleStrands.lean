/-
The strands of the lower circles through their crossings in tunnel and torus coordinates.
-/
import Canon.Lemmas.FloerAnalysis.HS.CrossingStrand
import Canon.Lemmas.FloerAnalysis.IND.RegionDefining
import Canon.Lemmas.FloerAnalysis.SURG.TriangleTransverse
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Strands of a family through a crossing

A family of curves that crosses the axis of band coordinates, or of periodic coordinates like
those of the torus, is next to the crossing one strand over the heights.  The torus coordinates
become those of a band when the height is bent by a sine.

## Main definitions

* `FloerAnalysis.Surgery.IsStrand`: one strand of a family over the heights.

## Main results

* `FloerAnalysis.Surgery.exists_isStrand_band`: in band coordinates.
* `FloerAnalysis.Surgery.exists_isStrand_periodic`: in periodic coordinates.
-/

open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Filter Function Manifold Manifold3 HeegaardFloer HeegaardFloer.CurveFamily

noncomputable section

namespace FloerAnalysis.Surgery

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}

/-- Over the heights below `r` the family `a` is, within `η` of `s₀`, the strand `s = σ t` of its
curve `k`, whose slope is at most `Ls` and along which the curve moves along `(σ' t, 1)`. -/
structure IsStrand (G : ℝ × ℝ → S) (a : Fin d → Circle → S) (k : Fin d) (s₀ η r Ls : ℝ)
    (σ : ℝ → ℝ) : Prop where
  /-- The width is positive. -/
  width_pos : 0 < η
  /-- The height is positive. -/
  height_pos : 0 < r
  /-- It starts at the crossing. -/
  zero : σ 0 = s₀
  /-- It stays near the crossing. -/
  near : ∀ t ∈ Ioo (-r) r, |σ t - s₀| < η
  /-- It has a derivative. -/
  differentiableAt : ∀ t ∈ Ioo (-r) r, DifferentiableAt ℝ σ t
  /-- The slope is bounded. -/
  deriv_le : ∀ t ∈ Ioo (-r) r, |deriv σ t| ≤ Ls
  /-- The slope is continuous. -/
  deriv_continuousOn : ContinuousOn (deriv σ) (Ioo (-r) r)
  /-- It is on the curve. -/
  mem : ∀ t ∈ Ioo (-r) r, G (σ t, t) ∈ range (a k)
  /-- It is all of the family there. -/
  only : ∀ p : ℝ × ℝ, |p.1 - s₀| < η → |p.2| < r → G p ∈ circleSet a → p.1 = σ p.2
  /-- The curve moves along it. -/
  velocity : ∀ t ∈ Ioo (-r) r, ∀ u : Circle, a k u = G (σ t, t) → ∃ q : ℝ → ℝ × ℝ, ∃ μ : ℝ, μ ≠ 0 ∧
    HasDerivAt q (μ * deriv σ t, μ) 0 ∧ q 0 = (σ t, t) ∧
    (fun φ => a k (u * Circle.exp φ)) =ᶠ[𝓝 0] G ∘ q

omit [TopologicalSpace S] [ChartedSpace ℂ S] in
/-- A lower height keeps a strand. -/
theorem IsStrand.mono {G : ℝ × ℝ → S} {a : Fin d → Circle → S} {k : Fin d} {s₀ η r Ls : ℝ}
    {σ : ℝ → ℝ} (h : IsStrand G a k s₀ η r Ls σ) {r' : ℝ} (hr : 0 < r') (hle : r' ≤ r) :
    IsStrand G a k s₀ η r' Ls σ where
  width_pos := h.width_pos
  height_pos := hr
  zero := h.zero
  near t ht := h.near t (Ioo_subset_Ioo (neg_le_neg hle) hle ht)
  differentiableAt t ht := h.differentiableAt t (Ioo_subset_Ioo (neg_le_neg hle) hle ht)
  deriv_le t ht := h.deriv_le t (Ioo_subset_Ioo (neg_le_neg hle) hle ht)
  deriv_continuousOn := h.deriv_continuousOn.mono (Ioo_subset_Ioo (neg_le_neg hle) hle)
  mem t ht := h.mem t (Ioo_subset_Ioo (neg_le_neg hle) hle ht)
  only p hp hp' := h.only p hp (hp'.trans_le hle)
  velocity t ht := h.velocity t (Ioo_subset_Ioo (neg_le_neg hle) hle ht)

variable [RiemannSurface S]

/-- **The strand in band coordinates.** -/
theorem exists_isStrand_band {G : ℝ × ℝ → S} (hG : Isotopy.IsBand G) {a : Fin d → Circle → S}
    (ha : IsCurveFamily a) {k : Fin d} {θ₀ s₀ : ℝ} (h₀ : a k (Circle.exp θ₀) = G (s₀, 0))
    (htr : signedArea (curveVelocity (fun θ => a k (Circle.exp θ)) θ₀)
      (Isotopy.bandDeriv G (s₀, 0) ((1 : ℝ), (0 : ℝ))) ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ σ : ℝ → ℝ, ∃ η r Ls : ℝ, η ≤ δ ∧ r ≤ δ ∧ IsStrand G a k s₀ η r Ls σ := by
  -- the other curves are away from the crossing
  have hO : IsOpen (⋃ j ∈ {j | j ≠ k}, range (a j))ᶜ :=
    ((Set.toFinite {j | j ≠ k}).isClosed_biUnion fun j _ =>
      (isCompact_range (ha.continuous j)).isClosed).isOpen_compl
  have hmem : G (s₀, 0) ∈ (⋃ j ∈ {j | j ≠ k}, range (a j))ᶜ := by
    simp only [mem_compl_iff, mem_iUnion, not_exists]
    exact fun j hj hm => disjoint_left.1 (ha.disjoint hj) hm ⟨_, h₀⟩
  obtain ⟨δ₁, hδ₁, hout⟩ := Metric.mem_nhds_iff.1
    (hG.contMDiff.continuous.continuousAt.preimage_mem_nhds (hO.mem_nhds hmem))
  have hper : Periodic (fun s => G (s, (0 : ℝ → ℝ) s)) (2 * π) := fun s => hG.periodic s 0
  have hb : ∀ s : ℝ, graphCircle G 0 (Circle.exp s) = G (s, 0) := circleDescent_exp hper
  have hb1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => graphCircle G 0 (Circle.exp θ) :=
    ((hG.contMDiff.of_le (by simp)).comp
      (contDiff_id.prodMk (contDiff_const (c := (0 : ℝ)))).contMDiff).congr hb
  have htr' : (conj (velocity (a k) (Circle.exp θ₀)) *
      velocity (graphCircle G 0) (Circle.exp s₀)).im ≠ 0 := by
    rw [im_conj_mul_eq_signedArea, ← RegionIndex.curveVelocity_comp_exp (ha.contMDiff k),
      hG.velocity_eq hb1 (q := fun s => (s, (0 : ℝ)))
        ((hasDerivAt_id s₀).prodMk (hasDerivAt_const s₀ (0 : ℝ))) (Eventually.of_forall hb)]
    exact htr
  obtain ⟨σ, η, hη, r, hr, Ls, h0, hσ, hσc, honly, hvel⟩ :=
    HS.exists_strand hG (ha.injective k) (ha.contMDiff k) hb1 hb h₀ htr' (lt_min hδ hδ₁)
  refine ⟨σ, η, min r (min δ δ₁), Ls, hη.2.trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_left _ _), ?_⟩
  have hr' : Ioo (-min r (min δ δ₁)) (min r (min δ δ₁)) ⊆ Ioo (-r) r :=
    Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
  exact
    { width_pos := hη.1
      height_pos := lt_min hr.1 (lt_min hδ hδ₁)
      zero := h0
      near := fun t ht => (hσ t (hr' ht)).1
      differentiableAt := fun t ht => (hσ t (hr' ht)).2.1
      deriv_le := fun t ht => (hσ t (hr' ht)).2.2.1
      deriv_continuousOn := hσc.mono hr'
      mem := fun t ht => (hσ t (hr' ht)).2.2.2
      only := fun p hp hp' hp'' => by
        obtain ⟨j, hj⟩ := mem_iUnion.1 hp''
        obtain rfl : j = k := by
          by_contra hne
          refine hout (show p ∈ Metric.ball (s₀, (0 : ℝ)) δ₁ from ?_)
            (mem_iUnion₂.2 ⟨j, hne, hj⟩)
          rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
          exact max_lt (hp.trans_le (hη.2.trans (min_le_right _ _)))
            (hp'.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
        exact honly p hp (hp'.trans_le (min_le_left _ _)) hj
      velocity := fun t ht => hvel t (hr' ht) }

omit [RiemannSurface S] in
/-- Periodic coordinates about an axis, with the height bent by a sine, are band coordinates. -/
theorem isBand_bend {G : ℝ × ℝ → S} {ρ : ℝ} (hρ : 0 < ρ)
    (hper : ∀ (x : ℝ × ℝ) (m : ℤ), G (x.1 + m, x.2) = G x)
    (hloc : ∀ x : ℝ × ℝ, |x.2| ≤ ρ → IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ G x)
    (hinj : ∀ x y : ℝ × ℝ, |x.2| ≤ ρ → |y.2| ≤ ρ → G x = G y →
      x.2 = y.2 ∧ ∃ m : ℤ, x.1 - y.1 = m) :
    Isotopy.IsBand fun p : ℝ × ℝ => G (p.1 / (2 * π), ρ * Real.sin p.2) := by
  set L : ℝ × ℝ → ℝ × ℝ := fun p => (p.1 / (2 * π), ρ * Real.sin p.2)
  have hL : ContDiff ℝ ∞ L :=
    (contDiff_fst.div_const _).prodMk (contDiff_const.mul (Real.contDiff_sin.comp contDiff_snd))
  have hLρ : ∀ p, |(L p).2| ≤ ρ := fun p => by
    show |ρ * Real.sin p.2| ≤ ρ
    rw [abs_mul, abs_of_pos hρ]
    exact mul_le_of_le_one_right hρ.le (Real.abs_sin_le_one _)
  refine ⟨fun p => ((hloc _ (hLρ p)).contMDiffAt).comp p hL.contMDiff.contMDiffAt, fun s t => ?_,
    fun p hp => ?_, fun p q hp hq h => ?_⟩
  · show G ((s + 2 * π) / (2 * π), _) = G (s / (2 * π), _)
    rw [add_div, div_self Real.two_pi_pos.ne']
    simpa using hper (s / (2 * π), ρ * Real.sin t) 1
  · have hcos : Real.cos p.2 ≠ 0 := by
      rw [abs_lt] at hp
      exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.two_le_pi],
        by linarith [Real.two_le_pi]⟩).ne'
    set A : ℝ × ℝ →L[ℝ] ℝ × ℝ := ((2 * π)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      ((ρ * Real.cos p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ)
    have hd : HasFDerivAt L A p := by
      refine HasFDerivAt.prodMk ?_ ?_
      · simpa [div_eq_inv_mul] using (hasFDerivAt_fst (p := p)).const_mul (2 * π)⁻¹
      · refine (((Real.hasDerivAt_sin p.2).comp_hasFDerivAt p hasFDerivAt_snd).const_mul
          ρ).congr_fderiv ?_
        ext <;> simp
    have hb : Bijective A := by
      refine ⟨fun u v e => ?_, fun v => ⟨(2 * π * v.1, v.2 / (ρ * Real.cos p.2)), ?_⟩⟩
      · simp [A, Real.pi_ne_zero, hρ.ne', hcos] at e
        exact Prod.ext e.1 e.2
      · simp [A, Prod.ext_iff]
        constructor <;> field_simp
    exact (isLocalDiffeomorphAt_of_hasFDerivAt_bijective
      (Eventually.of_forall fun y => hL.contDiffAt) hd hb).comp _ _ (hloc _ (hLρ p))
  · obtain ⟨h2, m, hm⟩ := hinj _ _ (hLρ p) (hLρ q) h
    refine ⟨Real.injOn_sin ?_ ?_ (mul_left_cancel₀ hρ.ne' h2), m, ?_⟩
    · rw [abs_lt] at hp
      constructor <;> linarith [Real.two_le_pi]
    · rw [abs_lt] at hq
      constructor <;> linarith [Real.two_le_pi]
    · simp only [L, ← sub_div, div_eq_iff Real.two_pi_pos.ne'] at hm
      linarith

/-- **The strand in periodic coordinates.** -/
theorem exists_isStrand_periodic {G : ℝ × ℝ → S} {ρ : ℝ} (hρ : 0 < ρ)
    (hper : ∀ (x : ℝ × ℝ) (m : ℤ), G (x.1 + m, x.2) = G x)
    (hloc : ∀ x : ℝ × ℝ, |x.2| ≤ ρ → IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ G x)
    (hinj : ∀ x y : ℝ × ℝ, |x.2| ≤ ρ → |y.2| ≤ ρ → G x = G y →
      x.2 = y.2 ∧ ∃ m : ℤ, x.1 - y.1 = m)
    {a : Fin d → Circle → S} (ha : IsCurveFamily a) {k : Fin d} {θ₀ s₀ : ℝ}
    (h₀ : a k (Circle.exp θ₀) = G (s₀, 0))
    (htr : signedArea (curveVelocity (fun θ => a k (Circle.exp θ)) θ₀)
      (Isotopy.bandDeriv G (s₀, 0) ((1 : ℝ), (0 : ℝ))) ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ σ : ℝ → ℝ, ∃ η r Ls : ℝ, η ≤ δ ∧ r ≤ δ ∧ IsStrand G a k s₀ η r Ls σ := by
  have hG := isBand_bend hρ hper hloc hinj
  have h2π : (2 * π) ≠ 0 := Real.two_pi_pos.ne'
  have hs : s₀ * (2 * π) / (2 * π) = s₀ := mul_div_cancel_right₀ s₀ h2π
  set G₀ := fun p : ℝ × ℝ => G (p.1 / (2 * π), ρ * Real.sin p.2) with hG₀
  have hder : Isotopy.bandDeriv G₀ (s₀ * (2 * π), 0) ((1 : ℝ), (0 : ℝ)) =
      (2 * π)⁻¹ • Isotopy.bandDeriv G (s₀, 0) ((1 : ℝ), (0 : ℝ)) := by
    have h1 := hG.curveVelocity_eq (γ := fun s => G₀ (s, 0)) (q := fun s => (s, (0 : ℝ)))
      (s := s₀ * (2 * π)) ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ (0 : ℝ))) EventuallyEq.rfl
    have h2 := curveVelocity_comp (G := G) (q := fun s => (s / (2 * π), (0 : ℝ)))
      (θ := s₀ * (2 * π)) ((hloc _ (by simpa using hρ.le)).mdifferentiableAt (by simp))
      (((hasDerivAt_id' _).div_const _).prodMk (hasDerivAt_const _ (0 : ℝ)))
      (c := fun s => G₀ (s, 0)) (Eventually.of_forall fun s => by simp [hG₀])
    refine h1.symm.trans (h2.trans ?_)
    show Isotopy.bandDeriv G (s₀ * (2 * π) / (2 * π), 0) (1 / (2 * π), (0 : ℝ)) = _
    rw [hs, ← map_smul, Prod.smul_mk, smul_eq_mul, smul_eq_mul, mul_one, mul_zero, one_div]
  obtain ⟨σ₀, η, r, Ls, hη, hr, h⟩ := exists_isStrand_band hG ha
    (k := k) (θ₀ := θ₀) (s₀ := s₀ * (2 * π))
    (by simp only [hG₀, Real.sin_zero, mul_zero, hs]; exact h₀)
    (by
      rw [hder, signedArea_smul_right]
      exact mul_ne_zero (inv_ne_zero h2π) htr) (δ := min δ 1) (lt_min hδ one_pos)
  have hπ1 : (1 : ℝ) ≤ 2 * π := by linarith [Real.two_le_pi]
  set r' := min δ (min (ρ / 2) (ρ * r / 4)) with hr'def
  have hr' : 0 < r' := lt_min hδ (lt_min (by linarith) (by have := h.height_pos; positivity))
  set τ : ℝ → ℝ := fun t => Real.arcsin (t / ρ) with hτ
  have hfrac : ∀ t ∈ Ioo (-r') r', |t / ρ| < min (1 / 2) (r / 4) := fun t ht => by
    have h0 : |t| < r' := abs_lt.2 ⟨ht.1, ht.2⟩
    rw [abs_div, abs_of_pos hρ, div_lt_iff₀ hρ]
    have h1 : r' ≤ ρ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : r' ≤ ρ * r / 4 := (min_le_right _ _).trans (min_le_right _ _)
    rw [min_mul_of_nonneg _ _ hρ.le, lt_min_iff]
    exact ⟨by linarith, by nlinarith⟩
  have hsin : ∀ t ∈ Ioo (-r') r', ρ * Real.sin (τ t) = t := fun t ht => by
    have := abs_lt.1 ((hfrac t ht).trans_le (min_le_left _ _))
    rw [hτ, Real.sin_arcsin (by linarith) (by linarith), mul_div_cancel₀ _ hρ.ne']
  have hτd : ∀ t ∈ Ioo (-r') r', HasDerivAt τ (1 / √(1 - (t / ρ) ^ 2) * (1 / ρ)) t ∧
      |1 / √(1 - (t / ρ) ^ 2) * (1 / ρ)| ≤ 2 / ρ ∧ τ t ∈ Ioo (-r) r := fun t ht => by
    have hf := hfrac t ht
    have h1 := abs_lt.1 (hf.trans_le (min_le_left _ _))
    refine ⟨(Real.hasDerivAt_arcsin (by linarith) (by linarith)).comp t
      ((hasDerivAt_id t).div_const ρ), ?_, ?_⟩
    · have hsq : 1 / 2 ≤ √(1 - (t / ρ) ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / ρ), abs_div, abs_one,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      calc 1 / √(1 - (t / ρ) ^ 2) * (1 / ρ) ≤ 2 * (1 / ρ) :=
            mul_le_mul_of_nonneg_right ((div_le_iff₀ (by linarith)).2 (by linarith))
              (by positivity)
        _ = 2 / ρ := by ring
    · have hr4 := abs_lt.1 (hf.trans_le (min_le_right _ _))
      have hr1 : r ≤ 1 := hr.trans (min_le_right _ _)
      have hsr : r / 4 < Real.sin r := by
        refine lt_trans ?_ (Real.mul_lt_sin h.height_pos (by linarith [Real.pi_gt_three]))
        rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by norm_num) Real.pi_pos]
        nlinarith [h.height_pos, Real.pi_le_four]
      have hlo : -(π / 2) ≤ -r ∧ r ≤ π / 2 := ⟨by linarith [Real.two_le_pi],
        by linarith [Real.two_le_pi]⟩
      simp only [hτ, mem_Ioo]
      refine ⟨?_, ?_⟩
      · rw [Real.lt_arcsin_iff_sin_lt ⟨hlo.1, by linarith [h.height_pos]⟩
          ⟨by linarith, by linarith⟩, Real.sin_neg]
        linarith
      · rw [Real.arcsin_lt_iff_lt_sin ⟨by linarith, by linarith⟩
          ⟨by linarith [h.height_pos], hlo.2⟩]
        linarith
  refine ⟨fun t => σ₀ (τ t) / (2 * π), η / (2 * π), r', Ls * (2 / ρ) / (2 * π),
    (div_le_self h.width_pos.le hπ1).trans (hη.trans (min_le_left _ _)), min_le_left _ _, ?_⟩
  have hσd : ∀ t ∈ Ioo (-r') r', HasDerivAt (fun t => σ₀ (τ t) / (2 * π))
      (deriv σ₀ (τ t) * (1 / √(1 - (t / ρ) ^ 2) * (1 / ρ)) / (2 * π)) t := fun t ht =>
    ((h.differentiableAt _ (hτd t ht).2.2).hasDerivAt.comp t (hτd t ht).1).div_const _
  exact
    { width_pos := div_pos h.width_pos Real.two_pi_pos
      height_pos := hr'
      zero := by simp [hτ, h.zero, hs]
      near := fun t ht => by
        have e := h.near _ (hτd t ht).2.2
        show |σ₀ (τ t) / (2 * π) - s₀| < η / (2 * π)
        rw [show σ₀ (τ t) / (2 * π) - s₀ = (σ₀ (τ t) - s₀ * (2 * π)) / (2 * π) by field_simp,
          abs_div, abs_of_pos Real.two_pi_pos, div_lt_div_iff_of_pos_right Real.two_pi_pos]
        exact e
      differentiableAt := fun t ht => (hσd t ht).differentiableAt
      deriv_le := fun t ht => by
        rw [(hσd t ht).deriv, abs_div, abs_of_pos Real.two_pi_pos, abs_mul,
          div_le_div_iff_of_pos_right Real.two_pi_pos]
        exact mul_le_mul (h.deriv_le _ (hτd t ht).2.2) (hτd t ht).2.1 (abs_nonneg _)
          ((abs_nonneg _).trans (h.deriv_le _ (hτd t ht).2.2))
      deriv_continuousOn := by
        have hτc : ContinuousOn τ (Ioo (-r') r') :=
          (Real.continuous_arcsin.comp (continuous_id.div_const ρ)).continuousOn
        refine (((h.deriv_continuousOn.comp hτc fun t ht => (hτd t ht).2.2).mul
          ((continuousOn_const.div (f := fun _ => (1 : ℝ))
            (g := fun t => √(1 - (t / ρ) ^ 2)) (Real.continuous_sqrt.comp (by fun_prop)).continuousOn
            fun t ht => (Real.sqrt_pos.2 ?_).ne').mul continuousOn_const)).div_const _).congr
          fun t ht => (hσd t ht).deriv
        have h1 := abs_lt.1 ((hfrac t ht).trans_le (min_le_left _ _))
        nlinarith
      mem := fun t ht => by
        have e := h.mem _ (hτd t ht).2.2
        simp only [hG₀, hsin t ht] at e
        exact e
      only := fun p hp hp' hp'' => by
        have ht : p.2 ∈ Ioo (-r') r' := abs_lt.1 hp'
        have e := h.only (p.1 * (2 * π), τ p.2) ?_ (abs_lt.2 (hτd _ ht).2.2) ?_
        · simp only at e
          rw [← e, mul_div_cancel_right₀ _ h2π]
        · show |p.1 * (2 * π) - s₀ * (2 * π)| < η
          rw [← sub_mul, abs_mul, abs_of_pos Real.two_pi_pos]
          exact (lt_div_iff₀ Real.two_pi_pos).1 hp
        · simp only [hG₀, hsin _ ht, mul_div_cancel_right₀ _ h2π]
          exact hp''
      velocity := fun t ht u hu => by
        have hτ' := hτd t ht
        obtain ⟨q, μ, hμ, hq, hq0, hqe⟩ := h.velocity _ hτ'.2.2 u
          (by simp only [hG₀, hsin t ht]; exact hu)
        set c := Real.cos (τ t) with hc
        have hc0 : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by
            linarith [hτ'.2.2.1, hr.trans (min_le_right δ 1), Real.two_le_pi], by
            linarith [hτ'.2.2.2, hr.trans (min_le_right δ 1), Real.two_le_pi]⟩
        have hcd : c * (1 / √(1 - (t / ρ) ^ 2)) = 1 := by
          rw [hc, hτ, Real.cos_arcsin, mul_one_div, div_self]
          have h1 := abs_lt.1 ((hfrac t ht).trans_le (min_le_left _ _))
          exact (Real.sqrt_pos.2 (by nlinarith)).ne'
        refine ⟨fun φ => ((q φ).1 / (2 * π), ρ * Real.sin (q φ).2), μ * (ρ * c),
          mul_ne_zero hμ (mul_ne_zero hρ.ne' hc0.ne'), ?_, ?_, ?_⟩
        · have h1 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hq).div_const
            (2 * π)
          have h2 := (((Real.hasDerivAt_sin (q 0).2).comp 0
            ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hq)).const_mul ρ)
          refine (h1.prodMk h2).congr_deriv (Prod.ext ?_ ?_)
          · simp only [ContinuousLinearMap.coe_fst', (hσd t ht).deriv]
            rw [show μ * (ρ * c) * (deriv σ₀ (τ t) * (1 / √(1 - (t / ρ) ^ 2) * (1 / ρ)) / (2 * π)) =
              μ * deriv σ₀ (τ t) / (2 * π) * (c * (1 / √(1 - (t / ρ) ^ 2))) * (ρ * (1 / ρ)) by ring,
              hcd, mul_one_div_cancel hρ.ne', mul_one, mul_one]
          · simp [hq0, hc]
            ring
        · simp [hq0, hsin t ht]
        · exact hqe }

end FloerAnalysis.Surgery

/-
One move of an arc inside a chart.
-/
import Canon.Lemmas.DiscEmbedding.Grope.GraphIsotopy.Perturbation
import Canon.Lemmas.HandleCalculus.Proofs.Isotopy.Extension
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Sweep.Stable
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Geometry.Manifold.SmoothApprox

/-!
# Moving a piece of an arc inside a chart

An arc of a manifold of dimension at least four whose piece over `[a, b]` lies in a convex part of
a chart is moved by an ambient isotopy, fixed on the rest of the arc and on given curves, until
the piece is as close as wished to any given path in that part with the same ends: the straight
homotopy, pushed generically, is a family of embedded arcs, and isotopy extension follows it.

## Main definitions

* `DiscEmbedding.IsGoodArc W L γ`: an embedded arc with interior in `W` off `L`.

## Main results

* `DiscEmbedding.exists_move`: the move.
-/

open Set Function Filter Metric Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-- An arc: regular on the open interval, which it carries one to one into `W` off `L` and apart
from the two ends. The ends may coincide. -/
structure IsGoodArc (W L : Set M) (γ : ℝ → M) : Prop where
  /-- The arc is smooth. -/
  contMDiff : ContMDiff 𝓘(ℝ) 𝓘(ℝ, E) ∞ γ
  /-- It is regular inside. -/
  injective_mfderiv : ∀ s ∈ Ioo (0 : ℝ) 1, Injective (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) γ s)
  /-- No inner point is met again. -/
  eq_of_mem : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, γ s = γ s' → s = s'
  /-- The inner points lie in `W` off `L`. -/
  mapsTo : MapsTo γ (Ioo (0 : ℝ) 1) (W \ L)

variable {W L : Set M} {γ : ℝ → M}

/-- An isotopy inside `W` off `L` carries arcs to arcs. -/
theorem IsGoodArc.comp (hγ : IsGoodArc (E := E) W L γ) {h : M → M}
    (hh : Canon.IsIsotopicToIdIn 𝓘(ℝ, E) (W \ L) h) : IsGoodArc (E := E) W L (h ∘ γ) := by
  obtain ⟨φ, rfl⟩ := hh.exists_diffeomorph
  refine ⟨φ.contMDiff.comp hγ.contMDiff, fun s hs => ?_,
    fun s hs s' hs' e => hγ.eq_of_mem s hs s' hs' (φ.injective e), hh.mapsTo.comp hγ.mapsTo⟩
  rw [mfderiv_comp s (φ.contMDiff.mdifferentiableAt (by simp))
    (hγ.contMDiff.mdifferentiableAt (by simp))]
  exact ((φ.mfderivToContinuousLinearEquiv (by simp) _).injective).comp
    (hγ.injective_mfderiv s hs)

variable [IsManifold 𝓘(ℝ, E) ∞ M] [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]

/-- **One move.**  In dimension at least four, a piece of a good arc in a convex part of a chart is
carried arbitrarily close to a given path there with the same ends, by an isotopy supported in `W`
off the given curves which fixes the rest of the arc. -/
theorem exists_move (hdim : 3 < finrank ℝ E) (hW : IsOpen W) {κ : Type*} [Finite κ]
    {c : κ → ℝ → M} (hc : ∀ j, ContMDiff 𝓘(ℝ) 𝓘(ℝ, E) ∞ (c j))
    (hγ : IsGoodArc (E := E) W (⋃ j, c j '' Icc 0 1) γ) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hb : b < 1) (z : M) {V : Set E} (hV : IsOpen V) (hVc : Convex ℝ V)
    (hVt : V ⊆ (extChartAt 𝓘(ℝ, E) z).target)
    (hVW : MapsTo (extChartAt 𝓘(ℝ, E) z).symm V W)
    (hγV : ∀ s ∈ Icc a b, γ s ∈ (extChartAt 𝓘(ℝ, E) z).source ∧
      extChartAt 𝓘(ℝ, E) z (γ s) ∈ V)
    {g : ℝ → E} (hg : Continuous g) (hgV : ∀ s ∈ Icc a b, g s ∈ V)
    (hga : g a = extChartAt 𝓘(ℝ, E) z (γ a)) (hgb : g b = extChartAt 𝓘(ℝ, E) z (γ b))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ h, Canon.IsIsotopicToIdIn 𝓘(ℝ, E) (W \ ⋃ j, c j '' Icc 0 1) h ∧
      (∀ s ∈ Icc (0 : ℝ) 1, s ∉ Ioo a b → h (γ s) = γ s) ∧
      ∀ s ∈ Icc a b, h (γ s) ∈ (extChartAt 𝓘(ℝ, E) z).source ∧
        dist (extChartAt 𝓘(ℝ, E) z (h (γ s))) (g s) < ε := by
  classical
  set φ := extChartAt 𝓘(ℝ, E) z with hφ
  set L : Set M := ⋃ j, c j '' Icc 0 1 with hL
  have hsrc : IsOpen φ.source := isOpen_extChartAt_source z
  have hI : Icc a b ⊆ Ioo 0 1 := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  -- the piece of the arc as a curve of the whole line
  obtain ⟨δ, hδ, hδO⟩ : ∃ δ > 0, Icc (a - δ) (b + δ) ⊆ γ ⁻¹' φ.source := by
    obtain ⟨δ, hδ, hsub⟩ := isCompact_Icc.exists_cthickening_subset_open
      (hsrc.preimage hγ.contMDiff.continuous) fun s hs => (hγV s hs).1
    refine ⟨δ, hδ, fun s hs => hsub (Metric.mem_cthickening_of_dist_le s (max a (min s b)) δ _
      ⟨le_max_left _ _, max_le hab.le (min_le_right _ _)⟩ ?_)⟩
    rw [Real.dist_eq, abs_le]
    rcases le_total s a with h | h <;> rcases le_total s b with h' | h' <;>
      simp [max_def, min_def] <;> (repeat' split_ifs) <;> constructor <;> linarith [hs.1, hs.2]
  let lam : ContDiffBump ((a + b) / 2 : ℝ) :=
    ⟨(b - a) / 2 + δ / 3, (b - a) / 2 + 2 * δ / 3, by linarith, by linarith⟩
  set f : ℝ → E := fun s => lam s • φ (γ s) with hf
  have hfs : ContDiff ℝ ∞ f := contDiff_iff_contDiffAt.2 fun s => by
    by_cases hs : γ s ∈ φ.source
    · refine lam.contDiff.contDiffAt.smul (ContMDiffAt.contDiffAt ?_)
      exact (contMDiffAt_extChartAt' (by simpa [hφ, extChartAt_source] using hs)).comp s
        (hγ.contMDiff s)
    · refine (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
      have hs' : s ∉ closedBall ((a + b) / 2) ((b - a) / 2 + 2 * δ / 3) := fun h => by
        rw [mem_closedBall, Real.dist_eq, abs_le] at h
        exact hs (hδO ⟨by linarith [h.1], by linarith [h.2]⟩)
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hs'] with u hu
      show lam u • φ (γ u) = 0
      rw [lam.zero_of_le_dist (le_of_lt (not_le.1 fun h => hu (mem_closedBall.2 h))), zero_smul]
  have hfγ : ∀ s ∈ Icc a b, f =ᶠ[𝓝 s] fun u => φ (γ u) := fun s hs => by
    filter_upwards [Icc_mem_nhds (show a - δ / 3 < s by linarith [hs.1])
      (show s < b + δ / 3 by linarith [hs.2])] with u hu
    show lam u • φ (γ u) = _
    rw [lam.one_of_mem_closedBall, one_smul]
    rw [mem_closedBall, Real.dist_eq, abs_le]
    exact ⟨by show -((b - a) / 2 + δ / 3) ≤ _; linarith [hu.1],
      by show _ ≤ (b - a) / 2 + δ / 3; linarith [hu.2]⟩
  have hfeq : ∀ s ∈ Icc a b, f s = φ (γ s) := fun s hs => (hfγ s hs).eq_of_nhds
  have hfV : ∀ s ∈ Icc a b, f s ∈ V := fun s hs => hfeq s hs ▸ (hγV s hs).2
  have hreg : ∀ s ∈ Icc a b, deriv f s ≠ 0 := fun s hs => by
    rw [(hfγ s hs).deriv_eq]
    exact (HandleCalculus.Wall.injective_mfderiv_iff_deriv_ne_zero
      (hγ.contMDiff.mdifferentiableAt (by simp)) (hγV s hs).1).1 (hγ.injective_mfderiv s (hI hs))
  -- margins where the path is near the piece
  obtain ⟨η, hη, hηab, hnear⟩ : ∃ η > 0, η ≤ (b - a) / 4 ∧ ∀ s ∈ Icc a b,
      (s ≤ a + η ∨ b - η ≤ s) → dist (f s) (g s) < ε / 4 := by
    have hk : Continuous fun s => dist (f s) (g s) := hfs.continuous.dist hg
    obtain ⟨r₁, hr₁, hb₁⟩ := Metric.mem_nhds_iff.1 ((isOpen_gt' (ε / 4)).preimage hk |>.mem_nhds
      (show dist (f a) (g a) < ε / 4 by rw [hfeq a (left_mem_Icc.2 hab.le), hga, dist_self]; linarith))
    obtain ⟨r₂, hr₂, hb₂⟩ := Metric.mem_nhds_iff.1 ((isOpen_gt' (ε / 4)).preimage hk |>.mem_nhds
      (show dist (f b) (g b) < ε / 4 by rw [hfeq b (right_mem_Icc.2 hab.le), hgb, dist_self]; linarith))
    refine ⟨min (min r₁ r₂ / 2) ((b - a) / 4), lt_min (half_pos (lt_min hr₁ hr₂)) (by linarith),
      min_le_right _ _, fun s hs hor => ?_⟩
    have hle : min (min r₁ r₂ / 2) ((b - a) / 4) ≤ min r₁ r₂ / 2 := min_le_left _ _
    have h₁ := min_le_left r₁ r₂
    have h₂ := min_le_right r₁ r₂
    rcases hor with h | h
    · exact hb₁ (by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1])
    · exact hb₂ (by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hs.2])
  set c₁ := a + η / 4 with hc₁
  set d₁ := b - η / 4 with hd₁
  have hcd : c₁ < d₁ := by linarith
  have hcdI : Icc c₁ d₁ ⊆ Ioo a b := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  let θ : ContDiffBump ((a + b) / 2 : ℝ) :=
    ⟨(b - a) / 2 - η, (b - a) / 2 - η / 2, by linarith, by linarith⟩
  have hθ0 : ∀ s, (s ≤ a + η / 2 ∨ b - η / 2 ≤ s) → θ s = 0 := fun s hs => θ.zero_of_le_dist (by
    rw [Real.dist_eq, le_abs]
    show (b - a) / 2 - η / 2 ≤ _ ∨ (b - a) / 2 - η / 2 ≤ _
    rcases hs with hs | hs
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith))
  have hθ1 : ∀ s, a + η ≤ s → s ≤ b - η → θ s = 1 := fun s h h' => θ.one_of_mem_closedBall (by
    rw [mem_closedBall, Real.dist_eq, abs_le]
    exact ⟨by show -((b - a) / 2 - η) ≤ _; linarith, by show _ ≤ (b - a) / 2 - η; linarith⟩)
  set μ : ℝ → ℝ := fun s => expNegInvGlue ((s - c₁) * (d₁ - s))
  have hμs : ContDiff ℝ ∞ μ :=
    expNegInvGlue.contDiff.comp ((contDiff_id.sub contDiff_const).mul (contDiff_const.sub contDiff_id))
  have hμne : ∀ s, μ s ≠ 0 ↔ s ∈ Ioo c₁ d₁ := fun s => by
    rw [Ne, expNegInvGlue.zero_iff_nonpos, not_le, mem_Ioo]
    constructor
    · intro h
      rcases mul_pos_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨by linarith, by linarith⟩
      · linarith
    · exact fun h => mul_pos (by linarith [h.1]) (by linarith [h.2])
  have hμ0 : ∀ {s}, s ∉ Ioo c₁ d₁ → μ s = 0 := fun {s} hs => by
    by_contra h
    exact hs ((hμne s).1 h)
  have hμle : ∀ s, |μ s| ≤ 1 := fun s => by
    rw [abs_of_nonneg (expNegInvGlue.nonneg _)]
    rcases le_or_gt ((s - c₁) * (d₁ - s)) 0 with h | h
    · exact (expNegInvGlue.zero_of_nonpos h).trans_le zero_le_one
    · show expNegInvGlue _ ≤ 1
      rw [expNegInvGlue, if_neg (not_le.2 h), Real.exp_le_one_iff]
      exact neg_nonpos.2 (inv_nonneg.2 h.le)
  -- a smooth target
  obtain ⟨r₀, hr₀, hr₀V⟩ := (isCompact_Icc.image hg).exists_cthickening_subset_open hV
    (by rintro _ ⟨s, hs, rfl⟩; exact hgV s hs)
  obtain ⟨g', hg's, hg'g, -⟩ := hg.exists_contDiff_approx (⊤ : ℕ∞) (ε := fun _ => min r₀ (ε / 4))
    continuous_const fun _ => lt_min hr₀ (by linarith)
  set β₀ : ℝ → E := fun s => f s + θ s • (g' s - f s) with hβ₀
  have hβ₀s : ContDiff ℝ ∞ β₀ := hfs.add (θ.contDiff.smul (hg's.sub hfs))
  have hβ₀f : ∀ s, (s ≤ a + η / 2 ∨ b - η / 2 ≤ s) → β₀ s = f s := fun s hs => by
    simp [hβ₀, hθ0 s hs]
  have hcomb : ∀ s, β₀ s = (1 - θ s) • f s + θ s • g' s := fun s => by
    simp only [hβ₀, smul_sub, sub_smul, one_smul]; abel
  have hg'V : ∀ s ∈ Icc a b, g' s ∈ V := fun s hs => hr₀V (Metric.mem_cthickening_of_dist_le _ _ _ _
    (mem_image_of_mem g hs) ((hg'g s).le.trans (min_le_left _ _)))
  have hβ₀V : ∀ s ∈ Icc a b, β₀ s ∈ V := fun s hs => by
    rw [hcomb]
    exact hVc (hfV s hs) (hg'V s hs) (sub_nonneg.2 θ.le_one) θ.nonneg (sub_add_cancel _ _)
  have hβ₀g : ∀ s ∈ Icc a b, dist (β₀ s) (g s) ≤ ε / 2 := fun s hs => by
    have h1 : dist (g' s) (g s) ≤ ε / 4 := (hg'g s).le.trans (min_le_right _ _)
    have h2 : (1 - θ s) * dist (f s) (g s) ≤ ε / 4 := by
      by_cases hm : s ≤ a + η ∨ b - η ≤ s
      · exact (mul_le_of_le_one_left dist_nonneg (sub_le_self _ θ.nonneg)).trans (hnear s hs hm).le
      · rw [not_or, not_le, not_le] at hm
        rw [hθ1 s hm.1.le hm.2.le, sub_self, zero_mul]
        linarith
    rw [dist_eq_norm, show β₀ s - g s = (1 - θ s) • (f s - g s) + θ s • (g' s - g s) by
      rw [hcomb]; module]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 θ.le_one),
      Real.norm_of_nonneg θ.nonneg, ← dist_eq_norm, ← dist_eq_norm]
    linarith [mul_le_of_le_one_left (dist_nonneg (x := g' s) (y := g s)) (θ.le_one (x := s))]
  -- the curves to be missed
  let u : Option κ → ℝ → E := fun o => o.elim (fun s => φ (γ s)) fun j s => φ (c j s)
  let O : Option κ → Set ℝ := fun o =>
    o.elim (γ ⁻¹' φ.source ∩ (Icc c₁ d₁)ᶜ) fun j => c j ⁻¹' φ.source
  have hO : ∀ o, IsOpen (O o) := by
    rintro (_ | j)
    · exact (hsrc.preimage hγ.contMDiff.continuous).inter isClosed_Icc.isOpen_compl
    · exact hsrc.preimage (hc j).continuous
  have hu : ∀ o, DifferentiableOn ℝ (u o) (O o) := by
    rintro (_ | j) s hs
    · exact (((contMDiffAt_extChartAt' (n := ∞) (by simpa [hφ, extChartAt_source] using hs.1)).comp s
        (hγ.contMDiff s)).contDiffAt.differentiableAt (by simp)).differentiableWithinAt
    · exact (((contMDiffAt_extChartAt' (n := ∞) (by simpa [hφ, O, extChartAt_source] using hs)).comp
        s (hc j s)).contDiffAt.differentiableAt (by simp)).differentiableWithinAt
  have hsmall : ∀ v : E × E, ∀ t : ℝ, |t| ≤ 1 → ∀ s ∈ Icc a b,
      ‖(t * μ s) • (v.1 + s • v.2)‖ ≤ 2 * ‖v‖ := fun v t ht s hs => by
    have hs1 : |s| ≤ 1 := abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have h1 : ‖v.1 + s • v.2‖ ≤ 2 * ‖v‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs]
      linarith [norm_fst_le v, norm_snd_le v,
        mul_le_of_le_one_left (norm_nonneg v.2) hs1]
    rw [norm_smul, Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (mul_le_one₀ ht (abs_nonneg _) (hμle s))).trans h1
  -- the end of the move
  obtain ⟨r₁, hr₁, hr₁V⟩ := (isCompact_Icc.image hβ₀s.continuous).exists_cthickening_subset_open hV
    (by rintro _ ⟨s, hs, rfl⟩; exact hβ₀V s hs)
  obtain ⟨v₁, hv₁, hi₁, hd₁', ho₁⟩ := exists_pushArcs hdim (h := fun _ => β₀) (ρ := fun _ => 1)
    (μ := μ) (hβ₀s.comp contDiff_snd) contDiff_const hμs u O hO hu
    (show 0 < min r₁ (ε / 4) / 2 by positivity)
  set β : ℝ → E := pushArcs (fun _ => β₀) (fun _ => 1) μ v₁ 0 with hβ
  have hβs : ContDiff ℝ ∞ β := hβ₀s.add
    ((contDiff_const.mul hμs).smul (contDiff_const.add (contDiff_id.smul contDiff_const)))
  have hββ₀ : ∀ s ∈ Icc a b, dist (β s) (β₀ s) ≤ min r₁ (ε / 4) := fun s hs => by
    rw [dist_eq_norm, hβ, pushArcs, add_sub_cancel_left]
    linarith [hsmall v₁ 1 (by simp) s hs]
  have hβV : ∀ s ∈ Icc a b, β s ∈ V := fun s hs => hr₁V (Metric.mem_cthickening_of_dist_le _ _ _ _
    (mem_image_of_mem β₀ hs) ((hββ₀ s hs).trans (min_le_left _ _)))
  -- the family
  set T := Real.smoothTransition
  set h₀ : ℝ → ℝ → E := fun t s => f s + T t • (β s - f s) with hh₀
  have hh₀s : ContDiff ℝ ∞ fun p : ℝ × ℝ => h₀ p.1 p.2 :=
    (hfs.comp contDiff_snd).add ((Real.smoothTransition.contDiff.comp contDiff_fst).smul
      ((hβs.comp contDiff_snd).sub (hfs.comp contDiff_snd)))
  set ρ : ℝ → ℝ := fun t => expNegInvGlue (t * (1 - t))
  have hρs : ContDiff ℝ ∞ ρ :=
    expNegInvGlue.contDiff.comp (contDiff_id.mul (contDiff_const.sub contDiff_id))
  have hρle : ∀ t, |ρ t| ≤ 1 := fun t => by
    rw [abs_of_nonneg (expNegInvGlue.nonneg _)]
    rcases le_or_gt (t * (1 - t)) 0 with h | h
    · exact (expNegInvGlue.zero_of_nonpos h).trans_le zero_le_one
    · show expNegInvGlue _ ≤ 1
      rw [expNegInvGlue, if_neg (not_le.2 h), Real.exp_le_one_iff]
      exact neg_nonpos.2 (inv_nonneg.2 h.le)
  have hh₀V : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc a b, h₀ p.1 p.2 ∈ V := fun p hp => by
    rw [show h₀ p.1 p.2 = (1 - T p.1) • f p.2 + T p.1 • β p.2 by simp only [hh₀]; module]
    exact hVc (hfV _ hp.2) (hβV _ hp.2) (sub_nonneg.2 (Real.smoothTransition.le_one _))
      (Real.smoothTransition.nonneg _) (sub_add_cancel _ _)
  obtain ⟨r₂, hr₂, hr₂V⟩ := ((isCompact_Icc.prod isCompact_Icc).image
    hh₀s.continuous).exists_cthickening_subset_open hV
      (by rintro _ ⟨p, hp, rfl⟩; exact hh₀V p hp)
  obtain ⟨v₂, hv₂, hi₂, hd₂, ho₂⟩ :=
    exists_pushArcs hdim hh₀s hρs hμs u O hO hu (half_pos hr₂)
  set P : ℝ → ℝ → E := pushArcs h₀ ρ μ v₂ with hP
  have hPs : ContDiff ℝ ∞ fun p : ℝ × ℝ => P p.1 p.2 := hh₀s.add
    (((hρs.comp contDiff_fst).mul (hμs.comp contDiff_snd)).smul
      (contDiff_const.add (contDiff_snd.smul contDiff_const)))
  have hPV : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc a b, P t s ∈ V := fun t ht s hs =>
    hr₂V (Metric.mem_cthickening_of_dist_le _ _ _ _
      (mem_image_of_mem (fun p : ℝ × ℝ => h₀ p.1 p.2) (mk_mem_prod ht hs)) (by
        rw [dist_eq_norm, hP, pushArcs, add_sub_cancel_left]
        linarith [hsmall v₂ _ (hρle t) s hs]))
  have hβf : ∀ s, s ∉ Ioo c₁ d₁ → (s ≤ a + η / 2 ∨ b - η / 2 ≤ s) ∧ β s = f s := fun s hs => by
    have hor : s ≤ a + η / 2 ∨ b - η / 2 ≤ s := by
      rw [mem_Ioo, not_and_or, not_lt, not_lt] at hs
      exact hs.imp (fun h => by linarith) fun h => by linarith
    exact ⟨hor, (pushArcs_of_eq_zero (Or.inr (hμ0 hs))).trans (hβ₀f s hor)⟩
  have hPf : ∀ t, ∀ s, s ∉ Ioo c₁ d₁ → P t s = f s := fun t s hs => by
    rw [hP, pushArcs_of_eq_zero (Or.inr (hμ0 hs))]
    simp [hh₀, (hβf s hs).2]
  have hP0 : ∀ s, P 0 s = f s := fun s => by
    rw [hP, pushArcs_of_eq_zero (Or.inl (show ρ _ = 0 from expNegInvGlue.zero_of_nonpos (by simp)))]
    simp [hh₀, T]
  have hP1 : ∀ s, P 1 s = β s := fun s => by
    rw [hP, pushArcs_of_eq_zero (Or.inl (show ρ _ = 0 from expNegInvGlue.zero_of_nonpos (by simp)))]
    simp [hh₀, T]
  -- what the pushes give along the moving interval
  have hgood : ∀ t ∈ Ioc (0 : ℝ) 1,
      (∀ s ∈ Ioo c₁ d₁, ∀ s', P t s = P t s' → s = s') ∧
      (∀ s ∈ Ioo c₁ d₁, deriv (P t) s ≠ 0) ∧
      ∀ s ∈ Ioo c₁ d₁, ∀ o, ∀ r ∈ O o, P t s ≠ u o r := fun t ht => by
    rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · rw [show P 1 = β from funext hP1]
      exact ⟨fun s hs s' => hi₁ 0 s s' one_ne_zero ((hμne s).2 hs),
        fun s hs => hd₁' 0 s one_ne_zero ((hμne s).2 hs),
        fun s hs o r hr => ho₁ 0 s one_ne_zero ((hμne s).2 hs) o r hr⟩
    · have hρ : ρ t ≠ 0 := by
        rw [Ne, expNegInvGlue.zero_iff_nonpos, not_le]
        exact mul_pos ht.1 (by linarith)
      exact ⟨fun s hs s' => hi₂ t s s' hρ ((hμne s).2 hs),
        fun s hs => hd₂ t s hρ ((hμne s).2 hs),
        fun s hs o r hr => ho₂ t s hρ ((hμne s).2 hs) o r hr⟩
  have hPend : ∀ t, ∀ s ∈ Icc c₁ d₁, s ∉ Ioo c₁ d₁ → deriv (P t) s ≠ 0 := fun t s hs hs' => by
    have hdμ : deriv μ s = 0 := IsLocalMin.deriv_eq_zero (Eventually.of_forall fun r => by
      rw [hμ0 hs']; exact expNegInvGlue.nonneg _)
    have hβ₀d : deriv β₀ s = deriv f s := by
      refine EventuallyEq.deriv_eq ?_
      rw [mem_Ioo, not_and_or, not_lt, not_lt] at hs'
      rcases hs' with h | h
      · filter_upwards [Iio_mem_nhds (show s < a + η / 2 by linarith)] with r hr
        exact hβ₀f r (Or.inl hr.le)
      · filter_upwards [Ioi_mem_nhds (show b - η / 2 < s by linarith)] with r hr
        exact hβ₀f r (Or.inr hr.le)
    have hβd : deriv β s = deriv f s := by
      rw [hβ, (hasDerivAt_pushArcs v₁ ((hβ₀s.differentiable (by simp)) s)
        ((hμs.differentiable (by simp)) s)).deriv, hdμ, hμ0 hs', hβ₀d]
      simp
    have hh₀d : deriv (h₀ t) s = deriv f s := by
      refine (((hfs.differentiable (by simp) s).hasDerivAt.add
        ((((hβs.differentiable (by simp)) s).hasDerivAt.sub
          (hfs.differentiable (by simp) s).hasDerivAt).const_smul (T t))).congr_deriv ?_).deriv
      rw [hβd]; simp
    rw [hP, (hasDerivAt_pushArcs v₂ (((hh₀s.comp (contDiff_prodMk_right t)).differentiable
      (by simp)) s) ((hμs.differentiable (by simp)) s)).deriv, hdμ, hμ0 hs', hh₀d]
    simpa using hreg s (Ioo_subset_Icc_self (hcdI hs))
  -- the family of arcs
  let G : ℝ × ℝ → M := fun p => if p.2 ∈ Ioo a b then φ.symm (P p.1 p.2) else γ p.2
  have hGout : ∀ t, ∀ s, s ∉ Ioo c₁ d₁ → G (t, s) = γ s := fun t s hs => by
    by_cases hs' : s ∈ Ioo a b
    · simp only [G, hs', if_true, hPf t s hs, hfeq s (Ioo_subset_Icc_self hs')]
      exact φ.left_inv (hγV s (Ioo_subset_Icc_self hs')).1
    · simp only [G, hs', if_false]
  have hGin : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc a b, G (t, s) ∈ φ.source ∧ φ (G (t, s)) = P t s :=
    fun t ht s hs => by
    by_cases hs' : s ∈ Ioo a b
    · simp only [G, hs', if_true]
      exact ⟨φ.map_target (hVt (hPV t ht s hs)), φ.right_inv (hVt (hPV t ht s hs))⟩
    · have : s ∉ Ioo c₁ d₁ := fun h => hs' (hcdI (Ioo_subset_Icc_self h))
      rw [hGout t s this, hPf t s this, hfeq s hs]
      exact ⟨(hγV s hs).1, rfl⟩
  have hG : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ, E) ∞ G (Icc (0 : ℝ) 1 ×ˢ univ) := by
    rintro ⟨t, s⟩ ⟨ht, -⟩
    by_cases hs : s ∈ Icc c₁ d₁
    · have hPm : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ, E) ∞ fun p : ℝ × ℝ => P p.1 p.2 :=
        hPs.contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd)
      refine (((contMDiffOn_extChartAt_symm z).contMDiffAt ((isOpen_extChartAt_target z).mem_nhds
        (hVt (hPV t ht s (Ioo_subset_Icc_self (hcdI hs)))))).comp (t, s)
          (hPm (t, s))).congr_of_eventuallyEq ?_ |>.contMDiffWithinAt
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
        (isOpen_Ioo.mem_nhds (hcdI hs))] with p hp
      simp only [G, mem_preimage.1 hp, if_true]
      rfl
    · refine ((hγ.contMDiff.comp contMDiff_snd).contMDiffAt.congr_of_eventuallyEq ?_).contMDiffWithinAt
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
        (isClosed_Icc.isOpen_compl.mem_nhds hs)] with p hp
      exact hGout _ _ fun h => hp (Ioo_subset_Icc_self h)
  have hG0 : ∀ s, G (0, s) = γ s := fun s => by
    by_cases hs : s ∈ Ioo a b
    · simp only [G, hs, if_true, hP0, hfeq s (Ioo_subset_Icc_self hs)]
      exact φ.left_inv (hγV s (Ioo_subset_Icc_self hs)).1
    · simp only [G, hs, if_false]
  -- moving points stay off the rest
  have hsep : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Ioo c₁ d₁,
      (∀ s' ∈ Icc (0 : ℝ) 1, G (t, s) = G (t, s') → s = s') ∧ G (t, s) ∈ W \ L := by
    intro t ht s hs
    have hsI : s ∈ Icc a b := Ioo_subset_Icc_self (hcdI (Ioo_subset_Icc_self hs))
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simp only [hG0]
      exact ⟨hγ.eq_of_mem s (hI hsI), hγ.mapsTo (hI hsI)⟩
    obtain ⟨hi, -, ho⟩ := hgood t ⟨ht0, ht.2⟩
    obtain ⟨hsrc', hval⟩ := hGin t ht s hsI
    refine ⟨fun s' hs' e => ?_, ?_, fun hmem => ?_⟩
    · by_cases hs'' : s' ∈ Icc c₁ d₁
      · refine hi s hs s' ?_
        rw [← hval, e, (hGin t ht s' (Ioo_subset_Icc_self (hcdI hs''))).2]
      · have hout := hGout t s' fun h => hs'' (Ioo_subset_Icc_self h)
        rw [hout] at e
        exact absurd (show P t s = u none s' by rw [← hval, e]; rfl)
          (ho s hs none s' ⟨by rw [mem_preimage, ← e]; exact hsrc', hs''⟩)
    · simp only [G, hcdI (Ioo_subset_Icc_self hs), if_true]
      exact hVW (hPV t ht s hsI)
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hmem
      obtain ⟨r, -, hr⟩ := hj
      exact ho s hs (some j) r (by show c j r ∈ φ.source; rw [hr]; exact hsrc')
        (by rw [← hval, ← hr]; rfl)
  set W' : Set M := (W \ L) \ γ '' (Icc 0 a ∪ Icc b 1) with hW'
  have hW'o : IsOpen W' := (hW.sdiff (isClosed_iUnion_of_finite fun j =>
    (isCompact_Icc.image (hc j).continuous).isClosed)).sdiff
      ((isCompact_Icc.union isCompact_Icc).image hγ.contMDiff.continuous).isClosed
  have hrest : ∀ r ∈ Icc 0 a ∪ Icc b 1, r ∈ Icc (0 : ℝ) 1 ∧ r ∉ Ioo a b := fun r hr => by
    rcases hr with hr | hr
    · exact ⟨⟨hr.1, by linarith [hr.2]⟩, fun h => by linarith [h.1, hr.2]⟩
    · exact ⟨⟨by linarith [hr.1], hr.2⟩, fun h => by linarith [h.2, hr.1]⟩
  have htrack : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc c₁ d₁, G (t, s) ∈ W' := fun t ht s hs => by
    by_cases hs' : s ∈ Ioo c₁ d₁
    · refine ⟨(hsep t ht s hs').2, fun ⟨r, hr, e⟩ => ?_⟩
      have hr' : r ∉ Ioo c₁ d₁ := fun h => (hrest r hr).2 (hcdI (Ioo_subset_Icc_self h))
      exact hr' ((hsep t ht s hs').1 r (hrest r hr).1 (by rw [hGout t r hr', e]) ▸ hs')
    · rw [hGout t s hs']
      refine ⟨hγ.mapsTo (hI (Ioo_subset_Icc_self (hcdI hs))), fun ⟨r, hr, e⟩ => ?_⟩
      exact (hrest r hr).2 (hγ.eq_of_mem s (hI (Ioo_subset_Icc_self (hcdI hs))) r (hrest r hr).1
        e.symm ▸ hcdI hs)
  have hinj : ∀ t ∈ Icc (0 : ℝ) 1, InjOn (fun s => G (t, s)) (Icc a b) := fun t ht s hs s' hs' e => by
    by_cases h : s ∈ Ioo c₁ d₁
    · exact (hsep t ht s h).1 s' (Ioo_subset_Icc_self (hI hs')) e
    by_cases h' : s' ∈ Ioo c₁ d₁
    · exact ((hsep t ht s' h').1 s (Ioo_subset_Icc_self (hI hs)) e.symm).symm
    simp only [hGout t s h, hGout t s' h'] at e
    exact hγ.eq_of_mem s (hI hs) s' (Ioo_subset_Icc_self (hI hs')) e
  have himm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc a b,
      Injective (mfderiv 𝓘(ℝ) 𝓘(ℝ, E) (fun r => G (t, r)) s) := fun t ht s hs => by
    by_cases h : s ∈ Icc c₁ d₁
    swap
    · rw [show mfderiv 𝓘(ℝ) 𝓘(ℝ, E) (fun r => G (t, r)) s = mfderiv 𝓘(ℝ) 𝓘(ℝ, E) γ s from
        EventuallyEq.mfderiv_eq (by
          filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds h] with r hr
          exact hGout t r fun h' => hr (Ioo_subset_Icc_self h'))]
      exact hγ.injective_mfderiv s (hI hs)
    have hd : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, E) (fun r => G (t, r)) s :=
      ((hG.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn
        fun r (_ : r ∈ univ) => ⟨ht, trivial⟩).contMDiffAt univ_mem).mdifferentiableAt (by simp)
    refine (HandleCalculus.Wall.injective_mfderiv_iff_deriv_ne_zero hd (hGin t ht s hs).1).2 ?_
    rw [EventuallyEq.deriv_eq (show (fun r => extChartAt 𝓘(ℝ, E) z (G (t, r))) =ᶠ[𝓝 s] P t by
      filter_upwards [isOpen_Ioo.mem_nhds (hcdI h)] with r hr
      exact (hGin t ht r (Ioo_subset_Icc_self hr)).2)]
    by_cases h' : s ∈ Ioo c₁ d₁
    · rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · rw [show P 0 = f from funext hP0]
        exact hreg s hs
      · exact (hgood t ⟨ht0, ht.2⟩).2.1 s h'
    · exact hPend t s h h'
  obtain ⟨Φ, σ, hΦ, hΦ', hΦ0, ⟨C, hC, hCW, hfix⟩, -, -, hσ1, -, hfollow⟩ :=
    HandleCalculus.Isotopy.exists_isotopy_of_family_of_stationary isOpen_univ hG isCompact_Icc
      (subset_univ _) hinj himm (K₁ := Icc c₁ d₁) isCompact_Icc
      (hcdI.trans Ioo_subset_Icc_self)
      (fun s _ hs t _ => by
        rw [hGout t s fun h => hs (Ioo_subset_Icc_self h),
          hGout 0 s fun h => hs (Ioo_subset_Icc_self h)])
      hW'o htrack
  refine ⟨Φ 1, ⟨Φ, hΦ, hΦ', hΦ0, rfl, C, hC, hCW.trans sdiff_subset, hfix⟩,
    fun s hs hs' => hfix 1 _ fun h => (hCW h).2 ⟨s, ?_, rfl⟩, fun s hs => ?_⟩
  · rw [mem_Ioo, not_and_or, not_lt, not_lt] at hs'
    exact hs'.imp (fun h => ⟨hs.1, h⟩) fun h => ⟨h, hs.2⟩
  · obtain ⟨h1, h2⟩ := hGin 1 (right_mem_Icc.2 zero_le_one) s hs
    rw [← hG0 s, hfollow 1 s hs, hσ1]
    refine ⟨h1, ?_⟩
    rw [h2, hP1]
    linarith [dist_triangle (β s) (β₀ s) (g s), hββ₀ s hs, hβ₀g s hs, min_le_right r₁ (ε / 4)]

end DiscEmbedding

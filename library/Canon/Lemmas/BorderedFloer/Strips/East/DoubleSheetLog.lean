/-
The exact form of a simple curve on a double sheet near the puncture.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.Branched
import Canon.Lemmas.BorderedFloer.Strips.East.SheetLog
import Canon.Lemmas.BorderedFloer.Strips.Ramification.Basic
import Canon.Lemmas.RiemannSurface.SectorLogarithmAnnulus

/-!
# The logarithm on a double sheet near the puncture

A double sheet with coordinate `z` and projection `z + (q - p) - p q / z` that lies in the chart
at the puncture, where the structure is split, and meets east infinity at height `t` only, meets it
at `p` or at `-q` or at both.  The surface projection there is `exp (i θ + doubleLog + G)` with
`G` holomorphic on the annulus and real on the axis: the exponents at `p` and `-q` are those of
the chords, the chord at `p` ends at the angle `θ` and that at `-q` at `θ + π (a - c)`.

## Main results

* `BorderedFloer.Strips.East.IsDoubleSheet.exists_doubleLog`: the normal form.
-/

open scoped Manifold ContDiff Topology Real ComplexConjugate
open Set Filter Metric HeegaardFloer DiscBranchedCover EuclideanHalfSpace SectorPuncture

noncomputable section

namespace BorderedFloer.Strips.East

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {J : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ}

/-- A small half annulus lies among the parameters of a double sheet. -/
theorem annulus_subset_doubleDomain {p q r R : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hR : 2 * r + |q - p| ≤ R) :
    annulus (p * q / r) r ∩ {z | 0 ≤ z.im} ⊆ doubleDomain p q R := fun z hz => by
  have h0 : (0 : ℝ) < p * q / r := div_pos (mul_pos hp hq) hr
  have hz0 : 0 < ‖z‖ := h0.trans hz.1.1
  refine ⟨norm_pos_iff.1 hz0, hz.2, ?_⟩
  rw [mem_ball_zero_iff, doubleCover]
  have h1 : ‖((p * q : ℝ) : ℂ) / z‖ < r := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (mul_pos hp hq).le, div_lt_iff₀ hz0]
    have := (div_lt_iff₀ hr).1 hz.1.1
    linarith
  have h2 := norm_sub_le (z + ((q - p : ℝ) : ℂ)) (((p * q : ℝ) : ℂ) / z)
  have h3 := norm_add_le z ((q - p : ℝ) : ℂ)
  rw [Complex.norm_real, Real.norm_eq_abs] at h3
  linarith [hz.1.2]

/-- The fibres over a small half disc at the line over the α-curves are full. -/
theorem exists_full_halfDisc (h : IsSimpleCurve H J x y ρs Pm Pp E u v) (t : ℝ) {R : ℝ}
    (hR : 0 < R) (hR1 : R ≤ 1) :
    ∃ R₀ > 0, R₀ ≤ R ∧ ∀ ζ ∈ ball (0 : ℂ) R₀ ∩ {ζ : ℂ | 0 ≤ ζ.im},
      {a | a ∉ Pm ∪ Pp ∧ v a = eastPoint t ζ}.ncard = H.genus := by
  obtain ⟨-, hline, hfin⟩ := h.fibre_bounds
  obtain ⟨ε, hε, hεs⟩ := Metric.isOpen_iff.1
    (hfin.isClosed.isOpen_compl.preimage (continuous_eastPoint t)) 0 fun hb =>
      hb.2 (hline _ (Or.inr (by simp)))
  refine ⟨min ε R, lt_min hε hR, min_le_right _ _, fun ζ hζ => ?_⟩
  by_contra hne
  exact hεs (ball_subset_ball (min_le_left _ _) hζ.1) ⟨eastPoint_mem_strip t
    ((mem_ball_zero_iff.1 (ball_subset_ball (min_le_right _ _) hζ.1)).le.trans hR1) hζ.2, hne⟩

/-- On the axis the imaginary part of the double logarithm jumps at `p`, at `-q` and at the
origin. -/
theorem doubleLog_im_ofReal {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (a b c : ℝ) {x : ℝ} :
    (p < x → (doubleLog p q a b c x).im = 0) ∧
      (-q < x → x < 0 → (doubleLog p q a b c x).im = π * (a - c)) := by
  refine ⟨fun h => ?_, fun h1 h2 => ?_⟩
  · simp [doubleLog, upperLog_im_of_pos (z := (x : ℂ) - p) (by simp) (by simpa using h),
      upperLog_im_of_pos (z := (x : ℂ) + q) (by simp) (by simp; linarith),
      upperLog_im_of_pos (z := (x : ℂ)) (by simp) (by simp; linarith)]
  · simp [doubleLog, upperLog_im_of_neg (z := (x : ℂ) - p) (by simp) (by simp; linarith),
      upperLog_im_of_pos (z := (x : ℂ) + q) (by simp) (by simp; linarith),
      upperLog_im_of_neg (z := (x : ℂ)) (by simp) (by simpa using h2)]
    ring

namespace IsDoubleSheet

variable {t R p q : ℝ} {τ : ℂ → X}

/-- A double sheet goes to the boundary exactly over the axis. -/
theorem mem_boundary_iff (hτ : IsDoubleSheet Pm Pp v t R p q τ)
    (h : IsSimpleCurve H J x y ρs Pm Pp E u v) (hR : R ≤ 1) {z : ℂ}
    (hz : z ∈ doubleDomain p q R) : τ z ∈ (𝓡∂ 2).boundary X ↔ z.im = 0 := by
  have := h.source.1
  have := h.source.2
  obtain ⟨hP, hv⟩ := hτ.lifts z hz
  rw [← doubleCover_im_eq_zero_iff hτ.pos.1.le hτ.pos.2.le]
  constructor
  · intro hb
    have hlt : (doubleCover p q z).im < 1 :=
      ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans_lt
        ((mem_ball_zero_iff.1 hz.2.2).trans_le hR)
    rcases h.isStripMap.boundary _ hb hP with h1 | h1 <;>
      rw [hv, eastPoint_re] at h1 <;> linarith
  · intro hi
    by_contra hb
    have := (h.isStripMap.re_mem_Ioo hb).2
    rw [hv, eastPoint_re, hi] at this
    linarith

/-- At a puncture at height `t` on a double sheet the surface projection has a zero of sector
type. -/
theorem isSectorZero (hτ : IsDoubleSheet Pm Pp v t R p q τ)
    (h : IsSimpleCurve H J x y ρs Pm Pp E u v) (hR : R ≤ 1) {V : Set H.Surface}
    (hV : V ∈ 𝓝 H.puncture)
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ a ∈ V, ∀ w : ℂ, (J s a w : ℂ) = Complex.I * w) {s : ℝ}
    (hs : (s : ℂ) ∈ doubleDomain p q R) (hs0 : doubleCover p q s = 0) (hE : τ s ∈ E)
    {c : Fin (4 * k) × Fin (4 * k)} (hc : H.HasChord u (τ s) c) :
    IsSectorZero (fun z => H.endChart (u (τ z))) s (H.angle c.2) (exponent H c) := by
  have hR0 : 0 < R := (norm_nonneg _).trans_lt (mem_ball_zero_iff.1 hs.2.2)
  have hc₀ : c.1 < c.2 := hc.1
  have hκ : 0 < exponent H c :=
    div_pos (sub_pos.2 (H.angle_spec.1 hc₀)) Real.pi_pos
  obtain ⟨R₀, hR₀, hR₀R, hfull⟩ := exists_full_halfDisc h t hR0 hR
  obtain ⟨S, hS, -, hall⟩ := exists_sheets h.toIsCurveData hR₀ (hR₀R.trans hR) hfull
  obtain ⟨hP, hv⟩ := hτ.lifts _ hs
  rw [hs0] at hv
  obtain ⟨i, hi⟩ := hall 0 ⟨mem_ball_self hR₀, le_refl (0 : ℝ)⟩ _ hP hv
  obtain ⟨r, hr, hrR, g, hgd, hgim, hform⟩ :=
    (hS i).exists_log_at h.toIsCurveData hR₀ (hR₀R.trans hR) hV hJ
    (hi.symm ▸ hE) (hi.symm ▸ hc)
  have hF : IsSectorZero (fun ζ => H.endChart (u (S i ζ))) 0 (H.angle c.2) (exponent H c) :=
    isSectorZero_of_log hr hκ.ne' hgd (hgim 0 (mem_ball_self hr) rfl) fun z hz hz0 hne =>
      (hform z ⟨hz, hz0⟩).2 hne
  have hs' : (s : ℂ) ≠ 0 := hs.1
  have hd := hasDerivAt_doubleCover (p := p) (q := q) hs'
  have hder : deriv (doubleCover p q) (s : ℂ) = ((1 + p * q / s ^ 2 : ℝ) : ℂ) := by
    rw [hd.deriv]
    push_cast
    ring
  refine hF.comp (ψ := doubleCover p q)
    ((eventually_ne_nhds hs').mono fun z hz => (hasDerivAt_doubleCover hz).differentiableAt)
    (by simpa using hs0) ?_ (by rw [hder, Complex.ofReal_im]) ?_
  · rw [hder, Complex.ofReal_re]
    exact add_pos_of_pos_of_nonneg one_pos
      (div_nonneg (mul_pos hτ.pos.1 hτ.pos.2).le (sq_nonneg s))
  have hcont : ∀ᶠ z in 𝓝 (s : ℂ), z ≠ 0 ∧ doubleCover p q z ∈ ball (0 : ℂ) R₀ :=
    (eventually_ne_nhds hs').and
      (hd.continuousAt.eventually_mem (hs0.symm ▸ ball_mem_nhds _ hR₀))
  have hiso : ∀ᶠ z in 𝓝[doubleDomain p q R] (s : ℂ), ∀ ζ ∈ ball (0 : ℂ) R₀ ∩ {ζ : ℂ | 0 ≤ ζ.im},
      v (τ z) = eastPoint t ζ → S i ζ = τ z := by
    have := (hS i).isolated 0 ⟨mem_ball_self hR₀, le_refl (0 : ℝ)⟩
    rw [hi] at this
    exact (hτ.continuousOn _ hs).eventually this
  have hnbhd : ∀ᶠ z : ℂ in 𝓝 (s : ℂ), 0 ≤ z.im → z ≠ s →
      doubleCover p q z ≠ 0 := by
    filter_upwards [(eventually_ne_nhds hs').and ((eventually_lt_nhds
      (show ‖(s : ℂ) - s‖ < p + q by simp; linarith [hτ.pos.1, hτ.pos.2]) |>.filter_mono
        ((continuous_id.sub continuous_const).norm.tendsto (s : ℂ))))] with z ⟨hz0, hzs⟩ _ hne he
    simp only [Pi.sub_apply, id_eq] at hzs
    rcases (doubleCover_eq_zero_iff hz0).1 he with rfl | rfl <;>
      rcases (doubleCover_eq_zero_iff hs').1 hs0 with e | e
    · exact hne e.symm
    · rw [e, sub_neg_eq_add, ← Complex.ofReal_add, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [hτ.pos.1, hτ.pos.2])] at hzs
      exact lt_irrefl _ hzs
    · rw [e, show -(q : ℂ) - p = -((p + q : ℝ) : ℂ) by push_cast; ring, norm_neg,
        Complex.norm_real, Real.norm_of_nonneg (by linarith [hτ.pos.1, hτ.pos.2])] at hzs
      exact lt_irrefl _ hzs
    · exact hne e.symm
  filter_upwards [eventually_nhdsWithin_iff.1 hiso, hcont, hnbhd] with z hz ⟨hz0, hzR⟩ hzne him hne
  have hdom : z ∈ doubleDomain p q R := ⟨hz0, him, ball_subset_ball hR₀R hzR⟩
  have him' : (0 : ℝ) ≤ (doubleCover p q z).im := doubleCover_im_nonneg hτ.pos.1.le hτ.pos.2.le him
  refine ⟨him', by simpa using hzne him hne, ?_⟩
  show H.endChart (u (τ z)) = H.endChart (u (S i (doubleCover p q z)))
  rw [hz hdom _ ⟨hzR, him'⟩ (hτ.lifts z hdom).2]

/-- **The normal form on a double sheet.** -/
theorem exists_doubleLog (hτ : IsDoubleSheet Pm Pp v t R p q τ)
    (h : IsSimpleCurve H J x y ρs Pm Pp E u v) (hR : R ≤ 1) {V : Set H.Surface}
    (hV : V ∈ 𝓝 H.puncture)
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ a ∈ V, ∀ w : ℂ, (J s a w : ℂ) = Complex.I * w) {r : ℝ}
    (hpr : p < r) (hqr : q < r) (hrR : 2 * r + |q - p| ≤ R)
    (hnear : ∀ z ∈ annulus (p * q / r) r ∩ {z : ℂ | 0 ≤ z.im}, u (τ z) ∈ V ∩ H.endChart.source)
    (hheight : ∀ s : ℝ, p * q / r < |s| → |s| < r → τ s ∈ E → s = p ∨ s = -q)
    {c₁ c₂ : Fin (4 * k) × Fin (4 * k)} (hc₁ : τ p ∈ E → H.HasChord u (τ p) c₁)
    (hc₂ : τ (-q : ℝ) ∈ E → H.HasChord u (τ (-q : ℝ)) c₂) {a b : ℝ}
    (ha : a = open Classical in if τ p ∈ E then exponent H c₁ else 0)
    (hb : b = open Classical in if τ (-q : ℝ) ∈ E then exponent H c₂ else 0) :
    ∃ (θ γ : ℝ) (G : ℂ → ℂ), DifferentiableOn ℂ G (annulus (p * q / r) r) ∧
      (∀ z ∈ annulus (p * q / r) r, G (conj z) = conj (G z)) ∧
      (∀ z ∈ annulus (p * q / r) r ∩ {z : ℂ | 0 ≤ z.im}, τ z ∉ E →
        H.endChart (u (τ z)) =
          Complex.exp ((θ : ℂ) * Complex.I + doubleLog p q a b γ z + G z)) ∧
      (τ p ∈ E → Complex.exp ((H.angle c₁.2 : ℂ) * Complex.I) =
        Complex.exp ((θ : ℂ) * Complex.I)) ∧
      (τ (-q : ℝ) ∈ E → Complex.exp ((H.angle c₂.2 : ℂ) * Complex.I) =
        Complex.exp (((θ + π * (a - γ) : ℝ) : ℂ) * Complex.I)) := by
  classical
  obtain ⟨hp, hq⟩ := hτ.pos
  have hr : 0 < r := hp.trans hpr
  set r₁ := p * q / r
  have hr₁ : 0 < r₁ := div_pos (mul_pos hp hq) hr
  set A : Set ℂ := annulus r₁ r ∩ {z | 0 ≤ z.im}
  have hAD : A ⊆ doubleDomain p q R := annulus_subset_doubleDomain hp hq hr hrR
  have hreal : ∀ s : ℝ, r₁ < |s| → |s| < r → (s : ℂ) ∈ A := fun s h1 h2 =>
    ⟨by simpa [annulus] using ⟨h1, h2⟩, show (0 : ℝ) ≤ (s : ℂ).im by simp⟩
  have hr₁p : r₁ < p := (div_lt_iff₀ hr).2 (mul_lt_mul_of_pos_left hqr hp)
  have hr₁q : r₁ < q := (div_lt_iff₀ hr).2 (by
    rw [mul_comm p q]; exact mul_lt_mul_of_pos_left hpr hq)
  have hpA : (p : ℂ) ∈ A :=
    hreal p (by rwa [abs_of_pos hp]) (by rwa [abs_of_pos hp])
  have hqA : ((-q : ℝ) : ℂ) ∈ A :=
    hreal (-q) (by rwa [abs_neg, abs_of_pos hq]) (by rwa [abs_neg, abs_of_pos hq])
  obtain ⟨hsrc₀, hctr, -, -, -⟩ := H.endChart_spec
  set f := fun z => H.endChart (u (τ z))
  set Q : Finset ℝ := ({p, -q} : Finset ℝ).filter fun s => τ (s : ℂ) ∈ E
  have hQ : ∀ z ∈ A, τ z ∈ E → ∃ s ∈ Q, z = (s : ℂ) := fun z hz hE => by
    have hi := (hτ.mem_boundary_iff h hR (hAD hz)).1 (h.punctures.2.1 (Or.inr hE))
    have hre : z = (z.re : ℂ) := Complex.ext rfl (by simp [hi])
    rw [hre] at hz hE
    obtain ⟨h1, h2⟩ : r₁ < |z.re| ∧ |z.re| < r := by simpa [annulus] using hz.1
    refine ⟨z.re, Finset.mem_filter.2 ⟨?_, hE⟩, hre⟩
    simpa using hheight _ h1 h2 hE
  have hzero : ∀ z ∈ A, f z = 0 ↔ τ z ∈ E := fun z hz => by
    rw [← h.eq_puncture_iff, ← hctr]
    exact ⟨fun e => H.endChart.injOn (hnear z hz).2 hsrc₀ e, fun e => by simp only [f, e]⟩
  have hfc : ContinuousOn f A :=
    H.endChart.continuousOn.comp (h.continuous.1.comp_continuousOn (hτ.continuousOn.mono hAD))
      fun z hz => (hnear z hz).2
  have hO : IsOpen (annulus r₁ r ∩ {z | 0 < z.im}) :=
    (isOpen_annulus _ _).inter (isOpen_lt continuous_const Complex.continuous_im)
  have hsub : annulus r₁ r ∩ {z | 0 < z.im} ⊆ A := fun z hz =>
    ⟨hz.1, show (0 : ℝ) ≤ z.im from le_of_lt hz.2⟩
  have hfd : DifferentiableOn ℂ f (annulus r₁ r ∩ {z | 0 < z.im}) := fun z hz => by
    have hev := hO.eventually_mem hz
    have hzA := hsub hz
    refine (differentiableAt_endChart_lift h.toIsCurveData (φ := doubleCover p q) hJ
      (hev.mono fun w hw => ((hτ.continuousOn.mono hAD).mono hsub).continuousAt (hO.mem_nhds hw))
      (hev.mono fun w hw => (hasDerivAt_doubleCover (hAD (hsub hw)).1).differentiableAt)
      (fun hc => ?_) ?_ (hτ.lifts z (hAD hzA)).1
      (fun hb => (ne_of_gt hz.2) ((hτ.mem_boundary_iff h hR (hAD hzA)).1 hb))
      (hev.mono fun w hw => (hτ.lifts w (hAD (hsub hw))).2) (hnear z hzA).1
      (hnear z hzA).2).differentiableWithinAt
    · have hroot : ∀ᶠ w in 𝓝[≠] z, w ≠ -((p * q : ℝ) : ℂ) / z := by
        rcases eq_or_ne z (-((p * q : ℝ) : ℂ) / z) with e | e
        · rw [← e]
          exact eventually_mem_nhdsWithin
        · exact nhdsWithin_le_nhds (eventually_ne_nhds e)
      obtain ⟨w, ⟨⟨hw, hwA⟩, hw'⟩, hne⟩ := (((hc.and hev).filter_mono nhdsWithin_le_nhds).and
        hroot |>.and (eventually_mem_nhdsWithin (a := z) (s := {z}ᶜ))).exists
      have hw0 := (hAD (hsub hwA)).1
      have hz0 := (hAD hzA).1
      rcases (doubleCover_eq_iff hw0 hz0).1 hw with e | e
      · exact hne e
      · exact hw' (by rw [eq_div_iff hz0]; exact e)
    · filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with w hw hne e
      exact hne (hτ.injOn (hAD (hsub hw)) (hAD hzA) e)
  set κ : ℝ → ℝ := fun s => if s = p then exponent H c₁ else exponent H c₂
  set arg₀ : ℝ → ℝ := fun s => if s = p then H.angle c₁.2 else H.angle c₂.2
  have hpq : p ≠ -q := by linarith
  have hdc : ∀ s : ℝ, (s = p ∨ s = -q) → doubleCover p q (s : ℂ) = 0 := fun s hs => by
    refine (doubleCover_eq_zero_iff (fun e => ?_)).2 (by rcases hs with rfl | rfl <;> simp)
    rcases hs with rfl | rfl <;> simp at e <;> linarith
  have hzp : τ p ∈ E → IsSectorZero f p (H.angle c₁.2) (exponent H c₁) := fun hE =>
    hτ.isSectorZero h hR hV hJ (hAD hpA) (hdc p (Or.inl rfl)) hE (hc₁ hE)
  have hzq : τ (-q : ℝ) ∈ E → IsSectorZero f (-q) (H.angle c₂.2) (exponent H c₂) := fun hE =>
    hτ.isSectorZero h hR hV hJ (hAD hqA) (hdc _ (Or.inr rfl)) hE (hc₂ hE)
  have hzeros : ∀ s ∈ Q, IsSectorZero f s (arg₀ s) (κ s) := fun s hs => by
    simp only [Q, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs.1 with rfl | rfl
    · simpa [arg₀, κ] using hzp hs.2
    · simpa [arg₀, κ, hpq.symm] using hzq hs.2
  have hray : ∀ s : ℝ, r₁ < |s| → |s| < r → s ∉ Q → ∃ t ∈ range H.angle,
      f s = (‖f s‖ : ℂ) * Complex.exp ((t : ℂ) * Complex.I) := fun s h1 h2 hsQ => by
    have hsA := hreal s h1 h2
    have hE : τ s ∉ E := fun e => by
      obtain ⟨s', hs', he⟩ := hQ _ hsA e
      exact hsQ (Complex.ofReal_injective he ▸ hs')
    obtain ⟨hP, -⟩ := hτ.lifts _ (hAD hsA)
    obtain ⟨c, hc⟩ := EastInfinity.exists_angle_of_mem_curves (hnear _ hsA).2
      (fun e => hE ((h.eq_puncture_iff _).1 e))
      ((h.boundary _ ⟨(hτ.mem_boundary_iff h hR (hAD hsA)).2 (by simp),
        fun h' => h'.elim hP hE⟩).imp And.right And.right)
    exact ⟨_, mem_range_self c, hc⟩
  obtain ⟨θ, γ, G, hGd, hGs, hGe⟩ := exists_eq_exp_annulus hr₁ (countable_range H.angle) hfc hfd
    (fun z hz hzQ e => by
      obtain ⟨s, hs, rfl⟩ := hQ z hz ((hzero z hz).1 e)
      exact hzQ s hs rfl) hzeros hray
  have hform : ∀ z ∈ A, τ z ∉ E → H.endChart (u (τ z)) =
      Complex.exp ((θ : ℂ) * Complex.I + doubleLog p q a b (-γ) z + G z) := fun z hz hE => by
    have hzQ : ∀ s ∈ Q, z ≠ (s : ℂ) := fun s hs e => hE (e ▸ (Finset.mem_filter.1 hs).2)
    refine (hGe z hz hzQ).trans (congrArg Complex.exp ?_)
    rw [Finset.sum_filter, Finset.sum_pair hpq, doubleLog, ha, hb]
    simp only [κ, if_pos, if_neg hpq.symm, Complex.ofReal_neg, sub_neg_eq_add, neg_mul]
    split_ifs <;> push_cast <;> ring
  -- the arguments at the punctures
  have hGim : ∀ s : ℝ, r₁ < |s| → |s| < r → (G s).im = 0 := fun s h1 h2 => by
    have := hGs _ (hreal s h1 h2).1
    rw [Complex.conj_ofReal] at this
    exact Complex.conj_eq_iff_im.1 this.symm
  have hright : ∀ s₀ s₁ T : ℝ, s₀ < s₁ → (∀ s ∈ Ioo s₀ s₁, r₁ < |s| ∧ |s| < r ∧ s ≠ p ∧ s ≠ -q ∧
      (doubleLog p q a b (-γ) s).im = T) →
      ∀ᶠ s : ℝ in 𝓝[>] s₀, ∃ W : ℂ, f s = Complex.exp W ∧ W.im = θ + T := fun s₀ s₁ T hlt hs => by
    filter_upwards [Ioo_mem_nhdsGT hlt] with s hs'
    obtain ⟨h1, h2, h3, h4, h5⟩ := hs s hs'
    refine ⟨_, hform _ (hreal s h1 h2) fun hE => ?_, by simp [h5, hGim s h1 h2]⟩
    exact (hheight s h1 h2 hE).elim h3 h4
  refine ⟨θ, -γ, G, hGd, hGs, hform, fun hE => ?_, fun hE => ?_⟩
  · have h1 := hright p r 0 hpr fun s hs =>
      ⟨by rw [abs_of_pos (hp.trans hs.1)]; exact hr₁p.trans hs.1,
        by rw [abs_of_pos (hp.trans hs.1)]; exact hs.2, hs.1.ne',
      fun e => by linarith [hs.1], (doubleLog_im_ofReal hp hq a b (-γ)).1 hs.1⟩
    simpa using exp_argument_eq_of_eventually (hzp hE) h1
  · have h1 := hright (-q) (-r₁) (π * (a - -γ)) (by linarith) fun s hs => by
      have hneg : s < 0 := hs.2.trans (neg_lt_zero.2 hr₁)
      rw [abs_of_neg hneg]
      exact ⟨by linarith [hs.2], by linarith [hs.1], by linarith, hs.1.ne',
        (doubleLog_im_ofReal hp hq a b (-γ)).2 hs.1 hneg⟩
    exact exp_argument_eq_of_eventually (hzq hE) h1

end IsDoubleSheet

end BorderedFloer.Strips.East

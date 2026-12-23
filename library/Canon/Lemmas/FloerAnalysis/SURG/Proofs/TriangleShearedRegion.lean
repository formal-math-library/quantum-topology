/-
The small triangle between two graphs and a strand.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.TriangleWindowRegion
import Canon.Lemmas.FloerAnalysis.SURG.TriangleProfiles

/-!
# The triangle between two graphs

In the coordinates sheared by a flat graph `f` that graph is the axis and a strand is still a
strand.  So two flat graphs that part at `θ` bound with the strand the region of a small
translate, with its vertices at their crossings with the strand and at `θ`.

## Main results

* `FloerAnalysis.Surgery.IsStrand.exists_mono_near`: a strand lower down stays near the crossing.
* `FloerAnalysis.Surgery.IsStrand.shear`: the strand in sheared coordinates.
* `FloerAnalysis.Surgery.bandArea_self`: the orientation of coordinates at their own point.
* `FloerAnalysis.Surgery.exists_shearedRegion`: the region.
-/

open Set Filter Topology Function Complex HeegaardFloer HeegaardFloer.CurveFamily Manifold
open Manifold3 FloerAnalysis.HS
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis.Surgery

/-- The orientation of coordinates read in the chart at the point is that of their derivative. -/
theorem bandArea_self {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {G : ℝ × ℝ → S}
    {p : ℝ × ℝ} (h : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) G p) :
    bandArea G (G p) p = signedArea (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) G p ((1 : ℝ), (0 : ℝ)))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) G p ((0 : ℝ), (1 : ℝ))) := by
  have e : fderiv ℝ (fun r => chartAt ℂ (G p) (G r)) p =
      mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) G p := by
    rw [h.mfderiv]
    simp [mfld_simps, Function.comp_def]
    rfl
  rw [bandArea, e]
  rfl

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}

omit [TopologicalSpace S] [ChartedSpace ℂ S] in
/-- **Lower down a strand stays near its crossing.** -/
theorem IsStrand.exists_mono_near {G : ℝ × ℝ → S} {a : Fin d → Circle → S} {k : Fin d}
    {s₀ η r Ls : ℝ} {σ : ℝ → ℝ} (h : IsStrand G a k s₀ η r Ls σ) :
    ∃ r' > 0, r' ≤ r ∧ IsStrand G a k s₀ η r' Ls σ ∧
      ∀ u ∈ Ioo (-r') r', |σ u - s₀| < η / 4 := by
  have hr := h.height_pos
  have hη := h.width_pos
  have hLs : 0 ≤ Ls := (abs_nonneg _).trans (h.deriv_le 0 ⟨by linarith, hr⟩)
  have hr' : 0 < min r (η / (4 * (Ls + 1))) := lt_min hr (by positivity)
  refine ⟨_, hr', min_le_left _ _, h.mono hr' (min_le_left _ _), fun u hu => ?_⟩
  have hh := h.mono hr' (min_le_left _ _)
  have hd := (convex_Ioo _ _).norm_image_sub_le_of_norm_deriv_le
    (fun x hx => hh.differentiableAt x hx) (fun x hx => hh.deriv_le x hx)
    (show (0 : ℝ) ∈ Ioo (-min r (η / (4 * (Ls + 1)))) (min r (η / (4 * (Ls + 1)))) from
      ⟨by linarith, hr'⟩) hu
  rw [h.zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hd
  have h1 : |u| < η / (4 * (Ls + 1)) := (abs_lt.2 hu).trans_le (min_le_right _ _)
  rw [lt_div_iff₀ (by positivity)] at h1
  nlinarith [abs_nonneg u]

omit [TopologicalSpace S] [ChartedSpace ℂ S] in
/-- **A strand in sheared coordinates.**  A strand that stays in the inner quarter of its box
stays a strand of half the size in coordinates sheared by a flat graph. -/
theorem IsStrand.shear {G : ℝ × ℝ → S} {a : Fin d → Circle → S} {k : Fin d} {s₀ η r Ls : ℝ}
    {σ : ℝ → ℝ} (h : IsStrand G a k s₀ η r Ls σ)
    (hnear : ∀ u ∈ Ioo (-r) r, |σ u - s₀| < η / 4) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {τ : ℝ}
    (hfb : ∀ s, |s - s₀| < η → |f s| < r / 4 ∧ |deriv f s| ≤ τ) (hflat : Ls * τ ≤ 1 / 2) :
    ∃ (s₀' : ℝ) (ρ : ℝ → ℝ), |s₀' - s₀| < η / 4 ∧
      IsStrand (fun p => G (p.1, p.2 + f p.1)) a k s₀' (η / 2) (r / 2) (2 * Ls) ρ := by
  have hr := h.height_pos
  obtain ⟨ρ, hρ, hρc, huniq⟩ := exists_sheared_strand hr
    (fun u hu => ⟨h.differentiableAt u hu, h.deriv_le u hu⟩) h.deriv_continuousOn
    (hf.differentiable one_ne_zero) hf.continuous_deriv_one
    (fun u hu => hfb _ (h.near u hu)) hflat
  have hρnear : ∀ t ∈ Ioo (-(r / 2)) (r / 2), |ρ t - s₀| < η / 4 := fun t ht => by
    rw [← (hρ t ht).2.1]
    exact hnear _ (hρ t ht).1
  have h0 : (0 : ℝ) ∈ Ioo (-(r / 2)) (r / 2) := ⟨by linarith, half_pos hr⟩
  have hmid := abs_lt.1 (hρnear 0 h0)
  refine ⟨ρ 0, ρ, hρnear 0 h0,
    { width_pos := half_pos h.width_pos
      height_pos := half_pos hr
      zero := rfl
      near := fun t ht => ?_
      differentiableAt := fun t ht => (hρ t ht).2.2.1
      deriv_le := fun t ht => (hρ t ht).2.2.2
      deriv_continuousOn := hρc
      mem := fun t ht => ?_
      only := fun p hp hp' hp'' => ?_
      velocity := fun t ht u hu => ?_ }⟩
  · have := abs_lt.1 (hρnear t ht)
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  · have := h.mem _ (hρ t ht).1
    rwa [(hρ t ht).2.1] at this
  · have h1 := abs_lt.1 hp
    have hps : |p.1 - s₀| < η := abs_lt.2 ⟨by linarith, by linarith⟩
    have h2 := abs_lt.1 (hfb _ hps).1
    have h3 := abs_lt.1 hp'
    have hu : p.2 + f p.1 ∈ Ioo (-r) r := ⟨by linarith, by linarith⟩
    exact huniq p.2 (abs_lt.1 hp') p.1 hu (h.only (p.1, p.2 + f p.1) hps (abs_lt.2 hu) hp'').symm
  · obtain ⟨hu', hσ', hρd, -⟩ := hρ t ht
    obtain ⟨q, μ, hμ, hq, hq0, hev⟩ := h.velocity _ hu' u (by rw [hσ']; exact hu)
    set s' := deriv σ (t + f (ρ t))
    set f' := deriv f (ρ t)
    have hfd : HasDerivAt f f' (ρ t) := (hf.differentiable one_ne_zero _).hasDerivAt
    have heq : ρ =ᶠ[𝓝 t] fun x => σ (x + f (ρ x)) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx using (hρ x hx).2.1.symm
    have hsum : HasDerivAt (fun x => x + f (ρ x)) (1 + f' * deriv ρ t) t :=
      (hasDerivAt_id t).add (hfd.comp t hρd.hasDerivAt)
    have hder : deriv ρ t = s' * (1 + f' * deriv ρ t) :=
      (((h.differentiableAt _ hu').hasDerivAt.comp t hsum).congr_of_eventuallyEq heq).deriv
    have hne : 1 - f' * s' ≠ 0 := by
      have h1 : |f' * s'| ≤ τ * Ls := by
        rw [abs_mul]
        exact mul_le_mul (hfb _ ((hρnear t ht).trans_le (by linarith [h.width_pos]))).2
          (h.deriv_le _ hu') (abs_nonneg _)
          ((abs_nonneg _).trans (hfb _ ((hρnear t ht).trans_le (by linarith [h.width_pos]))).2)
      have := le_abs_self (f' * s')
      intro e
      nlinarith
    refine ⟨fun φ => ((q φ).1, (q φ).2 - f (q φ).1), μ * (1 - f' * s'), mul_ne_zero hμ hne,
      ?_, ?_, hev.trans (Eventually.of_forall fun φ => ?_)⟩
    · have h1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hq
      have h2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hq
      have hfd' : HasDerivAt f f' (q 0).1 := by rw [hq0, hσ']; exact hfd
      refine (h1.prodMk (h2.sub (hfd'.comp 0 h1))).congr_deriv (Prod.ext ?_ ?_)
      · simp only [ContinuousLinearMap.coe_fst']
        linear_combination (-μ) * hder
      · simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
        ring
    · simp [hq0, hσ']
    · simp

variable [RiemannSurface S] [PreconnectedSpace S]

/-- **The triangle between two graphs.**  It lies over `[L, R]` between the graphs; its vertices
are their crossings with the strand near the middle of its box and their common point at `θ`. -/
theorem exists_shearedRegion {G : ℝ × ℝ → S} {lo hi L R ρ : ℝ}
    (hloc : ∀ p ∈ Ioo lo hi ×ˢ Ioo (-ρ) ρ, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ G p)
    (hinj : InjOn G (Ioo lo hi ×ˢ Ioo (-ρ) ρ))
    (hpos : ∀ p ∈ Ioo lo hi ×ˢ Ioo (-ρ) ρ, 0 < bandArea G (G p) p)
    (hlo : lo < L) (hhi : R < hi) {a : Fin d → Circle → S} (ha : IsCurveFamily a) {k : Fin d}
    {s₀ η r Ls : ℝ} {σ : ℝ → ℝ} (hσ : IsStrand G a k s₀ η r Ls σ) (hrρ : r ≤ ρ)
    (hnear : ∀ u ∈ Ioo (-r) r, |σ u - s₀| < η / 4)
    (hwin : Icc (s₀ - η) (s₀ + η) ⊆ Icc L R) {θ : ℝ} (hθ : θ ∈ Icc L R) (hside : η < |s₀ - θ|)
    {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ 1 g) (h0 : g θ = f θ)
    (hslope : deriv f θ < deriv g θ)
    (hsign : ∀ s ∈ Icc L R, s ≠ θ → 0 < (s - θ) * (g s - f s))
    (hsmall : ∀ s ∈ Icc L R, |f s| < r / 8 ∧ |g s| < r / 8) {τ : ℝ}
    (hflat : ∀ s, |s - s₀| < η → |deriv f s| ≤ τ ∧ |deriv g s| ≤ τ) (hτ : Ls * τ ≤ 1 / 8)
    {β γ : Circle → S}
    (hβrun : ∀ s ∈ Icc L R, RunsAlong G β (s, f s) (1, deriv f s))
    (hγrun : ∀ s ∈ Icc L R, RunsAlong G γ (s, g s) (1, deriv g s))
    (hβonly : ∀ p ∈ Icc L R ×ˢ Ioo (-r) r, G p ∈ range β → p.2 = f p.1)
    (hγonly : ∀ p ∈ Icc L R ×ˢ Ioo (-r) r, G p ∈ range γ → p.2 = g p.1)
    {s₁ s₂ : ℝ} (h₁ : |s₁ - s₀| < η / 4) (h₁a : G (s₁, f s₁) ∈ circleSet a)
    (h₂ : |s₂ - s₀| < η / 4) (h₂a : G (s₂, g s₂) ∈ range (a k))
    (h₂γ : G (s₂, g s₂) ∈ range γ) :
    ∃ (K E : Set S) (Φ : S → ℂ) (Ψ : ℂ → S) (φ : OpenPartialHomeomorph S ℂ),
      IsTranslateRegion (circleSet a) (a k) β γ K E Φ Ψ φ ∧
      K ⊆ G '' {p | p.1 ∈ Icc L R ∧ |p.2 - f p.1| ≤ |g p.1 - f p.1|} ∧
      Ψ (-I) = G (s₁, f s₁) ∧ Ψ I = G (s₂, g s₂) ∧ Ψ (-1) = G (θ, f θ) := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by simp)
  have hfd : ∀ s, HasDerivAt f (deriv f s) s :=
    fun s => (hf1.differentiable one_ne_zero s).hasDerivAt
  have hgd : ∀ s, HasDerivAt g (deriv g s) s :=
    fun s => (hg.differentiable one_ne_zero s).hasDerivAt
  have hr := hσ.height_pos
  have hη := hσ.width_pos
  have hin : ∀ {s}, |s - s₀| < η → s ∈ Icc L R := fun hs => by
    have := abs_lt.1 hs
    exact hwin ⟨by linarith, by linarith⟩
  have hLs : 0 ≤ Ls := (abs_nonneg _).trans (hσ.deriv_le 0 ⟨by linarith, hr⟩)
  obtain ⟨s₀', ρ', hs₀', hσ'⟩ := hσ.shear hnear hf1
    (fun s hs => ⟨(hsmall s (hin hs)).1.trans (by linarith), (hflat s hs).1⟩) (by linarith)
  -- a window in which the shear stays in the coordinates
  obtain ⟨e, he, heL, heR⟩ : ∃ e > 0, (∀ s, |s - L| < e → |f s| < r / 4) ∧
      ∀ s, |s - R| < e → |f s| < r / 4 := by
    have hev : ∀ s ∈ Icc L R, ∃ e > 0, ∀ u, |u - s| < e → |f u| < r / 4 := fun s hs => by
      obtain ⟨e, he, h⟩ := Metric.eventually_nhds_iff.1 (hf1.continuous.abs.continuousAt.eventually
        (gt_mem_nhds ((hsmall s hs).1.trans (by linarith : r / 8 < r / 4))))
      exact ⟨e, he, fun u hu => h hu⟩
    obtain ⟨e₁, he₁, h₁'⟩ := hev L ⟨le_rfl, hθ.1.trans hθ.2⟩
    obtain ⟨e₂, he₂, h₂'⟩ := hev R ⟨hθ.1.trans hθ.2, le_rfl⟩
    exact ⟨min e₁ e₂, lt_min he₁ he₂, fun s hs => h₁' s (hs.trans_le (min_le_left _ _)),
      fun s hs => h₂' s (hs.trans_le (min_le_right _ _))⟩
  set lo' := max lo (L - e) with hlo'
  set hi' := min hi (R + e) with hhi'
  have hloL : lo' < L := max_lt hlo (by linarith)
  have hRhi : R < hi' := lt_min hhi (by linarith)
  have hfw : ∀ s ∈ Ioo lo' hi', |f s| < r / 4 := fun s hs => by
    have a1 := le_max_right lo (L - e)
    have a2 := min_le_right hi (R + e)
    rcases lt_trichotomy s L with hsL | rfl | hsL
    · exact heL s (abs_lt.2 ⟨by linarith [hs.1], by linarith⟩)
    · exact heL s (by simpa using he)
    · rcases le_or_gt s R with hsR | hsR
      · exact (hsmall s ⟨hsL.le, hsR⟩).1.trans (by linarith)
      · exact heR s (abs_lt.2 ⟨by linarith, by linarith [hs.2]⟩)
  set H : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, p.2 + f p.1) with hH
  set W := Ioo lo' hi' ×ˢ Ioo (-(3 * r / 4)) (3 * r / 4)
  have hHW : MapsTo H W (Ioo lo hi ×ˢ Ioo (-ρ) ρ) := fun p hp => by
    have := abs_lt.1 (hfw _ hp.1)
    exact ⟨⟨(le_max_left _ _).trans_lt hp.1.1, hp.1.2.trans_le (min_le_left _ _)⟩,
      by simp only [hH]; linarith [hp.2.1], by simp only [hH]; linarith [hp.2.2]⟩
  have hHd : ∀ p : ℝ × ℝ, HasFDerivAt H ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ + deriv f p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ)) p := fun p =>
    (hasFDerivAt_fst).prodMk (hasFDerivAt_snd.add ((hfd p.1).comp_hasFDerivAt p hasFDerivAt_fst))
  have hHloc : ∀ p, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ H p := fun p => by
    refine isLocalDiffeomorphAt_of_hasFDerivAt_bijective (Eventually.of_forall fun y =>
      (contDiff_fst.prodMk (contDiff_snd.add (hf.comp contDiff_fst))).contDiffAt) (hHd p) ?_
    refine ⟨fun u v huv => ?_, fun v => ⟨(v.1, v.2 - deriv f p.1 * v.1), ?_⟩⟩
    · simp [Prod.ext_iff] at huv
      obtain ⟨e1, e2⟩ := huv
      exact Prod.ext e1 (by rw [e1] at e2; linarith)
    · simp
  have hrun : ∀ {c : Circle → S} {s w v : ℝ}, RunsAlong G c (s, w) (1, v) →
      RunsAlong (G ∘ H) c (s, w - f s) (1, v - deriv f s) := fun {c s w v} hc => by
    obtain ⟨u, hu, q, μ, hμ, hq, hq0, hev⟩ := hc
    refine ⟨u, by simpa [hH] using hu, fun φ => ((q φ).1, (q φ).2 - f (q φ).1), μ, hμ, ?_,
      by simp [hq0], hev.trans (Eventually.of_forall fun φ => by simp [hH])⟩
    have h1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hq
    have h2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hq
    have hfs : HasDerivAt f (deriv f s) (q 0).1 := by rw [hq0]; exact hfd s
    refine (h1.prodMk (h2.sub (hfs.comp 0 h1))).congr_deriv (Prod.ext ?_ ?_) <;> simp
    ring
  have hbox : ∀ p ∈ Icc L R ×ˢ Ioo (-(r / 2)) (r / 2), H p ∈ Icc L R ×ˢ Ioo (-r) r := fun p hp => by
    have := abs_lt.1 (hsmall _ hp.1).1
    exact ⟨hp.1, by simp only [hH]; linarith [hp.2.1], by simp only [hH]; linarith [hp.2.2]⟩
  have hdh : ∀ s, deriv (fun s => g s - f s) s = deriv g s - deriv f s := fun s =>
    ((hgd s).sub (hfd s)).deriv
  have habs : ∀ {s}, s ∈ Icc L R → |g s - f s| < r / 4 := fun hs => by
    have := abs_lt.1 (hsmall _ hs).1
    have := abs_lt.1 (hsmall _ hs).2
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  have hs₁ : s₁ = s₀' := by
    have := hσ'.only (s₁, 0) ?_ (by simpa using half_pos hr) (by simpa [hH] using h₁a)
    · rw [hσ'.zero] at this; exact this
    · have a1 := abs_lt.1 h₁
      have a2 := abs_lt.1 hs₀'
      exact abs_lt.2 ⟨by linarith, by linarith⟩
  have hs₂ : |s₂ - s₀'| < η / 2 := by
    have a1 := abs_lt.1 h₂
    have a2 := abs_lt.1 hs₀'
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  have hs₀2 := abs_lt.1 hs₀'
  obtain ⟨K, E, Φ, Ψ, φ, hreg, hK, hm, hI, h1⟩ := exists_windowRegion (G := G ∘ H) (lo := lo')
    (hi := hi') (L := L) (R := R) (ρ := 3 * r / 4)
    (fun p hp => (hHloc p).comp _ _ (hloc _ (hHW hp)))
    (fun p hp p' hp' e => by
      obtain ⟨e1, e2⟩ := Prod.mk.inj (hinj (hHW hp) (hHW hp') e)
      exact Prod.ext e1 (by rw [e1] at e2; linarith))
    (fun p hp => by
      set Γ := fun q => chartAt ℂ (G (H p)) (G q)
      have hΓ : HasFDerivAt Γ (fderiv ℝ Γ (H p)) (H p) :=
        ((contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_of_mem_maximalAtlas (I := 𝓘(ℝ, ℂ)) (n := 1)
          (IsManifold.chart_mem_maximalAtlas (G (H p))) (mem_chart_source ℂ _)).comp (H p)
          ((hloc _ (hHW hp)).contMDiffAt.of_le (by simp)))).differentiableAt
            one_ne_zero).hasFDerivAt
      have hcomp : HasFDerivAt (fun q => chartAt ℂ ((G ∘ H) p) ((G ∘ H) q)) _ p :=
        hΓ.comp p (hHd p)
      rw [bandArea, hcomp.fderiv]
      have hpos' := hpos _ (hHW hp)
      rw [bandArea] at hpos'
      have key := Isotopy.signedArea_map (fderiv ℝ Γ (H p)) (1, deriv f p.1) (0, 1)
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, add_apply,
        smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
        zero_add, mul_one, mul_zero, add_zero]
      rw [key]
      simpa using hpos')
    hloL hRhi ha hσ' (by linarith)
    (fun s hs => hwin ⟨by linarith [hs.1], by linarith [hs.2]⟩) hθ
    (by
      rcases lt_abs.1 hside with h | h
      · exact lt_abs.2 (Or.inl (by linarith))
      · exact lt_abs.2 (Or.inr (by linarith)))
    (h := fun s => g s - f s) (hg.sub hf1) (by simp [h0]) (by rw [hdh]; linarith) hsign
    (fun s hs => (habs hs).trans (by linarith))
    (fun s hs => by
      have a1 := abs_lt.1 hs
      obtain ⟨b1, b2⟩ := hflat s (abs_lt.2 ⟨by linarith, by linarith⟩)
      rw [hdh]
      calc |deriv g s - deriv f s| * (2 * Ls) ≤ (τ + τ) * (2 * Ls) :=
            mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (add_le_add b2 b1)) (by linarith)
        _ < 1 := by linarith)
    (β := β) (γ := γ)
    (fun s hs => by simpa using hrun (hβrun s hs))
    (fun s hs => by rw [hdh]; exact hrun (hγrun s hs))
    (fun p hp hpβ => by
      have := hβonly _ (hbox p hp) hpβ
      simp only [hH] at this
      linarith)
    (fun p hp hpγ => by
      have := hγonly _ (hbox p hp) hpγ
      simp only [hH] at this
      linarith)
    (p₁ := (s₂, g s₂ - f s₂)) hs₂
    ((habs (hin (h₂.trans (by linarith)))).trans (by linarith))
    (by simpa [hH] using h₂a) (by simpa [hH] using h₂γ)
  refine ⟨K, E, Φ, Ψ, φ, hreg, hK.trans ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨p, ⟨hp, hp', -⟩, rfl⟩
    exact ⟨H p, ⟨hp, by simpa [hH] using hp'⟩, rfl⟩
  · simpa [hH, ← hs₁] using hm
  · simpa [hH] using hI
  · simpa [hH] using h1

end FloerAnalysis.Surgery

end

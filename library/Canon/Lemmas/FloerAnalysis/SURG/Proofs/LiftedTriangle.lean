/-
The conformal triangle of a region of the strip that covers a band.
-/
import Canon.Lemmas.Bordism.Covering.Charts
import Canon.Lemmas.FloerAnalysis.ISO.BandOrientation
import Canon.Lemmas.FloerAnalysis.ISO.Proofs.BandRegion
import Canon.Lemmas.FloerAnalysis.SURG.LiftedTriangle

/-!
# Conformal triangles over a band

Let a map of the standard triangle `σ, τ ≥ 0`, `σ + τ ≤ 1` into the strip over a positive band be
injective, with a derivative of positive determinant inside.  In the strip, with the complex
structure pulled back along the band, its image is a conformal triangle, also when its image in
the surface winds several times round the band.

## Main results

* `FloerAnalysis.Isotopy.IsBand.exists_isLiftedTriangle`: the triangle.
-/

noncomputable section

open Set Filter Topology Metric Function HeegaardFloer
open scoped Manifold ContDiff Real

namespace FloerAnalysis.Isotopy

/-- The standard triangle of the plane. -/
def standardTriangle : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}

/-- The point of the standard triangle over a point of the closed disc. -/
def triangleCoord (z : ℂ) : ℝ × ℝ :=
  (z.im + regionHeight (-1) 1 (fun u => max (-u) 0) (fun u => (1 - u) / 2) z,
    regionHeight (-1) 1 (fun u => max (-u) 0) (fun u => (1 - u) / 2) z)

/-- Its values on the circle. -/
theorem triangleCoord_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    (0 ≤ z.re → triangleCoord z = (z.im + max (-z.im) 0, max (-z.im) 0)) ∧
      (z.re ≤ 0 → triangleCoord z = (z.im + (1 - z.im) / 2, (1 - z.im) / 2)) := by
  have hu : regionAngle (-1) 1 z = z.im := by simp [regionAngle]
  obtain ⟨h1, h2⟩ := regionHeight_of_norm_eq_one (L := -1) (R := 1)
    (lo := fun u => max (-u) 0) (hi := fun u => (1 - u) / 2) (by norm_num) (by norm_num) hz
  exact ⟨fun h => by rw [triangleCoord, h1 h, hu], fun h => by rw [triangleCoord, h2 h, hu]⟩

/-- The coordinates identify the closed disc with the standard triangle. -/
theorem bijOn_triangleCoord : BijOn triangleCoord (closedBall 0 1) standardTriangle := by
  have hu : ∀ z, regionAngle (-1) 1 z = z.im := fun z => by simp [regionAngle]
  have hlt : ∀ t ∈ Ioo (-1 : ℝ) 1, max (-t) 0 < (1 - t) / 2 := fun t ht =>
    max_lt (by linarith [ht.1]) (by linarith [ht.2])
  have himg := image_regionCoord (lo := fun u => max (-u) 0) (hi := fun u => (1 - u) / 2)
    (by norm_num : (-1 : ℝ) < 1) hlt (by norm_num) (by norm_num)
  refine ⟨fun z hz => ?_, fun z hz w hw h => ?_, fun p hp => ?_⟩
  · obtain ⟨hm, h1, h2⟩ := himg.le (mem_image_of_mem _ hz)
    simp only [hu] at hm h1 h2
    obtain ⟨h3, h4⟩ := max_le_iff.1 h1
    exact ⟨by simp only [triangleCoord]; linarith, h4, by simp only [triangleCoord]; linarith⟩
  · obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact injOn_regionCoord (by norm_num : (-1 : ℝ) < 1) hlt hz hw
      (Prod.ext (by simp only [hu]; linarith) h2)
  · obtain ⟨h1, h2, h3⟩ := hp
    obtain ⟨z, hz, he⟩ := himg.ge (show (p.1 - p.2, p.2) ∈ betweenGraphs (-1) 1
      (fun u => max (-u) 0) (fun u => (1 - u) / 2) from
        ⟨⟨by linarith, by linarith⟩, max_le (by linarith) h2, by linarith⟩)
    obtain ⟨e1, e2⟩ := Prod.mk.inj he
    rw [hu] at e1
    exact ⟨z, hz, Prod.ext (by simp only [triangleCoord]; linarith) e2⟩

/-- The coordinates are continuous. -/
theorem continuousOn_triangleCoord : ContinuousOn triangleCoord (closedBall 0 1) := by
  have h := continuousOn_regionHeight (lo := fun u => max (-u) 0) (hi := fun u => (1 - u) / 2)
    (by norm_num : (-1 : ℝ) ≤ 1) (by fun_prop) (by fun_prop) (by norm_num) (by norm_num)
  exact (Complex.continuous_im.continuousOn.add h).prodMk h

/-- At one inner point the coordinates have a derivative of positive determinant. -/
theorem exists_hasFDerivAt_triangleCoord :
    ∃ a : ℂ, ‖a‖ < 1 ∧ triangleCoord a ∈ interior standardTriangle ∧ ∃ A : ℂ →L[ℝ] ℝ × ℝ,
      HasFDerivAt triangleCoord A a ∧
        0 < (A 1).1 * (A Complex.I).2 - (A 1).2 * (A Complex.I).1 := by
  have hev : (fun u : ℝ => max (-u) 0) =ᶠ[𝓝 (1 / 2 : ℝ)] fun _ => 0 := by
    filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)] with u hu
    exact max_eq_right (by linarith [show (0 : ℝ) < u from hu])
  obtain ⟨a, ha, hat, A, hA, hdet⟩ := exists_hasFDerivAt_regionCoord
    (lo := fun u => max (-u) 0) (hi := fun u => (1 - u) / 2) (t := 1 / 2)
    (by norm_num : (-1 : ℝ) < 1) (by norm_num) (by norm_num)
    ((differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq hev)
    (((differentiableAt_const (1 : ℝ)).sub differentiableAt_id).div_const 2)
  set sh : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hsh : triangleCoord = fun z => sh (regionAngle (-1) 1 z,
      regionHeight (-1) 1 (fun u => max (-u) 0) (fun u => (1 - u) / 2) z) :=
    funext fun z => by simp [triangleCoord, sh, regionAngle]
  refine ⟨a, ha, ?_, sh.comp A, hsh ▸ sh.hasFDerivAt.comp a hA, ?_⟩
  · have hm := bijOn_triangleCoord.mapsTo (mem_closedBall_zero_iff.2 ha.le)
    have hU : IsOpen {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1} :=
      (isOpen_lt continuous_const continuous_fst).inter ((isOpen_lt continuous_const
        continuous_snd).inter (isOpen_lt (continuous_fst.add continuous_snd) continuous_const))
    refine interior_maximal (s := standardTriangle)
      (t := {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1})
      (fun p hp => ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩) hU ?_
    have him : a.im = 1 / 2 := by simpa [regionAngle] using hat
    have hq : |(-a.re / √(1 - a.im ^ 2))| < 1 := by
      have h : a.re ^ 2 + a.im ^ 2 < 1 := by
        have := Complex.sq_norm a
        rw [Complex.normSq_apply] at this
        nlinarith [norm_nonneg a]
      rw [abs_div, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _),
        div_lt_one (Real.sqrt_pos.2 (by nlinarith)), ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
    rw [abs_lt] at hq
    simp only [triangleCoord, regionHeight, regionAngle, him, mem_ofPred_eq] at hq ⊢
    norm_num at hq ⊢
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  · simp [sh]
    nlinarith

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {G : ℝ × ℝ → S}

/-- **The conformal triangle of a region over a band.**  The region is the image of the standard
triangle; `a` meets it in the side `σ = 0`, `b` in the side `σ + τ = 1` or elsewhere on the two
sides off `a`, and `c` likewise with `τ = 0`. -/
theorem IsBand.exists_isLiftedTriangle (hG : IsBand G) (hpos : IsPositiveAt G 0)
    {η : ℝ × ℝ → ℝ × ℝ} (hηc : ContinuousOn η standardTriangle)
    (hηi : InjOn η standardTriangle) (hηs : MapsTo η standardTriangle bandStrip)
    (hηd : ∀ p ∈ interior standardTriangle, ∃ D : ℝ × ℝ →L[ℝ] ℝ × ℝ, HasFDerivAt η D p ∧
      0 < (D (1, 0)).1 * (D (0, 1)).2 - (D (1, 0)).2 * (D (0, 1)).1)
    {a b c : Set (ℝ × ℝ)} (ha : ∀ p ∈ standardTriangle, p.1 = 0 → η p ∈ a)
    (hb : ∀ p ∈ standardTriangle, p.1 + p.2 = 1 → η p ∈ b)
    (hc : ∀ p ∈ standardTriangle, p.2 = 0 → η p ∈ c)
    (ha' : ∀ p ∈ standardTriangle, η p ∈ a → p.1 = 0)
    (hbc' : ∀ p ∈ standardTriangle, η p ∈ b ∪ c → p.2 = 0 ∨ p.1 + p.2 = 1) :
    ∃ Ψ : ℂ → ℝ × ℝ, IsLiftedTriangle G (η '' standardTriangle) a b c Ψ
      (η (0, 1)) (η (1, 0)) (η (0, 0)) := by
  classical
  -- the strip with the structure pulled back along the band
  set p : bandStrip → S := fun q => G q with hp
  have hloc : IsLocalHomeomorph p := hG.isLocalHomeomorph_strip
  let _ : ChartedSpace ℂ bandStrip := hloc.pullbackChartedSpace
  have : IsManifold 𝓘(ℂ) ω bandStrip := hloc.isManifold_pullbackChartedSpace 𝓘(ℂ) ω
  have : RiemannSurface bandStrip := {}
  have : PreconnectedSpace bandStrip :=
    Subtype.preconnectedSpace convex_bandStrip.isPreconnected
  have hdiff : IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω p :=
    hloc.isLocalDiffeomorph_pullbackChartedSpace 𝓘(ℂ) ω
  have hchart : ∀ y q : bandStrip, chartAt ℂ y q = chartAt ℂ (G y) (G q) := fun y q => by
    have h := (Classical.choose_spec (hloc y)).2
    change chartAt ℂ (p y) (Classical.choose (hloc y) q) = _
    rw [← congrFun h q]
  have hdown : ∀ {g : ℂ → bandStrip} {z : ℂ}, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g z →
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun w => G (g w)) z := fun {g z} hg =>
    ((hdiff (g z)).mdifferentiableAt (by simp)).comp z hg
  have hup : ∀ {g : ℂ → bandStrip} {z : ℂ}, ContinuousAt g z →
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun w => G (g w)) z → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g z := by
    intro g z hgc hg
    obtain ⟨Φ, hΦz, hΦ⟩ := hdiff (g z)
    have hmem : G (g z) ∈ Φ.target := by
      have h := hΦ hΦz
      simp only [hp] at h
      rw [h]
      exact Φ.map_source hΦz
    have hsym : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) Φ.symm (G (g z)) :=
      ((Φ.contMDiffOn_invFun.mdifferentiableOn (by simp)) _ hmem).mdifferentiableAt
        (Φ.open_target.mem_nhds hmem)
    refine (hsym.comp (f := fun w => G (g w)) z hg).congr_of_eventuallyEq ?_
    filter_upwards [hgc.eventually_mem (Φ.open_source.mem_nhds hΦz)] with w hw
    exact ((congrArg Φ.symm (hΦ hw)).trans (Φ.left_inv hw)).symm
  -- a point of the strip as such
  set q₀ : bandStrip := ⟨(0, 0), by simp [mem_bandStrip]⟩
  set emb : ℝ × ℝ → bandStrip := fun q => if h : q ∈ bandStrip then ⟨q, h⟩ else q₀ with hemb
  have hval : ∀ q ∈ bandStrip, (emb q : ℝ × ℝ) = q := fun q hq => by simp [hemb, hq]
  have hcont : ∀ {g : ℂ → ℝ × ℝ} {s : Set ℂ}, ContinuousOn g s → MapsTo g s bandStrip →
      ContinuousOn (fun z => emb (g z)) s := fun {g s} hg hm =>
    IsInducing.subtypeVal.continuousOn_iff.2 (hg.congr fun z hz => hval _ (hm hz))
  -- the disc
  set e : ℂ → bandStrip := fun z => emb (η (triangleCoord z)) with he
  have hcm : MapsTo (fun z => η (triangleCoord z)) (closedBall 0 1) bandStrip :=
    hηs.comp bijOn_triangleCoord.mapsTo
  have hev : ∀ z ∈ closedBall (0 : ℂ) 1, (e z : ℝ × ℝ) = η (triangleCoord z) := fun z hz =>
    hval _ (hcm hz)
  have hec : ContinuousOn e (closedBall 0 1) :=
    hcont (hηc.comp continuousOn_triangleCoord bijOn_triangleCoord.mapsTo) hcm
  have hei : InjOn e (closedBall 0 1) := fun z hz w hw h =>
    bijOn_triangleCoord.injOn hz hw (hηi (bijOn_triangleCoord.mapsTo hz)
      (bijOn_triangleCoord.mapsTo hw) (by rw [← hev z hz, ← hev w hw, h]))
  obtain ⟨ho, hne⟩ := isOpen_image_ball_and_ne_univ hec hei
  -- the derivative at an inner point
  obtain ⟨z₁, hz₁, hint, A, hA, hAdet⟩ := exists_hasFDerivAt_triangleCoord
  have hz₁c : z₁ ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz₁.le
  obtain ⟨D, hD, hDdet⟩ := hηd _ hint
  set q₁ := η (triangleCoord z₁) with hq₁
  have hq₁s : q₁ ∈ bandStrip := hcm hz₁c
  set Γ := fun r => chartAt ℂ (G q₁) (G r)
  have hΓ : HasFDerivAt Γ (fderiv ℝ Γ q₁) q₁ :=
    ((HS.contDiffAt_chart_band hG (mem_chart_source ℂ (G q₁))).differentiableAt
      one_ne_zero).hasFDerivAt
  have hL : HasFDerivAt (chartAt ℂ (e z₁) ∘ e) ((fderiv ℝ Γ q₁).comp (D.comp A)) z₁ := by
    refine (hΓ.comp z₁ (hD.comp z₁ hA)).congr_of_eventuallyEq ?_
    filter_upwards [mem_of_superset (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz₁))
      ball_subset_closedBall] with z hz
    simp only [Function.comp_apply, Γ, hchart, hev z hz, hev z₁ hz₁c, hq₁]
  have hDmap : ∀ u v : ℝ × ℝ, (D u).1 * (D v).2 - (D u).2 * (D v).1 =
      ((D (1, 0)).1 * (D (0, 1)).2 - (D (1, 0)).2 * (D (0, 1)).1) *
        (u.1 * v.2 - u.2 * v.1) := fun u v => by
    have h : ∀ x : ℝ × ℝ, D x = x.1 • D (1, 0) + x.2 • D (0, 1) := fun x => by
      rw [← D.map_smul, ← D.map_smul, ← D.map_add]
      congr 1
      simp
    rw [h u, h v]
    simp
    ring
  have hpos' : 0 < signedArea (((fderiv ℝ Γ q₁).comp (D.comp A)) 1)
      (((fderiv ℝ Γ q₁).comp (D.comp A)) Complex.I) := by
    simp only [ContinuousLinearMap.comp_apply]
    rw [signedArea_map, hDmap]
    exact mul_pos (mul_pos hDdet hAdet) (hG.bandArea_pos hpos (mem_bandStrip.1 hq₁s))
  -- the three arcs
  have hπ := Real.pi_pos
  have hpt : ∀ s, triangleCoord (NICE.circlePoint s) = if 0 ≤ Real.cos s then
      (Real.sin s + max (-Real.sin s) 0, max (-Real.sin s) 0)
      else (Real.sin s + (1 - Real.sin s) / 2, (1 - Real.sin s) / 2) := fun s => by
    have h := triangleCoord_of_norm_eq_one (NICE.norm_circlePoint s)
    simp only [NICE.circlePoint, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at h ⊢
    split_ifs with hs
    · exact h.1 hs
    · exact h.2 (not_le.1 hs).le
  have hlow : ∀ s ∈ Icc (-(π / 2)) 0, triangleCoord (NICE.circlePoint s) = (0, -Real.sin s) :=
    fun s hs => by
      rw [hpt, if_pos (Real.cos_nonneg_of_mem_Icc ⟨hs.1, by linarith [hs.2]⟩)]
      have : Real.sin s ≤ 0 := Real.sin_nonpos_of_nonpos_of_neg_pi_le hs.2 (by linarith [hs.1])
      simp [max_eq_left (neg_nonneg.2 this)]
  have hmid : ∀ s ∈ Icc 0 (π / 2), triangleCoord (NICE.circlePoint s) = (Real.sin s, 0) :=
    fun s hs => by
      rw [hpt, if_pos (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hs.1], hs.2⟩)]
      have : 0 ≤ Real.sin s := Real.sin_nonneg_of_nonneg_of_le_pi hs.1 (by linarith [hs.2])
      simp [max_eq_right (neg_nonpos.2 this)]
  have hupp : ∀ s ∈ Icc (π / 2) (3 * π / 2),
      triangleCoord (NICE.circlePoint s) = ((1 + Real.sin s) / 2, (1 - Real.sin s) / 2) :=
    fun s hs => by
      have h := (triangleCoord_of_norm_eq_one (NICE.norm_circlePoint s)).2 (by
        simp only [NICE.circlePoint, Complex.exp_ofReal_mul_I_re]
        exact Real.cos_nonpos_of_pi_div_two_le_of_le hs.1 (by linarith [hs.2]))
      simp only [NICE.circlePoint, Complex.exp_ofReal_mul_I_im] at h ⊢
      rw [h]
      ring_nf
  have hcirc : ∀ s, NICE.circlePoint s ∈ closedBall (0 : ℂ) 1 := fun s =>
    mem_closedBall_zero_iff.2 (NICE.norm_circlePoint s).le
  have hat : ∀ {z : ℂ} {w : bandStrip} {s : ℝ}, z ∈ closedBall (0 : ℂ) 1 → e z = w →
      triangleCoord (NICE.circlePoint s) = triangleCoord z → e (NICE.circlePoint s) = w :=
    fun {z w s} _ hw h => by rw [← hw, he]; simp only [h]
  set A' : Set bandStrip := Subtype.val ⁻¹' a
  set B' : Set bandStrip := Subtype.val ⁻¹' (b ∪ c)
  have hA' : e '' closedBall 0 1 ∩ A' ⊆ e '' NICE.arc (-(π / 2)) 0 := by
    rintro _ ⟨⟨z, hz, rfl⟩, hza⟩
    have hm := bijOn_triangleCoord.mapsTo hz
    have h0 := ha' _ hm (show η (triangleCoord z) ∈ a from hev z hz ▸ hza)
    set τ := (triangleCoord z).2
    refine ⟨_, ⟨-Real.arcsin τ, ⟨by linarith [Real.arcsin_le_pi_div_two τ],
      by linarith [Real.arcsin_nonneg.2 hm.2.1]⟩, rfl⟩, hat hz rfl ?_⟩
    rw [hlow _ ⟨by linarith [Real.arcsin_le_pi_div_two τ],
      by linarith [Real.arcsin_nonneg.2 hm.2.1]⟩, Real.sin_neg, neg_neg,
      Real.sin_arcsin (by linarith [hm.2.1]) (by linarith [hm.2.2, hm.1])]
    exact Prod.ext h0.symm rfl
  have hB' : e '' closedBall 0 1 ∩ B' ⊆ e '' NICE.arc 0 (3 * π / 2) := by
    rintro _ ⟨⟨z, hz, rfl⟩, hzb⟩
    have hm := bijOn_triangleCoord.mapsTo hz
    rcases hbc' _ hm (show η (triangleCoord z) ∈ b ∪ c from hev z hz ▸ hzb) with h0 | h1
    · set σ := (triangleCoord z).1
      refine ⟨_, ⟨Real.arcsin σ, ⟨Real.arcsin_nonneg.2 hm.1,
        by linarith [Real.arcsin_le_pi_div_two σ]⟩, rfl⟩, hat hz rfl ?_⟩
      rw [hmid _ ⟨Real.arcsin_nonneg.2 hm.1, Real.arcsin_le_pi_div_two σ⟩,
        Real.sin_arcsin (by linarith [hm.1]) (by linarith [hm.2.2, hm.2.1])]
      exact Prod.ext rfl h0.symm
    · set u := (triangleCoord z).1 - (triangleCoord z).2
      have hs : π - Real.arcsin u ∈ Icc (π / 2) (3 * π / 2) :=
        ⟨by linarith [Real.arcsin_le_pi_div_two u], by linarith [Real.neg_pi_div_two_le_arcsin u]⟩
      refine ⟨_, ⟨π - Real.arcsin u, ⟨by linarith [hs.1], hs.2⟩, rfl⟩, hat hz rfl ?_⟩
      rw [hupp _ hs, Real.sin_pi_sub, Real.sin_arcsin (by simp only [u]; linarith [hm.1, hm.2.2])
        (by simp only [u]; linarith [hm.2.1, hm.2.2])]
      exact Prod.ext (by simp only [u]; linarith) (by simp only [u]; linarith)
  obtain ⟨Φ, Ψ, hR, v0, v1, v2, s0, s1, s2⟩ := exists_isTriangleRegion_of_positive hec hei ho hne
    hz₁ hL hpos' (θ₁ := 0) (θ₂ := π / 2) (by linarith) (by linarith) (by linarith) hA' hB'
  have himage : Subtype.val '' (e '' closedBall 0 1) = η '' standardTriangle := by
    rw [← bijOn_triangleCoord.image_eq, image_image, image_image]
    exact image_congr hev
  have hKT : ∀ w : bandStrip, w ∈ e '' closedBall 0 1 ↔ (w : ℝ × ℝ) ∈ η '' standardTriangle :=
    fun w => by rw [← himage, Subtype.val_injective.mem_set_image]
  have hTs : η '' standardTriangle ⊆ bandStrip := hηs.image_subset
  have hΨc := hR.inv_continuousOn
  have hmem : ∀ z ∈ closedBall (0 : ℂ) 1, (Ψ z : ℝ × ℝ) ∈ η '' standardTriangle := fun z hz =>
    (hKT _).1 (hR.inv_mapsTo hz)
  have hinj : InjOn Ψ (closedBall 0 1) := fun z hz w hw h => by
    rw [← hR.right_inv z hz, h, hR.right_inv w hw]
  have hopen : IsOpen (Ψ '' ball 0 1) := by
    rcases eq_const_or_isOpen_image isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected
      hR.inv_mdifferentiable with ⟨k, hk⟩ | ho'
    · have := hinj (ball_subset_closedBall (mem_ball_self one_pos))
        (mem_closedBall_zero_iff.2 (by norm_num : ‖((1 / 2 : ℝ) : ℂ)‖ ≤ 1))
        ((hk 0 (mem_ball_self one_pos)).trans
          (hk _ (mem_ball_zero_iff.2 (by norm_num : ‖((1 / 2 : ℝ) : ℂ)‖ < 1))).symm)
      norm_num at this
    · exact ho' _ subset_rfl isOpen_ball
  have hball : ∀ w ∈ interior (e '' closedBall 0 1), Φ w ∈ ball (0 : ℂ) 1 := by
    intro w hw
    set χ := chartAt ℂ w
    set U := χ.target ∩ χ.symm ⁻¹' interior (e '' closedBall 0 1)
    have hU : IsOpen U := χ.isOpen_inter_preimage_symm isOpen_interior
    have hsub : (Φ ∘ χ.symm) '' U ⊆ closedBall 0 1 := by
      rintro _ ⟨x, hx, rfl⟩
      exact hR.mapsTo (interior_subset hx.2)
    have hgi : InjOn (Φ ∘ χ.symm) U := fun x hx x' hx' h => by
      refine χ.symm.injOn hx.1 hx'.1 ?_
      rw [← hR.left_inv _ (interior_subset hx.2), ← hR.left_inv _ (interior_subset hx'.2)]
      exact congrArg Ψ h
    have h := interior_maximal hsub (Brouwer.isOpen_image_of_injOn hU
      (hR.continuousOn.comp (χ.continuousOn_symm.mono inter_subset_left)
        fun x hx => interior_subset hx.2) hgi)
    rw [interior_closedBall (0 : ℂ) one_ne_zero] at h
    have hwU : χ w ∈ U :=
      ⟨χ.map_source (mem_chart_source ℂ w), by
        rw [mem_preimage, χ.left_inv (mem_chart_source ℂ w)]; exact hw⟩
    have := h (mem_image_of_mem _ hwU)
    rwa [Function.comp_apply, χ.left_inv (mem_chart_source ℂ w)] at this
  refine ⟨fun z => (Ψ z : ℝ × ℝ), hTs, continuous_subtype_val.comp_continuousOn hΨc,
    ⟨hmem, fun z hz w hw h => hinj hz hw (Subtype.ext h), fun q hq => ?_⟩,
    ⟨fun z hz => ?_, fun z hz w hw h => hinj (ball_subset_closedBall hz)
      (ball_subset_closedBall hw) (Subtype.ext h), fun q hq => ?_⟩,
    fun z hz => hdown (hR.inv_mdifferentiable z hz), fun z hz => ?_, ?_, ?_, ?_,
    fun z hz hre => ?_, fun z hz hre him => ?_, fun z hz hre him => ?_,
    fun w hwc hwT hwd hwa hwb hwv => ?_⟩
  · refine ⟨Φ ⟨q, hTs hq⟩, hR.mapsTo ((hKT _).2 hq), ?_⟩
    show ((Ψ (Φ ⟨q, hTs hq⟩)) : ℝ × ℝ) = q
    rw [hR.left_inv _ ((hKT _).2 hq)]
  · refine interior_maximal (t := Subtype.val '' (Ψ '' ball 0 1)) ?_
      (isOpen_bandStrip.isOpenMap_subtype_val _ hopen) ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact hmem x (ball_subset_closedBall hx)
  · have hq' : q ∈ bandStrip := hTs (interior_subset hq)
    have hin : (⟨q, hq'⟩ : bandStrip) ∈ interior (e '' closedBall 0 1) :=
      interior_maximal (t := Subtype.val ⁻¹' interior (η '' standardTriangle))
        (fun w hw => (hKT w).2 (interior_subset hw))
        (isOpen_interior.preimage continuous_subtype_val) hq
    exact ⟨_, hball _ hin, congrArg Subtype.val (hR.left_inv _ (interior_subset hin))⟩
  · -- the inverse conformal map gives the derivative an inverse
    set χ := chartAt ℂ (Ψ z)
    have hK : Ψ z ∈ interior (e '' closedBall 0 1) :=
      interior_maximal (t := Ψ '' ball 0 1)
        (by rintro _ ⟨x, hx, rfl⟩; exact hR.inv_mapsTo (ball_subset_closedBall hx)) hopen
        (mem_image_of_mem _ hz)
    have hd1 : DifferentiableAt ℂ (Φ ∘ χ.symm) (χ (Ψ z)) := by
      refine mdifferentiableAt_iff_differentiableAt.1 (MDifferentiableAt.comp _ ?_
        (mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ _)
          (χ.map_source (mem_chart_source ℂ _))))
      rw [χ.left_inv (mem_chart_source ℂ _)]
      exact hR.mdifferentiable _ hK
    have hd2 : DifferentiableAt ℂ (fun w => χ (Ψ w)) z :=
      mdifferentiableAt_iff_differentiableAt.1 ((mdifferentiableAt_atlas (chart_mem_atlas ℂ _)
        (mem_chart_source ℂ _)).comp z (hR.inv_mdifferentiable z hz))
    intro h0
    have hfun : (fun w => chartAt ℂ (G (Ψ z : ℝ × ℝ)) (G (Ψ w : ℝ × ℝ))) = fun w => χ (Ψ w) :=
      funext fun w => (hchart _ _).symm
    rw [hfun] at h0
    have hev' : (Φ ∘ χ.symm) ∘ (fun w => χ (Ψ w)) =ᶠ[𝓝 z] id := by
      filter_upwards [isOpen_ball.mem_nhds hz, ((hR.inv_mdifferentiable z hz).continuousAt
        ).eventually_mem (χ.open_source.mem_nhds (mem_chart_source ℂ _))] with w hw hws
      simp only [Function.comp_apply, χ.left_inv hws, id_eq]
      exact hR.right_inv w (ball_subset_closedBall hw)
    have := (hd1.hasDerivAt.comp z hd2.hasDerivAt).unique
      ((hasDerivAt_id z).congr_of_eventuallyEq hev')
    rw [h0, mul_zero] at this
    exact zero_ne_one this
  · show (Ψ (-Complex.I) : ℝ × ℝ) = _
    rw [v0, show -Complex.I = NICE.circlePoint (-(π / 2)) from
      ModelDisk.exp_neg_pi_div_two_mul_I.symm, hev _ (hcirc _),
      hlow _ ⟨le_rfl, by linarith⟩, Real.sin_neg, Real.sin_pi_div_two, neg_neg]
  · show (Ψ (-1) : ℝ × ℝ) = _
    rw [v2, hev _ (hcirc _), hmid _ ⟨by linarith, le_rfl⟩, Real.sin_pi_div_two]
  · show (Ψ Complex.I : ℝ × ℝ) = _
    rw [v1, hev _ (hcirc _), hmid _ ⟨le_rfl, by linarith⟩, Real.sin_zero]
  · obtain ⟨_, ⟨s, hs, rfl⟩, hsz⟩ := s0 z hz hre
    show (Ψ z : ℝ × ℝ) ∈ a
    rw [← hsz, hev _ (hcirc _)]
    exact ha _ (bijOn_triangleCoord.mapsTo (hcirc s)) (by rw [hlow s hs])
  · obtain ⟨_, ⟨s, hs, rfl⟩, hsz⟩ := s2 z hz hre him
    show (Ψ z : ℝ × ℝ) ∈ b
    rw [← hsz, hev _ (hcirc _)]
    exact hb _ (bijOn_triangleCoord.mapsTo (hcirc s)) (by rw [hupp s hs]; ring)
  · obtain ⟨_, ⟨s, hs, rfl⟩, hsz⟩ := s1 z hz hre him
    show (Ψ z : ℝ × ℝ) ∈ c
    rw [← hsz, hev _ (hcirc _)]
    exact hc _ (bijOn_triangleCoord.mapsTo (hcirc s)) (by rw [hmid s hs])
  · intro z hz
    have hws : MapsTo w (closedBall 0 1) bandStrip := hwT.mono_right hTs
    have hwcirc : ∀ {x : ℂ}, ‖x‖ = 1 → x ∈ closedBall (0 : ℂ) 1 := fun h =>
      mem_closedBall_zero_iff.2 h.le
    have hcong := hR.eqOn_inverse (g := fun x => emb (w x)) (hcont hwc hws)
      (fun x hx => (hKT _).2 (by rw [hval _ (hws hx)]; exact hwT hx))
      (fun x hx => hup
        ((hcont hwc hws).continuousAt (closedBall_mem_nhds_of_mem hx)) ?_)
      (fun x hx hre => by
        show (emb (w x) : ℝ × ℝ) ∈ a
        rw [hval _ (hws (hwcirc hx))]
        exact hwa x hx hre)
      (fun x hx hre => by
        show (emb (w x) : ℝ × ℝ) ∈ b ∪ c
        rw [hval _ (hws (hwcirc hx))]
        exact hwb x hx hre)
      (fun x hx => Subtype.ext (by
        rw [hval _ (hws (by rcases hx with rfl | rfl | rfl <;> simp))]
        exact hwv x hx)) hz
    · exact (hval _ (hws hz)).symm.trans (congrArg Subtype.val hcong)
    · refine (hwd x hx).congr_of_eventuallyEq ?_
      filter_upwards [closedBall_mem_nhds_of_mem hx] with y hy
      show G (emb (w y) : ℝ × ℝ) = G (w y)
      rw [hval _ (hws hy)]

end FloerAnalysis.Isotopy

end

/-
The local triangles of the two maps of the surgery triangle in the tunnels.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.TriangleLocalRegion
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.TriangleShearedRegion
import Canon.Lemmas.FloerAnalysis.SURG.TriangleSameIndex

/-!
# The local triangles in a tunnel

In a tunnel the circles of each map are two waves of amplitude at most `2 ε` that differ by a
wave through their common point of the top.  At a crossing of a lower circle with the core, less
than half a turn from that point and away from it, they bound with the lower circle one small
triangle for small `ε`.

## Main results

* `FloerAnalysis.Surgery.TriangleFrame.exists_bandTriangles`: the triangles of both maps.
-/

open Set Filter Topology Function Complex HeegaardFloer HeegaardFloer.CurveFamily Manifold
open Manifold3 FloerAnalysis.HS
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis.Surgery

namespace TriangleFrame

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [PreconnectedSpace S] {t : ℕ} (F : TriangleFrame S t)

omit [RiemannSurface S] [PreconnectedSpace S] in
/-- A point of the strip on a small graph of the tunnel is on it in the coordinates. -/
private theorem eq_of_mem_graphCircle (i : Fin t) {h : ℝ → ℝ} (hh : Periodic h (2 * π))
    (hb : ∀ s, |h s| < 1) {p : ℝ × ℝ} (hp : |p.2| < 1)
    (hmem : F.band i p ∈ range (graphCircle (F.band i) h)) : p = (p.1, h p.1) := by
  rw [F.range_band_graph i hh] at hmem
  obtain ⟨s, hs⟩ := hmem
  obtain ⟨e2, m, hm⟩ := (F.isBand i).injective (s, h s) p (hb s) hp hs
  simp only at e2 hm
  refine Prod.ext rfl ?_
  rw [← e2, show p.1 = s - m * (2 * π) by linarith, hh.sub_int_mul_eq]

omit [RiemannSurface S] [PreconnectedSpace S] in
/-- A graph circle of the tunnel runs along its graph. -/
private theorem runsAlong_graphCircle (i : Fin t) {h : ℝ → ℝ} (hh : Periodic h (2 * π))
    (hd : Differentiable ℝ h) (s : ℝ) :
    RunsAlong (F.band i) (graphCircle (F.band i) h) (s, h s) (1, deriv h s) :=
  runsAlong_of_graph (Eventually.of_forall fun s =>
    circleDescent_exp ((F.isBand i).periodic_graph hh) s) (hd s).hasDerivAt

/-- **The triangle of two waves.**  Two waves in a tunnel, small multiples of fixed ones that
differ by `c sin (s - θ)`, bound with a lower circle that crosses the core less than half a turn
from `θ` a triangle with the vertices next to the crossing and at `θ`. -/
theorem exists_waveTriangle (i : Fin t) {k : Fin (t + 1)} {θ₀ θ s₀ : ℝ}
    (h₀ : F.lower k (Circle.exp θ₀) = F.band i (s₀, 0)) (hs : |s₀ - θ| < π) (hne : s₀ ≠ θ)
    {c : ℝ} (hc : 0 < c) (hc2 : c ≤ 2) {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfp : Periodic f (2 * π)) (hgp : Periodic g (2 * π))
    (hfb : ∀ s, |f s| ≤ 1 ∧ |deriv f s| ≤ 2) (hgb : ∀ s, |g s| ≤ 2 ∧ |deriv g s| ≤ 2)
    (hfg : ∀ s, g s - f s = c * Real.sin (s - θ)) :
    ∃ N ∈ 𝓝 (F.band i (s₀, 0)), ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ β γ : Fin (t + 1) → Circle → S,
        β i.castSucc = graphCircle (F.band i) (fun s => ε * f s) →
        γ i.castSucc = graphCircle (F.band i) (fun s => ε * g s) →
        ∀ u ∈ N, ∀ v ∈ N, u ∈ range (F.lower k) → u ∈ range (β i.castSucc) →
          v ∈ range (F.lower k) → v ∈ range (γ i.castSucc) →
          F.HasLocalTriangle β γ ε k i.castSucc u (F.band i (θ, ε * f θ)) v := by
  have hG := F.isBand i
  have ha := Diag.isCurveFamily_of_isSmoothEmbedding F.lower_isSmoothEmbedding F.lower_disjoint
  have hd : 0 < |s₀ - θ| := abs_pos.2 (sub_ne_zero.2 hne)
  have hgap : 0 < π - |s₀ - θ| := sub_pos.2 hs
  obtain ⟨σ, η, r₀, Ls, hηδ, hr₀δ, hσ₀⟩ := exists_isStrand_band hG ha h₀
    (F.lower_transverse_core k θ₀ i s₀ h₀) (δ := min (min (|s₀ - θ| / 2) ((π - |s₀ - θ|) / 2)) 1)
    (lt_min (lt_min (half_pos hd) (half_pos hgap)) one_pos)
  have hη := hσ₀.width_pos
  have hηd : η < |s₀ - θ| := by
    linarith [hηδ.trans ((min_le_left _ _).trans (min_le_left _ _))]
  have hηπ : η ≤ (π - |s₀ - θ|) / 2 := hηδ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hLs : 0 ≤ Ls :=
    (abs_nonneg _).trans (hσ₀.deriv_le 0 ⟨by linarith [hσ₀.height_pos], hσ₀.height_pos⟩)
  obtain ⟨r, hr, hrr, hσ, hnear⟩ := hσ₀.exists_mono_near
  have hr1 : r ≤ 1 := hrr.trans (hr₀δ.trans (min_le_right _ _))
  set B : Set (ℝ × ℝ) := Ioo (s₀ - η / 4) (s₀ + η / 4) ×ˢ Ioo (-r) r
  have hB1 : ∀ p ∈ B, |p.2| < 1 := fun p hp => (abs_lt.2 hp.2).trans_le hr1
  refine ⟨F.band i '' B, (isOpen_image_of_isLocalDiffeomorphAt (isOpen_Ioo.prod isOpen_Ioo)
      fun p hp => hG.isLocalDiffeomorphAt p (hB1 p hp)).mem_nhds
      ⟨(s₀, 0), ⟨⟨by linarith, by linarith⟩, by linarith, hr⟩, rfl⟩,
    min (r / 16) (1 / (16 * (Ls + 1))), lt_min (by linarith) (by positivity),
    fun ε hε hlt β γ hβ hγ u hu v hv huα huβ hvα hvγ => ?_⟩
  obtain ⟨hεr, hεL⟩ := lt_min_iff.1 hlt
  have hL : Ls * (2 * ε) ≤ 1 / 8 := by
    rw [lt_div_iff₀ (by positivity)] at hεL
    nlinarith
  have hsm : ∀ {h : ℝ → ℝ}, (∀ s, |h s| ≤ 2) → ∀ s, |ε * h s| < r / 8 := fun hb s => by
    rw [abs_mul, abs_of_pos hε]
    nlinarith [hb s]
  have hder : ∀ {h : ℝ → ℝ}, ContDiff ℝ ∞ h → ∀ s, deriv (fun s => ε * h s) s = ε * deriv h s :=
    fun hh s => ((hh.differentiable (by simp) s).hasDerivAt.const_mul ε).deriv
  have hsm' : ∀ {h : ℝ → ℝ}, (∀ s, |h s| ≤ 2) → ∀ s, |ε * h s| < 1 := fun hb s =>
    (hsm hb s).trans_le (by linarith)
  have hfb' : ∀ s, |f s| ≤ 2 := fun s => (hfb s).1.trans one_le_two
  have hgb' : ∀ s, |g s| ≤ 2 := fun s => (hgb s).1
  have hper : ∀ {h : ℝ → ℝ}, Periodic h (2 * π) → Periodic (fun s => ε * h s) (2 * π) :=
    fun hh s => by simp only [hh s]
  obtain ⟨p, hp, rfl⟩ := hu
  obtain ⟨p', hp', rfl⟩ := hv
  rw [hβ] at huβ
  rw [hγ] at hvγ
  have ep : p = (p.1, ε * f p.1) := F.eq_of_mem_graphCircle i (hper hfp) (hsm' hfb') (hB1 p hp) huβ
  have ep' : p' = (p'.1, ε * g p'.1) :=
    F.eq_of_mem_graphCircle i (hper hgp) (hsm' hgb') (hB1 p' hp') hvγ
  have hsd := abs_lt.1 hs
  have hd1 := le_abs_self (s₀ - θ)
  have hd2 := neg_le_abs (s₀ - θ)
  set L := min θ (s₀ - η) with hLdef
  set R := max θ (s₀ + η) with hRdef
  have hI : ∀ s ∈ Icc L R, |s - θ| < π := fun s hs => by
    refine abs_lt.2 ⟨?_, ?_⟩
    · have : θ - π < L := lt_min (by linarith [Real.pi_pos]) (by linarith)
      linarith [hs.1]
    · have : R < θ + π := max_lt (by linarith [Real.pi_pos]) (by linarith)
      linarith [hs.2]
  have hLR : θ - π < L ∧ R < θ + π ∧ R < L + π := by
    refine ⟨lt_min (by linarith [Real.pi_pos]) (by linarith),
      max_lt (by linarith [Real.pi_pos]) (by linarith), max_lt ?_ ?_⟩ <;>
      rw [hLdef, ← min_add_add_right] <;> refine lt_min ?_ ?_ <;> linarith [Real.pi_pos]
  have h0' : ε * g θ = ε * f θ := by
    rw [show g θ = f θ by linarith [hfg θ, show c * Real.sin (θ - θ) = 0 by simp]]
  have hgd : deriv g θ = deriv f θ + c := by
    have h1 : HasDerivAt (fun s => c * Real.sin (s - θ)) (c * (Real.cos (θ - θ) * 1)) θ :=
      (((hasDerivAt_id θ).sub_const θ).sin).const_mul c
    have h2 := (hg.differentiable (by simp) θ).hasDerivAt.sub
      (hf.differentiable (by simp) θ).hasDerivAt
    have := h2.unique (h1.congr_of_eventuallyEq (Eventually.of_forall hfg))
    simp only [sub_self, Real.cos_zero, mul_one] at this
    linarith
  obtain ⟨K, E, Φ, Ψ, φ, hreg, hK, hm, hI', h1⟩ := exists_shearedRegion (G := F.band i)
    (lo := θ - π) (hi := θ + π) (L := L) (R := R) (ρ := 1)
    (fun p hp => hG.isLocalDiffeomorphAt p (abs_lt.2 hp.2))
    (fun p hp q hq e => hG.eq_of_abs_lt (abs_lt.2 hp.2) (abs_lt.2 hq.2) e
      (abs_lt.2 ⟨by linarith [hp.1.1, hq.1.2], by linarith [hp.1.2, hq.1.1]⟩))
    (fun p hp => by
      rw [bandArea_self ((hG.isLocalDiffeomorphAt p (abs_lt.2 hp.2)).mdifferentiableAt (by simp))]
      exact F.band_pos i p (abs_lt.2 hp.2))
    hLR.1 hLR.2.1 ha hσ hr1 hnear
    (fun s hs => ⟨(min_le_right _ _).trans hs.1, hs.2.trans (le_max_right _ _)⟩)
    ⟨min_le_left _ _, le_max_left _ _⟩ hηd (f := fun s => ε * f s) (g := fun s => ε * g s)
    (contDiff_const.mul hf) ((contDiff_const.mul hg).of_le (by simp)) h0'
    (by rw [hder hf, hder hg, hgd]; nlinarith [mul_pos hε hc])
    (fun s hs hne' => by
      rw [← mul_sub, hfg, mul_left_comm]
      refine mul_pos hε ?_
      rw [mul_left_comm]
      exact mul_pos hc (mul_sin_sub_pos (hI s hs) hne'))
    (fun s _ => ⟨hsm hfb' s, hsm hgb' s⟩) (τ := 2 * ε)
    (fun s _ => by
      rw [hder hf, hder hg, abs_mul, abs_mul, abs_of_pos hε]
      exact ⟨by nlinarith [(hfb s).2], by nlinarith [(hgb s).2]⟩)
    hL (β := β i.castSucc) (γ := γ i.castSucc)
    (fun s _ => hβ ▸ F.runsAlong_graphCircle i (hper hfp) ((hf.differentiable (by simp)).const_mul ε) s)
    (fun s _ => hγ ▸ F.runsAlong_graphCircle i (hper hgp) ((hg.differentiable (by simp)).const_mul ε) s)
    (fun q hq hm => congrArg Prod.snd (F.eq_of_mem_graphCircle i (hper hfp) (hsm' hfb')
      ((abs_lt.2 hq.2).trans_le hr1) (hβ ▸ hm)))
    (fun q hq hm => congrArg Prod.snd (F.eq_of_mem_graphCircle i (hper hgp) (hsm' hgb')
      ((abs_lt.2 hq.2).trans_le hr1) (hγ ▸ hm)))
    (s₁ := p.1) (s₂ := p'.1) (abs_lt.2 ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩)
    (ep ▸ mem_iUnion.2 ⟨k, huα⟩) (abs_lt.2 ⟨by linarith [hp'.1.1], by linarith [hp'.1.2]⟩)
    (ep' ▸ hvα) (by rw [hγ, ← ep']; exact hvγ)
  refine ⟨K, E, Φ, Ψ, φ, hreg, by rw [hm, ← ep], h1, by rw [hI', ← ep'], fun i' hi' => ?_,
    fun hl => absurd hl (Fin.castSucc_ne_last i)⟩
  obtain rfl : i' = i := Fin.castSucc_injective t hi'.symm
  refine ⟨L, R, hLR.2.2, hK.trans (image_mono fun q hq => ⟨hq.1, abs_le.1 ?_⟩)⟩
  have a1 : |ε * f q.1| ≤ ε := by
    rw [abs_mul, abs_of_pos hε]
    exact mul_le_of_le_one_right hε.le (hfb q.1).1
  have a2 : |ε * g q.1 - ε * f q.1| ≤ 2 * ε := by
    rw [← mul_sub, hfg, abs_mul, abs_mul, abs_of_pos hε, abs_of_pos hc]
    nlinarith [mul_le_of_le_one_right hc.le (Real.abs_sin_le_one (q.1 - θ))]
  calc |q.2| ≤ |q.2 - ε * f q.1| + |ε * f q.1| := by
        simpa using abs_add_le (q.2 - ε * f q.1) (ε * f q.1)
    _ ≤ 3 * ε := by linarith [hq.2]

/-- **The triangles of both maps in a tunnel.**  Next to a crossing of a lower circle with the core
the crossings with the circles of each map are joined through the point of the top. -/
theorem exists_bandTriangles (i : Fin t) {k : Fin (t + 1)} {p : S} (hpk : p ∈ range (F.lower k))
    (hpi : p ∈ range (F.meridianSystem i.castSucc)) :
    ∃ N ∈ 𝓝 p, ∃ ε₀ > 0, ∀ ε (hε : 0 < ε) (hε' : ε ≤ 1), ε < ε₀ →
      (∀ v ∈ N, v ∈ range (F.lower k) → v ∈ range (F.middleSystem hε hε' i.castSucc) →
        F.HasLocalTriangle F.meridianSystem (F.middleSystem hε hε') ε k i.castSucc p
          (F.band i (0, 0)) v) ∧
      ∀ u ∈ N, ∀ v ∈ N, u ∈ range (F.lower k) → u ∈ range (F.middleSystem hε hε' i.castSucc) →
        v ∈ range (F.lower k) → v ∈ range (F.longitudeSystem ε i.castSucc) →
          F.HasLocalTriangle (F.middleSystem hε hε') (F.longitudeSystem ε) ε k i.castSucc u
            (F.band i (π / 2, ε)) v := by
  obtain ⟨u₀, rfl⟩ := hpk
  obtain ⟨θ₀, rfl⟩ := Circle.exp_surjective u₀
  have hcore : F.meridianSystem i.castSucc = graphCircle (F.band i) 0 := by
    simp [meridianSystem]
  rw [hcore, F.range_band_graph i fun _ => rfl] at hpi
  obtain ⟨s, hs⟩ := hpi
  -- a representative next to an angle
  have hrep : ∀ θ : ℝ, (∀ x, Real.sin (x - θ) = 0 →
      F.band i (x, 0) ∉ circleSet F.lower) → ∃ s₀, |s₀ - θ| < π ∧ s₀ ≠ θ ∧
        F.lower k (Circle.exp θ₀) = F.band i (s₀, 0) := by
    intro θ hθ
    obtain ⟨y, hy, he⟩ := Periodic.exists_mem_Ico (f := fun x => F.band i (x, 0))
      (fun x => (F.isBand i).periodic x 0) Real.two_pi_pos s (θ - π)
    have hy' : F.lower k (Circle.exp θ₀) = F.band i (y, 0) := hs.symm.trans he
    have hsin : Real.sin (y - θ) ≠ 0 := fun h0 =>
      hθ y h0 (hy' ▸ mem_iUnion.2 ⟨k, mem_range_self _⟩)
    refine ⟨y, abs_lt.2 ⟨lt_of_le_of_ne (by linarith [hy.1]) fun e => hsin ?_,
      by linarith [hy.2]⟩, fun e => hsin (by simp [e]), hy'⟩
    rw [← e, Real.sin_neg, Real.sin_pi, neg_zero]
  obtain ⟨s₁, hs₁, hne₁, h₁⟩ := hrep 0 fun x hx =>
    F.lower_avoids_phases i x (Or.inl (by simpa using hx))
  obtain ⟨s₂, hs₂, hne₂, h₂⟩ := hrep (π / 2) fun x hx =>
    F.lower_avoids_phases i x (Or.inr (Or.inl (by
      rw [Real.sin_sub_pi_div_two] at hx
      exact neg_eq_zero.1 hx)))
  have hsin : ∀ x, |Real.sin x| ≤ 1 ∧ |deriv Real.sin x| ≤ 2 := fun x =>
    ⟨Real.abs_sin_le_one x, by
      rw [Real.deriv_sin]; exact (Real.abs_cos_le_one x).trans one_le_two⟩
  have hthird : ∀ x, |2 * Real.sin (x - π / 3)| ≤ 2 ∧
      |deriv (fun x => 2 * Real.sin (x - π / 3)) x| ≤ 2 := fun x => by
    have hd : HasDerivAt (fun x => 2 * Real.sin (x - π / 3)) (2 * Real.cos (x - π / 3)) x := by
      simpa using ((hasDerivAt_id' x).sub_const (π / 3)).sin.const_mul 2
    rw [hd.deriv, abs_mul, abs_mul, abs_two]
    exact ⟨mul_le_of_le_one_right two_pos.le (Real.abs_sin_le_one _),
      mul_le_of_le_one_right two_pos.le (Real.abs_cos_le_one _)⟩
  have hper : Periodic (fun x => 2 * Real.sin (x - π / 3)) (2 * π) := fun x => by
    simp only [show x + 2 * π - π / 3 = x - π / 3 + 2 * π by ring, Real.sin_add_two_pi]
  obtain ⟨N₁, hN₁, ε₁, hε₁, hT₁⟩ := F.exists_waveTriangle i h₁ hs₁ hne₁ one_pos one_le_two
    (f := 0) (g := Real.sin) contDiff_const Real.contDiff_sin (fun _ => rfl) Real.sin_periodic
    (fun x => by simp) (fun x => ⟨(hsin x).1.trans one_le_two, (hsin x).2⟩) (fun x => by simp)
  obtain ⟨N₂, hN₂, ε₂, hε₂, hT₂⟩ := F.exists_waveTriangle i h₂ hs₂ hne₂
    (c := √3) (by norm_num) (Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩)
    (f := Real.sin) (g := fun x => 2 * Real.sin (x - π / 3)) Real.contDiff_sin
    (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_id.sub contDiff_const)))
    Real.sin_periodic hper hsin hthird fun x => by
      simpa using longitudeGraph_sub_middleGraph 1 x
  rw [← h₁] at hN₁
  rw [← h₂] at hN₂
  refine ⟨N₁ ∩ N₂, inter_mem hN₁ hN₂, min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε hε' hlt => ?_⟩
  obtain ⟨hlt₁, hlt₂⟩ := lt_min_iff.1 hlt
  have hm : F.middleSystem hε hε' i.castSucc =
      graphCircle (F.band i) fun x => ε * Real.sin x := by
    simp [middleSystem]
  have hl : F.longitudeSystem ε i.castSucc =
      graphCircle (F.band i) fun x => ε * (2 * Real.sin (x - π / 3)) := by
    simp only [longitudeSystem, Fin.snoc_castSucc]
    exact congrArg _ (funext fun x => by ring)
  have h0 : F.meridianSystem i.castSucc =
      graphCircle (F.band i) fun x => ε * (0 : ℝ → ℝ) x := by
    rw [hcore]
    exact congrArg _ (funext fun x => by simp)
  refine ⟨fun v hv hvk hvm => ?_, fun u hu v hv huk hum hvk hvl => ?_⟩
  · have hp : F.lower k (Circle.exp θ₀) ∈ range (F.meridianSystem i.castSucc) := by
      rw [hcore, F.range_band_graph i fun _ => rfl]
      exact ⟨s, hs⟩
    simpa using hT₁ ε hε hlt₁ _ _ h0 hm _ (mem_of_mem_nhds hN₁) v hv.1
      (mem_range_self _) hp hvk hvm
  · simpa using hT₂ ε hε hlt₂ _ _ hm hl u hu.2 v hv.2 huk hum hvk hvl

end TriangleFrame

end FloerAnalysis.Surgery

end

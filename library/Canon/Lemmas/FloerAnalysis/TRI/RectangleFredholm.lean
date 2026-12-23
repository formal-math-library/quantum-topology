/-
The linearised equation at a rectangle of a multi-diagram has the index of its class.
-/
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedFrameOperator
import Canon.Lemmas.FloerAnalysis.TRI.RectangleAugmentation
import Canon.Lemmas.FloerAnalysis.TRI.RectangleCoefficients
import Canon.Lemmas.FloerAnalysis.TRI.RectangleEndCoordinates
import Canon.Lemmas.FloerAnalysis.TRI.RectangleFramedSection
import Canon.Lemmas.FloerAnalysis.TRI.RectangleIndexBridge
import Canon.Lemmas.FloerAnalysis.TRI.RectangleSectionDecay

/-!
# The index of the linearised equation at a rectangle

In every chart family the equation at a fixed height linearised at a smooth rectangle of a family
with moved coordinates is, in the frame of the index bridge, the operator of a framed strip with
two punctures.  So it is Fredholm and its index is
`∑ ⌊φ₃ / π⌋ - ∑ ⌊φ₀ / π⌋ - ∑ ⌊φ₁ / π⌋ - ∑ ⌊φ₂ / π⌋ - 2 d`, which is the index of the class of the
rectangle.

## Main results

* `FloerAnalysis.MultiAnalyticData.hasRectangleFredholmIndex`: the linearisation is Fredholm of
  the index of the class.
-/

open Set Metric Filter HeegaardFloer HeegaardFloer.PathCoefficients
open scoped Manifold ContDiff Topology ENNReal Real
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FloerAnalysis.MultiAnalyticData

open Gauge GLUB IndexBridge

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l o : Fin N}
  (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o) (hio : i ≠ o)
  {P : Fin 4 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P m))
  {σ : Fin 4 → ℝ → ℝ} {J : RectangleFields D.Surface D.d}
  (hJ : IsMovedRectangleFamily Δ.nearDiagonal Δ.metric P σ J)
  {x y z v : SymmetricProductSpace D.Surface D.d} {h : ℝ}
  {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
  {W₀ : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)} {ρ R : ℝ}
  (H : IsRectangleChart (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) h x y z v Φ Ψ V W₀ ρ R)
  {Q : (ℝ × ℝ) × (Fin D.d → ℂ) → RealLinearMaps D.d} {f : ℝ × ℝ → Fin D.d → ℂ} {r r' T : ℝ}
  (hQ : IsStripFrame (rectangleStrip h) Φ Q f ρ r r') (hRT : R < T)
  (hQT : ∀ p ∈ rectangleStrip h, ∀ p' ∈ rectangleStrip h, RectangleEndEquiv h T p p' →
    ∀ w, Q (p, w) = Q (p', w))

include Δ hP hJ H hQ hRT hQT in
/-- **One end along a section**: the turned end and the limits of the frame. -/
theorem exists_rectangle_end (k : Fin 4) {lt : Filter ℝ} {U : Set ℝ} {W : ℝ × ℝ → ℝ × ℝ}
    {κ : ℝ × ℝ → ℂ} {θ : ℝ × ℝ → ℝ} {q₀ : SymmetricProductSpace D.Surface D.d}
    (he : IsStripEnd (rectangleStrip h) (fun q => J (h, trianglePoint q)) (P k) lt U W κ θ)
    (hequiv : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ U, ∀ t' ∈ U,
      RectangleEndEquiv h T (W (s, t)) (W (s, t')))
    {t₀ : ℝ} (ht₀ : t₀ ∈ U) (hq₀ : ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ U, Φ (W w, 0) = q₀)
    {φ : Fin D.d → ℝ}
    (hbridge : ∀ s ∈ Icc (0 : ℝ) 1, ∃ Q' B : RealLinearMaps D.d,
      HasDerivWithinAt (fun a => Q (W (a, t₀), 0)) Q' (Icc 0 1) s ∧
      HasFDerivAt (fun w => Punctured.cornerFactor
        (chartA Φ (fun _ => J (h, trianglePoint (W (s, t₀)))) (W (s, t₀), w)) (κ (s, t₀))
        (chartB Φ (fun _ => J (h, trianglePoint (W (s, t₀)))) (W (s, t₀), w))) B 0 ∧
      ∀ u, Q' u + B (Q (W (s, t₀), 0) u) = Q (W (s, t₀), 0) fun m => (φ m * Complex.I) * u m)
    (hf₀ : ∀ s ∈ Icc (0 : ℝ) 1,
      Tendsto (fun w => f (W w)) ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ lt) (𝓝 0) ∧
        Tendsto (fderivWithin ℝ (fun w => f (W w)) HeegaardFloer.strip)
          ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ lt) (𝓝 0)) :
    (∃ Jl, Punctured.IsTurnedEnd lt φ
      (fun q => stripStructure (rectangleStrip h) Φ Q (fun q => J (h, trianglePoint q)) f
        (q.1, W q.2))
      (fun w => Punctured.cornerFactor
        (stripStructure (rectangleStrip h) Φ Q (fun q => J (h, trianglePoint q)) f (1, W w)) (κ w) *
          stripTerm Φ Q (fun q => J (h, trianglePoint q)) f (W w)) Jl) ∧
      Punctured.HasFrameLimits lt fun w => Q (W w, f (W w)) := by
  have hWm : ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ U, W w ∈ rectangleStrip h := fun w hw => (he.point w hw).1
  have hc := H.isStaticChart hRT hWm hequiv
  have hQW : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ U, ∀ t' ∈ U, ∀ w, Q (W (s, t), w) = Q (W (s, t'), w) :=
    fun s hs t ht t' ht' =>
      hQT _ (hWm (s, t) ⟨hs, ht⟩) _ (hWm (s, t') ⟨hs, ht'⟩) (hequiv s hs t ht t' ht')
  have h1 : ((1, t₀) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ U := ⟨right_mem_Icc.2 zero_le_one, ht₀⟩
  obtain ⟨m, hm⟩ := exists_rectangle_edge_torus H (hWm _ h1) ((he.point _ h1).2 (Or.inr rfl))
  have hk₀ : q₀ ∈ torus (range ∘ D.curve m) :=
    hq₀ _ h1 ▸ hm 0 (mem_ball_self H.radius_pos) fun _ => Complex.zero_im
  have hJc := fun x₀ => contDiffOn_coefficients_family hJ.smooth x₀
  have hpt : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => (h, trianglePoint q)) (rectangleStrip h) :=
    contDiffOn_const.prodMk (contDiffOn_trianglePoint.mono sdiff_subset)
  refine ⟨⟨_, Δ.isTurnedEnd_strip hc hQ hQW
    (fun q hq hq' => exists_rectangle_edge_torus H hq hq')
    (fun τ hτ => isNearlySymmetricPathFor_const (hP k) hτ)
    (fun x₀ => contDiffOn_coefficients_family (hP k).1.2 x₀)
    (fun q hq => hJ.nearlySymmetric _ (trianglePoint_mem_domain H.height_pos hq))
    (fun x₀ => (hJc x₀).comp (f := fun b : (ℝ × ℝ) × (Fin D.d → ℂ) =>
        ((h, trianglePoint b.1), b.2))
      ((hpt.comp contDiffOn_fst fun b hb => hb.1).prodMk contDiffOn_snd)
      fun b hb => ⟨trianglePoint_mem_domain H.height_pos hb.1, hb.2⟩)
    he ht₀ hk₀ hq₀ hbridge hf₀⟩, ?_⟩
  exact he.hasFrameLimits_frame hQ hQW ht₀ hf₀ fun s hs =>
    let ⟨Q', _, hQ', _⟩ := hbridge s hs; ⟨Q', hQ'⟩

variable {φ : Fin 4 → Fin D.d → ℝ}
  (hend : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (t : ℝ) (ψ : Fin D.d → ℝ),
    T ≤ t ∧ ψ = φ 3 ∨ t ≤ -T ∧ ψ = φ 0 →
    ∀ Jp : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d),
    ∃ Q' B : RealLinearMaps D.d,
      HasDerivWithinAt (fun a => Q ((a, t), 0)) Q' (Icc 0 1) s ∧
      HasFDerivAt (fun w => chartB Φ Jp ((s, t), w)) B 0 ∧
      ∀ u, Q' u + B (Q ((s, t), 0) u) = Q ((s, t), 0) fun k => (ψ k * Complex.I) * u k)
  (hcor : ∀ (τ : ℝ) (ψ : Fin D.d → ℝ), τ = 0 ∧ ψ = φ 1 ∨ τ = h ∧ ψ = φ 2 →
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, t ≤ -T → ∀ x₀, x₀ = holoMap (cornerInv τ) (s, t) →
    ∀ Jp : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d),
    (∀ w u, flatPath Jp x₀.1 w (flatPath Jp x₀.1 w u) = -u) → ∃ Q' B : RealLinearMaps D.d,
      HasDerivWithinAt (fun a => Q (holoMap (cornerInv τ) (a, t), 0)) Q' (Icc 0 1) s ∧
      HasFDerivAt (fun w => Punctured.cornerFactor (chartA Φ Jp (x₀, w))
        (cornerDeriv τ (Complex.equivRealProdCLM.symm x₀))⁻¹ (chartB Φ Jp (x₀, w))) B 0 ∧
      ∀ u, Q' u + B (Q (x₀, 0) u) = Q (x₀, 0) fun k => (ψ k * Complex.I) * u k)
  {K κ₀ : ℝ} (hκ : 0 < κ₀) (hf : Punctured.HasPuncturedDecay ({0, h} : Finset ℝ) K κ₀ f)

include Δ hP hJ H hQ hRT hQT hend hcor hκ hf in
/-- **The framed strip along a section from the bridge**, with the frame as gauge. -/
theorem isFramedStrip_rectangle_of_bridge :
    Punctured.IsFramedStrip ({0, h} : Finset ℝ)
        (stripStructure (rectangleStrip h) Φ Q (fun q => J (h, trianglePoint q)) f)
        (stripTerm Φ Q (fun q => J (h, trianglePoint q)) f) (φ 3) (φ 0)
        (fun c => if (c : ℝ) = 0 then φ 1 else φ 2) ∧
      Punctured.IsScaledGauge ({0, h} : Finset ℝ) (fun q => Q (q, f q)) ∧
      Punctured.IsScaledGauge ({0, h} : Finset ℝ) fun q => Ring.inverse (Q (q, f q)) := by
  have hh := H.height_pos
  have hR := H.time_nonneg
  have hlim := fun s : ℝ => hf.tendsto_zero hκ s
  have hone : ∀ a : RealLinearMaps D.d, Punctured.cornerFactor a 1 = 1 := fun a =>
    ContinuousLinearMap.ext fun w => by simp [Punctured.cornerFactor_apply]
  obtain ⟨M, hTM, hM, ⟨θp, hep⟩, ⟨θm, hem⟩, hEM⟩ := exists_rectangleEnd_main hh hJ T
  have htp : M + 1 ∈ Ioi M := lt_add_one M
  have htm : -(M + 1) ∈ Iio (-M) := neg_lt_neg (lt_add_one M)
  have hbp : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (t : ℝ) (ψ : Fin D.d → ℝ),
      T ≤ t ∧ ψ = φ 3 ∨ t ≤ -T ∧ ψ = φ 0 → ∃ Q' B : RealLinearMaps D.d,
      HasDerivWithinAt (fun a => Q (id (a, t), 0)) Q' (Icc 0 1) s ∧
      HasFDerivAt (fun w => Punctured.cornerFactor
        (chartA Φ (fun _ => J (h, trianglePoint (id (s, t)))) (id (s, t), w)) 1
        (chartB Φ (fun _ => J (h, trianglePoint (id (s, t)))) (id (s, t), w))) B 0 ∧
      ∀ u, Q' u + B (Q (id (s, t), 0) u) = Q (id (s, t), 0) fun k => (ψ k * Complex.I) * u k :=
    fun s hs t ψ ht => by
      simpa [Punctured.cornerFactor_apply] using
        hend s hs t ψ ht fun _ => J (h, trianglePoint (s, t))
  obtain ⟨⟨Jp, hp⟩, hgp⟩ := Δ.exists_rectangle_end hP hJ H hQ hRT hQT 3 hep
    (fun s _ t ht t' ht' => hEM _ (Or.inl rfl) s t ht t' ht') htp
    (fun w hw => H.zero_pos w (H.zero_mem (hep.point w hw).1) (by linarith [mem_Ioi.1 hw.2]))
    (φ := φ 3) (fun s hs => hbp s hs _ _ (Or.inl ⟨by linarith, rfl⟩))
    fun s _ => (hlim s).1 atTop (Or.inl rfl)
  obtain ⟨⟨Jm, hm⟩, hgm⟩ := Δ.exists_rectangle_end hP hJ H hQ hRT hQT 0 hem
    (fun s _ t ht t' ht' => hEM _ (Or.inr rfl) s t ht t' ht') htm
    (fun w hw => H.zero_neg w (H.zero_mem (hem.point w hw).1) (by linarith [mem_Iio.1 hw.2]))
    (φ := φ 0) (fun s hs => hbp s hs _ _ (Or.inr ⟨by linarith, rfl⟩))
    fun s _ => (hlim s).1 atBot (Or.inr rfl)
  have hc : ∀ (c : ℝ) (k : Fin 4), c = 0 ∧ k = 1 ∨ c = h ∧ k = 2 →
      (∃ Jl, Punctured.IsTurnedEnd atBot (φ k)
        (Punctured.cornerPull c
          (stripStructure (rectangleStrip h) Φ Q (fun q => J (h, trianglePoint q)) f))
        (Punctured.cornerPullTerm c
          (stripStructure (rectangleStrip h) Φ Q (fun q => J (h, trianglePoint q)) f)
          (stripTerm Φ Q (fun q => J (h, trianglePoint q)) f)) Jl) ∧
      Punctured.HasFrameLimits atBot fun w =>
        Q (holoMap (cornerInv c) w, f (holoMap (cornerInv c) w)) := by
    intro c k hck
    obtain ⟨M', hTM', hM', ⟨θ, he⟩, hE⟩ := exists_rectangleEnd_corner hh hJ T hck
    have ht : -(M' + 1) ∈ Iio (-M') := neg_lt_neg (lt_add_one M')
    have hcC : c ∈ ({0, h} : Finset ℝ) := by rcases hck with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp
    have hq₀ : ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ Iio (-M'),
        Φ (holoMap (cornerInv c) w, 0) = ![x, y, z, v] k := fun w hw => by
      have hp := (he.point w hw).1
      have hw2 := mem_Iio.1 hw.2
      have hco : holoMap (cornerMap c) (holoMap (cornerInv c) w) = w := by
        rw [← cornerCoordAt_eq, cornerCoordAt, holoMap_cornerInv_eq,
          show holoMap (cornerInv 0) w + (0, c) + (0, -c) = holoMap (cornerInv 0) w by ext <;> simp]
        exact (cornerInv_point hw.1 (by linarith : w.2 < 0)).2.1
      rcases hck with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact H.zero_origin _ hp (by rw [hco]; linarith)
      · exact H.zero_height _ hp (by rw [hco]; linarith)
    exact Δ.exists_rectangle_end hP hJ H hQ hRT hQT k he hE ht hq₀ (φ := φ k)
      (fun s hs => hcor c (φ k) (by
          rcases hck with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp) s hs _ (by linarith) _ rfl _
        fun w u => (hJ.nearlySymmetric _ (trianglePoint_mem_domain hh
          (he.point (s, -(M' + 1)) ⟨hs, ht⟩).1)).1.1 0 (left_mem_Icc.2 zero_le_one) w u)
      fun s _ => (hlim s).2 c hcC
  refine Δ.isFramedStrip_rectangle H hJ hQ ⟨Jp, by simpa [hone] using hp⟩
    ⟨Jm, by simpa [hone] using hm⟩ (fun c k hck => (hc c k hck).1) hgp hgm fun c hcm => ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at hcm
  rcases hcm with e | e
  exacts [(hc c 1 (Or.inl ⟨e, rfl⟩)).2, (hc c 2 (Or.inr ⟨e, rfl⟩)).2]

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)

include Δ hij hjl hlo hio hP hp hp' in
/-- **The linearised equation at a rectangle of a multi-diagram is Fredholm and has the index of
the class.** -/
theorem hasRectangleFredholmIndex (σ : Fin 4 → ℝ → ℝ) :
    HasRectangleFredholmIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) Δ.nearDiagonal
      Δ.metric P σ p := by
  intro J hJ x y z v h hC u hh5 hs Φ Ψ V₀ W₀ ρ R H ξ hξ
  obtain ⟨r', hr', hle⟩ := hξ.exists_norm_rep_le H.radius_pos
  obtain ⟨r, hr'r, hrρ⟩ := exists_between (max_lt hr' H.radius_pos)
  have hr0 : 0 < r := (le_max_right _ _).trans_lt hr'r
  obtain ⟨Q, T₁, φ, hT₁, -, hQs, hQf, hQT, hQr, hφ, hend, hcor, hμ⟩ :=
    exists_rectangle_bridge (Nat.one_le_iff_ne_zero.2 D.d_pos.ne') (D.isCurveFamily_curve i)
      (D.isCurveFamily_curve j) (D.isCurveFamily_curve l) (D.isCurveFamily_curve o)
      (D.transverse i j hij) (D.transverse j l hjl) (D.transverse l o hlo)
      (D.transverse i o hio) H hr0.le hrρ
  obtain ⟨hfs, K, κ₀, hκ, hdec⟩ :=
    Δ.exists_hasPuncturedDecay_rectangle hij hjl hlo hio hP hJ hs H hξ
  set f := Punctured.rep ξ with hf
  have hpunc := rectangleStrip_eq h
  have hQ : IsStripFrame (rectangleStrip h) Φ Q f ρ r r' :=
    { radius_pos := hr0
      radius_lt := hrρ
      value_lt := (le_max_left _ _).trans_lt hr'r
      norm_le := hle
      smooth := hfs
      real := fun q hq he m => Punctured.rep_mem_edge ξ he m
      frame_smooth := hQs
      frame := hQf
      frame_real := hQr }
  obtain ⟨hstrip, hG, hG'⟩ :=
    Δ.isFramedStrip_rectangle_of_bridge hP hJ H hQ hT₁ hQT hend hcor hκ hdec
  obtain ⟨R', hco⟩ := (Δ.hasRectangleCoefficients hij hjl hlo P σ).exists_fixed_height hh5 H
    isOpen_univ (hJ.isSmoothRectangleFamilies 0)
  have hmem : ∀ q ∈ openStrip, q ∈ rectangleStrip h := fun q hq =>
    openStrip_subset_rectangleStrip h hq
  have hnhds : ∀ q ∈ openStrip, triangleStrip ∈ 𝓝 q := fun q hq =>
    mem_of_superset (isOpen_openStrip.mem_nhds hq) fun q' hq' =>
      (mem_triangleStrip_of_rectangleStrip (hmem q' hq')).1
  have hGu : ∀ q ∈ openStrip, IsUnit (Q (q, f q)) := fun q hq =>
    (hQf (q, f q) ⟨hmem q hq, (hQ.mem_ball q).1⟩).1
  have hψ : ∀ (c : ({0, h} : Finset ℝ)) (k : Fin D.d) (n : ℤ),
      (if (c : ℝ) = 0 then φ 1 else φ 2) k ≠ n * π := fun c k n => by
    split_ifs <;> exact hφ _ k n
  have key := hstrip.isFredholm_index_of_frame hp hp' (hφ 3) (hφ 0) hψ hco
    (z := ((0 : EuclideanSpace ℝ (Fin 0)), ξ)) ⟨mem_univ _, r', hr', hle⟩
    ((hfs.of_le (by simp)).mono fun q hq => hmem q hq) hG hG' hGu (fun q hq => ?_) fun q hq => ?_
  · refine ⟨key.1, fun hh hu μ hiu => ?_⟩
    rw [key.2, (hμ u f hh hu hξ μ).1 hiu]
    rw [Finset.sum_coe_sort ({0, h} : Finset ℝ)
        (fun c => ∑ k, ⌊(if c = 0 then φ 1 else φ 2) k / π⌋),
      Finset.sum_pair hh.ne, Finset.card_pair hh.ne, if_pos rfl, if_neg hh.ne']
    push_cast
    ring
  · rw [stripStructure_of_mem (hmem q hq),
      Δ.scaledFrame_one (hJ.nearlySymmetric _ (trianglePoint_mem_domain H.height_pos (hmem q hq))),
      ← mul_assoc, ← mul_assoc, Ring.mul_inverse_cancel _ (hGu q hq), one_mul]
    rfl
  · rw [stripTerm, frameTerm, ← mul_assoc, Ring.mul_inverse_cancel _ (hGu q hq), one_mul,
      sectionTerm, fderivWithin_of_mem_nhds (hnhds q hq), fderivWithin_of_mem_nhds (hnhds q hq)]
    rfl

end FloerAnalysis.MultiAnalyticData

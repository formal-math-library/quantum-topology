/-
A lower circle of a diagram translated to its right in a band.
-/
import Canon.Lemmas.FloerAnalysis.BP.FingerDisc
import Canon.Lemmas.FloerAnalysis.BP.WithLower
import Canon.Lemmas.FloerAnalysis.MOV.GeneralPosition
import Canon.Lemmas.Manifold.CircleVelocity

/-!
# Translating a lower circle in a band

A lower circle has band coordinates off any closed set that it misses.  A straight segment of a
disc in it can be made to have its right hand side at positive heights.  For almost every small
height the translate of the circle is transverse to given curves, so that it can replace the
circle, and it is reached through disjoint circles.

## Main results

* `FloerAnalysis.BP.exists_band_of_lower`: the band.
* `FloerAnalysis.BP.exists_band_side`: heights along a straight segment.
* `FloerAnalysis.BP.exists_small_height`: transverse translates.
* `FloerAnalysis.BP.isLowerFamily_translate`, `FloerAnalysis.BP.isSmoothCircleIsotopy_translate`.
-/

open Set Function Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FloerAnalysis.BP

open Isotopy (IsBand)

/-- Band coordinates with the heights negated. -/
theorem isBand_flip {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    {G : ℝ × ℝ → S} (hG : IsBand G) : IsBand fun p => G (p.1, -p.2) := by
  let A : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
    (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.neg ℝ)
  have hA : ∀ p, A p = (p.1, -p.2) := fun p => by simp [A]
  refine ⟨hG.contMDiff.comp (contDiff_fst.prodMk contDiff_snd.neg).contMDiff,
    fun s t => hG.periodic s (-t), fun p hp => ?_, fun p q hp hq h => ?_⟩
  · have hd : Bijective (fderiv ℝ (A : ℝ × ℝ → ℝ × ℝ) p) := by
      rw [A.fderiv]
      exact A.bijective
    have h1 := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y => A.contDiff.contMDiff y)
      (x := p) (by rw [mfderiv_eq_fderiv]; exact hd)
    have h2 := IsLocalDiffeomorphAt.comp 𝓘(ℝ, ℂ) S h1
      (hG.isLocalDiffeomorphAt (A p) (by rw [hA]; simpa using hp))
    rwa [show (G ∘ (A : ℝ × ℝ → ℝ × ℝ)) = fun p => G (p.1, -p.2) from funext fun p => by
      simp [hA]] at h2
  · obtain ⟨h1, k, hk⟩ := hG.injective (p.1, -p.2) (q.1, -q.2) (by simpa using hp)
      (by simpa using hq) h
    exact ⟨neg_injective h1, k, hk⟩

/-- A lower circle has a band off a closed set that it misses, the other lower circles and the
basepoints. -/
theorem exists_band_of_lower (D : PointedDiagram) (j : Fin D.d) {K : Set D.Surface}
    (hK : IsClosed K) (hjK : Disjoint (range (D.lower j)) K) :
    ∃ G : ℝ × ℝ → D.Surface, IsBand G ∧ (range fun s => G (s, 0)) = range (D.lower j) ∧
      ∀ p : ℝ × ℝ, |p.2| < 1 →
        G p ∉ K ∧ G p ∉ range D.w ∧ ∀ i, i ≠ j → G p ∉ range (D.lower i) := by
  set γ : ℝ → D.Surface := fun θ => D.lower j (Circle.exp θ) with hγ
  have hs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ γ :=
    (D.lower_isSmoothEmbedding j).contMDiff.comp contMDiff_circleExp
  have hne : ∀ s, curveVelocity γ s ≠ 0 := fun s => by
    rw [RegionIndex.curveVelocity_comp_exp (D.isCurveFamily_lower.contMDiff j)]
    exact D.isCurveFamily_lower.velocity_ne_zero j _
  have hinj : ∀ s t, γ s = γ t → ∃ m : ℤ, s - t = m * (2 * Real.pi) := fun s t h => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (D.isCurveFamily_lower.injective j h)
    exact ⟨m, by linarith⟩
  have hrange : range γ = range (D.lower j) := Circle.exp_surjective.range_comp (D.lower j)
  set K' : Set D.Surface := K ∪ range D.w ∪ ⋃ i, ⋃ (_ : i ≠ j), range (D.lower i)
  have hK' : IsClosed K' := (hK.union (finite_range D.w).isClosed).union
    (isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun _ =>
      (D.isClosed_circles i).1)
  have hdis : Disjoint (range γ) K' := by
    rw [hrange]
    simp only [K', disjoint_union_right, disjoint_iUnion_right]
    exact ⟨⟨hjK, disjoint_left.2 fun x hx ⟨m, hm⟩ =>
      (D.w_notMem_circle m j).1 (hm ▸ hx)⟩, fun i hi => D.lower_disjoint hi.symm⟩
  obtain ⟨G, hG, hG0, hGK, -⟩ := Isotopy.exists_isBand (n := Unit) (fun _ => hs)
    (fun _ => fun θ => by simp only [hγ, Circle.periodic_exp θ]) (fun _ => hne) (fun _ => hinj)
    (fun a b h => absurd (Subsingleton.elim a b) h) hK' (fun _ => hdis)
  refine ⟨G (), hG (), ?_, fun p hp => ?_⟩
  · rw [← hrange]
    exact congrArg range (funext fun s => hG0 () s)
  · have := hGK () p hp
    simp only [K', mem_union, mem_iUnion, not_or, not_exists] at this
    exact ⟨this.1.1, this.1.2, this.2⟩

/-- The height of a point in a band. -/
def bandHeight {S : Type*} (G : ℝ × ℝ → S) (x : S) : ℝ :=
  (invFunOn G {q | |q.2| < 1} x).2

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {G : ℝ × ℝ → S}

omit [RiemannSurface S] in
/-- The height is the second coordinate. -/
theorem bandHeight_apply (hG : IsBand G) {q : ℝ × ℝ} (hq : |q.2| < 1) :
    bandHeight G (G q) = q.2 := by
  have hm : |(invFunOn G {q | |q.2| < 1} (G q)).2| < 1 :=
    invFunOn_mem (f := G) (s := {r : ℝ × ℝ | |r.2| < 1}) ⟨q, hq, rfl⟩
  exact (hG.injective _ q hm hq
    (invFunOn_eq (f := G) (s := {r : ℝ × ℝ | |r.2| < 1}) ⟨q, hq, rfl⟩)).1

omit [RiemannSurface S] in
/-- The band is open. -/
theorem isOpen_band (hG : IsBand G) : IsOpen (G '' {q | |q.2| < 1}) :=
  Manifold.isOpen_image_of_isLocalDiffeomorphAt
    (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const) hG.isLocalDiffeomorphAt

omit [RiemannSurface S] in
/-- The height is continuous in the band. -/
theorem continuousOn_bandHeight (hG : IsBand G) :
    ContinuousOn (bandHeight G) (G '' {q | |q.2| < 1}) := by
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨Φ, hqΦ, hΦ⟩ := hG.isLocalDiffeomorphAt q hq
  have hO : IsOpen (Φ.source ∩ {q : ℝ × ℝ | |q.2| < 1}) :=
    Φ.open_source.inter (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const)
  have hN : Φ '' (Φ.source ∩ {q : ℝ × ℝ | |q.2| < 1}) ∈ 𝓝 (G q) := by
    rw [hΦ hqΦ]
    exact Φ.toOpenPartialHomeomorph.image_mem_nhds hqΦ (hO.mem_nhds ⟨hqΦ, hq⟩)
  have hcs : ContinuousAt (Φ.symm : S → ℝ × ℝ) (G q) := by
    refine Φ.toOpenPartialHomeomorph.continuousAt_symm ?_
    rw [hΦ hqΦ]
    exact Φ.map_source hqΦ
  refine ((continuous_snd.continuousAt.comp hcs).congr ?_).continuousWithinAt
  filter_upwards [hN] with x hx
  obtain ⟨r, ⟨hrΦ, hr1⟩, rfl⟩ := hx
  show (Φ.symm (Φ r)).2 = bandHeight G (Φ r)
  conv_rhs => rw [← hΦ hrΦ, bandHeight_apply hG hr1]
  exact congrArg Prod.snd (Φ.left_inv hrΦ)

/-- **Sides along a straight segment.**  Let the core of a band meet the rectangle
`[c - w, c + w] × [-L, L]` of a disc in its middle vertical.  After possibly negating the heights,
in a narrower rectangle the points to the right have positive and those to the left negative
height. -/
theorem exists_band_side (hG : IsBand G) {φ : ℂ → S} {O : Set ℂ} (hφ : IsDisc φ O)
    {c w L : ℝ} (hw : 0 < w) (hL : 0 < L) (hbox : Icc (c - w) (c + w) ×ℂ Icc (-L) L ⊆ O)
    (hcore : ∀ z ∈ Icc (c - w) (c + w) ×ℂ Icc (-L) L,
      φ z ∈ (range fun s => G (s, 0)) ↔ z.re = c) :
    ∃ G' : ℝ × ℝ → S, (G' = G ∨ G' = fun p => G (p.1, -p.2)) ∧ IsBand G' ∧
      ∃ η, 0 < η ∧ η ≤ w ∧ ∀ z ∈ Icc (c - η) (c + η) ×ℂ Icc (-L) L,
        φ z ∈ G' '' {q | |q.2| < 1} ∧ (c < z.re → 0 < bandHeight G' (φ z)) ∧
          (z.re < c → bandHeight G' (φ z) < 0) := by
  set B : Set ℂ := Icc (c - w) (c + w) ×ℂ Icc (-L) L
  have hseg : ∀ z : ℂ, z.re = c → z.im ∈ Icc (-L) L → z ∈ B := fun z h1 h2 =>
    ⟨⟨by linarith, by linarith⟩, h2⟩
  -- a thin rectangle inside the band
  set V : Set ℂ := O ∩ φ ⁻¹' (G '' {q | |q.2| < 1})
  have hV : IsOpen V :=
    hφ.contMDiffOn.continuousOn.isOpen_inter_preimage hφ.isOpen (isOpen_band hG)
  set seg : Set ℂ := ({c} : Set ℝ) ×ℂ Icc (-L) L
  have hsegV : seg ⊆ V := fun z hz => by
    have hzB := hseg z hz.1 hz.2
    obtain ⟨s, hs⟩ := (hcore z hzB).2 hz.1
    exact ⟨hbox hzB, (s, 0), by simp, hs⟩
  obtain ⟨δ, hδ, hδV⟩ := (isCompact_singleton.reProdIm isCompact_Icc).exists_cthickening_subset_open
    hV hsegV
  set η : ℝ := min δ w
  have hη : 0 < η := lt_min hδ hw
  set N : Set ℂ := Icc (c - η) (c + η) ×ℂ Icc (-L) L
  have hNB : N ⊆ B := fun z hz =>
    ⟨⟨by linarith [hz.1.1, min_le_right δ w], by linarith [hz.1.2, min_le_right δ w]⟩, hz.2⟩
  have hNV : N ⊆ V := fun z hz => hδV (mem_cthickening_of_dist_le z ⟨c, z.im⟩ δ _ ⟨rfl, hz.2⟩ (by
    have h1 : z - ⟨c, z.im⟩ = ((z.re - c : ℝ) : ℂ) := Complex.ext (by simp) (by simp)
    rw [dist_eq_norm, h1, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hz.1.1, hz.1.2, min_le_left δ w]))
  have hcont : ContinuousOn (fun z => bandHeight G (φ z)) N :=
    (continuousOn_bandHeight hG).comp (hφ.contMDiffOn.continuousOn.mono fun z hz => (hNV hz).1)
      fun z hz => (hNV hz).2
  have hzero : ∀ z ∈ N, bandHeight G (φ z) = 0 → z.re = c := fun z hz h0 => by
    obtain ⟨q, hq, he⟩ := (hNV hz).2
    rw [← he, bandHeight_apply hG hq] at h0
    exact (hcore z (hNB hz)).1 ⟨q.1, by rw [← he, ← h0]⟩
  set Np : Set ℂ := Ioc c (c + η) ×ℂ Icc (-L) L
  set Nm : Set ℂ := Ico (c - η) c ×ℂ Icc (-L) L
  have hp : IsPreconnected Np := (((convex_Ioc c (c + η)).linear_preimage Complex.reLm).inter
    ((convex_Icc (-L) L).linear_preimage Complex.imLm)).isPreconnected
  have hm : IsPreconnected Nm := (((convex_Ico (c - η) c).linear_preimage Complex.reLm).inter
    ((convex_Icc (-L) L).linear_preimage Complex.imLm)).isPreconnected
  have hpN : Np ⊆ N := fun z hz => ⟨⟨by linarith [hz.1.1], hz.1.2⟩, hz.2⟩
  have hmN : Nm ⊆ N := fun z hz => ⟨⟨hz.1.1, by linarith [hz.1.2]⟩, hz.2⟩
  have hsign : ∀ P : Set ℂ, IsPreconnected P → P ⊆ N → (∀ z ∈ P, z.re ≠ c) →
      (∀ z ∈ P, 0 < bandHeight G (φ z)) ∨ ∀ z ∈ P, bandHeight G (φ z) < 0 := by
    intro P hP hPN hne
    by_contra hcon
    simp only [not_or, not_forall, not_lt] at hcon
    obtain ⟨⟨a, ha, ha0⟩, b, hb, hb0⟩ := hcon
    obtain ⟨z, hz, hz0⟩ := hP.intermediate_value ha hb (hcont.mono hPN) ⟨ha0, hb0⟩
    exact hne z hz (hzero z (hPN hz) hz0)
  -- small heights of both signs lie in the rectangle
  obtain ⟨s₀, hs₀⟩ := (hcore ⟨c, 0⟩ (hseg _ rfl ⟨by linarith, hL.le⟩)).2 rfl
  set N₀ : Set ℂ := Ioo (c - η) (c + η) ×ℂ Ioo (-L) L
  have hN₀ : φ '' N₀ ∈ 𝓝 (G (s₀, 0)) := by
    simp only at hs₀
    rw [hs₀]
    exact (hφ.isOpen_image (isOpen_Ioo.reProdIm isOpen_Ioo) fun z hz =>
      (hNV ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩).1).mem_nhds
      (mem_image_of_mem φ ⟨⟨by linarith, by linarith⟩, by linarith, hL⟩)
  have hboth : ∀ᶠ t : ℝ in 𝓝 0, G (s₀, t) ∈ φ '' N₀ ∧ |t| < 1 := by
    have h1 : (fun t : ℝ => G (s₀, t)) ⁻¹' (φ '' N₀) ∈ 𝓝 (0 : ℝ) :=
      (hG.contMDiff.continuous.comp (continuous_const.prodMk continuous_id)).continuousAt
        |>.preimage_mem_nhds hN₀
    exact Filter.Eventually.and h1
      (continuous_abs.continuousAt.eventually_lt continuousAt_const (by simp))
  obtain ⟨δ', hδ', hball⟩ := Metric.eventually_nhds_iff.1 hboth
  have hpick : ∀ t : ℝ, t ≠ 0 → |t| < δ' →
      ∃ z ∈ Np ∪ Nm, bandHeight G (φ z) = t := fun t ht ht' => by
    obtain ⟨⟨z, hz, he⟩, h1⟩ := hball (show dist t 0 < δ' by simpa using ht')
    have hh : bandHeight G (φ z) = t := by rw [he, bandHeight_apply hG (q := (s₀, t)) h1]
    refine ⟨z, ?_, hh⟩
    rcases lt_trichotomy z.re c with hlt | heq | hgt
    · exact Or.inr ⟨⟨hz.1.1.le, hlt⟩, Ioo_subset_Icc_self hz.2⟩
    · exfalso
      have hzN : z ∈ N := ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩
      obtain ⟨s, hs⟩ := (hcore z (hNB hzN)).2 heq
      rw [← hs, bandHeight_apply hG (q := (s, 0)) (by simp)] at hh
      exact ht hh.symm
    · exact Or.inl ⟨⟨hgt, hz.1.2.le⟩, Ioo_subset_Icc_self hz.2⟩
  have hdisj : (∀ z ∈ Np, 0 < bandHeight G (φ z)) ∧ (∀ z ∈ Nm, bandHeight G (φ z) < 0) ∨
      (∀ z ∈ Np, bandHeight G (φ z) < 0) ∧ ∀ z ∈ Nm, 0 < bandHeight G (φ z) := by
    have h2 : |δ' / 2| < δ' := by rw [abs_of_pos (half_pos hδ')]; linarith
    obtain ⟨a, ha, ha'⟩ := hpick (δ' / 2) (half_pos hδ').ne' h2
    obtain ⟨b, hb, hb'⟩ := hpick (-(δ' / 2)) (neg_ne_zero.2 (half_pos hδ').ne') (by rwa [abs_neg])
    rcases hsign Np hp hpN (fun z hz => (hz.1.1).ne') with hpos | hpos <;>
      rcases hsign Nm hm hmN (fun z hz => (hz.1.2).ne) with hneg | hneg
    · exfalso; rcases hb with hb | hb
      · linarith [hpos b hb]
      · linarith [hneg b hb]
    · exact Or.inl ⟨hpos, hneg⟩
    · exact Or.inr ⟨hpos, hneg⟩
    · exfalso; rcases ha with ha | ha
      · linarith [hpos a ha]
      · linarith [hneg a ha]
  rcases hdisj with ⟨hpos, hneg⟩ | ⟨hpos, hneg⟩
  · exact ⟨G, Or.inl rfl, hG, η, hη, min_le_right _ _, fun z hz => ⟨(hNV hz).2,
      fun h => hpos z ⟨⟨h, hz.1.2⟩, hz.2⟩, fun h => hneg z ⟨⟨hz.1.1, h⟩, hz.2⟩⟩⟩
  · refine ⟨_, Or.inr rfl, isBand_flip hG, η, hη, min_le_right _ _, fun z hz => ?_⟩
    obtain ⟨q, hq, he⟩ := (hNV hz).2
    have hq' : |-q.2| < 1 := by rw [abs_neg]; exact hq
    have hh : bandHeight (fun p => G (p.1, -p.2)) (φ z) = -bandHeight G (φ z) := by
      conv_lhs => rw [← he, show G q = (fun p : ℝ × ℝ => G (p.1, -p.2)) (q.1, -q.2) by simp,
        bandHeight_apply (isBand_flip hG) (q := (q.1, -q.2)) hq']
      rw [← he, bandHeight_apply hG hq]
    refine ⟨⟨(q.1, -q.2), hq', by simpa using he⟩, fun h => ?_, fun h => ?_⟩
    · rw [hh, neg_pos]; exact hpos z ⟨⟨h, hz.1.2⟩, hz.2⟩
    · rw [hh, neg_lt_zero]; exact hneg z ⟨⟨hz.1.1, h⟩, hz.2⟩

omit [RiemannSurface S] in
/-- In any interval some height gives a translate transverse to finitely many given curves. -/
theorem exists_small_height (hG : IsBand G) {ι : Type*} [Finite ι] {b : ι → Circle → S}
    (hb : ∀ j, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b j)) {σ₀ : ℝ} (h0 : 0 < σ₀) (h1 : σ₀ ≤ 1) :
    ∃ σ ∈ Ioo 0 σ₀, ∀ j θ t, G (θ, σ) = b j (Circle.exp t) →
      signedArea (curveVelocity (fun u => G (u, σ)) θ)
        (curveVelocity (fun u => b j (Circle.exp u)) t) ≠ 0 := by
  have hae := eventually_all.2 fun j => hG.ae_transverse_graph_add (g := fun _ => (0 : ℝ))
    contDiff_const (fun _ => rfl) ((hb j).comp contMDiff_circleExp)
  obtain ⟨σ, hσ, hσt⟩ : (Ioo 0 σ₀ ∩ {c : ℝ | ∀ j, ∀ t θ, |(0 : ℝ) + c| < 1 →
      (b j ∘ Circle.exp) t = G (θ, 0 + c) →
        signedArea (curveVelocity (b j ∘ Circle.exp) t)
          (curveVelocity (fun u => G (u, 0 + c)) θ) ≠ 0}).Nonempty := by
    refine nonempty_of_measure_ne_zero (μ := volume) ?_
    erw [measure_inter_conull (ae_iff.1 hae)]
    simp [Real.volume_Ioo, h0]
  refine ⟨σ, hσ, fun j θ t heq hzero => hσt j t θ ?_ ?_ ?_⟩
  · rw [zero_add, abs_of_pos hσ.1]
    linarith [hσ.2]
  · rw [zero_add]
    exact heq.symm
  · simp only [zero_add]
    rw [signedArea] at hzero ⊢
    show (curveVelocity (fun u => b j (Circle.exp u)) t).re * _ -
      (curveVelocity (fun u => b j (Circle.exp u)) t).im * _ = 0
    linarith

/-- The translate of the core of a band at a height. -/
def bandTranslate (_hG : IsBand G) (a : ℝ) : Circle → S :=
  Manifold.circleDescent (fun θ => G (θ, a))

omit [RiemannSurface S] in
/-- The points of a translate. -/
theorem range_bandTranslate (hG : IsBand G) (a : ℝ) :
    range (bandTranslate hG a) = range fun θ => G (θ, a) :=
  Manifold.range_circleDescent (fun θ => hG.periodic θ a)

/-- A translate is a smoothly embedded circle. -/
theorem isSmoothEmbedding_bandTranslate [CompactSpace S] (hG : IsBand G) {a : ℝ}
    (ha : |a| < 1) : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (bandTranslate hG a) := by
  obtain ⟨h1, h2, h3, h4⟩ := graphCurve_spec hG.contMDiff hG.periodic hG.isLocalDiffeomorphAt
    hG.injective (contDiff_const (c := a)) (fun _ => rfl) fun _ => ha
  exact Manifold.isSmoothEmbedding_circleDescent (by simp) h1 h2
    (fun θ h0 => h3 θ (by rw [curveVelocity]; exact h0 ▸ rfl)) h4

/-- A translate transverse to a circle in band coordinates is transverse to it. -/
theorem im_velocity_bandTranslate_ne_zero [CompactSpace S] (hG : IsBand G) {σ : ℝ} (hσ : |σ| < 1)
    {b : Circle → S} (hb : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ b)
    (ht : ∀ θ t, G (θ, σ) = b (Circle.exp t) →
      signedArea (curveVelocity (fun u => G (u, σ)) θ)
        (curveVelocity (fun u => b (Circle.exp u)) t) ≠ 0)
    {s t : Circle} (hst : bandTranslate hG σ s = b t) :
    ((starRingEnd ℂ) (HeegaardFloer.velocity (bandTranslate hG σ) s) *
      HeegaardFloer.velocity b t).im ≠ 0 := by
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
  obtain ⟨τ, rfl⟩ := Circle.exp_surjective t
  have h1 := ht θ τ (by
    rw [← hst]
    exact (Manifold.circleDescent_exp (γ := fun θ => G (θ, σ))
      (fun θ => hG.periodic θ σ) θ).symm)
  have hsm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun u : ℝ => bandTranslate hG σ (Circle.exp u) :=
    ((isSmoothEmbedding_bandTranslate hG hσ).contMDiff.comp contMDiff_circleExp).of_le (by simp)
  have hbm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun u : ℝ => b (Circle.exp u) :=
    (hb.comp contMDiff_circleExp).of_le (by simp)
  rw [← RegionIndex.curveVelocity_comp_exp hsm θ, ← RegionIndex.curveVelocity_comp_exp hbm τ,
    show (fun u : ℝ => bandTranslate hG σ (Circle.exp u)) = fun u => G (u, σ) from
      funext fun u => Manifold.circleDescent_exp (γ := fun θ => G (θ, σ))
        (fun θ => hG.periodic θ σ) u]
  simpa [signedArea, Complex.mul_im, sub_eq_add_neg, add_comm] using h1

/-- A translate of a lower circle at a height transverse to the upper circles can replace it. -/
theorem isLowerFamily_translate {D : PointedDiagram} {j : Fin D.d} {G : ℝ × ℝ → D.Surface}
    (hG : IsBand G) (hcore : (range fun s => G (s, 0)) = range (D.lower j))
    (hoff : ∀ p : ℝ × ℝ, |p.2| < 1 →
      G p ∉ range D.w ∧ ∀ i, i ≠ j → G p ∉ range (D.lower i))
    {σ : ℝ} (hσ : |σ| < 1 / 4)
    (ht : ∀ l θ t, G (θ, σ) = D.upper l (Circle.exp t) →
      signedArea (curveVelocity (fun u => G (u, σ)) θ)
        (curveVelocity (fun u => D.upper l (Circle.exp u)) t) ≠ 0) :
    IsLowerFamily D (update D.lower j (bandTranslate hG σ)) := by
  have hσ1 : |σ| < 1 := hσ.trans (by norm_num)
  have hne : ∀ i, i ≠ j → Disjoint (range (bandTranslate hG σ)) (range (D.lower i)) := by
    intro i hi
    rw [range_bandTranslate, disjoint_left]
    rintro _ ⟨θ, rfl⟩
    exact (hoff (θ, σ) hσ1).2 i hi
  obtain ⟨e, -, -, hfix, hmap⟩ := MOV.exists_bandShear (d := 1) (G := fun _ => G) (fun _ => hG)
    (fun _ _ _ _ _ _ _ => Subsingleton.elim _ _) hσ
  have hej : e 1 '' range (D.lower j) = range (bandTranslate hG σ) := by
    rw [range_bandTranslate, ← hcore]
    exact hmap 0
  have hei : ∀ i, i ≠ j → e 1 '' range (D.lower i) = range (D.lower i) := fun i hi => by
    refine (EqOn.image_eq fun x hx => ?_).trans (image_id _)
    exact hfix 1 x fun _ p hp he => (hoff p hp).2 i hi (he ▸ hx)
  have hw : ∀ m, e 1 (D.w m) = D.w m := fun m =>
    hfix 1 _ fun _ p hp he => (hoff p hp).1 ⟨m, he.symm⟩
  have hU : e 1 '' (⋃ i, range (D.lower i)) =
      ⋃ i, range (update D.lower j (bandTranslate hG σ) i) := by
    rw [image_iUnion]
    refine iUnion_congr fun i => ?_
    rcases eq_or_ne i j with rfl | hi
    · rw [update_self, hej]
    · rw [update_of_ne hi, hei i hi]
  refine ⟨fun i => ?_, fun i i' h => ?_, fun i l s t hst => ?_, fun m hm => ?_, fun p hp => ?_⟩
  · rcases eq_or_ne i j with rfl | hi
    · rw [update_self]
      exact isSmoothEmbedding_bandTranslate hG hσ1
    · rw [update_of_ne hi]
      exact D.lower_isSmoothEmbedding i
  · rcases eq_or_ne i j with rfl | hi
    · rw [update_self, update_of_ne h.symm]
      exact hne i' h.symm
    · rcases eq_or_ne i' j with rfl | hi'
      · rw [update_self, update_of_ne hi]
        exact (hne i hi).symm
      · rw [update_of_ne hi, update_of_ne hi']
        exact D.lower_disjoint h
  · rcases eq_or_ne i j with rfl | hi
    · rw [update_self] at hst ⊢
      exact im_velocity_bandTranslate_ne_zero hG hσ1 (D.upper_isSmoothEmbedding l).contMDiff
        (ht l) hst
    · rw [update_of_ne hi] at hst ⊢
      exact D.transverse i l s t hst
  · rw [← hU] at hm
    obtain ⟨x, hx, he⟩ := hm
    obtain rfl : x = D.w m := (e 1).injective (he.trans (hw m).symm)
    exact D.w_notMem m (Or.inl hx)
  · rw [← hU] at hp ⊢
    obtain ⟨q, rfl⟩ := (e 1).surjective p
    have hq : q ∉ ⋃ i, range (D.lower i) := fun h => hp (mem_image_of_mem _ h)
    obtain ⟨m, hm, hu⟩ := D.lower_component q hq
    have hc : e 1 '' connectedComponentIn (⋃ i, range (D.lower i))ᶜ q =
        connectedComponentIn (e 1 '' ⋃ i, range (D.lower i))ᶜ (e 1 q) := by
      rw [← image_compl_eq (e 1).bijective]
      exact (e 1).image_connectedComponentIn hq
    refine ⟨m, hc ▸ ⟨D.w m, hm, hw m⟩, fun m' hm' => hu m' ?_⟩
    rw [← hc] at hm'
    obtain ⟨x, hx, he⟩ := hm'
    rwa [(e 1).injective (he.trans (hw m').symm)] at hx

/-- The translate is reached from the circle through disjoint circles. -/
theorem isSmoothCircleIsotopy_translate {D : PointedDiagram} {j : Fin D.d}
    {G : ℝ × ℝ → D.Surface} (hG : IsBand G)
    (hcore : (range fun s => G (s, 0)) = range (D.lower j)) {avoid : Set D.Surface}
    (hoff : ∀ p : ℝ × ℝ, |p.2| < 1 → ∀ i, i ≠ j → G p ∉ range (D.lower i))
    {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1)
    (hav : ∀ θ, ∀ a ∈ Icc 0 σ, G (θ, a) ∉ avoid)
    (hav' : ∀ i, i ≠ j → Disjoint (range (D.lower i)) avoid) :
    IsSmoothCircleIsotopy avoid D.lower (update D.lower j (bandTranslate hG σ)) := by
  have hT : ∀ t : ℝ, σ * Real.smoothTransition t ∈ Icc 0 σ ∧
      |σ * Real.smoothTransition t| < 1 := fun t => by
    have h1 := mul_nonneg hσ.le (Real.smoothTransition.nonneg t)
    have h2 := mul_le_of_le_one_right hσ.le (Real.smoothTransition.le_one t)
    exact ⟨⟨h1, h2⟩, by rw [abs_of_nonneg h1]; linarith⟩
  set F : Fin D.d → ℝ × Circle → D.Surface := fun i q =>
    if i = j then bandTranslate hG (σ * Real.smoothTransition q.1) q.2 else D.lower i q.2 with hF
  have hFj : ∀ t, (fun u => F j (t, u)) = bandTranslate hG (σ * Real.smoothTransition t) :=
    fun t => by funext u; simp [hF]
  have hFi : ∀ t i, i ≠ j → (fun u => F i (t, u)) = D.lower i := fun t i hi => by
    funext u; simp [hF, hi]
  refine ⟨F, fun i => ?_, ?_, ?_, fun t _ => ⟨fun i => ?_, fun i i' h => ?_⟩⟩
  · rcases eq_or_ne i j with rfl | hi
    · intro q₀
      have heq : F i = fun q : ℝ × Circle =>
          G (Manifold.circleSection q₀.2 q.2, σ * Real.smoothTransition q.1) := by
        funext q
        rw [hF]
        simp only [↓reduceIte, bandTranslate]
        rw [Manifold.circleDescent_eq_comp_circleSection (fun θ => hG.periodic θ _) q₀.2]
        rfl
      rw [heq]
      exact (hG.contMDiff _).comp q₀ (((Manifold.contMDiffAt_circleSection q₀.2).comp q₀
        contMDiffAt_snd).prodMk_space
          (((contDiff_const.mul Real.smoothTransition.contDiff).contMDiff).comp contMDiff_fst q₀))
    · rw [show F i = fun q => D.lower i q.2 from funext fun q => by simp [hF, hi]]
      exact (D.lower_isSmoothEmbedding i).contMDiff.comp contMDiff_snd
  · refine congrArg range (funext fun i => ?_)
    rcases eq_or_ne i j with rfl | hi
    · show range (fun u => F i (0, u)) = range (D.lower i)
      rw [hFj, Real.smoothTransition.zero, mul_zero, range_bandTranslate, hcore]
    · exact congrArg range (hFi 0 i hi)
  · refine congrArg range (funext fun i => ?_)
    rcases eq_or_ne i j with rfl | hi
    · show range (fun u => F i (1, u)) = range (update D.lower i _ i)
      rw [hFj, Real.smoothTransition.one, mul_one, update_self]
    · show range (fun u => F i (1, u)) = range (update D.lower j _ i)
      rw [hFi 1 i hi, update_of_ne hi]
  · rcases eq_or_ne i j with rfl | hi
    · rw [hFj]
      refine ⟨isSmoothEmbedding_bandTranslate hG (hT t).2, ?_⟩
      rw [range_bandTranslate, disjoint_left]
      rintro _ ⟨θ, rfl⟩
      exact hav θ _ (hT t).1
    · rw [hFi t i hi]
      exact ⟨D.lower_isSmoothEmbedding i, hav' i hi⟩
  · have key : ∀ i', i' ≠ j → Disjoint (range (bandTranslate hG (σ * Real.smoothTransition t)))
        (range (D.lower i')) := fun i' hi' => by
      rw [range_bandTranslate, disjoint_left]
      rintro _ ⟨θ, rfl⟩
      exact hoff (θ, _) (hT t).2 i' hi'
    show Disjoint (range fun u => F i (t, u)) (range fun u => F i' (t, u))
    rcases eq_or_ne i j with rfl | hi
    · rw [hFj, hFi t i' h.symm]
      exact key i' h.symm
    · rcases eq_or_ne i' j with rfl | hi'
      · rw [hFj, hFi t i hi]
        exact (key i hi).symm
      · rw [hFi t i hi, hFi t i' hi']
        exact D.lower_disjoint h

end FloerAnalysis.BP

end

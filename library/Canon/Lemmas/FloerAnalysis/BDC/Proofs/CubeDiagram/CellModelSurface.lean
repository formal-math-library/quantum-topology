/-
The surface of a topological Heegaard diagram as a Riemann surface with two crossing families.
-/
import Canon.Bridge.Proofs.Heegaard.Pointed
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.FloerAnalysis.Diag.Assembly
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.GenericStructureExists
import Canon.Lemmas.FloerAnalysis.NICE.CellsChart
import Canon.Lemmas.Manifold3.HeegaardDiagram

/-!
# Riemann surfaces of topological diagrams

A Heegaard diagram in any Hausdorff space whose circles cross as the axes of charts is a pair of
crossing curve families on a Riemann surface embedded onto the Heegaard surface: the smoothing of
circles that cross in charts gives a smooth surface, which has a complex structure, and curves
along the two axes of a smooth chart have independent velocities.

## Main results

* `HeegaardFloer.CurveFamily.crosses_of_axes`: curves along the axes of charts cross.
* `FloerAnalysis.BDC.exists_curvePair`: the Riemann surface and its two families of smoothly
  embedded circles.
-/

noncomputable section

open Set Function Filter Topology Metric
open scoped Manifold ContDiff

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

namespace HeegaardFloer.CurveFamily

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}

/-- Curves which near each common point run along the two axes of a smooth chart cross. -/
theorem crosses_of_axes [IsManifold 𝓘(ℝ, ℂ) ∞ S] {a b : Fin d → Circle → S}
    (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hax : ∀ i j s t, a i s = b j t → ∃ κ : OpenPartialHomeomorph S E2,
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) 1 κ κ.source ∧ ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) 1 κ.symm κ.target ∧
        a i s ∈ κ.source ∧ (∀ᶠ u in 𝓝 s, κ (a i u) 1 = 0) ∧ ∀ᶠ u in 𝓝 t, κ (b j u) 0 = 0) :
    Crosses a b := by
  intro i j s t e
  obtain ⟨κ, hκ, hκ', hp, hA, hB⟩ := hax i j s t e
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
  obtain ⟨φ, rfl⟩ := Circle.exp_surjective t
  set p := a i (Circle.exp θ)
  set T := chartAt ℂ p
  have hTp : p ∈ T.source := mem_chart_source ℂ p
  have hT : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 T p :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) hTp
  have hTs : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 T.symm (T p) :=
    (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p)).contMDiffAt
      (T.open_target.mem_nhds (T.map_source hTp))
  have hψ : DifferentiableAt ℝ (κ ∘ T.symm) (T p) :=
    (contMDiffAt_iff_contDiffAt.1 (((hκ.contMDiffAt (κ.open_source.mem_nhds hp)).comp_of_eq hTs
      (T.left_inv hTp)))).differentiableAt one_ne_zero
  have hχ : DifferentiableAt ℝ (T ∘ κ.symm) (κ p) :=
    (contMDiffAt_iff_contDiffAt.1 (hT.comp_of_eq (hκ'.contMDiffAt
      (κ.open_target.mem_nhds (κ.map_source hp))) (κ.left_inv hp))).differentiableAt one_ne_zero
  set D := fderiv ℝ (κ ∘ T.symm) (T p)
  have hinj : Injective D := by
    have hχ' : HasFDerivAt (T ∘ κ.symm) (fderiv ℝ (T ∘ κ.symm) (κ p)) ((κ ∘ T.symm) (T p)) := by
      rw [comp_apply, T.left_inv hTp]
      exact hχ.hasFDerivAt
    have h1 := hχ'.comp (T p) hψ.hasFDerivAt
    have h2 : HasFDerivAt ((T ∘ κ.symm) ∘ κ ∘ T.symm) (ContinuousLinearMap.id ℝ ℂ) (T p) := by
      refine (hasFDerivAt_id (T p)).congr_of_eventuallyEq ?_
      filter_upwards [T.open_target.mem_nhds (T.map_source hTp),
        hTs.continuousAt.preimage_mem_nhds (κ.open_source.mem_nhds (by rwa [T.left_inv hTp]))]
        with z hz hzs
      show T (κ.symm (κ (T.symm z))) = z
      rw [κ.left_inv hzs, T.right_inv hz]
    exact LeftInverse.injective fun v => congrArg (fun L : ℂ →L[ℝ] ℂ => L v) (h1.unique h2)
  have key : ∀ (c : Circle → S), ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 (fun x : ℝ => c (Circle.exp x)) →
      ∀ x, c (Circle.exp x) = p → ∀ k, (∀ᶠ u in 𝓝 (Circle.exp x), κ (c u) k = 0) →
        D (velocity c (Circle.exp x)) k = 0 := by
    intro c hc x hx k hk
    have hd := hasDerivAt_velocity hc x
    rw [hx] at hd
    have h1 := (PiLp.proj 2 (fun _ : Fin 2 => ℝ) k).hasFDerivAt.comp_hasDerivAt x
      (hψ.hasFDerivAt.comp_hasDerivAt_of_eq x hd (congrArg T hx).symm)
    refine h1.unique ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_)
    filter_upwards [Circle.exp.continuous.continuousAt.eventually hk,
      hc.continuous.continuousAt.preimage_mem_nhds (T.open_source.mem_nhds (hx ▸ hTp))]
      with u hu hus
    show (κ (T.symm (T (c (Circle.exp u))))) k = 0
    rw [T.left_inv hus, hu]
  intro h0
  set va := velocity (a i) (Circle.exp θ)
  set vb := velocity (b j) (Circle.exp φ)
  have hva : va ≠ 0 := ha.velocity_ne_zero i _
  have hr : vb = (vb / va).re • va := by
    have : (vb / va).im = 0 := by
      rw [Complex.div_im, ← sub_div, div_eq_zero_iff]
      exact Or.inl (by simpa [sub_eq_add_neg, mul_comm, add_comm] using h0)
    rw [Complex.real_smul, show (((vb / va).re : ℝ) : ℂ) = vb / va from
      Complex.ext rfl this.symm, div_mul_cancel₀ _ hva]
  refine hb.velocity_ne_zero j (Circle.exp φ) (hinj (?_ : D vb = D 0))
  rw [map_zero]
  ext k
  fin_cases k
  · exact key _ (hb.contMDiff j) φ e.symm 0 hB
  · show D vb 1 = 0
    rw [hr, map_smul, PiLp.smul_apply, key _ (ha.contMDiff i) θ rfl 1 hA, smul_zero]

end HeegaardFloer.CurveFamily

namespace FloerAnalysis.BDC

open HeegaardFloer HeegaardFloer.CurveFamily
open Canon.Floer.Heegaard (CurveSystem)

universe v

variable {Y : Type v} [TopologicalSpace Y] [T2Space Y] {g : ℕ} {H₁ H₂ : Set Y}
  {a b : Fin g → Circle → Y}

/-- **The Riemann surface of a diagram.**  A Heegaard diagram whose circles cross as the axes of
charts is carried by an embedding of a Riemann surface from two crossing curve families of
smoothly embedded circles. -/
theorem exists_curvePair (h : Manifold3.IsHeegaardDiagram g H₁ H₂ a b)
    (hcross : ∀ p ∈ range (uncurry a) ∩ range (uncurry b), ∃ c : OpenPartialHomeomorph
      (H₁ ∩ H₂ : Set Y) ℂ, Manifold3.IsCrossingChart (H₁ ∩ H₂) (range (uncurry a))
        (range (uncurry b)) p c) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace ℂ S) (_ : RiemannSurface S)
      (_ : CompactSpace S) (_ : ConnectedSpace S) (P : Cells.CurvePair S g) (ι : S → Y),
      IsEmbedding ι ∧ range ι = H₁ ∩ H₂ ∧
        (∀ e i, range (ι ∘ P.curve e i) = range ((bif e then b else a) i)) ∧
        ∀ e i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (P.curve e i) := by
  obtain ⟨e⟩ := h.isHeegaardSplitting.nonempty_homeomorph_inter
  obtain ⟨ψ⟩ := Manifold3.nonempty_homeomorph_frontier_handlebody_standard g
  let X : Type := ↥(frontier (Manifold3.handlebody g))
  have : CompactSpace X := isCompact_iff_compactSpace.1
    ((Manifold3.isCompact_handlebody g).of_isClosed_subset isClosed_frontier
      (Manifold3.isClosed_handlebody g).frontier_subset)
  have hX : Canon.IsSurfaceOfType g 0 X :=
    (Surface.isSurfaceOfType_standard g).of_homeomorph ψ.symm
  have htype : Surface.IsOfType X g 0 0 := Surface.isOfType_of_homeomorph_standard ψ
  let j : X → Y := fun x => (e.symm x : Y)
  have hj : IsEmbedding j := IsEmbedding.subtypeVal.comp e.symm.isEmbedding
  have hr : range j = H₁ ∩ H₂ := by
    rw [show j = Subtype.val ∘ e.symm from rfl, range_comp, e.symm.surjective.range_eq,
      image_univ, Subtype.range_coe]
  have hpull : ∀ {γ : Circle → Y}, IsEmbedding γ → range γ ⊆ H₁ ∩ H₂ →
      ∃ c : Circle → X, IsEmbedding c ∧ range γ = j '' range c := by
    intro γ hγ hs
    choose c hc using fun u => (hr ▸ hs (mem_range_self u) : γ u ∈ range j)
    have he : j ∘ c = γ := funext hc
    refine ⟨c, IsEmbedding.of_comp ?_ hj.continuous (he ▸ hγ), by rw [← range_comp, he]⟩
    rw [hj.continuous_iff, he]
    exact hγ.continuous
  choose A hAe hA using fun i => hpull (h.lower_isEmbedding i) (h.lower_subset i)
  choose B hBe hB using fun i => hpull (h.upper_isEmbedding i) (h.upper_subset i)
  have hu : ∀ {u : Fin g → Circle → Y} {C : Fin g → Circle → X},
      (∀ i, range (u i) = j '' range (C i)) → range (uncurry u) = j '' ⋃ i, range (C i) := by
    intro u C hC
    rw [image_iUnion, ← iUnion_congr hC]
    ext y
    simp [uncurry]
  have hd : ∀ {u : Fin g → Circle → Y} {C : Fin g → Circle → X},
      (∀ i, range (u i) = j '' range (C i)) →
      (Pairwise fun i i' => Disjoint (range (u i)) (range (u i'))) →
      Pairwise fun i i' => Disjoint (range (C i)) (range (C i')) :=
    fun hC hu' i i' hne => (disjoint_image_iff hj.injective).1 (hC i ▸ hC i' ▸ hu' hne)
  obtain ⟨_, _, o, hsa, hsb, htr⟩ := Bridge.exists_smooth_curveSystem (k := 0) hX A B Fin.elim0
    hAe hBe (hd hA h.lower_disjoint) (hd hB h.upper_disjoint) fun p hp => by
      obtain ⟨c, hc⟩ := hcross (j p)
        ⟨hu hA ▸ mem_image_of_mem j hp.1, hu hB ▸ mem_image_of_mem j hp.2⟩
      rw [hu hA, hu hB] at hc
      exact Bridge.exists_chart_of_isCrossingChart hj hr hc
  choose fa hfa hfar using hsa
  choose fb hfb hfbr using hsb
  obtain ⟨S, _, _, _, _, _, _, _, oS, Φ, -, -, -, -⟩ := Diag.exists_generic_complexStructure htype
    (Manifold.Orientation.ofOther o) (P := (∅ : Set X)) finite_empty
  have := SmoothEmbedding.isManifold_real S
  have hfam : ∀ {f : Fin g → Circle → X} {C : Fin g → Circle → X},
      (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (f i)) → (∀ i, range (f i) = range (C i)) →
      (Pairwise fun i i' => Disjoint (range (C i)) (range (C i'))) →
      IsCurveFamily fun i => Φ.symm ∘ f i := fun hf hfr hC =>
    Diag.isCurveFamily_of_isSmoothEmbedding
      (fun i => Diag.isSmoothEmbedding_diffeomorph_comp Φ.symm (hf i)) fun i i' hne => by
        simp only [range_comp, hfr]
        exact (disjoint_image_iff (f := ⇑Φ.symm) Φ.symm.injective).2 (hC hne)
  have hFa := hfam hfa hfar (hd hA h.lower_disjoint)
  have hFb := hfam hfb hfbr (hd hB h.upper_disjoint)
  have hcr : Crosses (fun i => Φ.symm ∘ fa i) fun i => Φ.symm ∘ fb i := by
    refine crosses_of_axes hFa hFb fun i k s t est => ?_
    have est' : fa i s = fb k t := Φ.symm.injective est
    have hla : fa i s ∈ ⋃ l, range (A l) := mem_iUnion_of_mem i (hfar i ▸ mem_range_self s)
    have hlb : fa i s ∈ ⋃ l, range (B l) :=
      est' ▸ mem_iUnion_of_mem k (hfbr k ▸ mem_range_self t)
    obtain ⟨c⟩ := htr (fa i s) ⟨hla, hlb⟩
    refine ⟨Φ.toHomeomorph.transOpenPartialHomeomorph c.chart, ?_, ?_, ?_, ?_, ?_⟩
    · exact ((contMDiffOn_of_mem_maximalAtlas c.isPositive.1).of_le (by simp)).comp
        (Φ.contMDiff.of_le (by simp)).contMDiffOn fun z hz => hz
    · exact (Φ.symm.contMDiff.of_le (by simp)).comp_contMDiffOn
        ((contMDiffOn_symm_of_mem_maximalAtlas c.isPositive.1).of_le (by simp))
    · show Φ (Φ.symm (fa i s)) ∈ c.chart.source
      rw [Φ.apply_symm_apply]
      exact c.mem_source
    · filter_upwards [(hfa i).isEmbedding.continuous.continuousAt.preimage_mem_nhds
        (c.chart.open_source.mem_nhds c.mem_source)] with u hu'
      show c.chart (Φ (Φ.symm (fa i u))) 1 = 0
      rw [Φ.apply_symm_apply, ← c.alpha_iff _ hu']
      exact mem_iUnion_of_mem i (show fa i u ∈ range (A i) from hfar i ▸ mem_range_self u)
    · filter_upwards [(hfb k).isEmbedding.continuous.continuousAt.preimage_mem_nhds
        (c.chart.open_source.mem_nhds (est' ▸ c.mem_source))] with u hu'
      show c.chart (Φ (Φ.symm (fb k u))) 0 = 0
      rw [Φ.apply_symm_apply, ← c.beta_iff _ hu']
      exact mem_iUnion_of_mem k (show fb k u ∈ range (B k) from hfbr k ▸ mem_range_self u)
  refine ⟨S, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨fun c i => bif c then Φ.symm ∘ fb i else Φ.symm ∘ fa i, fun c => by cases c <;> assumption,
      hcr⟩, j ∘ Φ, hj.comp Φ.toHomeomorph.isEmbedding, ?_, fun c i => ?_, fun c i => ?_⟩
  · rw [range_comp, (show Surjective ⇑Φ from Φ.surjective).range_eq, image_univ, hr]
  · cases c <;>
      simp only [cond_false, cond_true, comp_assoc, range_comp j, range_comp Φ, range_comp Φ.symm,
        image_image, Φ.apply_symm_apply, image_id', hfar, hfbr, hA, hB]
  · cases c
    exacts [Diag.isSmoothEmbedding_diffeomorph_comp Φ.symm (hfa i),
      Diag.isSmoothEmbedding_diffeomorph_comp Φ.symm (hfb i)]

end FloerAnalysis.BDC

/-
An exponential map of a bordered diagram for which the curves are totally geodesic.
-/
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.FlatCharts
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.SeveralVariables
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Flat differences on the surface

Differences of coordinates in flat charts, patched by a partition of unity, give for nearby points
`a`, `z` a tangent vector at `a`; read in a chart `c` it is `flatDifference e c a z`.  Near the
puncture the difference of the logarithms of the chart there is used, so there it is exact and
invariant under scaling.  On the curves it is tangent, and as a function of `z` its derivative at
`z = a` is the identity, so it has an inverse, the exponential map of the curves.

## Main definitions

* `BorderedFloer.Strips.FlatSystem`: finitely many flat charts with a partition of unity.
* `BorderedFloer.Strips.flatDifference`: the difference read in a chart.
* `BorderedFloer.Strips.FlatSystem.domain`: the pairs of nearby points.

## Main results

* `BorderedFloer.Strips.nonempty_flatSystem`: existence.
* `BorderedFloer.Strips.FlatSystem.contMDiffOn_flatDifference`,
  `BorderedFloer.Strips.FlatSystem.flatDifference_change`: smoothness and change of chart.
* `BorderedFloer.Strips.FlatSystem.im_flatDifference`,
  `BorderedFloer.Strips.FlatSystem.re_flatDifference`: the curves are totally geodesic.
* `BorderedFloer.Strips.FlatSystem.exists_exponential`: the inverse near a compact set.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter HeegaardFloer

noncomputable section

namespace BorderedFloer.Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} (H : AnalyticBorderedDiagram Z)

/-- A smooth map that is injective on a compact set, with injective derivative there, is a
diffeomorphism near the set. -/
theorem exists_openPartialHomeomorph_of_injOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → E} {O K : Set E} (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O)
    (hK : IsCompact K) (hKO : K ⊆ O) (hinj : InjOn f K)
    (hder : ∀ x ∈ K, Function.Injective (fderiv ℝ f x)) :
    ∃ Θ : OpenPartialHomeomorph E E, K ⊆ Θ.source ∧ Θ.source ⊆ O ∧ EqOn Θ f Θ.source ∧
      ContDiffOn ℝ ∞ Θ Θ.source ∧ ContDiffOn ℝ ∞ Θ.symm Θ.target := by
  have := FiniteDimensional.complete ℝ E
  set G : Set E := O ∩ fderiv ℝ f ⁻¹' range ((↑) : (E ≃L[ℝ] E) → E →L[ℝ] E)
  have hGo : IsOpen G :=
    (hf.continuousOn_fderiv_of_isOpen hO (by simp)).isOpen_inter_preimage hO
      (ContinuousLinearEquiv.isOpen (𝕜 := ℝ) (E := E) (F := E))
  have hKG : K ⊆ G := fun x hx =>
    ⟨hKO hx, (LinearEquiv.ofInjectiveEndo _ (hder x hx)).toContinuousLinearEquiv,
      ContinuousLinearMap.ext fun w => rfl⟩
  have hstrict : ∀ y ∈ G, ∃ L : E ≃L[ℝ] E, HasStrictFDerivAt f (L : E →L[ℝ] E) y := by
    rintro y ⟨hy, L, hL⟩
    exact ⟨L, hL ▸ (hf.contDiffAt (hO.mem_nhds hy)).hasStrictFDerivAt (by simp)⟩
  obtain ⟨N, hN, hKN, hNinj⟩ := hinj.exists_isOpen_superset hK
    (fun y hy => hf.continuousOn.continuousAt (hO.mem_nhds (hKO hy))) fun y hy => by
      obtain ⟨L, hL⟩ := hstrict y (hKG hy)
      exact ⟨_, (hL.toOpenPartialHomeomorph f).open_source.mem_nhds
        hL.mem_toOpenPartialHomeomorph_source, (hL.toOpenPartialHomeomorph f).injOn⟩
  have hopen : IsOpenMap ((G ∩ N).domRestrict f) := isOpenMap_iff_nhds_le.2 fun y => by
    obtain ⟨L, hL⟩ := hstrict y y.2.1
    rw [domRestrict_eq, ← Filter.map_map, map_nhds_subtype_coe_eq_nhds y.2
      ((hGo.inter hN).mem_nhds y.2), hL.map_nhds_eq_of_equiv]
    exact le_rfl
  set Θ := OpenPartialHomeomorph.ofContinuousOpenRestrict
    ((hNinj.mono (inter_subset_right (s := G))).toPartialEquiv f (G ∩ N))
    (hf.continuousOn.mono fun y hy => hy.1.1) hopen (hGo.inter hN)
  refine ⟨Θ, fun x hx => ⟨hKG hx, hKN hx⟩, fun y hy => hy.1.1, fun y _ => rfl,
    hf.mono fun y hy => hy.1.1, fun z hz => ?_⟩
  have hy : Θ.symm z ∈ G ∩ N := Θ.map_target hz
  obtain ⟨L, hL⟩ := hstrict _ hy.1
  exact (Θ.contDiffAt_symm hz hL.hasFDerivAt
    (hf.contDiffAt (hO.mem_nhds hy.1.1))).contDiffWithinAt

/-- The chart at the puncture is smooth in both directions. -/
theorem contMDiffOn_endChart :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ H.endChart H.endChart.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ H.endChart.symm H.endChart.target :=
  ⟨StableMappingClass.Moduli.contMDiffOn_real_of_mdifferentiableOn H.endChart.open_source
      H.endChart_spec.2.2.2.1,
    StableMappingClass.Moduli.contMDiffOn_real_of_mdifferentiableOn H.endChart.open_target
      H.endChart_spec.2.2.2.2⟩

/-- Finitely many flat charts and the chart at the puncture, with a partition of unity, and an
angle below which two rays of arcs at the puncture do not differ. -/
structure FlatSystem where
  /-- The number of flat charts. -/
  size : ℕ
  /-- The flat charts. -/
  chart : Fin size → OpenPartialHomeomorph H.Surface ℂ
  /-- They are flat. -/
  flat : ∀ i, IsFlatChart H (chart i)
  /-- The partition of unity; `none` belongs to the puncture. -/
  weight : SmoothPartitionOfUnity (Option (Fin size)) 𝓘(ℝ, ℂ) H.Surface univ
  /-- The weight of a flat chart is carried by it. -/
  subset_chart : ∀ i, tsupport (weight (some i)) ⊆ (chart i).source
  /-- The weight of the puncture is carried by the chart there. -/
  subset_endChart : tsupport (weight none) ⊆ H.endChart.source
  /-- The gap. -/
  gap : ℝ
  /-- The gap is positive. -/
  gap_pos : 0 < gap
  /-- Two rays of arcs whose angles differ by less than the gap modulo a turn are one. -/
  gap_spec : ∀ p q, ∀ m : ℤ, |H.angle p - H.angle q + m * (2 * Real.pi)| < gap →
    H.angle p - H.angle q + m * (2 * Real.pi) = 0

/-- Flat systems exist. -/
theorem nonempty_flatSystem : Nonempty (FlatSystem H) := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := IsManifold.real_of_complex _
  have : T2Space H.Surface := RiemannSurface.toT2Space
  have hch : ∀ a : {a : H.Surface // a ≠ H.puncture}, ∃ c : OpenPartialHomeomorph H.Surface ℂ,
      a.1 ∈ c.source ∧ c.source ⊆ univ ∧ IsFlatChart H c := fun a =>
    exists_isFlatChart a.2 isOpen_univ (mem_univ _)
  choose c hc _ hflat using hch
  set K : Set H.Surface := H.endChart.sourceᶜ with hK
  obtain ⟨t, ht⟩ := (H.endChart.open_source.isClosed_compl.isCompact).elim_finite_subcover
    (fun a : {a : H.Surface // a ≠ H.puncture} => (c a).source) (fun a => (c a).open_source)
    fun a ha => mem_iUnion.2 ⟨⟨a, fun e => ha (e ▸ H.endChart_spec.1)⟩, hc _⟩
  set f : Fin t.card → OpenPartialHomeomorph H.Surface ℂ := fun i => c (t.equivFin.symm i).1
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, ℂ) isClosed_univ
    (fun i : Option (Fin t.card) => i.elim H.endChart.source fun j => (f j).source)
    (fun i => by cases i <;> first | exact H.endChart.open_source | exact (f _).open_source)
    fun a _ => by
      by_cases ha : a ∈ H.endChart.source
      · exact mem_iUnion.2 ⟨none, ha⟩
      · obtain ⟨b, hbt, hb⟩ := mem_iUnion₂.1 (ht ha)
        exact mem_iUnion.2 ⟨some (t.equivFin ⟨b, hbt⟩), by simpa [f] using hb⟩
  set S : Set ℝ := {d | ∃ p q, ∃ m : ℤ, d = H.angle p - H.angle q + m * (2 * Real.pi)}
  obtain ⟨δ, hδ, hgap⟩ : ∃ δ > 0, ∀ d ∈ S, |d| < δ → d = 0 := by
    have hfin : (S ∩ Icc (-1) 1).Finite := by
      refine (finite_iUnion fun p => finite_iUnion fun q =>
        (Set.finite_Icc (-(⌈(2 + |H.angle p - H.angle q|) / (2 * Real.pi)⌉))
          (⌈(2 + |H.angle p - H.angle q|) / (2 * Real.pi)⌉)).image
            fun m : ℤ => H.angle p - H.angle q + m * (2 * Real.pi)).subset ?_
      rintro d ⟨⟨p, q, m, rfl⟩, hd1, hd2⟩
      refine mem_iUnion.2 ⟨p, mem_iUnion.2 ⟨q, m, ?_, rfl⟩⟩
      have hπ : (0 : ℝ) < 2 * Real.pi := by positivity
      have hm : |(m : ℝ)| ≤ (2 + |H.angle p - H.angle q|) / (2 * Real.pi) := by
        rw [le_div_iff₀ hπ, show |(m : ℝ)| * (2 * Real.pi) = |(m : ℝ) * (2 * Real.pi)| by
          rw [abs_mul, abs_of_pos hπ]]
        have h1 := abs_le.2 ⟨hd1, hd2⟩
        have h2 := abs_sub_le (↑m * (2 * Real.pi)) (-(H.angle p - H.angle q)) 0
        simp only [sub_neg_eq_add, sub_zero, abs_neg] at h2
        rw [add_comm (↑m * (2 * Real.pi))] at h2
        linarith
      have := Int.le_ceil ((2 + |H.angle p - H.angle q|) / (2 * Real.pi))
      constructor <;> rify <;> linarith [abs_le.1 hm |>.1, abs_le.1 hm |>.2]
    obtain ⟨δ, hδ, hd⟩ : ∃ δ > 0, ∀ d ∈ (S ∩ Icc (-1) 1) \ {0}, δ ≤ |d| := by
      rcases ((S ∩ Icc (-1) 1) \ {0}).eq_empty_or_nonempty with h | h
      · exact ⟨1, one_pos, by simp [h]⟩
      · obtain ⟨d₀, hd₀, hmin⟩ := (hfin.sdiff).exists_minimalFor (fun d : ℝ => |d|) _ h
        exact ⟨|d₀|, abs_pos.2 hd₀.2, fun d hd => le_of_not_gt fun h =>
          (h.trans_le (hmin hd h.le)).false⟩
    refine ⟨min δ 1, lt_min hδ one_pos, fun d hdS hlt => ?_⟩
    by_contra hne
    have h1 : |d| ≤ 1 := (hlt.trans_le (min_le_right _ _)).le
    exact (hlt.trans_le (min_le_left _ _)).not_ge (hd d ⟨⟨hdS, abs_le.1 h1⟩, hne⟩)
  exact ⟨⟨t.card, f, fun i => hflat _, ρ, fun i => hρ (some i), hρ none, δ, hδ,
    fun p q m h => hgap _ ⟨p, q, m, rfl⟩ h⟩⟩

variable {H}

/-- The difference of two nearby points in the flat system, read in the chart `c`. -/
def flatDifference (e : FlatSystem H) (c : OpenPartialHomeomorph H.Surface ℂ)
    (a z : H.Surface) : ℂ :=
  (∑ i, e.weight (some i) a •
      fderiv ℝ (c ∘ (e.chart i).symm) (e.chart i a) (e.chart i z - e.chart i a)) +
    e.weight none a • fderiv ℝ (c ∘ H.endChart.symm) (H.endChart a)
      (H.endChart a * Complex.log (H.endChart z / H.endChart a))

namespace FlatSystem

variable (e : FlatSystem H)

/-- The pairs of points off the puncture of which the second lies in every chart that weighs the
first, at the puncture with the same direction up to the gap. -/
def domain : Set (H.Surface × H.Surface) :=
  {w | w.1 ≠ H.puncture ∧ w.2 ≠ H.puncture ∧
    (∀ i, w.1 ∈ tsupport (e.weight (some i)) → w.2 ∈ (e.chart i).source) ∧
    (w.1 ∈ tsupport (e.weight none) → w.2 ∈ H.endChart.source ∧
      H.endChart w.2 / H.endChart w.1 ∈ Complex.slitPlane ∧
      |(Complex.log (H.endChart w.2 / H.endChart w.1)).im| < e.gap)}

/-- In the chart at the puncture only the puncture is zero. -/
theorem endChart_ne_zero {a : H.Surface} (ha : a ∈ H.endChart.source) (hne : a ≠ H.puncture) :
    H.endChart a ≠ 0 := fun h =>
  hne (H.endChart.injOn ha H.endChart_spec.1 (h.trans H.endChart_spec.2.1.symm))

/-- The domain holds the diagonal off the puncture. -/
theorem diag_mem_domain {a : H.Surface} (hne : a ≠ H.puncture) : (a, a) ∈ e.domain :=
  ⟨hne, hne, fun i hi => e.subset_chart i hi, fun h => by
    have h0 := endChart_ne_zero (e.subset_endChart h) hne
    exact ⟨e.subset_endChart h, by simp [h0], by simp [h0, e.gap_pos]⟩⟩

/-- The domain is open. -/
theorem isOpen_domain : IsOpen e.domain := by
  have : T2Space H.Surface := RiemannSurface.toT2Space
  have h1 : IsOpen {a : H.Surface | a ≠ H.puncture} := isOpen_compl_singleton
  have hq : ContinuousOn (fun w : H.Surface × H.Surface => H.endChart w.2 / H.endChart w.1)
      (({a | a ≠ H.puncture} ∩ H.endChart.source) ×ˢ H.endChart.source) :=
    (H.endChart.continuousOn.comp continuous_snd.continuousOn fun w hw => hw.2).div
      (H.endChart.continuousOn.comp continuous_fst.continuousOn fun w hw => hw.1.2)
      fun w hw => endChart_ne_zero hw.1.2 hw.1.1
  set O : Set ℂ := {z | z ∈ Complex.slitPlane ∧ |(Complex.log z).im| < e.gap}
  have hO : IsOpen O := by
    have hc : ContinuousOn (fun z => |(Complex.log z).im|) Complex.slitPlane := fun _ hz =>
      ((Complex.continuous_im.continuousAt.comp (continuousAt_clog hz)).abs).continuousWithinAt
    exact hc.isOpen_inter_preimage Complex.isOpen_slitPlane isOpen_Iio
  have hopen := hq.isOpen_inter_preimage ((h1.inter H.endChart.open_source).prod
    H.endChart.open_source) hO
  have key : e.domain = {w | w.1 ≠ H.puncture} ∩ {w | w.2 ≠ H.puncture} ∩
      (⋂ i, (Prod.fst ⁻¹' (tsupport (e.weight (some i)))ᶜ ∪
        Prod.snd ⁻¹' (e.chart i).source)) ∩
      (Prod.fst ⁻¹' (tsupport (e.weight none))ᶜ ∪
        (({a | a ≠ H.puncture} ∩ H.endChart.source) ×ˢ H.endChart.source ∩
          (fun w : H.Surface × H.Surface => H.endChart w.2 / H.endChart w.1) ⁻¹' O)) := by
    ext w
    simp only [domain, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_union, mem_preimage,
      mem_compl_iff, mem_prod, O]
    constructor
    · rintro ⟨h₁, h₂, h₃, h₄⟩
      exact ⟨⟨⟨h₁, h₂⟩, fun i => or_iff_not_imp_left.2 fun h => h₃ i (not_not.1 h)⟩,
        or_iff_not_imp_left.2 fun h =>
          ⟨⟨⟨h₁, e.subset_endChart (not_not.1 h)⟩, (h₄ (not_not.1 h)).1⟩,
            (h₄ (not_not.1 h)).2⟩⟩
    · rintro ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩
      exact ⟨h₁, h₂, fun i hi => (h₃ i).resolve_left (not_not.2 hi),
        fun h => ⟨(h₄.resolve_left (not_not.2 h)).1.2, (h₄.resolve_left (not_not.2 h)).2⟩⟩
  rw [key]
  exact (((h1.preimage continuous_fst).inter (h1.preimage continuous_snd)).inter
    (isOpen_iInter_of_finite fun i => ((isClosed_tsupport _).isOpen_compl.preimage
      continuous_fst).union ((e.chart i).open_source.preimage continuous_snd))).inter
    (((isClosed_tsupport _).isOpen_compl.preimage continuous_fst).union hopen)

/-- The change between two smooth charts is smooth on its domain. -/
theorem contDiffOn_change {c d : OpenPartialHomeomorph H.Surface ℂ}
    (hc : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ c.symm c.target)
    (hd : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ d d.source) :
    ContDiffOn ℝ ∞ (d ∘ c.symm) (c.symm.trans d).source :=
  contMDiffOn_iff_contDiffOn.1 (hd.comp (hc.mono fun _ hz => hz.1) fun _ hz => hz.2)

variable {c : OpenPartialHomeomorph H.Surface ℂ}

/-- A term of the difference is smooth where its chart and the reading chart are defined. -/
theorem contMDiffOn_term {b : OpenPartialHomeomorph H.Surface ℂ}
    (hb : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ b b.source)
    (hb' : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ b.symm b.target)
    (hc : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ c c.source) {S : Set (H.Surface × H.Surface)}
    (hS : ∀ w ∈ S, w.1 ∈ b.source ∩ c.source) {f : H.Surface × H.Surface → ℂ}
    (hf : ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ f S) :
    ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
      (fun w => fderiv ℝ (c ∘ b.symm) (b w.1) (f w)) S := by
  have hD : ContDiffOn ℝ ∞ (fun z => fderiv ℝ (c ∘ b.symm) z) (b.symm.trans c).source :=
    (contDiffOn_change hb' hc).fderiv_of_isOpen (b.symm.trans c).open_source (by simp)
  refine ((contMDiffOn_iff_contDiffOn.2 hD).comp
    ((hb.comp contMDiffOn_fst (fun w hw => (hS w hw).1))) fun w hw => ?_).clm_apply hf
  exact ⟨b.map_source (hS w hw).1, by simpa [b.left_inv (hS w hw).1] using (hS w hw).2⟩

/-- **Smoothness of the difference.** -/
theorem contMDiffOn_flatDifference (hc : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ c c.source) :
    ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
      (fun w => flatDifference e c w.1 w.2) (e.domain ∩ c.source ×ˢ univ) := by
  have hwt : ∀ i, ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ) ∞
      fun w : H.Surface × H.Surface => e.weight i w.1 := fun i =>
    (e.weight i).contMDiff.comp contMDiff_fst
  refine ContMDiffOn.add (contMDiffOn_finsetSum ?_) ?_
  · intro i _ w hw
    by_cases hwi : w.1 ∈ tsupport (e.weight (some i))
    · set S : Set (H.Surface × H.Surface) := (e.chart i).source ×ˢ (e.chart i).source
      refine ContMDiffWithinAt.mono_of_mem_nhdsWithin (s := S ∩ c.source ×ˢ univ)
        ?_ (Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (((e.chart i).open_source.prod
          (e.chart i).open_source).mem_nhds ⟨e.subset_chart i hwi, hw.1.2.2.1 i hwi⟩))
          (mem_nhdsWithin.2 ⟨univ, isOpen_univ, mem_univ _, fun v hv => hv.2.2⟩))
      exact ((hwt _).contMDiffOn.smul (contMDiffOn_term (e.flat i).smooth
        (e.flat i).smooth_symm hc (fun v hv => ⟨hv.1.1, hv.2.1⟩)
        (((e.flat i).smooth.comp contMDiffOn_snd fun v hv => hv.1.2).sub
          ((e.flat i).smooth.comp contMDiffOn_fst fun v hv => hv.1.1)))) w
            ⟨⟨e.subset_chart i hwi, hw.1.2.2.1 i hwi⟩, hw.2⟩
    · refine (contMDiffWithinAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (((isClosed_tsupport _).isOpen_compl.preimage
          continuous_fst).mem_nhds hwi)] with v hv
        rw [image_eq_zero_of_notMem_tsupport hv, zero_smul]
      · rw [image_eq_zero_of_notMem_tsupport hwi, zero_smul]
  · intro w hw
    by_cases hwi : w.1 ∈ tsupport (e.weight none)
    · have hu : IsOpen (e.domain ∩ H.endChart.source ×ˢ H.endChart.source ∩
          {v | H.endChart v.2 / H.endChart v.1 ∈ Complex.slitPlane}) := by
        have hq : ContinuousOn (fun v : H.Surface × H.Surface =>
            H.endChart v.2 / H.endChart v.1) (e.domain ∩ H.endChart.source ×ˢ H.endChart.source) :=
          (H.endChart.continuousOn.comp continuous_snd.continuousOn fun v hv => hv.2.2).div
            (H.endChart.continuousOn.comp continuous_fst.continuousOn fun v hv => hv.2.1)
            fun v hv => endChart_ne_zero hv.2.1 hv.1.1
        exact hq.isOpen_inter_preimage (e.isOpen_domain.inter
          (H.endChart.open_source.prod H.endChart.open_source)) Complex.isOpen_slitPlane
      set S := e.domain ∩ H.endChart.source ×ˢ H.endChart.source ∩
          {v | H.endChart v.2 / H.endChart v.1 ∈ Complex.slitPlane}
      have hwS : w ∈ S := ⟨⟨hw.1, e.subset_endChart hwi, (hw.1.2.2.2 hwi).1⟩,
        (hw.1.2.2.2 hwi).2.1⟩
      refine ContMDiffWithinAt.mono_of_mem_nhdsWithin (s := S ∩ c.source ×ˢ univ) ?_
        (Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (hu.mem_nhds hwS))
          (mem_nhdsWithin.2 ⟨univ, isOpen_univ, mem_univ _, fun v hv => hv.2.2⟩))
      obtain ⟨hh, hh'⟩ := contMDiffOn_endChart H
      have hpair : ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ × ℂ) ∞
          (fun v => (H.endChart v.1, H.endChart v.2)) (S ∩ c.source ×ˢ univ) :=
        (hh.comp contMDiffOn_fst fun v hv => hv.1.1.2.1).prodMk_space
          (hh.comp contMDiffOn_snd fun v hv => hv.1.1.2.2)
      have hlog : ContDiffOn ℝ ∞ (fun y : ℂ × ℂ => y.1 * Complex.log (y.2 / y.1))
          {y | y.1 ≠ 0 ∧ y.2 / y.1 ∈ Complex.slitPlane} := fun y hy => by
        refine ContDiffAt.contDiffWithinAt ?_
        have hdiv : ContDiffAt ℝ ∞ (fun y : ℂ × ℂ => y.2 / y.1) y :=
          by simp only [div_eq_mul_inv]; exact contDiffAt_snd.mul (contDiffAt_fst.inv hy.1)
        have hl : ContDiffAt ℝ ∞ Complex.log (y.2 / y.1) :=
          (Complex.contDiffAt_log hy.2).restrict_scalars ℝ
        exact contDiffAt_fst.mul (hl.comp (f := fun y : ℂ × ℂ => y.2 / y.1) y hdiv)
      exact ((hwt _).contMDiffOn.smul (contMDiffOn_term hh hh' hc
        (fun v hv => ⟨hv.1.1.2.1, hv.2.1⟩) (hlog.contMDiffOn.comp hpair fun v hv =>
          ⟨endChart_ne_zero hv.1.1.2.1 hv.1.1.1.1, hv.1.2⟩))) w ⟨hwS, hw.2⟩
    · refine (contMDiffWithinAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (((isClosed_tsupport _).isOpen_compl.preimage
          continuous_fst).mem_nhds hwi)] with v hv
        rw [image_eq_zero_of_notMem_tsupport hv, zero_smul]
      · rw [image_eq_zero_of_notMem_tsupport hwi, zero_smul]

/-- The weights carried by a point that is read in a chart give a smooth change there. -/
theorem differentiableAt_change {b : OpenPartialHomeomorph H.Surface ℂ}
    (hb' : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ b.symm b.target)
    (hc : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ c c.source) {a : H.Surface} (hab : a ∈ b.source)
    (hac : a ∈ c.source) : DifferentiableAt ℝ (c ∘ b.symm) (b a) :=
  ((contDiffOn_change hb' hc).contDiffAt ((b.symm.trans c).open_source.mem_nhds
    ⟨b.map_source hab, by simpa [b.left_inv hab] using hac⟩)).differentiableAt (by simp)

/-- The derivatives of changes of charts compose. -/
theorem fderiv_change {b d : OpenPartialHomeomorph H.Surface ℂ}
    (hb' : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ b.symm b.target)
    (hc : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ c c.source)
    (hc' : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ c.symm c.target)
    (hd : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ d d.source) {a : H.Surface} (hab : a ∈ b.source)
    (hac : a ∈ c.source) (had : a ∈ d.source) (w : ℂ) :
    fderiv ℝ (d ∘ b.symm) (b a) w =
      fderiv ℝ (d ∘ c.symm) (c a) (fderiv ℝ (c ∘ b.symm) (b a) w) := by
  have hev : d ∘ b.symm =ᶠ[𝓝 (b a)] (d ∘ c.symm) ∘ (c ∘ b.symm) := by
    filter_upwards [(b.symm.trans c).open_source.mem_nhds
      (show b a ∈ (b.symm.trans c).source from
        ⟨b.map_source hab, by simpa [b.left_inv hab] using hac⟩)] with z hz
    show d (b.symm z) = d (c.symm (c (b.symm z)))
    rw [c.left_inv (x := b.symm z) hz.2]
  have hcb : (c ∘ b.symm) (b a) = c a := by simp [b.left_inv hab]
  rw [hev.fderiv_eq, fderiv_comp _ (hcb.symm ▸ differentiableAt_change hc' hd hac had)
    (differentiableAt_change hb' hc hab hac), hcb]
  rfl

/-- **Change of the reading chart.** -/
theorem flatDifference_change {d : OpenPartialHomeomorph H.Surface ℂ}
    (hc : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ c c.source)
    (hc' : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ c.symm c.target)
    (hd : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ d d.source) {a : H.Surface} (hac : a ∈ c.source)
    (had : a ∈ d.source) (z : H.Surface) :
    flatDifference e d a z = fderiv ℝ (d ∘ c.symm) (c a) (flatDifference e c a z) := by
  simp only [flatDifference, map_add, map_sum, map_smul]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : a ∈ tsupport (e.weight (some i))
    · rw [fderiv_change (e.flat i).smooth_symm hc hc' hd (e.subset_chart i hi) hac had]
    · simp [image_eq_zero_of_notMem_tsupport hi]
  · by_cases hi : a ∈ tsupport (e.weight none)
    · rw [fderiv_change (contMDiffOn_endChart H).2 hc hc' hd (e.subset_endChart hi) hac had]
    · simp [image_eq_zero_of_notMem_tsupport hi]

/-- The difference of a point from itself vanishes. -/
theorem flatDifference_self (a : H.Surface) : flatDifference e c a a = 0 := by
  simp only [flatDifference, sub_self, map_zero, smul_zero, Finset.sum_const_zero, zero_add]
  by_cases h : H.endChart a = 0 <;> simp [h]

/-- The derivative of a change of charts carries the tangent line of a set straightened by both to
itself. -/
theorem apply_change_eq_zero {b : OpenPartialHomeomorph H.Surface ℂ} (L : ℂ →L[ℝ] ℝ)
    {T : Set H.Surface} (hb' : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ b.symm b.target)
    (hc : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ c c.source) {a : H.Surface} (hab : a ∈ b.source)
    (hac : a ∈ c.source) (hT : ∀ q ∈ c.source, q ∈ T → L (c q) = 0) {w : ℂ}
    (hw : ∀ᶠ t : ℝ in 𝓝 0, b.symm (b a + t • w) ∈ T) :
    L (fderiv ℝ (c ∘ b.symm) (b a) w) = 0 := by
  have hd := (differentiableAt_change hb' hc hab hac).hasFDerivAt
  have hl : HasDerivAt (fun t : ℝ => b a + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add (b a)
  have h1 : HasDerivAt (fun t : ℝ => L ((c ∘ b.symm) (b a + t • w)))
      (L (fderiv ℝ (c ∘ b.symm) (b a) w)) 0 :=
    L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hd.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp))
  have h2 : (fun t : ℝ => L ((c ∘ b.symm) (b a + t • w))) =ᶠ[𝓝 0] fun _ => 0 := by
    have hmem : ∀ᶠ t : ℝ in 𝓝 0, b a + t • w ∈ (b.symm.trans c).source :=
      hl.continuousAt.eventually_mem ((b.symm.trans c).open_source.mem_nhds
        (show b a + (0 : ℝ) • w ∈ (b.symm.trans c).source from
          ⟨by simp [b.map_source hab], by simpa [b.left_inv hab] using hac⟩))
    filter_upwards [hw, hmem] with t ht htm
    exact hT _ htm.2 ht
  exact (h1.congr_of_eventuallyEq h2.symm).unique (hasDerivAt_const 0 (0 : ℝ))

/-- A point of the lower set in the chart at the puncture has the angle of an end. -/
theorem exists_angle {a : H.Surface} (ha : a ∈ H.endChart.source) (hne : a ≠ H.puncture)
    (hα : a ∈ H.alphaSet) :
    ∃ q, H.endChart a = (‖H.endChart a‖ : ℂ) * Complex.exp ((H.angle q : ℂ) * Complex.I) := by
  refine (DomainFiniteness.symm_mem_curves_iff H
    (H.endChart_spec.2.2.1 ▸ H.endChart.map_source ha) (endChart_ne_zero ha hne)).1 ?_
  rw [H.endChart.left_inv ha]
  exact Or.inl hα

/-- Nearby points of the lower set in the chart at the puncture are on one ray. -/
theorem im_log_div_eq_zero {a z : H.Surface} (hα : a ∈ H.alphaSet) (hzα : z ∈ H.alphaSet)
    (ha : a ∈ H.endChart.source) (hz : z ∈ H.endChart.source) (hane : a ≠ H.puncture)
    (hzne : z ≠ H.puncture)
    (hgap : |(Complex.log (H.endChart z / H.endChart a)).im| < e.gap) :
    (Complex.log (H.endChart z / H.endChart a)).im = 0 := by
  obtain ⟨p, hp⟩ := exists_angle ha hane hα
  obtain ⟨q, hq⟩ := exists_angle hz hzne hzα
  set A := H.endChart a
  set B := H.endChart z
  have hA0 : A ≠ 0 := endChart_ne_zero ha hane
  have hB0 : B ≠ 0 := endChart_ne_zero hz hzne
  have h1 : Complex.exp (((Complex.log (B / A)).im : ℂ) * Complex.I) =
      Complex.exp (((H.angle q - H.angle p : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.log_im]
    have h := Complex.norm_mul_exp_arg_mul_I (B / A)
    have hn : ((‖B / A‖ : ℝ) : ℂ) ≠ 0 := by simp [hA0, hB0]
    have hne : (‖A‖ : ℂ) * Complex.exp ((H.angle p : ℂ) * Complex.I) ≠ 0 := by
      rw [← hp]; exact hA0
    refine mul_left_cancel₀ hn (h.trans ?_)
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, norm_div, Complex.ofReal_div]
    conv_lhs => rw [hp, hq]
    field_simp
  have h2 : Circle.exp (Complex.log (B / A)).im = Circle.exp (H.angle q - H.angle p) :=
    Subtype.ext (by rw [Circle.coe_exp, Circle.coe_exp]; exact h1)
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp h2
  rw [hm] at hgap ⊢
  exact e.gap_spec q p m hgap

/-- The ray through a point of the lower set in the chart at the puncture stays in it. -/
theorem eventually_add_smul_mem_alphaSet {a : H.Surface} (ha : a ∈ H.endChart.source)
    (hne : a ≠ H.puncture) (hα : a ∈ H.alphaSet) {l : ℂ} (hl : l.im = 0) :
    ∀ᶠ t : ℝ in 𝓝 0, H.endChart.symm (H.endChart a + t • (H.endChart a * l)) ∈ H.alphaSet := by
  have hne0 := endChart_ne_zero ha hne
  have hcont : Continuous fun t : ℝ => H.endChart a + t • (H.endChart a * l) := by fun_prop
  have hball : ∀ᶠ t : ℝ in 𝓝 0, H.endChart a + t • (H.endChart a * l) ∈
      Metric.ball (0 : ℂ) 1 := hcont.continuousAt.eventually_mem
    (Metric.isOpen_ball.mem_nhds (by
      simpa [← H.endChart_spec.2.2.1] using H.endChart.map_source ha))
  have hpos : ∀ᶠ t : ℝ in 𝓝 0, 0 < 1 + t * l.re :=
    continuousAt_const.eventually_lt (by fun_prop) (by simp)
  obtain ⟨p, hp⟩ := exists_angle ha hne hα
  filter_upwards [hball, hpos] with t htb htp
  have hcpl : H.endChart a + t • (H.endChart a * l) =
      ((1 + t * l.re : ℝ) : ℂ) * H.endChart a := by
    rw [show l = (l.re : ℂ) from Complex.ext (by simp) (by simpa using hl)]
    simp only [Complex.real_smul, Complex.ofReal_re]
    push_cast
    ring
  have hne' : H.endChart a + t • (H.endChart a * l) ≠ 0 := by
    rw [hcpl]
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 htp.ne') hne0
  rcases (DomainFiniteness.symm_mem_curves_iff H htb hne').2 ⟨p, by
      rw [hcpl, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos htp,
        Complex.ofReal_mul]
      conv_lhs => rw [hp]
      ring⟩ with h | h
  · exact h
  · obtain ⟨j, hj⟩ := mem_iUnion.1 h
    exact absurd (H.endChart.map_target (H.endChart_spec.2.2.1 ▸ htb))
      (disjoint_left.1 (H.circle_spec.1 j).2 hj)

/-- **The lower set is totally geodesic.** -/
theorem im_flatDifference (hc : IsFlatChart H c) {a z : H.Surface} (hac : a ∈ c.source)
    (hα : a ∈ H.alphaSet) (hzα : z ∈ H.alphaSet) (hd : (a, z) ∈ e.domain) :
    (flatDifference e c a z).im = 0 := by
  have hT : ∀ q ∈ c.source, q ∈ H.alphaSet → Complex.imCLM (c q) = 0 := fun q hq hqα =>
    ((hc.alpha.resolve_left (not_disjoint_iff.2 ⟨a, hac, hα⟩)) q hq).1 hqα
  simp only [flatDifference, Complex.add_im, Complex.im_sum, Complex.smul_im, smul_eq_mul]
  rw [Finset.sum_eq_zero fun i _ => ?_, zero_add]
  · by_cases hi : a ∈ tsupport (e.weight none)
    · obtain ⟨hzs, -, hgap⟩ := hd.2.2.2 hi
      have has := e.subset_endChart hi
      have h0 := e.im_log_div_eq_zero hα hzα has hzs hd.1 hd.2.1 hgap
      exact mul_eq_zero_of_right _ (apply_change_eq_zero Complex.imCLM
        (contMDiffOn_endChart H).2 hc.smooth has hac hT
        (eventually_add_smul_mem_alphaSet has hd.1 hα h0))
    · simp [image_eq_zero_of_notMem_tsupport hi]
  · by_cases hi : a ∈ tsupport (e.weight (some i))
    · have hb := e.flat i
      have hai := e.subset_chart i hi
      have hbα := hb.alpha.resolve_left (not_disjoint_iff.2 ⟨a, hai, hα⟩)
      refine mul_eq_zero_of_right _ (apply_change_eq_zero Complex.imCLM hb.smooth_symm hc.smooth
        hai hac hT ?_)
      have hcont : Continuous fun t : ℝ =>
          e.chart i a + t • (e.chart i z - e.chart i a) := by fun_prop
      filter_upwards [hcont.continuousAt.eventually_mem ((e.chart i).open_target.mem_nhds
        (by simpa using (e.chart i).map_source hai))] with t ht
      refine (hbα _ ((e.chart i).map_target ht)).2 ?_
      rw [(e.chart i).right_inv ht]
      simp [(hbα a hai).1 hα, (hbα z (hd.2.2.1 i hi)).1 hzα]
    · simp [image_eq_zero_of_notMem_tsupport hi]

/-- **The upper set is totally geodesic.** -/
theorem re_flatDifference (hc : IsFlatChart H c) {a z : H.Surface} (hac : a ∈ c.source)
    (hβ : a ∈ H.betaSet) (hzβ : z ∈ H.betaSet) (hd : (a, z) ∈ e.domain) :
    (flatDifference e c a z).re = 0 := by
  have hT : ∀ q ∈ c.source, q ∈ H.betaSet → Complex.reCLM (c q) = 0 := fun q hq hqβ =>
    ((hc.beta.resolve_left (not_disjoint_iff.2 ⟨a, hac, hβ⟩)) q hq).1 hqβ
  have hnone : a ∉ tsupport (e.weight none) := fun h => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 hβ
    exact disjoint_left.1 (H.circle_spec.1 j).2 hj (e.subset_endChart h)
  simp only [flatDifference, image_eq_zero_of_notMem_tsupport hnone, zero_smul, add_zero,
    Complex.re_sum, Complex.smul_re, smul_eq_mul]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : a ∈ tsupport (e.weight (some i))
  · have hb := e.flat i
    have hai := e.subset_chart i hi
    have hbβ := hb.beta.resolve_left (not_disjoint_iff.2 ⟨a, hai, hβ⟩)
    refine mul_eq_zero_of_right _ (apply_change_eq_zero Complex.reCLM hb.smooth_symm hc.smooth
      hai hac hT ?_)
    have hcont : Continuous fun t : ℝ =>
        e.chart i a + t • (e.chart i z - e.chart i a) := by fun_prop
    filter_upwards [hcont.continuousAt.eventually_mem ((e.chart i).open_target.mem_nhds
      (by simpa using (e.chart i).map_source hai))] with t ht
    refine (hbβ _ ((e.chart i).map_target ht)).2 ?_
    rw [(e.chart i).right_inv ht]
    simp [(hbβ a hai).1 hβ, (hbβ z (hd.2.2.1 i hi)).1 hzβ]
  · simp [image_eq_zero_of_notMem_tsupport hi]

/-- The weights sum to one. -/
theorem sum_weight (a : H.Surface) : ∑ i, e.weight (some i) a + e.weight none a = 1 := by
  have h := e.weight.sum_eq_one (mem_univ a)
  rw [finsum_eq_sum_of_fintype, Fintype.sum_option] at h
  rw [add_comm]
  exact h

/-- A term of the difference has the derivative `id` in the second point on the diagonal. -/
theorem hasFDerivAt_term {b : OpenPartialHomeomorph H.Surface ℂ}
    (hb : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ b b.source)
    (hb' : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ b.symm b.target)
    (hc : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ c c.source)
    (hc' : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ c.symm c.target) {a : H.Surface} (hab : a ∈ b.source)
    (hac : a ∈ c.source) {f : ℂ → ℂ}
    (hf : HasFDerivAt f (ContinuousLinearMap.id ℝ ℂ) (b a)) :
    HasFDerivAt (fun y => fderiv ℝ (c ∘ b.symm) (b a) (f (b (c.symm y))))
      (ContinuousLinearMap.id ℝ ℂ) (c a) := by
  have h1 := (differentiableAt_change hc' hb hac hab).hasFDerivAt
  have hf' : HasFDerivAt f (ContinuousLinearMap.id ℝ ℂ) ((b ∘ c.symm) (c a)) := by
    simpa [c.left_inv hac] using hf
  have h2 := (fderiv ℝ (c ∘ b.symm) (b a)).hasFDerivAt.comp (c a) (hf'.comp (c a) h1)
  refine h2.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
  have hev : c ∘ c.symm =ᶠ[𝓝 (c a)] id :=
    (c.open_target.eventually_mem (c.map_source hac)).mono fun y hy => c.right_inv hy
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
  rw [← fderiv_change hc' hb hb' hc hac hab hac w, hev.fderiv_eq, fderiv_id]
  rfl

/-- **The derivative on the diagonal.** -/
theorem hasFDerivAt_flatDifference (hc : IsFlatChart H c) {a : H.Surface} (hac : a ∈ c.source) :
    HasFDerivAt (fun y => flatDifference e c a (c.symm y)) (ContinuousLinearMap.id ℝ ℂ)
      (c a) := by
  have hne : a ≠ H.puncture := fun h => hc.puncture_notMem (h ▸ hac)
  have hsum : (∑ i, e.weight (some i) a • ContinuousLinearMap.id ℝ ℂ) +
      e.weight none a • ContinuousLinearMap.id ℝ ℂ = ContinuousLinearMap.id ℝ ℂ := by
    rw [← Finset.sum_smul, ← add_smul, e.sum_weight a, one_smul]
  rw [← hsum]
  refine (HasFDerivAt.fun_sum fun i _ => ?_).add ?_
  · by_cases hi : a ∈ tsupport (e.weight (some i))
    · exact (hasFDerivAt_term (f := fun q => q - e.chart i a) (e.flat i).smooth
        (e.flat i).smooth_symm hc.smooth hc.smooth_symm (e.subset_chart i hi) hac
        ((hasFDerivAt_id (𝕜 := ℝ) (e.chart i a)).sub_const _)).fun_const_smul (e.weight (some i) a)
    · simp only [image_eq_zero_of_notMem_tsupport hi, zero_smul]
      exact (hasFDerivAt_const _ _).congr_fderiv (zero_smul ℝ _).symm
  · by_cases hi : a ∈ tsupport (e.weight none)
    · have has := e.subset_endChart hi
      have h0 := endChart_ne_zero has hne
      obtain ⟨hh, hh'⟩ := contMDiffOn_endChart H
      refine (hasFDerivAt_term (f := fun q => H.endChart a * Complex.log (q / H.endChart a))
        hh hh' hc.smooth hc.smooth_symm has hac ?_).fun_const_smul (e.weight none a)
      have hd : HasDerivAt (fun q : ℂ => H.endChart a * Complex.log (q / H.endChart a)) 1
          (H.endChart a) := by
        have h := (((hasDerivAt_id (H.endChart a)).div_const (H.endChart a)).clog
          (by simp [h0])).const_mul (H.endChart a)
        simpa [h0] using h
      exact ((hd.hasFDerivAt).restrictScalars ℝ).congr_fderiv
        (ContinuousLinearMap.ext fun w => by simp)
    · simp only [image_eq_zero_of_notMem_tsupport hi, zero_smul]
      exact (hasFDerivAt_const _ _).congr_fderiv (zero_smul ℝ _).symm

/-- **Near the puncture.**  There only the chart at the puncture counts. -/
theorem exists_near_puncture :
    ∃ r > (0 : ℝ), ∀ a ∈ H.endChart.source, a ≠ H.puncture → ‖H.endChart a‖ < r →
      (∀ c z, flatDifference e c a z = fderiv ℝ (c ∘ H.endChart.symm) (H.endChart a)
        (H.endChart a * Complex.log (H.endChart z / H.endChart a))) ∧
      ∀ z, (a, z) ∈ e.domain ↔ z ≠ H.puncture ∧ z ∈ H.endChart.source ∧
        H.endChart z / H.endChart a ∈ Complex.slitPlane ∧
        |(Complex.log (H.endChart z / H.endChart a)).im| < e.gap := by
  have hU : (⋂ i, (tsupport (e.weight (some i)))ᶜ) ∈ 𝓝 H.puncture :=
    (isOpen_iInter_of_finite fun i => (isClosed_tsupport _).isOpen_compl).mem_nhds
      (mem_iInter.2 fun i h => (e.flat i).puncture_notMem (e.subset_chart i h))
  obtain ⟨hsrc, h0, htgt, -, -⟩ := H.endChart_spec
  have hev : ∀ᶠ y in 𝓝 (0 : ℂ), H.endChart.symm y ∈ ⋂ i, (tsupport (e.weight (some i)))ᶜ := by
    rw [← h0]
    exact (H.endChart.tendsto_symm hsrc).eventually hU
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨r, hr, fun a ha hne hlt => ?_⟩
  have hnot : ∀ i, a ∉ tsupport (e.weight (some i)) := fun i => by
    have h := hball (y := H.endChart a) (by simpa using hlt)
    rw [H.endChart.left_inv ha] at h
    exact mem_iInter.1 h i
  have h1 : e.weight none a = 1 := by
    have h := e.sum_weight a
    rwa [Finset.sum_eq_zero fun i _ => image_eq_zero_of_notMem_tsupport (hnot i), zero_add] at h
  refine ⟨fun c z => ?_, fun z => ⟨fun h => ?_, fun h => ?_⟩⟩
  · simp [flatDifference, h1, image_eq_zero_of_notMem_tsupport (hnot _)]
  · exact ⟨h.2.1, h.2.2.2 (subset_tsupport _ (by simp [h1]))⟩
  · exact ⟨hne, h.1, fun i hi => absurd hi (hnot i), fun _ => h.2⟩

/-- **The exponential map.**  Near the diagonal over a compact part of a flat chart the difference
is a diffeomorphism in the second point. -/
theorem exists_exponential (hc : IsFlatChart H c) {K : Set ℂ} (hK : IsCompact K)
    (hKc : K ⊆ c.target) :
    ∃ Θ : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ), (∀ x ∈ K, (x, x) ∈ Θ.source) ∧
      (∀ y ∈ Θ.source, y.1 ∈ c.target ∧ y.2 ∈ c.target ∧
        (c.symm y.1, c.symm y.2) ∈ e.domain ∧
        Θ y = (y.1, flatDifference e c (c.symm y.1) (c.symm y.2))) ∧
      ContDiffOn ℝ ∞ Θ Θ.source ∧ ContDiffOn ℝ ∞ Θ.symm Θ.target := by
  set O : Set (ℂ × ℂ) :=
    c.target ×ˢ c.target ∩ (fun y => (c.symm y.1, c.symm y.2)) ⁻¹' e.domain with hO
  set F : ℂ × ℂ → ℂ × ℂ := fun y => (y.1, flatDifference e c (c.symm y.1) (c.symm y.2)) with hF
  have hOo : IsOpen O := (c.continuousOn_symm.prodMap c.continuousOn_symm).isOpen_inter_preimage
    (c.open_target.prod c.open_target) e.isOpen_domain
  have hFs : ContDiffOn ℝ ∞ F O := by
    refine contDiffOn_fst.prodMk (contMDiffOn_iff_contDiffOn.1 ?_)
    have hc1 : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞
        (fun y : ℂ × ℂ => (c.symm y.1, c.symm y.2)) O :=
      (hc.smooth_symm.comp contDiff_fst.contMDiff.contMDiffOn fun y hy => hy.1.1).prodMk
        (hc.smooth_symm.comp contDiff_snd.contMDiff.contMDiffOn fun y hy => hy.1.2)
    exact (e.contMDiffOn_flatDifference hc.smooth).comp hc1
      fun y hy => ⟨hy.2, c.map_target hy.1.1, mem_univ _⟩
  have hdiag : (fun x => (x, x)) '' K ⊆ O := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨⟨hKc hx, hKc hx⟩, e.diag_mem_domain fun h =>
      hc.puncture_notMem (h ▸ c.map_target (hKc hx))⟩
  have hinj : InjOn F ((fun x => (x, x)) '' K) := by
    rintro _ ⟨x, -, rfl⟩ _ ⟨x', -, rfl⟩ h
    obtain rfl : x = x' := congrArg Prod.fst h
    rfl
  have hder : ∀ y ∈ (fun x => (x, x)) '' K, Function.Injective (fderiv ℝ F y) := by
    rintro _ ⟨x, hx, rfl⟩
    have hd : HasFDerivAt F (fderiv ℝ F (x, x)) (x, x) := ((hFs.contDiffAt
      (hOo.mem_nhds (hdiag ⟨x, hx, rfl⟩))).differentiableAt (by simp)).hasFDerivAt
    have h1 := hd.comp x ((hasFDerivAt_const x x).prodMk (hasFDerivAt_id (𝕜 := ℝ) x))
    have h2 : HasFDerivAt (fun y => F (x, y))
        ((0 : ℂ →L[ℝ] ℂ).prod (ContinuousLinearMap.id ℝ ℂ)) x := by
      have h := e.hasFDerivAt_flatDifference hc (c.map_target (hKc hx))
      rw [c.right_inv (hKc hx)] at h
      exact (hasFDerivAt_const x x).prodMk h
    have hpart : ∀ w, fderiv ℝ F (x, x) (0, w) = (0, w) := fun w => by
      simpa using DFunLike.congr_fun (h1.unique h2) w
    have hfst : ∀ w, (fderiv ℝ F (x, x) w).1 = w.1 := fun w => DFunLike.congr_fun
      ((hd.fst).unique (hasFDerivAt_fst (𝕜 := ℝ) (E := ℂ) (F := ℂ) (p := (x, x)))) w
    refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
    have hw1 : w.1 = 0 := by rw [← hfst, hw]; rfl
    rw [show w = (0, w.2) from Prod.ext hw1 rfl, hpart] at hw
    exact Prod.ext hw1 (congrArg Prod.snd hw :)
  obtain ⟨Θ, hKΘ, hΘO, hΘF, hs, hs'⟩ := exists_openPartialHomeomorph_of_injOn hOo hFs
    (hK.image (by fun_prop)) hdiag hinj hder
  exact ⟨Θ, fun x hx => hKΘ ⟨x, hx, rfl⟩,
    fun y hy => ⟨(hΘO hy).1.1, (hΘO hy).1.2, (hΘO hy).2, hΘF hy⟩, hs, hs'⟩

end FlatSystem

end BorderedFloer.Strips

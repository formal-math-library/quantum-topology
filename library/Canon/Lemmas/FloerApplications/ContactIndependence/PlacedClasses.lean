/-
Classes of discs of a diagram from those of a placed connected sum with a torus.
-/
import Canon.Lemmas.FloerTheory.ConjugationDegree.PlacedMap
import Canon.Lemmas.FloerAnalysis.BP.CrossingMeasure
import Canon.Lemmas.FloerAnalysis.CLS.DiagramRealisation
import Canon.Lemmas.FloerAnalysis.CLS.DiagramRealisationOne
import Canon.Lemmas.FloerAnalysis.HS.DomainCorners
import Canon.Lemmas.FloerAnalysis.MINUS.PointedOfAnalytic
import Canon.Lemmas.FloerAnalysis.Stab.ModelIndex
import Canon.Lemmas.HeegaardFloer.DiagramCurves

/-!
# Classes of a placed connected sum

Every class of discs between generators `x × {c}` and `x' × {c}` of a connected sum with a torus
comes from a class between `x` and `x'`: the two have one domain on the old surface without its
disc, up to a constant.

## Main results

* `Supplements.ContactIndependence.exists_class_of_isPlacedBy`: the class of the diagram.
-/

open scoped Manifold ContDiff Topology
open Set Function Metric Filter FloerAnalysis HeegaardFloer HeegaardFloer.CurveFamily
open SymmetricProductSpace (points)
open FloerTheory.ConjugationDegree FloerTheory.NaturalityStabilisation

noncomputable section

namespace Supplements.ContactIndependence

/-- Round open annuli are connected. -/
theorem isPreconnected_setOf_norm_mem_Ioo {a b : ℝ} (ha : 0 ≤ a) :
    IsPreconnected {z : ℂ | ‖z‖ ∈ Ioo a b} := by
  have h : {z : ℂ | ‖z‖ ∈ Ioo a b} =
      (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) '' (Ioo a b ×ˢ univ) := by
    ext z
    constructor
    · exact fun hz => ⟨(‖z‖, z.arg), ⟨hz, mem_univ _⟩, Complex.norm_mul_exp_arg_mul_I z⟩
    · rintro ⟨p, ⟨hp, -⟩, rfl⟩
      simpa [Complex.norm_exp_ofReal_mul_I, abs_of_pos (ha.trans_lt hp.1)] using hp
  rw [h]
  exact (isPreconnected_Ioo.prod isPreconnected_univ).image _ (by fun_prop)

variable {X : BasedThreeManifold} {D D' : AnalyticDiagram X.orientation} {J : D.StructurePath}
  {J' : D'.StructurePath} {K : StabilisationDatum D J} {ε : Ioo (0 : ℝ) (1 / 4)}
  {h : K.ConnectedSum ε ≃ₜ D'.Surface}

/-- The points of the chart at the disc that lie in the old part are those off a smaller disc. -/
theorem chart_symm_mem_placedMap_source {w : ℂ} (hw : w ∈ K.chart.target) :
    K.chart.symm w ∈ (placedMap h).source ↔ (ε : ℝ) < ‖w‖ := by
  have hs : K.chart.symm w ∈ (placedMap h).source ↔
      K.chart.symm w ∉ K.chart.symm '' closedBall 0 (ε : ℝ) := by
    show K.chart.symm w ∈ (K.oldPart ε).source ↔ _
    rw [(K.isPlumbing ε).1]
    rfl
  rw [hs, ← not_le, not_iff_not]
  refine ⟨?_, fun h => mem_image_of_mem _ (mem_closedBall_zero_iff.2 h)⟩
  rintro ⟨v, hv, hvw⟩
  have hv' : v ∈ K.chart.target := K.closedBall_subset
    (closedBall_subset_closedBall (ε.2.2.le.trans (by norm_num)) hv)
  exact K.chart.symm.injOn hv' hw hvw ▸ mem_closedBall_zero_iff.1 hv

/-- The generator `x × {c}` has as many points at the image of a crossing as `x` at the crossing. -/
theorem count_points_of_appendsCrossing [DecidableEq D.Surface] [DecidableEq D'.Surface]
    {x : D.Generator} {y : D'.SymProduct} (hy : K.AppendsCrossing ε h x.1 y) {q : D.Surface}
    (hq : q ∈ (⋃ i, range (D.lower i)) ∪ ⋃ i, range (D.upper i)) :
    (points y).count (placedMap h q) = (points x.1).count q := by
  have hx : ∀ a ∈ points x.1, a ∈ (placedMap h).source := fun a ha => by
    obtain ⟨p, hp, hpx⟩ := x.2.1
    rw [← hpx] at ha
    obtain ⟨i, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 ha
    exact mem_placedMap_source (notMem_disc (Or.inl (mem_iUnion.2 ⟨i, hp i⟩)))
  have hqs : q ∈ (placedMap h).source := mem_placedMap_source (notMem_disc hq)
  rw [points_of_appendsCrossing hy, Multiset.count_cons_of_ne fun he => notMem_disc hq
    (mem_disc_of_eq hqs (mem_newPart_source (Or.inl crossing_mem.1)) he).1]
  by_cases hqx : q ∈ points x.1
  · exact Multiset.count_map_eq_count _ _ (fun a ha b hb =>
      (placedMap h).injOn (hx a ha) (hx b hb)) q hqx
  · rw [Multiset.count_eq_zero.2 hqx, Multiset.count_eq_zero]
    intro hm
    obtain ⟨a, ha, hae⟩ := Multiset.mem_map.1 hm
    exact hqx ((placedMap h).injOn (hx a ha) hqs hae ▸ ha)

/-- **The class of the diagram**: a class from `x × {c}` to `x' × {c}` comes from one from `x` to
`x'`, with the same domain on the old surface without its disc, up to a constant. -/
theorem exists_class_of_isPlacedBy (hh : K.IsPlacedBy ε D' J' h) (hg : 0 < D.genus)
    {x x' : D.Generator} {y y' : D'.Generator} (hy : K.AppendsCrossing ε h x.1 y.1)
    (hy' : K.AppendsCrossing ε h x'.1 y'.1)
    {ψ : WhitneyClass (torus (range ∘ D'.lower)) (torus (range ∘ D'.upper)) (y : D'.SymProduct) y'}
    {g : D'.Surface → ℤ} (hψ : IsDomain (range ∘ D'.lower) (range ∘ D'.upper) ψ g) :
    ∃ (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) x')
      (f : D.Surface → ℤ) (n : ℤ), IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f ∧
        ∀ q ∈ (placedMap h).source, f q = g (placedMap h q) + n := by
  classical
  have hd : 0 < D.genus + 1 - 1 := by omega
  set P := AnalyticBridge.pointed D hd
  obtain ⟨ha', hb', hab'⟩ := RationalGrading.crossing_families D'
  set e := placedMap h with he
  have hcar := carriesCurves_placedMap hh
  have hgo : ∀ z ∈ offCurves (range ∘ D'.lower) (range ∘ D'.upper), ∀ᶠ w in 𝓝 z, g w = g z :=
    fun z hz => hψ.eventually_eq ha' hb' hz
  -- the function on the old surface
  have hsrc : ∀ q, q ∈ e.source ↔ q ∉ K.chart.symm '' closedBall 0 (ε : ℝ) := fun q => by
    show q ∈ (K.oldPart ε).source ↔ _
    rw [(K.isPlumbing ε).1]
    rfl
  set m := g (e (K.chart.symm (1 / 2)))
  set f : D.Surface → ℤ := fun q => if q ∈ e.source then g (e q) else m with hf
  have hfe : ∀ q ∈ e.source, f q = g (e q) := fun q hq => if_pos hq
  have hoff : ∀ q ∈ K.chart.symm '' closedBall 0 1,
      q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) := fun q hq hq' => notMem_disc hq' hq
  -- it is constant on the disc
  have hball : ∀ q ∈ K.chart.symm '' ball 0 1, f q = m := by
    set N : Set ℂ := {z | ‖z‖ ∈ Ioo (ε : ℝ) 1}
    have hNt : N ⊆ K.chart.target := fun w hw =>
      K.closedBall_subset (mem_closedBall_zero_iff.2 hw.2.le)
    have hc : ContinuousOn (fun w => g (e (K.chart.symm w))) N := fun w hw => by
      have hw' : K.chart.symm w ∈ e.source := (chart_symm_mem_placedMap_source (hNt hw)).2 hw.1
      have h1 := (hgo _ ((Sheet.mem_offCurves_iff hcar hw').1 (hoff _ (mem_image_of_mem _
        (mem_closedBall_zero_iff.2 hw.2.le)))))
      have h2 := ((e.continuousAt hw').comp (K.chart.symm.continuousAt (hNt hw))).eventually h1
      exact (continuousAt_const.congr (h2.mono fun v hv => hv.symm)).continuousWithinAt
    rintro _ ⟨z, hz, rfl⟩
    have hzt := K.closedBall_subset (ball_subset_closedBall hz)
    by_cases hzs : K.chart.symm z ∈ e.source
    · rw [hfe _ hzs]
      exact (isPreconnected_setOf_norm_mem_Ioo ε.2.1.le).constant hc
        ⟨(chart_symm_mem_placedMap_source hzt).1 hzs, mem_ball_zero_iff.1 hz⟩
        ⟨by norm_num; linarith [ε.2.2], by norm_num⟩
    · exact if_neg hzs
  -- it is constant near every point off the circles
  have hfo : ∀ z ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), ∀ᶠ w in 𝓝 z, f w = f z := by
    intro z hz
    by_cases hzs : z ∈ e.source
    · filter_upwards [(e.continuousAt hzs).eventually (hgo _ ((Sheet.mem_offCurves_iff hcar hzs).1
        hz)), e.open_source.mem_nhds hzs] with w hw hws
      rw [hfe w hws, hfe z hzs, hw]
    · have hzb : z ∈ K.chart.symm '' ball 0 1 := by
        rw [hsrc, not_not] at hzs
        exact image_mono (closedBall_subset_ball (ε.2.2.trans (by norm_num))) hzs
      filter_upwards [(K.chart.symm.isOpen_image_of_subset_source isOpen_ball
        (ball_subset_closedBall.trans K.closedBall_subset)).mem_nhds hzb] with w hw
      rw [hball w hw, hball z hzb]
  have hreg := BP.eq_on_regions (D := P) hfo
  -- the corners
  have hcor : DomainBoundary.HasCorners (⋃ i, range (D.lower i)) (⋃ i, range (D.upper i)) f
      x.1 x'.1 := by
    intro q hq
    have hqs : q ∈ e.source := mem_placedMap_source (notMem_disc (Or.inl hq.1))
    have hq' : e q ∈ (⋃ i, range (D'.lower i)) ∩ ⋃ i, range (D'.upper i) :=
      ⟨(hcar.fst q hqs).1 hq.1, (hcar.snd q hqs).1 hq.2⟩
    have hd' : 0 < D'.genus + 1 - 1 := (mem_iUnion.1 hq'.1).choose.pos
    obtain ⟨Ψ, hst, hsub, hax⟩ := BP.exists_straightening_chart (AnalyticBridge.pointed D' hd') hq'
      ((e.isOpen_image_of_subset_source (e.open_source.inter (chartAt ℂ q).open_source)
        inter_subset_left).mem_nhds (mem_image_of_mem _ ⟨hqs, mem_chart_source ℂ q⟩))
    refine ⟨e ≫ₕ Ψ, isStraightening_comap e (mdifferentiableOn_placedMap hh) hqs hst hsub,
      fun z hz => ⟨(hcar.fst z hz.1).trans (hax _ hz.2).1, (hcar.snd z hz.1).trans (hax _ hz.2).2⟩,
      ?_⟩
    have halt := (hψ.hasCorners ha' hb' hab').alternatingSum_eq
      (BP.eq_on_regions (D := AnalyticBridge.pointed D' hd') hgo) hq' one_ne_zero hst hax
    rw [count_points_of_appendsCrossing hy (Or.inl hq.1),
      count_points_of_appendsCrossing hy' (Or.inl hq.1)] at halt
    have hval : ∀ j, f (quadrantPoint (CornerChart.onUniv (e ≫ₕ Ψ)) j) =
        g (quadrantPoint (CornerChart.onUniv Ψ) j) := fun j => by
      obtain ⟨w, hw, hwe⟩ := hsub (Stab.quadrantPoint_onUniv_mem_source hst.target_eq j)
      show f (e.symm (quadrantPoint (CornerChart.onUniv Ψ) j)) = _
      rw [← hwe, e.left_inv hw.1, hfe w hw.1]
    simp only [CornerChart.alternatingSum, hval] at halt ⊢
    exact halt
  rcases Nat.lt_or_ge (D.genus + 1 - 1) 2 with h2 | h2
  · obtain ⟨φ, n, hφ⟩ := PointedDiagram.exists_isDomain_add_of_hasCorners (D := P)
      (show D.genus + 1 - 1 = 1 by omega) x.2 x'.2 hreg hcor
    exact ⟨φ, _, n, hφ, fun q hq => by rw [hfe q hq]⟩
  · obtain ⟨φ, hφ⟩ := PointedDiagram.exists_isDomain_of_hasCorners (D := P) h2 x x' hreg hcor
    exact ⟨φ, f, 0, hφ, fun q hq => by rw [hfe q hq, add_zero]⟩

/-- Domains on the old surface that differ by a constant on the image of the old part, where they
are read off on the connected sum, differ by a constant. -/
theorem eq_add_of_placedMap {x y x' y' : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) y}
    {φ' : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x' : D.SymProduct) y'}
    {f f' : D.Surface → ℤ} (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f)
    (hf' : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ' f') {k : ℤ}
    (hk : ∀ q ∈ (placedMap h).source, q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) →
      f' q = f q + k) :
    ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), f' q = f q + k := by
  obtain ⟨ha, hb, -⟩ := RationalGrading.crossing_families D
  intro q hq
  by_cases hqs : q ∈ (placedMap h).source
  · exact hk q hqs hq
  have hqΔ : q ∈ K.chart.symm '' closedBall 0 1 := by
    by_contra h'
    exact hqs (mem_placedMap_source h')
  have hΔ : K.chart.symm '' closedBall 0 1 ⊆
      connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ D.upper)) q :=
    ((convex_closedBall (0 : ℂ) 1).isPreconnected.image _
      (K.chart.symm.continuousOn.mono K.closedBall_subset)).subset_connectedComponentIn hqΔ
        fun p hp hp' => notMem_disc hp' hp
  have hh : (1 / 2 : ℂ) ∈ closedBall (0 : ℂ) 1 := by norm_num
  have hp := hΔ (mem_image_of_mem K.chart.symm hh)
  rw [← hf.eq_of_mem_connectedComponentIn ha.isClosed_range hb.isClosed_range hq hp,
    ← hf'.eq_of_mem_connectedComponentIn ha.isClosed_range hb.isClosed_range hq hp]
  exact hk _ ((chart_symm_mem_placedMap_source (K.closedBall_subset hh)).2
    (by norm_num; linarith [ε.2.2])) (connectedComponentIn_subset _ _ hp)

end Supplements.ContactIndependence

end

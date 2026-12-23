import Canon.Lemmas.DerivedGeometry.SmoothPoints.CodifferentialOnCharts

/-!
# Inverse images of points of the singularities along maps of prestacks

Let `f : Z ⟶ Y` be a map of prestacks whose smooth affines are quasi-smooth of finite type. A point
of the singularities of `Y` and a point of `Z` over it, both of which pass through smooth affines,
have exactly one inverse image, and it is read on any one pair of these affines over `f`.

See more: Arinkin and Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, 8.1.5.

## Main results

* `DerivedGeometry.Prestack.isPullbackFunctional_iff_of_charts`: inverse images on one pair of
  affines;
* `DerivedGeometry.Prestack.existsUnique_isPullbackFunctional_map`: there is exactly one.
-/

universe u

open CategoryTheory SSet Simplicial Opposite CommDGAlgCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] [IsNoetherianRing k] {Y Z : Prestack k}
  (hT : InfinityCat.IsEquivalence (toAnimated k))
  (hY : ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌, Algebra.FiniteType k
    (zeroHomology (algebraOf ((smoothPoints.algebra Y).app _ y)).1))
  (hqY : ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌,
    DG.IsQuasiSmoothAlgebra (algebraOf ((smoothPoints.algebra Y).app _ y)))
  (hZ : ∀ z : (smoothPoints Z : SSet.{u + 1}) _⦋0⦌, Algebra.FiniteType k
    (zeroHomology (algebraOf ((smoothPoints.algebra Z).app _ z)).1))
  (hqZ : ∀ z : (smoothPoints Z : SSet.{u + 1}) _⦋0⦌,
    DG.IsQuasiSmoothAlgebra (algebraOf ((smoothPoints.algebra Z).app _ z)))
  {f : Z ⟶ Y} {w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} {w' : (dgPoints Z : SSet.{u + 1}) _⦋0⦌}
  {g : Edge w ((dgPointsMap f).app _ w')} {K K' : Type u} [CommRing K] [CommRing K'] {γ : K →+* K'}
  {ev : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w)).1 →+* K}
  {ev' : zeroHomology (algebraOf ((dgPoints.algebra Z).app _ w')).1 →+* K'}
  {A : singularityFibre Y w ev} {A' : singularityFibre Z w' ev'}

omit [IsNoetherianRing k] in
/-- An inverse image has the value of the singular codifferential on each pair of charts at the
points themselves. -/
theorem IsPullbackFunctional.isCodifferentialValue (h : IsPullbackFunctional g γ A A' f)
    {c : SmoothChartAt Y w} {c' : SmoothChartAt Z w'}
    {e : Edge c.chart.1 ((dgPointsMap f).app _ c'.chart.1)}
    {d : Edge c.chart.1 ((dgPointsMap f).app _ w')} (s : Nonempty (Edge.CompStruct c.edge g d))
    (s' : Nonempty (Edge.CompStruct e (c'.edge.map (dgPointsMap f)) d)) :
    DG.IsCodifferentialValue (edgeMap e) γ ((onCharts A).1 c) ((onCharts A').1 c') := by
  have t : Nonempty (Edge.CompStruct g ((Edge.id w').map (dgPointsMap f)) g) := by
    rw [Edge.map_id]
    exact ⟨.compId g⟩
  exact h.2 (.self ev) (.self ev') g γ g ⟨.idComp _⟩ t (fun _ => rfl) h.1 c c' e d s s'

include hT hY hqY hZ hqZ

/-- Functionals on charts that correspond over `f` give an inverse image. -/
theorem IsChartCodifferential.isPullbackFunctional (hw : Nonempty (SmoothChartAt Y w))
    (hw' : Nonempty (SmoothChartAt Z w')) {P : chartFunctionals Y ((dgPointsMap f).app _ w') ev'}
    (hP : IsChartPullback g γ (onCharts A) P) (hev : CarriesEvaluation g γ ev ev')
    (h : IsChartCodifferential P (onCharts A')) : IsPullbackFunctional g γ A A' f := by
  refine ⟨hev, fun v v' m δ d t t' hδ hm c c' e d' s s' => ?_⟩
  have hv : Nonempty (SmoothChartAt Y v.point) := hw.elim fun c =>
    (exists_pushChart c v.edge).elim fun d hd => hd.elim fun φ hφ => ⟨⟨c.chart, d, φ, hφ.1⟩⟩
  have hv' : CarriesEvaluation (v'.edge.map (dgPointsMap f)) (algebraMap K' v'.value) ev' v'.eval :=
    v'.over
  obtain ⟨d₀, ψ₀, hψ₀, -⟩ := exists_pushChart hw.some g
  obtain ⟨Q, hQ, -⟩ := existsUnique_isPullbackFunctional hT hY hqY (carriesEvaluation_iff.1 hm) hv
    (functionalsAt v A)
  obtain ⟨Q', hQ', -⟩ := existsUnique_isPullbackFunctional hT hY hqY (carriesEvaluation_iff.1 hv')
    ⟨⟨hw.some.chart, d₀, ψ₀, hψ₀⟩⟩ P
  have h₁ := (isChartPullback_onCharts A v).comp t hQ
  rw [show δ.comp (algebraMap K v.value) = (algebraMap K' v'.value).comp γ from
    RingHom.ext hδ] at h₁
  obtain rfl := (existsUnique_isPullbackFunctional hT hY hqY h₁.1 hw _).unique h₁ (hP.comp t' hQ')
  exact (DG.isCodifferentialValue_iff_of_map (hQ.2 c d' (edgeMap d') (algebraEdge_edgeMap d') s)).2
    (h.of_isChartPullback hT hY hqY hZ hqZ ⟨hw.some.chart, d₀, ψ₀, hψ₀⟩ hw'.some hQ'
      (isChartPullback_onCharts A' v') ⟨c.chart, d', edgeMap d', algebraEdge_edgeMap d'⟩ c' e
        (edgeMap e) (algebraEdge_edgeMap e) s')

/-- **Inverse images are read on any one pair of charts over `f`.** -/
theorem isPullbackFunctional_iff_of_charts (hev : CarriesEvaluation g γ ev ev')
    {c : SmoothChartAt Y w} {c' : SmoothChartAt Z w'}
    {e : Edge c.chart.1 ((dgPointsMap f).app _ c'.chart.1)}
    {d : Edge c.chart.1 ((dgPointsMap f).app _ w')} (s : Nonempty (Edge.CompStruct c.edge g d))
    (s' : Nonempty (Edge.CompStruct e (c'.edge.map (dgPointsMap f)) d)) :
    IsPullbackFunctional g γ A A' f ↔
      DG.IsCodifferentialValue (edgeMap e) γ ((onCharts A).1 c) ((onCharts A').1 c') := by
  refine ⟨fun h => h.isCodifferentialValue s s', fun h => ?_⟩
  obtain ⟨P, hP, -⟩ := existsUnique_isPullbackFunctional hT hY hqY (carriesEvaluation_iff.1 hev) ⟨c⟩
    (onCharts A)
  exact (isChartCodifferential_of_value hT hY hqY hZ hqZ
    (c₀ := ⟨c.chart, d, edgeMap d, algebraEdge_edgeMap d⟩) (c₀' := c') (algebraEdge_edgeMap e) s'
      ((DG.isCodifferentialValue_iff_of_map (hP.2 c d _ (algebraEdge_edgeMap d) s)).1
        h)).isPullbackFunctional hT hY hqY hZ hqZ ⟨c⟩ ⟨c'⟩ hP hev

set_option maxHeartbeats 400000 in
/-- **A point of the singularities and a point of the source over it have exactly one inverse image
along each map of quasi-smooth prestacks**, if both pass through smooth affines. -/
theorem existsUnique_isPullbackFunctional_map (hw : Nonempty (SmoothChartAt Y w))
    (hw' : Nonempty (SmoothChartAt Z w')) (hev : CarriesEvaluation g γ ev ev')
    (A : singularityFibre Y w ev) :
    ∃! A' : singularityFibre Z w' ev', IsPullbackFunctional g γ A A' f := by
  obtain ⟨c⟩ := hw
  obtain ⟨d, ψ, hψ, s⟩ := exists_pushChart c g
  obtain ⟨D, e, s'⟩ := exists_chart_over_map hT f ⟨c.chart, d, ψ, hψ⟩ hw'.some
  have : Algebra.FiniteType k (zeroHomology (algebraOf ((dgPoints.algebra Y).app _ c.chart.1)).1) :=
    hY c.chart
  obtain ⟨Q, hQ, hu⟩ := DG.existsUnique_isCodifferentialValue (φ := edgeMap e) (γ := γ)
    (ev' := D.eval ev') (hqY c.chart) (fun r => (apply_eval_eq_of_push (carriesEvaluation_iff.1 hev)
      hψ s r).trans (eval_eq_of_chartMap (algebraEdge_edgeMap e) s' r)) ((onCharts A).1 c)
  have hbij := (bijective_singularityFibre_chart hT hZ hqZ ev' D).comp
    (bijective_onCharts hT hZ hqZ hw')
  obtain ⟨A', rfl⟩ := hbij.2 Q
  have h (A'' : singularityFibre Z w' ev') :=
    isPullbackFunctional_iff_of_charts hT hY hqY hZ hqZ (A := A) (A' := A'') hev s s'
  exact ⟨A', (h A').2 hQ, fun A'' h' => hbij.1 (hu _ ((h A'').1 h'))⟩

end DerivedGeometry.Prestack

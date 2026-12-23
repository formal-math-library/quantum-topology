import Canon.Lemmas.DerivedGeometry.SingularSupport.CodifferentialValue
import Canon.Lemmas.DerivedGeometry.SmoothPoints.SingularityFibreOnCharts

/-!
# Points of the singularities along maps of charts

Let the affines smooth over a prestack be quasi-smooth of finite type. The functionals of a point of
the singularities on two charts through a dg point correspond under the singular codifferential of
each map between the charts, smooth or not.

See more: Arinkin and Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, 8.2.

## Main results

* `DerivedGeometry.Prestack.isCodifferentialValue_of_chartEdge`
-/

universe u

open CategoryTheory SSet Simplicial Opposite CommDGAlgCat InfinityCat
open SSet (edgeClass)

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] [IsNoetherianRing k] {Y : Prestack k}
  {w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} {K : Type u} [CommRing K]
  {ev : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w)).1 →+* K}

variable (hT : InfinityCat.IsEquivalence (toAnimated k))
  (hft : ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌, Algebra.FiniteType k
    (zeroHomology (algebraOf ((smoothPoints.algebra Y).app _ y)).1))
  (hqs : ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌,
    DG.IsQuasiSmoothAlgebra (algebraOf ((smoothPoints.algebra Y).app _ y)))
include hT hft hqs

/-- **The functionals of a point of the singularities correspond along every map of charts.** -/
theorem isCodifferentialValue_of_chartEdge (A : chartFunctionals Y w ev) {c c' : SmoothChartAt Y w}
    (m : Edge c.chart.1 c'.chart.1) (t : Nonempty (Edge.CompStruct m c'.edge c.edge)) {L : Type u}
    [CommRing L] {γ : L →+* K}
    {v : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ c.chart.1)).1 →+* L}
    {B : DG.singularityFunctionals v} (hB : ∀ ξ, (A.1 c).1 ξ = γ (B.1 ξ)) :
    DG.IsCodifferentialValue (edgeMap m) γ B (A.1 c') := by
  have := quasicategory_dgPoints Y
  obtain ⟨D, a, b, ta, tb, hD⟩ := exists_universalRefinement hT c c'
  have : Algebra.FiniteType k (zeroHomology (algebraOf ((dgPoints.algebra Y).app _ c.chart.1)).1) :=
    hft c.chart
  have : Algebra.FiniteType k
      (zeroHomology (algebraOf ((dgPoints.algebra Y).app _ c'.chart.1)).1) := hft c'.chart
  have : Algebra.FiniteType k (zeroHomology (algebraOf ((dgPoints.algebra Y).app _ D.chart.1)).1) :=
    hft D.chart
  obtain ⟨s, ⟨hsa, hsb⟩, -⟩ := hD c'.chart.1 (edgeClass m) (edgeClass (.id c'.chart.1))
  obtain ⟨δ, rfl⟩ := TwoCells.exists_homMk_eq s
  obtain ⟨tad⟩ := (TwoCells.nonempty_compStruct_iff _ δ _).2 hsa
  obtain ⟨tbd⟩ := (TwoCells.nonempty_compStruct_iff _ δ _).2 hsb
  have hid := algebraEdge_id_dgPoints (Y := Y) c'.chart.1
  have hδ (r) : D.eval ev r = c'.eval ev (zeroHomologyMap (edgeMap δ) r) := by
    have h : edgeClass δ ≫ edgeClass c'.edge = edgeClass D.edge := by
      refine (hD w (edgeClass c.edge) (edgeClass c'.edge)).unique ⟨?_, ?_⟩
        ⟨(TwoCells.nonempty_compStruct_iff _ _ _).1 ta,
          (TwoCells.nonempty_compStruct_iff _ _ _).1 tb⟩
      · rw [← Category.assoc, hsa]
        exact (TwoCells.nonempty_compStruct_iff _ _ _).1 t
      · rw [← Category.assoc, hsb]
        exact (congrArg (· ≫ _) (Truncated.HomotopyCategory.homMk_id _)).trans (Category.id_comp _)
    exact congrArg ev (zeroHomologyMap_apply_of_triangle
      ((TwoCells.nonempty_compStruct_iff _ _ _).2 h).some (algebraEdge_edgeMap δ) c'.map_edge
        D.map_edge r)
  obtain ⟨l, hl, hlA⟩ := exists_extension_pullbackClass (f := edgeMap m)
    (algebraOf ((dgPoints.algebra Y).app _ c.chart.1)).2
    (algebraOf ((dgPoints.algebra Y).app _ c'.chart.1)).2 (hqs c.chart) (c'.eval ev) (A.1 c).1
    fun r ξ => ((A.1 c).2 r ξ).trans (congrArg (· * _) (congrArg ev
      (zeroHomologyMap_apply_of_triangle t.some (algebraEdge_edgeMap m) c'.map_edge c.map_edge r)))
  refine DG.isCodifferentialValue_iff.2 ⟨l, hl, fun ξ => (hlA ξ).trans (hB ξ), fun η => ?_⟩
  let Q : DG.singularityFunctionals (c'.eval ev) :=
    ⟨l.comp (DG.tangentClassMap (edgeMap m)).toAddMonoidHom, fun r η => by
      show l (DG.tangentClassMap (edgeMap m) (r • η)) = _
      rw [map_smul, hl]
      rfl⟩
  obtain ⟨η', hη⟩ := (relatedClasses_of_smoothEdge hft hqs b
    (algebraEdge_edgeMap (chartEdge b))).2.2.1 η
  obtain ⟨ζ, hζ, e⟩ := exists_isRelatedClass_apply_eq hT hft hqs a δ tad
    (algebraEdge_edgeMap (chartEdge a)) (algebraEdge_edgeMap δ) (algebraEdge_edgeMap m) hδ
    (A.1 D) Q (fun ξ => (A.1 c).1 ξ)
    (apply_eq_of_isRelatedClass ev A a ta (algebraEdge_edgeMap (chartEdge a)))
    (fun ξ ζ h => (congrArg l ((isRelatedClass_iff_tangentClassMap _).1 h)).trans (hlA ξ)) η'
  obtain rfl : η = ζ := eq_of_isRelatedClass_id hft hqs c'.chart
    (isRelatedClass_of_triangle tbd (algebraEdge_edgeMap (chartEdge b)) (algebraEdge_edgeMap δ) hid
      (hqs c'.chart) (hqs D.chart) hη hζ)
  exact e.trans (apply_eq_of_isRelatedClass ev A b tb (algebraEdge_edgeMap (chartEdge b)) η η' hη)

/-- Functionals that agree along a map of points correspond along every map of charts over it. -/
theorem AgreeAlong.isCodifferentialValue {w' : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} {K' : Type u}
    [CommRing K'] {ev' : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w')).1 →+* K'}
    {g : Edge w w'} {γ : K →+* K'}
    {B : ∀ c : SmoothChartAt Y w, DG.singularityFunctionals (c.eval ev)}
    {A : chartFunctionals Y w' ev'} (h : AgreeAlong g γ B A.1) {c : SmoothChartAt Y w}
    {c' : SmoothChartAt Y w'} {m : Edge c.chart.1 c'.chart.1} {d : Edge c.chart.1 w'}
    (t : Nonempty (Edge.CompStruct c.edge g d)) (t' : Nonempty (Edge.CompStruct m c'.edge d)) :
    DG.IsCodifferentialValue (edgeMap m) γ (B c) (A.1 c') :=
  isCodifferentialValue_of_chartEdge hT hft hqs A
    (c := ⟨c.chart, d, edgeMap d, algebraEdge_edgeMap d⟩) m t' fun ξ => agreeAlong_iff.1 h c
      ⟨c.chart, d, edgeMap d, algebraEdge_edgeMap d⟩ (.id c.chart) d (𝟙 _) t ⟨.idComp _⟩
        (algebraEdge_id_dgPoints c.chart.1) ξ ξ (isRelatedClass_self _ ξ)

end DerivedGeometry.Prestack

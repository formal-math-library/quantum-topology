import Canon.Lemmas.DerivedGeometry.SingularSupport.CodifferentialComposites
import Canon.Lemmas.DerivedGeometry.SmoothPoints.ChartCodifferential
import Canon.Lemmas.DerivedGeometry.SmoothPoints.ChartsOverMap
import Canon.Lemmas.DerivedGeometry.SmoothPoints.SingularityInverseImage

/-!
# The singular codifferential of a map of prestacks on charts

Let `f : Z ⟶ Y` be a map of prestacks whose smooth affines are quasi-smooth of finite type, and let
a point of `Z` and its image in `Y` pass through smooth affines. Whether functionals on the charts
of `Y` and of `Z` correspond under the singular codifferential of `f` is read on any one pair of
charts.

See more: Arinkin and Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, 8.1.5.

## Main definitions and results

* `DerivedGeometry.DG.IsCodifferentialValue.long`,
  `DerivedGeometry.DG.IsCodifferentialValue.second`,
  `DerivedGeometry.DG.IsCodifferentialValue.first`: the sides of a triangle of algebras;
* `DerivedGeometry.Prestack.IsChartCodifferential`: the values on charts;
* `DerivedGeometry.Prestack.isChartCodifferential_of_value`: they are read on one pair of charts;
* `DerivedGeometry.Prestack.IsChartCodifferential.of_isChartPullback`: base change.
-/

universe u

open CategoryTheory SSet Simplicial Opposite CommDGAlgCat InfinityCat
open SSet (edgeClass)

noncomputable section

namespace DerivedGeometry

section Values

variable {k : Type u} [CommRing k] {R R' : CommDGAlgCat.{u} k} [Fact (IsSemifree R)]
  [Fact (IsSemifree R')] {φ : R ⟶ R'} {K K' : Type u} [CommRing K] [CommRing K']
  {ev : zeroHomology R →+* K} {ev₁ : zeroHomology R →+* K'} {B : DG.singularityFunctionals ev}
  {B₁ : DG.singularityFunctionals ev₁} {γ : K →+* K'} (hB : ∀ ξ, B₁.1 ξ = γ (B.1 ξ))
include hB

/-- The values over a map `γ` of values are those at the functional followed by `γ`. -/
theorem DG.isCodifferentialValue_iff_of_map {ev' : zeroHomology R' →+* K'}
    {B' : singularityFunctionals ev'} :
    IsCodifferentialValue φ γ B B' ↔ IsCodifferentialValue φ (RingHom.id K') B₁ B' :=
  exists_congr fun _ => and_congr_right fun _ => and_congr_left fun _ =>
    forall_congr' fun ξ => hB ξ ▸ Iff.rfl

/-- Values of the singular codifferential are compatible with maps of values. -/
theorem DG.IsCodifferentialValue.map {ev' : zeroHomology R' →+* K} {ev₁' : zeroHomology R' →+* K'}
    {B' : singularityFunctionals ev'} {B₁' : singularityFunctionals ev₁'}
    (h : IsCodifferentialValue φ (RingHom.id K) B B') (hev : ∀ r, γ (ev' r) = ev₁' r)
    (hB' : ∀ ξ, B₁'.1 ξ = γ (B'.1 ξ)) : IsCodifferentialValue φ (RingHom.id K') B₁ B₁' := by
  obtain ⟨x, hx, h₁, h₂⟩ := h
  exact ⟨γ.comp x, fun r => (congrArg γ (hx r)).trans (hev r),
    fun ξ => (congrArg γ (h₁ ξ)).trans (hB ξ).symm, fun ξ => (congrArg γ (h₂ ξ)).trans (hB' ξ).symm⟩

end Values

variable {k : Type u} [CommRing k] [Algebra ℚ k]

section Triangle

variable {R S T : {R : CommDGAlgCat.{u} k // IsSemifree R}} {f : R.1 ⟶ S.1} {g : S.1 ⟶ T.1}
  {h : R.1 ⟶ T.1} (t : Nonempty (Edge.CompStruct (algebraEdge f) (algebraEdge g) (algebraEdge h)))
include t

/-- The maps of `H₀` of a triangle of algebras compose. -/
theorem zeroHomologyMap_apply_of_compStruct (r : zeroHomology R.1) :
    zeroHomologyMap h r = zeroHomologyMap g (zeroHomologyMap f r) := by
  obtain ⟨H, h₀, h₁⟩ := exists_path_of_compStruct t.some
  obtain ⟨GR⟩ := FreeGenerators.nonempty_of_isSemifree R.2
  obtain ⟨GT⟩ := FreeGenerators.nonempty_of_isSemifree T.2
  simp only [← mapZeroHomology_eq_zeroHomologyMap, ← mapZeroHomology_comp_apply, ← h₀, ← h₁,
    mapZeroHomology_eval GT GR H]

namespace DG

variable [IsNoetherianRing k] [Algebra.FiniteType k (zeroHomology R.1)]
  [Algebra.FiniteType k (zeroHomology S.1)] (hR : IsQuasiSmoothAlgebra R)
  (hS : IsQuasiSmoothAlgebra S) {K : Type u} [CommRing K] {ev : zeroHomology R.1 →+* K}
  {ev' : zeroHomology S.1 →+* K} {ev'' : zeroHomology T.1 →+* K}
  (hev : ∀ r, ev r = ev' (zeroHomologyMap f r)) (hev' : ∀ r, ev' r = ev'' (zeroHomologyMap g r))
  {B : singularityFunctionals ev} {B' : singularityFunctionals ev'}
  {B'' : singularityFunctionals ev''}
include hR hS hev hev'

/-- Values of the singular codifferential along two sides of a triangle are values along the long
side. -/
theorem IsCodifferentialValue.long (h₁ : IsCodifferentialValue f (RingHom.id K) B B')
    (h₂ : IsCodifferentialValue g (RingHom.id K) B' B'') :
    IsCodifferentialValue h (RingHom.id K) B B'' := by
  obtain ⟨H, h₀, h₁'⟩ := exists_path_of_compStruct t.some
  exact h₁.comp hR h₀ h₁' hS hev hev' h₂

/-- Values along the first and the long side are values along the second side. -/
theorem IsCodifferentialValue.second (h₁ : IsCodifferentialValue f (RingHom.id K) B B')
    (h₃ : IsCodifferentialValue h (RingHom.id K) B B'') :
    IsCodifferentialValue g (RingHom.id K) B' B'' := by
  obtain ⟨Q, hQ, -⟩ := existsUnique_isCodifferentialValue (φ := g) (γ := RingHom.id K) hS hev' B'
  obtain rfl := (existsUnique_isCodifferentialValue (φ := h) (γ := RingHom.id K) hR (fun r =>
    (hev r).trans ((hev' _).trans (congrArg ev'' (zeroHomologyMap_apply_of_compStruct t r).symm)))
      B).unique (h₁.long t hR hS hev hev' hQ) h₃
  exact hQ

/-- Values along the long and the second side are values along the first side, if each value along
the second comes from one functional. -/
theorem IsCodifferentialValue.first (h₃ : IsCodifferentialValue h (RingHom.id K) B B'')
    (h₂ : ∀ Q : singularityFunctionals ev', IsCodifferentialValue g (RingHom.id K) Q B'' → Q = B') :
    IsCodifferentialValue f (RingHom.id K) B B' := by
  obtain ⟨Q, hQ, -⟩ := existsUnique_isCodifferentialValue (φ := f) (γ := RingHom.id K) hR hev B
  exact h₂ Q (hQ.second t hR hS hev hev' h₃) ▸ hQ

end DG

end Triangle

namespace Prestack

variable {Y Z : Prestack k}

omit [Algebra ℚ k] in
/-- A triangle of dg points gives one of algebras. -/
theorem nonempty_compStruct_algebraEdge {x y z : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} {a : Edge x y}
    {b : Edge y z} {d : Edge x z} (t : Nonempty (Edge.CompStruct a b d))
    {R S T : {R : CommDGAlgCat.{u} k // IsSemifree R}} {f : R.1 ⟶ S.1} {g : S.1 ⟶ T.1}
    {h : R.1 ⟶ T.1} (hf : (algebraEdge f).edge = (dgPoints.algebra Y).app _ a.edge)
    (hg : (algebraEdge g).edge = (dgPoints.algebra Y).app _ b.edge)
    (hh : (algebraEdge h).edge = (dgPoints.algebra Y).app _ d.edge) :
    Nonempty (Edge.CompStruct (algebraEdge f) (algebraEdge g) (algebraEdge h)) :=
  ⟨Edge.CompStruct.mk ((dgPoints.algebra Y).app _ t.some.simplex)
    ((t.some.map (dgPoints.algebra Y)).d₂.trans hf.symm)
    ((t.some.map (dgPoints.algebra Y)).d₀.trans hg.symm)
    ((t.some.map (dgPoints.algebra Y)).d₁.trans hh.symm)⟩

/-- Evaluation at a point is carried along the maps of its charts. -/
theorem eval_eq_of_chartEdge {w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} {K : Type u} [CommRing K]
    {ev : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w)).1 →+* K}
    {c c' : SmoothChartAt Y w} {a : Edge c.chart.1 c'.chart.1}
    (t : Nonempty (Edge.CompStruct a c'.edge c.edge)) (r) :
    c.eval ev r = c'.eval ev (zeroHomologyMap (edgeMap a) r) :=
  congrArg ev (zeroHomologyMap_apply_of_compStruct
    (nonempty_compStruct_algebraEdge t (algebraEdge_edgeMap a) c'.map_edge c.map_edge) r)

section Chart

variable [IsNoetherianRing k] (hT : InfinityCat.IsEquivalence (toAnimated k))
  (hft : ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌, Algebra.FiniteType k
    (zeroHomology (algebraOf ((smoothPoints.algebra Y).app _ y)).1))
  (hqs : ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌,
    DG.IsQuasiSmoothAlgebra (algebraOf ((smoothPoints.algebra Y).app _ y)))
  {K : Type u} [CommRing K]
include hT hft hqs

/-- The value of the singular codifferential on an affine through which a point passes is read on
any one chart at the point. -/
theorem isCodifferentialValue_of_chart {w z : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    {ev : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w)).1 →+* K}
    (B : chartFunctionals Y w ev) {q : Edge z w} {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    {ψ : R.1 ⟶ (algebraOf ((dgPoints.algebra Y).app _ w)).1}
    (hψ : (algebraEdge ψ).edge = (dgPoints.algebra Y).app _ q.edge)
    {Q : DG.singularityFunctionals (ev.comp (zeroHomologyMap ψ).toRingHom)}
    {c₀ c : SmoothChartAt Y w} {e₀ : Edge c₀.chart.1 z} {e : Edge c.chart.1 z}
    {ε₀ : (algebraOf ((dgPoints.algebra Y).app _ c₀.chart.1)).1 ⟶ R.1}
    {ε : (algebraOf ((dgPoints.algebra Y).app _ c.chart.1)).1 ⟶ R.1}
    (hε₀ : (algebraEdge ε₀).edge = (dgPoints.algebra Y).app _ e₀.edge)
    (hε : (algebraEdge ε).edge = (dgPoints.algebra Y).app _ e.edge)
    (t₀ : Nonempty (Edge.CompStruct e₀ q c₀.edge)) (t : Nonempty (Edge.CompStruct e q c.edge))
    (h : DG.IsCodifferentialValue ε₀ (RingHom.id K) (B.1 c₀) Q) :
    DG.IsCodifferentialValue ε (RingHom.id K) (B.1 c) Q := by
  have := quasicategory_dgPoints Y
  obtain ⟨E, a₀, a, ta₀, ta, hE⟩ := exists_universalRefinement hT c₀ c
  obtain ⟨s, ⟨hs₀, hs⟩, -⟩ := hE z (edgeClass e₀) (edgeClass e)
  obtain ⟨s, rfl⟩ := TwoCells.exists_homMk_eq (E := (dgPoints Y : SSet.{u + 1})) s
  have tE : Nonempty (Edge.CompStruct s q E.edge) := by
    simp only [TwoCells.nonempty_compStruct_iff] at *
    refine (hE w (edgeClass c₀.edge) (edgeClass c.edge)).unique ⟨?_, ?_⟩ ⟨ta₀, ta⟩
    · rw [← Category.assoc, hs₀, t₀]
    · rw [← Category.assoc, hs, t]
  obtain ⟨σ, hσ⟩ := exists_algebraEdge_eq ((s.map (dgPoints.algebra Y)).ofEq
    (algebraVertex_algebraOf _).symm ((q.map (dgPoints.algebra Y)).src_eq.symm.trans
      ((congrArg _ hψ.symm).trans (algebraEdge ψ).src_eq)))
  have (c : SmoothChartAt Y w) : Algebra.FiniteType k
      (zeroHomology (algebraOf ((dgPoints.algebra Y).app _ c.chart.1)).1) := hft c.chart
  have hv (r) : E.eval ev r = (ev.comp (zeroHomologyMap ψ).toRingHom) (zeroHomologyMap σ r) :=
    congrArg ev (zeroHomologyMap_apply_of_compStruct
      (nonempty_compStruct_algebraEdge tE hσ hψ E.map_edge) r)
  have hB {c : SmoothChartAt Y w} {a : Edge c.chart.1 E.chart.1}
      (ta : Nonempty (Edge.CompStruct a E.edge c.edge)) :=
    isCodifferentialValue_of_chartEdge hT hft hqs B a ta (γ := RingHom.id K) (B := B.1 c)
      fun _ => rfl
  exact (hB ta).long (nonempty_compStruct_algebraEdge
      ((TwoCells.nonempty_compStruct_iff _ _ _).2 hs) (algebraEdge_edgeMap (chartEdge a)) hσ hε)
        (hqs c.chart) (hqs E.chart) (eval_eq_of_chartEdge ta) hv
    ((hB ta₀).second (nonempty_compStruct_algebraEdge
      ((TwoCells.nonempty_compStruct_iff _ _ _).2 hs₀) (algebraEdge_edgeMap (chartEdge a₀)) hσ hε₀)
        (hqs c₀.chart) (hqs E.chart) (eval_eq_of_chartEdge ta₀) hv h)

end Chart

variable {f : Z ⟶ Y} {w : (dgPoints Z : SSet.{u + 1}) _⦋0⦌} {K : Type u} [CommRing K]
  {ev : zeroHomology (algebraOf ((dgPoints.algebra Z).app _ w)).1 →+* K}

omit [Algebra ℚ k] in
/-- The functionals of `B'` are the values of the singular codifferential at those of `B` along each
map of charts over `f`. -/
def IsChartCodifferential (B : chartFunctionals Y ((dgPointsMap f).app _ w) ev)
    (B' : chartFunctionals Z w ev) : Prop :=
  ∀ (c : SmoothChartAt Y ((dgPointsMap f).app _ w)) (c' : SmoothChartAt Z w)
    (e : Edge c.chart.1 ((dgPointsMap f).app _ c'.chart.1))
    (φ : (algebraOf ((dgPoints.algebra Y).app _ c.chart.1)).1 ⟶
      (algebraOf ((dgPoints.algebra Z).app _ c'.chart.1)).1),
    (algebraEdge φ).edge = (dgPoints.algebra Y).app _ e.edge →
      Nonempty (Edge.CompStruct e (c'.edge.map (dgPointsMap f)) c.edge) →
        DG.IsCodifferentialValue φ (RingHom.id K) (B.1 c) (B'.1 c')

/-- Evaluation at a point is carried along the maps of charts over `f`. -/
theorem eval_eq_of_chartMap {c : SmoothChartAt Y ((dgPointsMap f).app _ w)} {c' : SmoothChartAt Z w}
    {e : Edge c.chart.1 ((dgPointsMap f).app _ c'.chart.1)}
    {φ : (algebraOf ((dgPoints.algebra Y).app _ c.chart.1)).1 ⟶
      (algebraOf ((dgPoints.algebra Z).app _ c'.chart.1)).1}
    (hφ : (algebraEdge φ).edge = (dgPoints.algebra Y).app _ e.edge)
    (t : Nonempty (Edge.CompStruct e (c'.edge.map (dgPointsMap f)) c.edge)) (r) :
    SmoothChartAt.eval (w := (dgPointsMap f).app _ w) ev c r = c'.eval ev (zeroHomologyMap φ r) :=
  congrArg ev (zeroHomologyMap_apply_of_compStruct
    (nonempty_compStruct_algebraEdge t hφ c'.map_edge c.map_edge) r)

variable [IsNoetherianRing k] (hT : InfinityCat.IsEquivalence (toAnimated k))
  (hY : ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌, Algebra.FiniteType k
    (zeroHomology (algebraOf ((smoothPoints.algebra Y).app _ y)).1))
  (hqY : ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌,
    DG.IsQuasiSmoothAlgebra (algebraOf ((smoothPoints.algebra Y).app _ y)))
  (hZ : ∀ z : (smoothPoints Z : SSet.{u + 1}) _⦋0⦌, Algebra.FiniteType k
    (zeroHomology (algebraOf ((smoothPoints.algebra Z).app _ z)).1))
  (hqZ : ∀ z : (smoothPoints Z : SSet.{u + 1}) _⦋0⦌,
    DG.IsQuasiSmoothAlgebra (algebraOf ((smoothPoints.algebra Z).app _ z)))
include hT hY hqY hZ hqZ

/-- **The value on one pair of charts over `f` gives those on all.** -/
theorem isChartCodifferential_of_value {B : chartFunctionals Y ((dgPointsMap f).app _ w) ev}
    {B' : chartFunctionals Z w ev} {c₀ : SmoothChartAt Y ((dgPointsMap f).app _ w)}
    {c₀' : SmoothChartAt Z w} {e₀ : Edge c₀.chart.1 ((dgPointsMap f).app _ c₀'.chart.1)}
    {φ₀ : (algebraOf ((dgPoints.algebra Y).app _ c₀.chart.1)).1 ⟶
      (algebraOf ((dgPoints.algebra Z).app _ c₀'.chart.1)).1}
    (hφ₀ : (algebraEdge φ₀).edge = (dgPoints.algebra Y).app _ e₀.edge)
    (t₀ : Nonempty (Edge.CompStruct e₀ (c₀'.edge.map (dgPointsMap f)) c₀.edge))
    (h : DG.IsCodifferentialValue φ₀ (RingHom.id K) (B.1 c₀) (B'.1 c₀')) :
    IsChartCodifferential B B' := by
  intro c c' e φ hφ t
  obtain ⟨D, b₀, b, tb₀, tb, -⟩ := exists_universalRefinement hT c₀' c'
  obtain ⟨p₀, tp₀⟩ := exists_composite_edge e₀ ((chartEdge b₀).map (dgPointsMap f))
  obtain ⟨p, tp⟩ := exists_composite_edge e ((chartEdge b).map (dgPointsMap f))
  obtain ⟨π₀, hπ₀⟩ : ∃ φ : (algebraOf ((dgPoints.algebra Y).app _ c₀.chart.1)).1 ⟶
      (algebraOf ((dgPoints.algebra Z).app _ D.chart.1)).1,
    (algebraEdge φ).edge = (dgPoints.algebra Y).app _ p₀.edge := exists_algebraMap_of_edge p₀
  obtain ⟨π, hπ⟩ : ∃ φ : (algebraOf ((dgPoints.algebra Y).app _ c.chart.1)).1 ⟶
      (algebraOf ((dgPoints.algebra Z).app _ D.chart.1)).1,
    (algebraEdge φ).edge = (dgPoints.algebra Y).app _ p.edge := exists_algebraMap_of_edge p
  have (c : SmoothChartAt Y ((dgPointsMap f).app _ w)) : Algebra.FiniteType k
      (zeroHomology (algebraOf ((dgPoints.algebra Y).app _ c.chart.1)).1) := hY c.chart
  have (c' : SmoothChartAt Z w) : Algebra.FiniteType k
      (zeroHomology (algebraOf ((dgPoints.algebra Z).app _ c'.chart.1)).1) := hZ c'.chart
  have hB {c' : SmoothChartAt Z w} {b : Edge c'.chart.1 D.chart.1}
      (tb : Nonempty (Edge.CompStruct b D.edge c'.edge)) :=
    isCodifferentialValue_of_chartEdge hT hZ hqZ B' b tb (γ := RingHom.id K) (B := B'.1 c')
      fun _ => rfl
  have h₀ := h.long (nonempty_compStruct_algebraEdge tp₀ hφ₀ (algebraEdge_edgeMap (chartEdge b₀))
    hπ₀) (hqY c₀.chart) (hqZ c₀'.chart) (eval_eq_of_chartMap hφ₀ t₀) (eval_eq_of_chartEdge tb₀)
      (hB tb₀)
  have h₁ := isCodifferentialValue_of_chart hT hY hqY B (q := D.edge.map (dgPointsMap f))
    (R := algebraOf ((dgPoints.algebra Z).app _ D.chart.1)) (ψ := D.map) D.map_edge hπ₀ hπ
    (nonempty_compStruct_assoc ⟨tb₀.some.map (dgPointsMap f)⟩ tp₀ t₀)
    (nonempty_compStruct_assoc ⟨tb.some.map (dgPointsMap f)⟩ tp t) h₀
  refine h₁.first (nonempty_compStruct_algebraEdge tp hφ (algebraEdge_edgeMap (chartEdge b)) hπ)
    (hqY c.chart) (hqZ c'.chart) (eval_eq_of_chartMap hφ t) (eval_eq_of_chartEdge tb) fun Q hQ =>
      Subtype.ext (AddMonoidHom.ext fun ξ => ?_)
  obtain ⟨η, hη⟩ := (relatedClasses_of_smoothEdge hZ hqZ b
    (algebraEdge_edgeMap (chartEdge b))).2.2.1 ξ
  exact (hQ.apply_eq hη).symm.trans ((hB tb).apply_eq hη)

/-- Values on charts are compatible with maps of points. -/
theorem IsChartCodifferential.of_isChartPullback
    {B : chartFunctionals Y ((dgPointsMap f).app _ w) ev} {B' : chartFunctionals Z w ev}
    (h : IsChartCodifferential B B') (c : SmoothChartAt Y ((dgPointsMap f).app _ w))
    (c' : SmoothChartAt Z w) {w₁ : (dgPoints Z : SSet.{u + 1}) _⦋0⦌} {g : Edge w w₁} {K₁ : Type u}
    [CommRing K₁] {ev₁ : zeroHomology (algebraOf ((dgPoints.algebra Z).app _ w₁)).1 →+* K₁}
    {γ : K →+* K₁} {B₁ : chartFunctionals Y ((dgPointsMap f).app _ w₁) ev₁}
    {B₁' : chartFunctionals Z w₁ ev₁} (hB : IsChartPullback (g.map (dgPointsMap f)) γ B B₁)
    (hB' : IsChartPullback g γ B' B₁') : IsChartCodifferential B₁ B₁' := by
  obtain ⟨D, e, t⟩ := exists_chart_over_map hT f c c'
  obtain ⟨φ, hφ⟩ : ∃ φ : (algebraOf ((dgPoints.algebra Y).app _ c.chart.1)).1 ⟶
      (algebraOf ((dgPoints.algebra Z).app _ D.chart.1)).1,
    (algebraEdge φ).edge = (dgPoints.algebra Y).app _ e.edge := exists_algebraMap_of_edge e
  obtain ⟨d, ψ, hψ, td⟩ := exists_pushChart c (g.map (dgPointsMap f))
  obtain ⟨d', ψ', hψ', td'⟩ := exists_pushChart D g
  exact isChartCodifferential_of_value hT hY hqY hZ hqZ (c₀ := ⟨c.chart, d, ψ, hψ⟩)
    (c₀' := ⟨D.chart, d', ψ', hψ'⟩) hφ
    (nonempty_compStruct_along t ⟨td'.some.map (dgPointsMap f)⟩ td)
    ((h c D e φ hφ t).map (hB.2 c d ψ hψ td) (apply_eval_eq_of_push hB'.1 hψ' td')
      (hB'.2 D d' ψ' hψ' td'))

end Prestack

end DerivedGeometry

import Canon.DerivedGeometry.SingularityFunctional
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Gluing.Transport
import Canon.Lemmas.DerivedGeometry.SingularSupport.FunctionalExtension
import Canon.Lemmas.DerivedGeometry.SingularSupport.ImageLocusPullback
import Canon.Lemmas.DerivedGeometry.SmoothPoints.RefinementCoproduct
import Canon.Lemmas.DerivedGeometry.SmoothPoints.ChartFunctionals

/-!
# The singularities of a stack over a point are read on any one chart

Let the affines smooth over a prestack be quasi-smooth of finite type, and let a dg point pass
through one of them. A point of the singularities of the prestack over the dg point is then the
same as a point of the singularities of that one affine over it: two affines smooth over the
prestack are compared through their fibre product, to which classes of degree two pass along
smooth maps.

See more: Arinkin and Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, 2.4 and 8.2.

## Main results

* `DerivedGeometry.Prestack.bijective_singularityFibre_chart`
-/

universe u

open CategoryTheory SSet Simplicial Opposite CommDGAlgCat InfinityCat
open SSet (edgeClass)

noncomputable section

namespace DerivedGeometry.DG

variable {k : Type u} [CommRing k] [Algebra ℚ k] {A B : CommDGAlgCat.{u} k} {f : A ⟶ B}
  {K : Type u} [CommRing K] {v : zeroHomology A →+* K} {w : zeroHomology B →+* K}
  (hvw : ∀ r, v r = w (zeroHomologyMap f r))
include hvw

/-- Functionals that agree on classes related to generators agree on classes related to every
class. -/
theorem exists_isRelatedClass_apply_eq_of_span [Fact (IsSemifree A)] [Fact (IsSemifree B)]
    (P : singularityFunctionals v)
    (Q : singularityFunctionals w) {s : Set (DegreeTwoClass A)}
    (hs : Submodule.span (zeroHomology A) s = ⊤)
    (h : ∀ η ∈ s, ∃ ζ, IsRelatedClass f η ζ ∧ Q.1 ζ = P.1 η) (η : DegreeTwoClass A) :
    ∃ ζ, IsRelatedClass f η ζ ∧ Q.1 ζ = P.1 η := by
  have hη : η ∈ Submodule.span (zeroHomology A) s := hs ▸ Submodule.mem_top
  induction hη using Submodule.span_induction with
  | mem η hη => exact h η hη
  | zero => exact ⟨0, isRelatedClass_zero _, by rw [map_zero, map_zero]⟩
  | add η η' _ _ h h' =>
    obtain ⟨ζ, hζ, e⟩ := h
    obtain ⟨ζ', hζ', e'⟩ := h'
    exact ⟨_, isRelatedClass_add hζ hζ', by rw [map_add, map_add, e, e']⟩
  | smul r η _ h =>
    obtain ⟨ζ, hζ, e⟩ := h
    exact ⟨_, isRelatedClass_smul' r hζ, by rw [P.2, Q.2, e, hvw]⟩

/-- A functional on the target gives one on the source if each class of the source is related to
exactly one of the target. -/
theorem exists_singularityFunctionals_of_existsUnique [Fact (IsSemifree A)] [Fact (IsSemifree B)]
    (P : singularityFunctionals w)
    (hex : ∀ ξ, ∃ η, IsRelatedClass f ξ η)
    (huniq : ∀ ξ η η', IsRelatedClass f ξ η → IsRelatedClass f ξ η' → η = η') :
    ∃ Λ : singularityFunctionals v, ∀ ξ η, IsRelatedClass f ξ η → P.1 η = Λ.1 ξ := by
  choose r hr using hex
  have hu : ∀ {ξ η}, IsRelatedClass f ξ η → r ξ = η := fun {ξ η} hξ => huniq ξ _ η (hr ξ) hξ
  refine ⟨⟨AddMonoidHom.mk' (fun ξ => P.1 (r ξ)) fun ξ η => ?_, fun b ξ => ?_⟩, fun ξ η hξ => ?_⟩
  · rw [hu (isRelatedClass_add (hr ξ) (hr η)), map_add]
  · show P.1 (r (b • ξ)) = v b * P.1 (r ξ)
    rw [hu (isRelatedClass_smul' b (hr ξ)), P.2, hvw]
  · exact congrArg P.1 (hu hξ).symm

end DerivedGeometry.DG

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] [IsNoetherianRing k] {Y : Prestack k}

/-- A smooth map of charts, as an edge of dg points. -/
abbrev chartEdge {x y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌} (a : Edge x y) : Edge x.1 y.1 :=
  a.map (smoothPoints Y).ι

omit [IsNoetherianRing k] in
/-- The identity map of algebras goes over the degenerate edge of a dg point. -/
theorem algebraEdge_id_dgPoints (x : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    (algebraEdge (𝟙 (algebraOf ((dgPoints.algebra Y).app _ x)).1)).edge =
      (dgPoints.algebra Y).app _ (Edge.id x).edge := by
  refine (algebraEdge_id_edge_eq _).trans ?_
  rw [Edge.id_edge, Edge.id_edge, SSet.σ_naturality_apply (dgPoints.algebra Y)]
  exact congrArg ((DGAlgebra k).σ 0) (algebraVertex_algebraOf _)

omit [Algebra ℚ k] [IsNoetherianRing k] in
/-- Every edge of dg points has a map of algebras over it. -/
theorem exists_algebraMap_of_edge {x y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (e : Edge x y) :
    ∃ φ : (algebraOf ((dgPoints.algebra Y).app _ x)).1 ⟶
        (algebraOf ((dgPoints.algebra Y).app _ y)).1,
      (algebraEdge φ).edge = (dgPoints.algebra Y).app _ e.edge :=
  exists_algebraEdge_eq ((e.map (dgPoints.algebra Y)).ofEq (algebraVertex_algebraOf _).symm
    (algebraVertex_algebraOf _).symm)

omit [Algebra ℚ k] [IsNoetherianRing k] in
/-- The map of algebras of an edge of dg points goes over it. -/
private theorem edgeMap_goes_over {x y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (e : Edge x y) :
    (algebraEdge (edgeMap e)).edge = (dgPoints.algebra Y).app _ e.edge :=
  (existsUnique_algebraMap (e.map (dgPoints.algebra Y))).choose_spec.1

omit [Algebra ℚ k] [IsNoetherianRing k] in
/-- A map of algebras over an edge of dg points is the map of algebras of the edge. -/
private theorem eq_edgeMap {x y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (e : Edge x y)
    {φ : (algebraOf ((dgPoints.algebra Y).app _ x)).1 ⟶
      (algebraOf ((dgPoints.algebra Y).app _ y)).1}
    (hφ : (algebraEdge φ).edge = (dgPoints.algebra Y).app _ e.edge) : φ = edgeMap e :=
  (existsUnique_algebraMap (e.map (dgPoints.algebra Y))).choose_spec.2 φ hφ

section Triangle

variable {x y z : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} {a : Edge x y} {b : Edge y z} {c : Edge x z}
  (t : Edge.CompStruct a b c)
  {f : (algebraOf ((dgPoints.algebra Y).app _ x)).1 ⟶ (algebraOf ((dgPoints.algebra Y).app _ y)).1}
  {g : (algebraOf ((dgPoints.algebra Y).app _ y)).1 ⟶ (algebraOf ((dgPoints.algebra Y).app _ z)).1}
  {h : (algebraOf ((dgPoints.algebra Y).app _ x)).1 ⟶ (algebraOf ((dgPoints.algebra Y).app _ z)).1}
  (hf : (algebraEdge f).edge = (dgPoints.algebra Y).app _ a.edge)
  (hg : (algebraEdge g).edge = (dgPoints.algebra Y).app _ b.edge)
  (hh : (algebraEdge h).edge = (dgPoints.algebra Y).app _ c.edge)
include t hf hg hh

omit [IsNoetherianRing k] in
/-- The maps of `H₀` of a triangle of dg points compose. -/
theorem zeroHomologyMap_apply_of_triangle
    (r : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ x)).1) :
    zeroHomologyMap h r = zeroHomologyMap g (zeroHomologyMap f r) := by
  obtain ⟨H, h₀, h₁⟩ := exists_path_of_triangle t hf hg hh
  obtain ⟨GA⟩ := FreeGenerators.nonempty_of_isSemifree (algebraOf ((dgPoints.algebra Y).app _ x)).2
  obtain ⟨GC⟩ := FreeGenerators.nonempty_of_isSemifree (algebraOf ((dgPoints.algebra Y).app _ z)).2
  have e : mapZeroHomology h = mapZeroHomology (f ≫ g) := by
    rw [← h₁, ← h₀]
    exact mapZeroHomology_eval GC GA H
  rw [← mapZeroHomology_eq_zeroHomologyMap, e, mapZeroHomology_eq_zeroHomologyMap,
    zeroHomologyMap_comp]
  rfl

/-- Related classes along the third edge of a triangle are those along the composite. -/
theorem isRelatedClass_iff_of_triangle
    [Algebra.FiniteType k (zeroHomology (algebraOf ((dgPoints.algebra Y).app _ x)).1)]
    (hx : DG.IsQuasiSmoothAlgebra (algebraOf ((dgPoints.algebra Y).app _ x)))
    (ξ : DG.DegreeTwoClass (algebraOf ((dgPoints.algebra Y).app _ x)).1)
    (ζ : DG.DegreeTwoClass (algebraOf ((dgPoints.algebra Y).app _ z)).1) :
    DG.IsRelatedClass (f ≫ g) ξ ζ ↔ DG.IsRelatedClass h ξ ζ := by
  obtain ⟨H, h₀, h₁⟩ := exists_path_of_triangle t hf hg hh
  obtain ⟨GA⟩ := FreeGenerators.nonempty_of_isSemifree (algebraOf ((dgPoints.algebra Y).app _ x)).2
  obtain ⟨GC⟩ := FreeGenerators.nonempty_of_isSemifree (algebraOf ((dgPoints.algebra Y).app _ z)).2
  have := Algebra.FiniteType.isNoetherianRing k
    (zeroHomology (algebraOf ((dgPoints.algebra Y).app _ x)).1)
  obtain ⟨n, v, hv⟩ := exists_surjective_classMap
    (A := (algebraOf ((dgPoints.algebra Y).app _ x)).1)
  obtain ⟨eA, fA⟩ := (isQuasiSmoothAlgebra_iff GA).1 hx
  rw [← h₀, ← h₁]
  exact isRelatedClass_eval_iff GA eA (Amplitude.exists_contraction GA v hv eA fA) GC H 0 1 ξ ζ

/-- Related classes compose along a triangle. -/
theorem isRelatedClass_of_triangle
    [Algebra.FiniteType k (zeroHomology (algebraOf ((dgPoints.algebra Y).app _ x)).1)]
    [Algebra.FiniteType k (zeroHomology (algebraOf ((dgPoints.algebra Y).app _ y)).1)]
    (hx : DG.IsQuasiSmoothAlgebra (algebraOf ((dgPoints.algebra Y).app _ x)))
    (hy : DG.IsQuasiSmoothAlgebra (algebraOf ((dgPoints.algebra Y).app _ y)))
    {ξ : DG.DegreeTwoClass (algebraOf ((dgPoints.algebra Y).app _ x)).1}
    {η : DG.DegreeTwoClass (algebraOf ((dgPoints.algebra Y).app _ y)).1}
    {ζ : DG.DegreeTwoClass (algebraOf ((dgPoints.algebra Y).app _ z)).1}
    (h₁ : DG.IsRelatedClass f ξ η) (h₂ : DG.IsRelatedClass g η ζ) :
    DG.IsRelatedClass h ξ ζ := by
  obtain ⟨GA⟩ := FreeGenerators.nonempty_of_isSemifree (algebraOf ((dgPoints.algebra Y).app _ x)).2
  obtain ⟨GB⟩ := FreeGenerators.nonempty_of_isSemifree (algebraOf ((dgPoints.algebra Y).app _ y)).2
  obtain ⟨GC⟩ := FreeGenerators.nonempty_of_isSemifree (algebraOf ((dgPoints.algebra Y).app _ z)).2
  have := Algebra.FiniteType.isNoetherianRing k
    (zeroHomology (algebraOf ((dgPoints.algebra Y).app _ x)).1)
  have := Algebra.FiniteType.isNoetherianRing k
    (zeroHomology (algebraOf ((dgPoints.algebra Y).app _ y)).1)
  obtain ⟨n, v, hv⟩ := exists_surjective_classMap
    (A := (algebraOf ((dgPoints.algebra Y).app _ x)).1)
  obtain ⟨m, v', hv'⟩ := exists_surjective_classMap
    (A := (algebraOf ((dgPoints.algebra Y).app _ y)).1)
  obtain ⟨eA, fA⟩ := (isQuasiSmoothAlgebra_iff GA).1 hx
  obtain ⟨eB, fB⟩ := (isQuasiSmoothAlgebra_iff GB).1 hy
  exact (isRelatedClass_iff_of_triangle t hf hg hh hx ξ ζ).1
    (isRelatedClass_comp GA GB eA (Amplitude.exists_contraction GA v hv eA fA) eB
      (Amplitude.exists_contraction GB v' hv' eB fB) GC h₁ h₂)

end Triangle

variable (hT : InfinityCat.IsEquivalence (toAnimated k))
  (hft : ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌, Algebra.FiniteType k
    (zeroHomology (algebraOf ((smoothPoints.algebra Y).app _ y)).1))
  (hqs : ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌,
    DG.IsQuasiSmoothAlgebra (algebraOf ((smoothPoints.algebra Y).app _ y)))
include hft hqs

/-- Along a smooth map of charts related classes exist, are unique and generate. -/
theorem relatedClasses_of_smoothEdge {x y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌} (a : Edge x y)
    {φ : (algebraOf ((dgPoints.algebra Y).app _ x.1)).1 ⟶
      (algebraOf ((dgPoints.algebra Y).app _ y.1)).1}
    (hφ : (algebraEdge φ).edge = (dgPoints.algebra Y).app _ (chartEdge a).edge) :
    IsFlatMap φ ∧ (zeroHomologyMap φ).toRingHom.Smooth ∧
      (∀ ξ, ∃ η, DG.IsRelatedClass φ ξ η) ∧
      Submodule.span (zeroHomology (algebraOf ((dgPoints.algebra Y).app _ y.1)).1)
        {η | ∃ ξ, DG.IsRelatedClass φ ξ η} = ⊤ ∧
      ∀ ξ η η', DG.IsRelatedClass φ ξ η → DG.IsRelatedClass φ ξ η' → η = η' := by
  have : Algebra.FiniteType k (zeroHomology (algebraOf ((dgPoints.algebra Y).app _ x.1)).1) :=
    hft x
  have : Algebra.FiniteType k (zeroHomology (algebraOf ((dgPoints.algebra Y).app _ y.1)).1) :=
    hft y
  let R := algebraOf ((dgPoints.algebra Y).app _ x.1)
  let S := algebraOf ((dgPoints.algebra Y).app _ y.1)
  obtain ⟨hf, hs⟩ := isFlatMap_and_smooth_of_edge (R := R) (S := S) (chartEdge a)
    (φ := φ) hφ (isSmooth_point_of_smoothPoints a)
  obtain ⟨hex, hspan⟩ :=
    exists_isRelatedClass_and_span_eq_top R.2 S.2 (hqs x) (hqs y) (f := φ) hf hs
  exact ⟨hf, hs, hex, hspan, fun ξ η η' h h' =>
    DG.eq_of_isRelatedClass_of_smooth R.2 S.2 (hqs x) (hqs y) (f := φ) hf hs h h'⟩

include hT in
/-- Related classes exist along every edge between charts. -/
theorem exists_isRelatedClass_of_chartEdge {x y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌}
    (δ : Edge x.1 y.1)
    {φ : (algebraOf ((dgPoints.algebra Y).app _ x.1)).1 ⟶
      (algebraOf ((dgPoints.algebra Y).app _ y.1)).1}
    (hφ : (algebraEdge φ).edge = (dgPoints.algebra Y).app _ δ.edge)
    (ξ : DG.DegreeTwoClass (algebraOf ((dgPoints.algebra Y).app _ x.1)).1) :
    ∃ η, DG.IsRelatedClass φ ξ η :=
  exists_isRelatedClass_of_isSmoothPoint hT (fun z => hft z) (fun z => hqs z)
    (w₁ := x.1) (w₂ := y.1) (isSmoothPoint_of_mem_smoothPoints x)
    (isSmoothPoint_of_mem_smoothPoints y) δ φ hφ ξ

include hT in
/-- Functionals that agree on the classes related along a smooth edge agree on the classes related
along the triangle that an edge out of its target forms. -/
theorem exists_isRelatedClass_apply_eq {x₀ d x : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌}
    (a : Edge x₀ d) (δ : Edge d.1 x.1) {p : Edge x₀.1 x.1}
    (t : Edge.CompStruct (chartEdge a) δ p)
    {φa : (algebraOf ((dgPoints.algebra Y).app _ x₀.1)).1 ⟶
      (algebraOf ((dgPoints.algebra Y).app _ d.1)).1}
    (hφa : (algebraEdge φa).edge = (dgPoints.algebra Y).app _ (chartEdge a).edge)
    {φδ : (algebraOf ((dgPoints.algebra Y).app _ d.1)).1 ⟶
      (algebraOf ((dgPoints.algebra Y).app _ x.1)).1}
    (hφδ : (algebraEdge φδ).edge = (dgPoints.algebra Y).app _ δ.edge)
    {φp : (algebraOf ((dgPoints.algebra Y).app _ x₀.1)).1 ⟶
      (algebraOf ((dgPoints.algebra Y).app _ x.1)).1}
    (hφp : (algebraEdge φp).edge = (dgPoints.algebra Y).app _ p.edge)
    {K : Type u} [CommRing K]
    {u : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ d.1)).1 →+* K}
    {v : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ x.1)).1 →+* K}
    (huv : ∀ r, u r = v (zeroHomologyMap φδ r))
    (P : DG.singularityFunctionals u) (Q : DG.singularityFunctionals v)
    (Λ : DG.DegreeTwoClass (algebraOf ((dgPoints.algebra Y).app _ x₀.1)).1 → K)
    (hP : ∀ ξ η, DG.IsRelatedClass φa ξ η → P.1 η = Λ ξ)
    (hQ : ∀ ξ ζ, DG.IsRelatedClass φp ξ ζ → Q.1 ζ = Λ ξ)
    (η : DG.DegreeTwoClass (algebraOf ((dgPoints.algebra Y).app _ d.1)).1) :
    ∃ ζ, DG.IsRelatedClass φδ η ζ ∧ Q.1 ζ = P.1 η := by
  have : Algebra.FiniteType k (zeroHomology (algebraOf ((dgPoints.algebra Y).app _ x₀.1)).1) :=
    hft x₀
  have : Algebra.FiniteType k (zeroHomology (algebraOf ((dgPoints.algebra Y).app _ d.1)).1) :=
    hft d
  exact DG.exists_isRelatedClass_apply_eq_of_span (f := φδ) huv P Q
    (relatedClasses_of_smoothEdge hft hqs a hφa).2.2.2.1 (fun η hη => hη.elim fun ξ hξ =>
      (exists_isRelatedClass_of_chartEdge hT hft hqs δ hφδ η).elim fun ζ hζ => ⟨ζ, hζ,
        (hQ ξ ζ (isRelatedClass_of_triangle (x := x₀.1) (y := d.1) (z := x.1) t hφa hφδ hφp (hqs x₀)
          (hqs d) hξ hζ)).trans (hP ξ η hξ).symm⟩) η

section Chart

include hT

variable {w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} {K : Type u} [CommRing K]
  (ev : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w)).1 →+* K)

omit hT in
/-- A functional on a chart extends to a refinement of it. -/
theorem exists_functional_refinement {c D : SmoothChartAt Y w} (a : Edge c.chart D.chart)
    (ta : Edge.CompStruct (chartEdge a) D.edge c.edge)
    {φa : (algebraOf ((dgPoints.algebra Y).app _ c.chart.1)).1 ⟶
      (algebraOf ((dgPoints.algebra Y).app _ D.chart.1)).1}
    (hφa : (algebraEdge φa).edge = (dgPoints.algebra Y).app _ (chartEdge a).edge)
    (Λ : DG.singularityFunctionals (c.eval ev)) :
    ∃ P : DG.singularityFunctionals (D.eval ev),
      ∀ ξ η, DG.IsRelatedClass φa ξ η → P.1 η = Λ.1 ξ := by
  have : Algebra.FiniteType k (zeroHomology (algebraOf ((dgPoints.algebra Y).app _ c.chart.1)).1) :=
    hft c.chart
  have : Algebra.FiniteType k (zeroHomology (algebraOf ((dgPoints.algebra Y).app _ D.chart.1)).1) :=
    hft D.chart
  have h := relatedClasses_of_smoothEdge hft hqs a hφa
  exact (DG.existsUnique_singularityFunctionals_of_smooth
    (algebraOf ((dgPoints.algebra Y).app _ c.chart.1)).2
    (algebraOf ((dgPoints.algebra Y).app _ D.chart.1)).2 (hqs c.chart) (hqs D.chart) (f := φa)
    (w := D.eval ev)
    h.1 h.2.1 ⟨Λ.1, fun r ξ => (Λ.2 r ξ).trans (congrArg (· * Λ.1 ξ)
      (congrArg ev (zeroHomologyMap_apply_of_triangle ta hφa D.map_edge c.map_edge r)))⟩).exists

omit hT in
/-- A functional on a refinement of a chart gives one on the chart. -/
theorem exists_functional_of_refinement {c D : SmoothChartAt Y w} (a : Edge c.chart D.chart)
    (ta : Edge.CompStruct (chartEdge a) D.edge c.edge)
    {φa : (algebraOf ((dgPoints.algebra Y).app _ c.chart.1)).1 ⟶
      (algebraOf ((dgPoints.algebra Y).app _ D.chart.1)).1}
    (hφa : (algebraEdge φa).edge = (dgPoints.algebra Y).app _ (chartEdge a).edge)
    (P : DG.singularityFunctionals (D.eval ev)) :
    ∃ Λ : DG.singularityFunctionals (c.eval ev),
      ∀ ξ η, DG.IsRelatedClass φa ξ η → P.1 η = Λ.1 ξ := by
  have : Algebra.FiniteType k (zeroHomology (algebraOf ((dgPoints.algebra Y).app _ c.chart.1)).1) :=
    hft c.chart
  have : Algebra.FiniteType k (zeroHomology (algebraOf ((dgPoints.algebra Y).app _ D.chart.1)).1) :=
    hft D.chart
  have h := relatedClasses_of_smoothEdge hft hqs a hφa
  exact DG.exists_singularityFunctionals_of_existsUnique (f := φa) (v := c.eval ev)
    (w := D.eval ev)
    (fun r => congrArg ev (zeroHomologyMap_apply_of_triangle ta hφa D.map_edge c.map_edge r))
    P h.2.2.1 h.2.2.2.2

omit hT in
/-- Functionals on two charts that are got from functionals on a common refinement agree as soon as
those on one of the charts do. -/
theorem apply_eq_of_refinement {c c' D : SmoothChartAt Y w} (a : Edge c.chart D.chart)
    (b : Edge c'.chart D.chart) {φa φb}
    (hφa : (algebraEdge φa).edge = (dgPoints.algebra Y).app _ (chartEdge a).edge)
    (hφb : (algebraEdge φb).edge = (dgPoints.algebra Y).app _ (chartEdge b).edge)
    {P P' : DG.singularityFunctionals (D.eval ev)} {Λ Λ' : DG.singularityFunctionals (c.eval ev)}
    {M M' : DG.singularityFunctionals (c'.eval ev)}
    (hP : ∀ ξ η, DG.IsRelatedClass φa ξ η → P.1 η = Λ.1 ξ)
    (hP' : ∀ ξ η, DG.IsRelatedClass φa ξ η → P'.1 η = Λ'.1 ξ)
    (hM : ∀ ξ η, DG.IsRelatedClass φb ξ η → P.1 η = M.1 ξ)
    (hM' : ∀ ξ η, DG.IsRelatedClass φb ξ η → P'.1 η = M'.1 ξ)
    (h : Λ = Λ') : M = M' := by
  have : Algebra.FiniteType k (zeroHomology (algebraOf ((dgPoints.algebra Y).app _ c.chart.1)).1) :=
    hft c.chart
  have : Algebra.FiniteType k (zeroHomology (algebraOf ((dgPoints.algebra Y).app _ D.chart.1)).1) :=
    hft D.chart
  have ha := relatedClasses_of_smoothEdge hft hqs a hφa
  have hb := relatedClasses_of_smoothEdge hft hqs b hφb
  have hPP : P = P' :=
    DG.ext_singularityFunctionals_of_smooth (algebraOf ((dgPoints.algebra Y).app _ c.chart.1)).2
      (algebraOf ((dgPoints.algebra Y).app _ D.chart.1)).2 (hqs c.chart) (hqs D.chart) (f := φa)
      (w := D.eval ev) ha.1 ha.2.1 fun ξ η hξ =>
        (hP ξ η hξ).trans ((congrArg (fun L => L.1 ξ) h).trans (hP' ξ η hξ).symm)
  refine Subtype.ext (AddMonoidHom.ext fun ξ => ?_)
  have hex := hb.2.2.1 ξ
  obtain ⟨η, hη⟩ := hex
  exact (hM ξ η hη).symm.trans ((congrArg (fun L => L.1 η) hPP).trans (hM' ξ η hη))

omit hT in
/-- The universal refinement of a chart and the source of a smooth map of charts maps to any
refinement of the chart and the target, in a way that respects related classes. -/
theorem exists_refinementMap {c c₁ c₂ D₁ D₂ : SmoothChartAt Y w}
    (a₁ : Edge c.chart D₁.chart) (b₁ : Edge c₁.chart D₁.chart)
    (a₂ : Edge c.chart D₂.chart) (b₂ : Edge c₂.chart D₂.chart)
    (ta₁ : Edge.CompStruct (chartEdge a₁) D₁.edge c.edge)
    (tb₁ : Edge.CompStruct (chartEdge b₁) D₁.edge c₁.edge)
    (ta₂ : Edge.CompStruct (chartEdge a₂) D₂.edge c.edge)
    (tb₂ : Edge.CompStruct (chartEdge b₂) D₂.edge c₂.edge)
    (huniv : ∀ (z : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) (p₁ : hoObj c.chart.1 ⟶ hoObj z)
      (p₂ : hoObj c₁.chart.1 ⟶ hoObj z),
      ∃! t : hoObj D₁.chart.1 ⟶ hoObj z, edgeClass (chartEdge a₁) ≫ t = p₁ ∧
        edgeClass (chartEdge b₁) ≫ t = p₂)
    (e : Edge c₁.chart c₂.chart) (te : Edge.CompStruct (chartEdge e) c₂.edge c₁.edge)
    {φb₁ φb₂}
    (hφb₁ : (algebraEdge φb₁).edge = (dgPoints.algebra Y).app _ (chartEdge b₁).edge)
    (hφb₂ : (algebraEdge φb₂).edge = (dgPoints.algebra Y).app _ (chartEdge b₂).edge)
    {ψ : (algebraOf ((dgPoints.algebra Y).app _ c₁.chart.1)).1 ⟶
      (algebraOf ((dgPoints.algebra Y).app _ c₂.chart.1)).1}
    (he : (algebraEdge ψ).edge = (dgPoints.algebra Y).app _ (chartEdge e).edge) :
    ∃ (δ : Edge D₁.chart.1 D₂.chart.1)
      (φδ : (algebraOf ((dgPoints.algebra Y).app _ D₁.chart.1)).1 ⟶
        (algebraOf ((dgPoints.algebra Y).app _ D₂.chart.1)).1),
      (algebraEdge φδ).edge = (dgPoints.algebra Y).app _ δ.edge ∧
      Nonempty (Edge.CompStruct (chartEdge a₁) δ (chartEdge a₂)) ∧
      Nonempty (Edge.CompStruct δ D₂.edge D₁.edge) ∧
      ∀ ξ ξ' η ζ η', DG.IsRelatedClass ψ ξ ξ' → DG.IsRelatedClass φb₁ ξ η →
        DG.IsRelatedClass φδ η ζ → DG.IsRelatedClass φb₂ ξ' η' → ζ = η' := by
  have := quasicategory_dgPoints Y
  have : Algebra.FiniteType k
      (zeroHomology (algebraOf ((dgPoints.algebra Y).app _ c₁.chart.1)).1) := hft c₁.chart
  have : Algebra.FiniteType k
      (zeroHomology (algebraOf ((dgPoints.algebra Y).app _ c₂.chart.1)).1) := hft c₂.chart
  have : Algebra.FiniteType k
      (zeroHomology (algebraOf ((dgPoints.algebra Y).app _ D₁.chart.1)).1) := hft D₁.chart
  have : Algebra.FiniteType k
      (zeroHomology (algebraOf ((dgPoints.algebra Y).app _ D₂.chart.1)).1) := hft D₂.chart
  let e' := chartEdge e
  obtain ⟨s, ⟨hsa, hsb⟩, -⟩ := huniv D₂.chart.1 (edgeClass (chartEdge a₂))
    (edgeClass e' ≫ edgeClass (chartEdge b₂))
  obtain ⟨δ, rfl⟩ := TwoCells.exists_homMk_eq s
  obtain ⟨φδ, hφδ⟩ := exists_algebraMap_of_edge δ
  obtain ⟨k₀, hk₀⟩ := TwoCells.exists_homMk_eq
    (edgeClass e' ≫ edgeClass (chartEdge b₂))
  obtain ⟨φk, hφk⟩ := exists_algebraMap_of_edge k₀
  have hgg : edgeClass δ ≫ edgeClass D₂.edge = edgeClass D₁.edge := by
    refine (huniv w (edgeClass c.edge) (edgeClass c₁.edge)).unique ⟨?_, ?_⟩
      ⟨(TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨ta₁⟩,
        (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨tb₁⟩⟩
    · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hsa).trans
        ((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨ta₂⟩))
    · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hsb).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
          ((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨tb₂⟩)).trans
          ((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨te⟩))))
  obtain ⟨tδg⟩ := (TwoCells.nonempty_compStruct_iff δ D₂.edge D₁.edge).2 hgg
  obtain ⟨tad⟩ := (TwoCells.nonempty_compStruct_iff (chartEdge a₁) δ
    (chartEdge a₂)).2 hsa
  obtain ⟨tbd⟩ := (TwoCells.nonempty_compStruct_iff (chartEdge b₁) δ k₀).2
    (hsb.trans hk₀.symm)
  obtain ⟨teb⟩ := (TwoCells.nonempty_compStruct_iff e' (chartEdge b₂) k₀).2 hk₀.symm
  obtain ⟨hef, hes, -, -, -⟩ := relatedClasses_of_smoothEdge hft hqs e he
  obtain ⟨hb₂f, hb₂s, -, -, -⟩ := relatedClasses_of_smoothEdge hft hqs b₂ hφb₂
  have hs : (zeroHomologyMap (ψ ≫ φb₂)).toRingHom.Smooth := by
    rw [zeroHomologyMap_comp]
    exact hes.comp hb₂s
  refine ⟨δ, φδ, hφδ, ⟨tad⟩, ⟨tδg⟩, fun ξ ξ' η ζ η' hξ hη hζ hη' => ?_⟩
  exact DG.eq_of_isRelatedClass_of_smooth (algebraOf ((dgPoints.algebra Y).app _ c₁.chart.1)).2
    (algebraOf ((dgPoints.algebra Y).app _ D₂.chart.1)).2 (hqs c₁.chart) (hqs D₂.chart)
    (f := ψ ≫ φb₂) (hef.comp hb₂f) hs
    ((isRelatedClass_iff_of_triangle teb he hφb₂ hφk (hqs c₁.chart) ξ ζ).2
      (isRelatedClass_of_triangle tbd hφb₁ hφδ hφk (hqs c₁.chart) (hqs D₁.chart) hη hζ))
    ((isRelatedClass_iff_of_triangle teb he hφb₂ hφk (hqs c₁.chart) ξ η').2
      (isRelatedClass_of_triangle teb he hφb₂ hφk (hqs c₁.chart) (hqs c₂.chart) hξ hη'))

/-- The functionals got from the universal refinements of a chart are compatible along smooth maps
of charts. -/
private theorem apply_eq_apply_of_refinements {c c₁ c₂ D₁ D₂ : SmoothChartAt Y w}
    (a₁ : Edge c.chart D₁.chart) (b₁ : Edge c₁.chart D₁.chart)
    (a₂ : Edge c.chart D₂.chart) (b₂ : Edge c₂.chart D₂.chart)
    (ta₁ : Edge.CompStruct (chartEdge a₁) D₁.edge c.edge)
    (tb₁ : Edge.CompStruct (chartEdge b₁) D₁.edge c₁.edge)
    (ta₂ : Edge.CompStruct (chartEdge a₂) D₂.edge c.edge)
    (tb₂ : Edge.CompStruct (chartEdge b₂) D₂.edge c₂.edge)
    (huniv : ∀ (z : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) (p₁ : hoObj c.chart.1 ⟶ hoObj z)
      (p₂ : hoObj c₁.chart.1 ⟶ hoObj z),
      ∃! t : hoObj D₁.chart.1 ⟶ hoObj z, edgeClass (chartEdge a₁) ≫ t = p₁ ∧
        edgeClass (chartEdge b₁) ≫ t = p₂)
    {φa₁ φb₁ φa₂ φb₂}
    (hφa₁ : (algebraEdge φa₁).edge = (dgPoints.algebra Y).app _ (chartEdge a₁).edge)
    (hφb₁ : (algebraEdge φb₁).edge = (dgPoints.algebra Y).app _ (chartEdge b₁).edge)
    (hφa₂ : (algebraEdge φa₂).edge = (dgPoints.algebra Y).app _ (chartEdge a₂).edge)
    (hφb₂ : (algebraEdge φb₂).edge = (dgPoints.algebra Y).app _ (chartEdge b₂).edge)
    {Λ : DG.singularityFunctionals (c.eval ev)} {P₁ : DG.singularityFunctionals (D₁.eval ev)}
    {P₂ : DG.singularityFunctionals (D₂.eval ev)} {A₁ : DG.singularityFunctionals (c₁.eval ev)}
    {A₂ : DG.singularityFunctionals (c₂.eval ev)}
    (hP₁ : ∀ ξ η, DG.IsRelatedClass φa₁ ξ η → P₁.1 η = Λ.1 ξ)
    (hP₂ : ∀ ξ η, DG.IsRelatedClass φa₂ ξ η → P₂.1 η = Λ.1 ξ)
    (hA₁ : ∀ ξ η, DG.IsRelatedClass φb₁ ξ η → P₁.1 η = A₁.1 ξ)
    (hA₂ : ∀ ξ η, DG.IsRelatedClass φb₂ ξ η → P₂.1 η = A₂.1 ξ)
    (e : Edge c₁.chart c₂.chart)
    (te : Edge.CompStruct (chartEdge e) c₂.edge c₁.edge)
    {ψ : (algebraOf ((dgPoints.algebra Y).app _ c₁.chart.1)).1 ⟶
      (algebraOf ((dgPoints.algebra Y).app _ c₂.chart.1)).1}
    (he : (algebraEdge ψ).edge = (dgPoints.algebra Y).app _ (chartEdge e).edge)
    {ξ ξ'} (hξ : DG.IsRelatedClass ψ ξ ξ') : A₁.1 ξ = A₂.1 ξ' := by
  have hx := exists_refinementMap hft hqs a₁ b₁ a₂ b₂ ta₁ tb₁ ta₂ tb₂ huniv e te hφb₁ hφb₂ he
  exact hx.elim fun δ hx => hx.elim fun φδ hx => hx.2.1.elim fun tad => hx.2.2.1.elim fun tδg =>
    ((relatedClasses_of_smoothEdge hft hqs b₁ hφb₁).2.2.1 ξ).elim fun η hη =>
    ((relatedClasses_of_smoothEdge hft hqs b₂ hφb₂).2.2.1 ξ').elim fun η' hη' =>
    (exists_isRelatedClass_apply_eq hT hft hqs a₁ δ tad hφa₁ hx.1 hφa₂
      (u := D₁.eval ev) (v := D₂.eval ev)
      (fun r => congrArg ev (zeroHomologyMap_apply_of_triangle tδg hx.1 D₂.map_edge D₁.map_edge r))
      P₁ P₂ (fun ξ => Λ.1 ξ) hP₁ hP₂ η).elim fun ζ hζ =>
    (((hA₁ ξ η hη).symm.trans hζ.2.symm).trans
      (congrArg (fun z => P₂.1 z) (hx.2.2.2 ξ ξ' η ζ η' hξ hη hζ.1 hη'))).trans (hA₂ ξ' η' hη')

omit [IsNoetherianRing k] hT hft hqs in
/-- The universal refinement of a chart with itself maps back to the chart. -/
theorem exists_foldMap {c D : SmoothChartAt Y w} (a b : Edge c.chart D.chart)
    (ta : Edge.CompStruct (chartEdge a) D.edge c.edge)
    (tb : Edge.CompStruct (chartEdge b) D.edge c.edge)
    (huniv : ∀ (z : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) (p₁ : hoObj c.chart.1 ⟶ hoObj z)
      (p₂ : hoObj c.chart.1 ⟶ hoObj z),
      ∃! t : hoObj D.chart.1 ⟶ hoObj z, edgeClass (chartEdge a) ≫ t = p₁ ∧
        edgeClass (chartEdge b) ≫ t = p₂) :
    ∃ (δ : Edge D.chart.1 c.chart.1)
      (φδ : (algebraOf ((dgPoints.algebra Y).app _ D.chart.1)).1 ⟶
        (algebraOf ((dgPoints.algebra Y).app _ c.chart.1)).1),
      (algebraEdge φδ).edge = (dgPoints.algebra Y).app _ δ.edge ∧
      Nonempty (Edge.CompStruct (chartEdge a) δ (Edge.id c.chart.1)) ∧
      Nonempty (Edge.CompStruct (chartEdge b) δ (Edge.id c.chart.1)) ∧
      Nonempty (Edge.CompStruct δ c.edge D.edge) := by
  have := quasicategory_dgPoints Y
  obtain ⟨s, ⟨hsa, hsb⟩, -⟩ := huniv c.chart.1 (edgeClass (Edge.id c.chart.1))
    (edgeClass (Edge.id c.chart.1))
  obtain ⟨δ, rfl⟩ := TwoCells.exists_homMk_eq s
  obtain ⟨φδ, hφδ⟩ := exists_algebraMap_of_edge δ
  have hid : edgeClass (Edge.id c.chart.1) ≫ edgeClass c.edge = edgeClass c.edge :=
    (congrArg (· ≫ _) (Truncated.HomotopyCategory.homMk_id _)).trans (Category.id_comp _)
  have hgg : edgeClass δ ≫ edgeClass c.edge = edgeClass D.edge := by
    refine (huniv w (edgeClass c.edge) (edgeClass c.edge)).unique ⟨?_, ?_⟩
      ⟨(TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨ta⟩,
        (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨tb⟩⟩
    · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hsa).trans hid)
    · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hsb).trans hid)
  exact ⟨δ, φδ, hφδ, (TwoCells.nonempty_compStruct_iff _ δ _).2 hsa,
    (TwoCells.nonempty_compStruct_iff _ δ _).2 hsb,
    (TwoCells.nonempty_compStruct_iff δ c.edge D.edge).2 hgg⟩

omit hT in
/-- Along the degenerate edge of a chart only equal classes are related. -/
theorem eq_of_isRelatedClass_id (c : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) {ξ ζ}
    (h : DG.IsRelatedClass (𝟙 (algebraOf ((dgPoints.algebra Y).app _ c.1)).1) ξ ζ) : ξ = ζ := by
  have : Algebra.FiniteType k (zeroHomology (algebraOf ((dgPoints.algebra Y).app _ c.1)).1) :=
    hft c
  obtain ⟨GA⟩ := FreeGenerators.nonempty_of_isSemifree
    (algebraOf ((dgPoints.algebra Y).app _ c.1)).2
  have := Algebra.FiniteType.isNoetherianRing k
    (zeroHomology (algebraOf ((dgPoints.algebra Y).app _ c.1)).1)
  obtain ⟨n, v, hv⟩ := exists_surjective_classMap
    (A := (algebraOf ((dgPoints.algebra Y).app _ c.1)).1)
  obtain ⟨eA, fA⟩ := (isQuasiSmoothAlgebra_iff GA).1 (hqs c)
  exact ((isRelatedClass_id_iff GA eA (Amplitude.exists_contraction GA v hv eA fA) ξ ζ).1 h)

/-- The functional got on a chart from its refinement with itself is the one given. -/
theorem apply_eq_self_of_refinement {c D : SmoothChartAt Y w}
    (a b : Edge c.chart D.chart)
    (ta : Edge.CompStruct (chartEdge a) D.edge c.edge)
    (tb : Edge.CompStruct (chartEdge b) D.edge c.edge)
    (huniv : ∀ (z : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) (p₁ : hoObj c.chart.1 ⟶ hoObj z)
      (p₂ : hoObj c.chart.1 ⟶ hoObj z),
      ∃! t : hoObj D.chart.1 ⟶ hoObj z, edgeClass (chartEdge a) ≫ t = p₁ ∧
        edgeClass (chartEdge b) ≫ t = p₂)
    {φa φb}
    (hφa : (algebraEdge φa).edge = (dgPoints.algebra Y).app _ (chartEdge a).edge)
    (hφb : (algebraEdge φb).edge = (dgPoints.algebra Y).app _ (chartEdge b).edge)
    {Λ : DG.singularityFunctionals (c.eval ev)} {P : DG.singularityFunctionals (D.eval ev)}
    {A : DG.singularityFunctionals (c.eval ev)}
    (hP : ∀ ξ η, DG.IsRelatedClass φa ξ η → P.1 η = Λ.1 ξ)
    (hA : ∀ ξ η, DG.IsRelatedClass φb ξ η → P.1 η = A.1 ξ) : A = Λ := by
  have hx := exists_foldMap a b ta tb huniv
  have hid' := algebraEdge_id_dgPoints (Y := Y) c.chart.1
  have : Algebra.FiniteType k (zeroHomology (algebraOf ((dgPoints.algebra Y).app _ c.chart.1)).1) :=
    hft c.chart
  have : Algebra.FiniteType k (zeroHomology (algebraOf ((dgPoints.algebra Y).app _ D.chart.1)).1) :=
    hft D.chart
  refine Subtype.ext (AddMonoidHom.ext fun ξ => ?_)
  exact hx.elim fun δ hx => hx.elim fun φδ hx => hx.2.1.elim fun tad => hx.2.2.1.elim fun tbd =>
    hx.2.2.2.elim fun tδg =>
    ((relatedClasses_of_smoothEdge hft hqs b hφb).2.2.1 ξ).elim fun η hη =>
    (exists_isRelatedClass_apply_eq hT hft hqs a δ tad hφa hx.1 hid'
      (u := D.eval ev) (v := c.eval ev)
      (fun r => congrArg ev (zeroHomologyMap_apply_of_triangle tδg hx.1 c.map_edge D.map_edge r))
      P Λ (fun ξ => Λ.1 ξ) hP
      (fun ξ ζ hξ => congrArg (fun z => Λ.1 z) (eq_of_isRelatedClass_id hft hqs _ hξ).symm)
      η).elim fun ζ hζ =>
    ((hA ξ η hη).symm.trans hζ.2.symm).trans (congrArg (fun z => Λ.1 z)
      (eq_of_isRelatedClass_id hft hqs _
        (isRelatedClass_of_triangle tbd hφb hx.1 hid' (hqs c.chart) (hqs D.chart) hη hζ.1)).symm)

omit [IsNoetherianRing k] ev hft hqs in
/-- Two charts at a point have a universal refinement at it. -/
theorem exists_universalRefinement (c c' : SmoothChartAt Y w) :
    ∃ (D : SmoothChartAt Y w) (a : Edge c.chart D.chart) (b : Edge c'.chart D.chart),
      Nonempty (Edge.CompStruct (chartEdge a) D.edge c.edge) ∧
      Nonempty (Edge.CompStruct (chartEdge b) D.edge c'.edge) ∧
      ∀ (z : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) (p₁ : hoObj c.chart.1 ⟶ hoObj z)
        (p₂ : hoObj c'.chart.1 ⟶ hoObj z),
        ∃! t : hoObj D.chart.1 ⟶ hoObj z, edgeClass (chartEdge a) ≫ t = p₁ ∧
          edgeClass (chartEdge b) ≫ t = p₂ := by
  have := quasicategory_dgPoints Y
  obtain ⟨d, a, b, hd⟩ := exists_coproduct_smoothPoints hT c.chart c'.chart
  obtain ⟨t, ht⟩ := (hd w (edgeClass c.edge) (edgeClass c'.edge)).exists
  obtain ⟨g, hg⟩ := TwoCells.exists_homMk_eq (E := (dgPoints Y : SSet.{u + 1})) t
  obtain ⟨φg, hφg⟩ := exists_algebraMap_of_edge g
  exact ⟨⟨d, g, φg, hφg⟩, a, b,
    (TwoCells.nonempty_compStruct_iff _ _ _).2 ((congrArg (_ ≫ ·) hg).trans ht.1),
    (TwoCells.nonempty_compStruct_iff _ _ _).2 ((congrArg (_ ≫ ·) hg).trans ht.2), hd⟩

omit [Algebra ℚ k] [IsNoetherianRing k] hT hft hqs in
/-- A point of the singularities has equal functionals on related classes along a refinement. -/
theorem apply_eq_of_isRelatedClass (A : chartFunctionals Y w ev) {c D : SmoothChartAt Y w}
    (a : Edge c.chart D.chart) (ta : Nonempty (Edge.CompStruct (chartEdge a) D.edge c.edge))
    {φa} (hφa : (algebraEdge φa).edge = (dgPoints.algebra Y).app _ (chartEdge a).edge) (ξ η)
    (h : DG.IsRelatedClass φa ξ η) : (A.1 D).1 η = (A.1 c).1 ξ := by
  rw [eq_edgeMap (chartEdge a) hφa] at h
  exact A.2 c D a c.edge ⟨Edge.CompStruct.compId _⟩ ta ξ η h

/-- **A point of the singularities of a stack over a dg point is the same as a point of the
singularities of any one chart at it over it.** -/
theorem bijective_singularityFibre_chart (c : SmoothChartAt Y w) :
    Function.Bijective fun A : chartFunctionals Y w ev => A.1 c := by
  have := quasicategory_dgPoints Y
  choose D a b ta tb hd using exists_universalRefinement hT c
  choose φa hφa using fun c' => exists_algebraMap_of_edge (chartEdge (a c'))
  choose φb hφb using fun c' => exists_algebraMap_of_edge (chartEdge (b c'))
  refine ⟨fun A A' h => Subtype.ext (funext fun c' => ?_), fun Λ => ?_⟩
  · exact apply_eq_of_refinement hft hqs ev (a c') (b c') (hφa c') (hφb c')
      (apply_eq_of_isRelatedClass ev A (a c') (ta c') (hφa c'))
      (apply_eq_of_isRelatedClass ev A' (a c') (ta c') (hφa c'))
      (apply_eq_of_isRelatedClass ev A (b c') (tb c') (hφb c'))
      (apply_eq_of_isRelatedClass ev A' (b c') (tb c') (hφb c')) h
  choose P hP using fun c' => exists_functional_refinement hft hqs ev (D := D c') (a c')
    (ta c').some (hφa c') Λ
  choose A hA using fun c' => exists_functional_of_refinement hft hqs ev (D := D c') (b c')
    (tb c').some (hφb c') (P c')
  exact ⟨⟨A, fun c₁ c₂ e d hcd hed ξ ξ' hξ => by
      have hid : edgeClass c₁.edge ≫ edgeClass (Edge.id w) = edgeClass c₁.edge :=
        (congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id _)).trans (Category.comp_id _)
      have hc : edgeClass c₁.edge ≫ edgeClass (Edge.id w) = edgeClass d :=
        (TwoCells.nonempty_compStruct_iff _ _ _).1 hcd
      have he : edgeClass (chartEdge e) ≫ edgeClass c₂.edge = edgeClass d :=
        (TwoCells.nonempty_compStruct_iff _ _ _).1 hed
      obtain ⟨te⟩ := (TwoCells.nonempty_compStruct_iff (chartEdge e) c₂.edge c₁.edge).2
        (he.trans (hc.symm.trans hid))
      have key := apply_eq_apply_of_refinements hT hft hqs ev (D₁ := D c₁) (D₂ := D c₂) (a c₁)
        (b c₁) (a c₂) (b c₂) (ta c₁).some (tb c₁).some (ta c₂).some (tb c₂).some (hd c₁) (hφa c₁)
        (hφb c₁) (hφa c₂) (hφb c₂) (hP c₁) (hP c₂) (hA c₁) (hA c₂) e te
        (edgeMap_goes_over (chartEdge e)) hξ
      exact key.symm⟩,
    apply_eq_self_of_refinement hT hft hqs ev (D := D c) (a c) (b c) (ta c).some (tb c).some
      (hd c) (hφa c) (hφb c) (hP c) (hA c)⟩

end Chart

end DerivedGeometry.Prestack

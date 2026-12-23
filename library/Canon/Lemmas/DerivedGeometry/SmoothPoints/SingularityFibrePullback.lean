import Canon.Lemmas.DerivedGeometry.SmoothPoints.SingularityFibre

/-!
# Inverse images of points of the singularities of a stack

Where the affines smooth over a prestack are quasi-smooth of finite type, a point of the
singularities over a dg point with a chart has exactly one inverse image along each edge out of
that point and each compatible map of values; it is read on the image of any one chart.

See more: Arinkin and Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, 8.2.

## Main results

* `DerivedGeometry.Prestack.existsUnique_isPullbackFunctional`
-/

universe u

open CategoryTheory SSet Simplicial Opposite CommDGAlgCat InfinityCat
open SSet (edgeClass)

noncomputable section

namespace DerivedGeometry.DG

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k} {K K' : Type u} [CommRing K]
  [CommRing K'] {v : zeroHomology R →+* K} {v' : zeroHomology R →+* K'}

/-- A functional followed by a map of values is a functional. -/
theorem exists_singularityFunctionals_map [Fact (IsSemifree R)] (γ : K →+* K') (hγ : ∀ r, γ (v r) = v' r)
    (Λ : singularityFunctionals v) :
    ∃ Λ' : singularityFunctionals v', ∀ ξ, Λ'.1 ξ = γ (Λ.1 ξ) :=
  ⟨⟨γ.toAddMonoidHom.comp Λ.1, fun r ξ => by
    show γ (Λ.1 (r • ξ)) = v' r * γ (Λ.1 ξ)
    rw [Λ.2, map_mul, hγ]⟩, fun _ => rfl⟩

end DerivedGeometry.DG

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k}
  {w w' : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}

/-- An edge takes a chart at its source to a chart at its target. -/
theorem exists_pushChart (c : SmoothChartAt Y w) (g : Edge w w') :
    ∃ (d : Edge c.chart.1 w') (φ : (algebraOf ((dgPoints.algebra Y).app _ c.chart.1)).1 ⟶
        (algebraOf ((dgPoints.algebra Y).app _ w')).1),
      (algebraEdge φ).edge = (dgPoints.algebra Y).app _ d.edge ∧
        Nonempty (Edge.CompStruct c.edge g d) := by
  have := quasicategory_dgPoints Y
  obtain ⟨d, hd⟩ := TwoCells.exists_homMk_eq (E := (dgPoints Y : SSet.{u + 1}))
    (edgeClass c.edge ≫ edgeClass g)
  obtain ⟨φ, hφ⟩ := exists_algebraMap_of_edge d
  exact ⟨d, φ, hφ, (TwoCells.nonempty_compStruct_iff _ _ _).2 hd.symm⟩

/-- A triangle with a chart at the source, followed by an edge. -/
theorem nonempty_compStruct_push {c D : SmoothChartAt Y w} {g : Edge w w'}
    {a : Edge c.chart.1 D.chart.1} (ta : Nonempty (Edge.CompStruct a D.edge c.edge))
    {d : Edge c.chart.1 w'} (hd : Nonempty (Edge.CompStruct c.edge g d))
    {d' : Edge D.chart.1 w'} (hd' : Nonempty (Edge.CompStruct D.edge g d')) :
    Nonempty (Edge.CompStruct a d' d) := by
  have := quasicategory_dgPoints Y
  rw [TwoCells.nonempty_compStruct_iff] at ta hd hd' ⊢
  rw [← hd', ← Category.assoc, ta, hd]

variable {K K' : Type u} [CommRing K] [CommRing K']
  {ev : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w)).1 →+* K}
  {ev' : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w')).1 →+* K'}
  {g : Edge w w'} {γ : K →+* K'}

/-- The values at the pushed chart are those at the chart followed by the map of values. -/
theorem apply_eval_eq_of_push
    (hev : ∀ ψ, (algebraEdge ψ).edge = (dgPoints.algebra Y).app _ g.edge →
      ∀ x, γ (ev x) = ev' (zeroHomologyMap ψ x))
    {c : SmoothChartAt Y w} {d : Edge c.chart.1 w'} {φ}
    (hφ : (algebraEdge φ).edge = (dgPoints.algebra Y).app _ d.edge)
    (hd : Nonempty (Edge.CompStruct c.edge g d)) (r) :
    γ (c.eval ev r) = (⟨c.chart, d, φ, hφ⟩ : SmoothChartAt Y w').eval ev' r :=
  (exists_algebraMap_of_edge g).elim fun ψ hψ =>
    (hev ψ hψ _).trans
      (congrArg ev' (zeroHomologyMap_apply_of_triangle hd.some c.map_edge hψ hφ r).symm)

/-- A functional on a chart followed by the map of values is one on the pushed chart. -/
theorem exists_pushFunctional
    (hev : ∀ ψ, (algebraEdge ψ).edge = (dgPoints.algebra Y).app _ g.edge →
      ∀ x, γ (ev x) = ev' (zeroHomologyMap ψ x))
    {c : SmoothChartAt Y w} {d : Edge c.chart.1 w'} {φ}
    (hφ : (algebraEdge φ).edge = (dgPoints.algebra Y).app _ d.edge)
    (hd : Nonempty (Edge.CompStruct c.edge g d)) (A : chartFunctionals Y w ev) :
    ∃ P : DG.singularityFunctionals ((⟨c.chart, d, φ, hφ⟩ : SmoothChartAt Y w').eval ev'),
      ∀ ξ, P.1 ξ = γ ((A.1 c).1 ξ) :=
  DG.exists_singularityFunctionals_map γ (apply_eval_eq_of_push hev hφ hd) (A.1 c)

variable [IsNoetherianRing k] (hT : InfinityCat.IsEquivalence (toAnimated k))
  (hft : ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌, Algebra.FiniteType k
    (zeroHomology (algebraOf ((smoothPoints.algebra Y).app _ y)).1))
  (hqs : ∀ y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌,
    DG.IsQuasiSmoothAlgebra (algebraOf ((smoothPoints.algebra Y).app _ y)))
include hT hft hqs

omit hT in
/-- If on the image of a chart the functional is the given one followed by the map of values, so it
is on the image of a chart with a common refinement. -/
theorem apply_push_eq_of_refinement {A : chartFunctionals Y w ev}
    {A' : chartFunctionals Y w' ev'} {c₀ c D : SmoothChartAt Y w} (a : Edge c₀.chart D.chart)
    (b : Edge c.chart D.chart)
    (ta : Nonempty (Edge.CompStruct (chartEdge a) D.edge c₀.edge))
    (tb : Nonempty (Edge.CompStruct (chartEdge b) D.edge c.edge))
    {φa : (algebraOf ((dgPoints.algebra Y).app _ c₀.chart.1)).1 ⟶
      (algebraOf ((dgPoints.algebra Y).app _ D.chart.1)).1}
    {φb : (algebraOf ((dgPoints.algebra Y).app _ c.chart.1)).1 ⟶
      (algebraOf ((dgPoints.algebra Y).app _ D.chart.1)).1}
    (hφa : (algebraEdge φa).edge = (dgPoints.algebra Y).app _ (chartEdge a).edge)
    (hφb : (algebraEdge φb).edge = (dgPoints.algebra Y).app _ (chartEdge b).edge)
    {d₀ : Edge c₀.chart.1 w'}
    {φ₀ : (algebraOf ((dgPoints.algebra Y).app _ c₀.chart.1)).1 ⟶
      (algebraOf ((dgPoints.algebra Y).app _ w')).1}
    {hφ₀ : (algebraEdge φ₀).edge = (dgPoints.algebra Y).app _ d₀.edge}
    (hd₀ : Nonempty (Edge.CompStruct c₀.edge g d₀))
    {d : Edge c.chart.1 w'}
    {φ : (algebraOf ((dgPoints.algebra Y).app _ c.chart.1)).1 ⟶
      (algebraOf ((dgPoints.algebra Y).app _ w')).1}
    {hφ : (algebraEdge φ).edge = (dgPoints.algebra Y).app _ d.edge}
    (hd : Nonempty (Edge.CompStruct c.edge g d))
    {d' : Edge D.chart.1 w'}
    {φ' : (algebraOf ((dgPoints.algebra Y).app _ D.chart.1)).1 ⟶
      (algebraOf ((dgPoints.algebra Y).app _ w')).1}
    (hφ' : (algebraEdge φ').edge = (dgPoints.algebra Y).app _ d'.edge)
    (hd' : Nonempty (Edge.CompStruct D.edge g d'))
    {P : DG.singularityFunctionals
      ((⟨D.chart, d', φ', hφ'⟩ : SmoothChartAt Y w').eval ev')}
    {Λ : DG.singularityFunctionals
      ((⟨c₀.chart, d₀, φ₀, hφ₀⟩ : SmoothChartAt Y w').eval ev')}
    {M : DG.singularityFunctionals
      ((⟨c.chart, d, φ, hφ⟩ : SmoothChartAt Y w').eval ev')}
    (hP : ∀ ξ, P.1 ξ = γ ((A.1 D).1 ξ)) (hΛ : ∀ ξ, Λ.1 ξ = γ ((A.1 c₀).1 ξ))
    (hM : ∀ ξ, M.1 ξ = γ ((A.1 c).1 ξ)) (h₀ : A'.1 ⟨c₀.chart, d₀, φ₀, hφ₀⟩ = Λ) :
    A'.1 ⟨c.chart, d, φ, hφ⟩ = M := by
  have eA' := apply_eq_of_isRelatedClass ev' A' (c := ⟨c₀.chart, d₀, φ₀, hφ₀⟩)
    (D := ⟨D.chart, d', φ', hφ'⟩) a (nonempty_compStruct_push ta hd₀ hd') hφa
  have eB' := apply_eq_of_isRelatedClass ev' A' (c := ⟨c.chart, d, φ, hφ⟩)
    (D := ⟨D.chart, d', φ', hφ'⟩) b (nonempty_compStruct_push tb hd hd') hφb
  have eA := fun ξ η h => ((hP η).trans (congrArg γ
    (apply_eq_of_isRelatedClass ev A a ta hφa ξ η h))).trans (hΛ ξ).symm
  have eB := fun ξ η h => ((hP η).trans (congrArg γ
    (apply_eq_of_isRelatedClass ev A b tb hφb ξ η h))).trans (hM ξ).symm
  exact apply_eq_of_refinement hft hqs ev' (c := ⟨c₀.chart, d₀, φ₀, hφ₀⟩)
    (c' := ⟨c.chart, d, φ, hφ⟩) (D := ⟨D.chart, d', φ', hφ'⟩) a b hφa hφb eA' eA eB' eB h₀

/-- If the functional on the image of one chart is the given one followed by the map of values, so
it is on the image of every chart. -/
theorem apply_push_eq_of_push
    (hev : ∀ ψ, (algebraEdge ψ).edge = (dgPoints.algebra Y).app _ g.edge →
      ∀ x, γ (ev x) = ev' (zeroHomologyMap ψ x))
    (A : chartFunctionals Y w ev) (A' : chartFunctionals Y w' ev')
    {c₀ : SmoothChartAt Y w} {d₀ : Edge c₀.chart.1 w'} {φ₀}
    {hφ₀ : (algebraEdge φ₀).edge = (dgPoints.algebra Y).app _ d₀.edge}
    (hd₀ : Nonempty (Edge.CompStruct c₀.edge g d₀))
    (h₀ : ∀ ξ, (A'.1 ⟨c₀.chart, d₀, φ₀, hφ₀⟩).1 ξ = γ ((A.1 c₀).1 ξ))
    (c : SmoothChartAt Y w) (d : Edge c.chart.1 w') (φ)
    (hφ : (algebraEdge φ).edge = (dgPoints.algebra Y).app _ d.edge)
    (hd : Nonempty (Edge.CompStruct c.edge g d)) (ξ) :
    (A'.1 ⟨c.chart, d, φ, hφ⟩).1 ξ = γ ((A.1 c).1 ξ) :=
  (exists_universalRefinement hT c₀ c).elim fun D hD => hD.elim fun a hD => hD.elim fun b hD =>
    (exists_algebraMap_of_edge (chartEdge a)).elim fun _ hφa =>
    (exists_algebraMap_of_edge (chartEdge b)).elim fun _ hφb =>
    (exists_pushChart D g).elim fun _ hx => hx.elim fun _ hx =>
    (exists_pushFunctional hev hx.1 hx.2 A).elim fun _ hP =>
    (exists_pushFunctional hev hφ₀ hd₀ A).elim fun _ hΛ =>
    (exists_pushFunctional hev hφ hd A).elim fun _ hM =>
    (congrArg (fun L => L.1 ξ) (apply_push_eq_of_refinement hft hqs a b hD.1 hD.2.1 hφa hφb hd₀
      hd hx.1 hx.2 hP hΛ hM
      (Subtype.ext (AddMonoidHom.ext fun ξ => (h₀ ξ).trans (hΛ ξ).symm)))).trans (hM ξ)

/-- **A point of the singularities has exactly one inverse image along an edge out of a dg point
with a chart.** -/
theorem existsUnique_isPullbackFunctional
    (hev : ∀ ψ, (algebraEdge ψ).edge = (dgPoints.algebra Y).app _ g.edge →
      ∀ x, γ (ev x) = ev' (zeroHomologyMap ψ x))
    (hw : Nonempty (SmoothChartAt Y w)) (A : chartFunctionals Y w ev) :
    ∃! A' : chartFunctionals Y w' ev', IsChartPullback g γ A A' :=
  (exists_pushChart hw.some g).elim fun d hx => hx.elim fun φ hx =>
    (exists_pushFunctional hev hx.1 hx.2 A).elim fun Λ hΛ =>
    have hbij := bijective_singularityFibre_chart hT hft hqs ev' ⟨hw.some.chart, d, φ, hx.1⟩
    (hbij.2 Λ).elim fun A' hA' =>
    ⟨A', ⟨hev, apply_push_eq_of_push hT hft hqs hev A A' (hφ₀ := hx.1) hx.2
        fun ξ => (congrArg (fun L => L.1 ξ) hA').trans (hΛ ξ)⟩,
      fun _ h => hbij.1 (Subtype.ext (AddMonoidHom.ext fun ξ =>
        ((h.2 hw.some d φ hx.1 hx.2 ξ).trans (hΛ ξ).symm).trans
          (congrArg (fun L => L.1 ξ) hA').symm))⟩

end DerivedGeometry.Prestack

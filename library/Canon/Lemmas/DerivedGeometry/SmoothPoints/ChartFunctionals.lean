import Canon.DerivedGeometry.SingularityFunctional

/-!
# Compatible functionals on the charts through a point

Where a dg point `w` of a prestack passes through an affine smooth over it, a point of the
singularities over `w` is a compatible family of functionals on these affines alone
(`DerivedGeometry.Prestack.bijective_onCharts`).

See more: Arinkin and Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, 8.1.5.

## Main definitions

* `DerivedGeometry.Prestack.chartFunctionals`: the families;
* `DerivedGeometry.Prestack.LiesInOnCharts`: a family lies in a subset of the singularities;
* `DerivedGeometry.Prestack.IsChartPullback`: inverse images of families.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] (Y : Prestack k) (w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌)
  {K : Type u} [CommRing K]
  (ev : CommDGAlgCat.zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w)).1 →+* K)

/-- Functionals on the affines smooth over `Y` through which `w` passes, compatible with the smooth
maps of these affines over `w`. -/
def chartFunctionals : Submodule K (∀ c : SmoothChartAt Y w, DG.singularityFunctionals (c.eval ev))
    where
  carrier := {A | AgreeAlong (SSet.Edge.id w) (RingHom.id K) A A}
  add_mem' hA hB c c' e d hd hτ ξ ξ' h :=
    (congrArg₂ (fun x y : K => x + y) (hA c c' e d hd hτ ξ ξ' h)
      (hB c c' e d hd hτ ξ ξ' h) :)
  zero_mem' _ _ _ _ _ _ _ _ _ := rfl
  smul_mem' r _ hA c c' e d hd hτ ξ ξ' h :=
    (congrArg (fun x : K => r * x) (hA c c' e d hd hτ ξ ξ' h) :)

/-- On each chart at `w` the point of the family is in the inverse image of `N`. -/
def LiesInOnCharts [IsDomain K] (N : SupportCondition Y) (A : chartFunctionals Y w ev) : Prop :=
  ∀ c : SmoothChartAt Y w, DG.functionalPoint (c.eval ev) (A.1 c) ∈ N c.chart

variable {Y w ev} {w' : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} {K' : Type u} [CommRing K']
  {ev' : CommDGAlgCat.zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w')).1 →+* K'}

/-- On every chart at `w'` got from a chart at `w` by a triangle with `g` the functional of `A'` is
that of `A` followed by `γ`. -/
def IsChartPullback (g : SSet.Edge w w') (γ : K →+* K') (A : chartFunctionals Y w ev)
    (A' : chartFunctionals Y w' ev') : Prop :=
  (∀ ψ : (algebraOf ((dgPoints.algebra Y).app _ w)).1 ⟶
      (algebraOf ((dgPoints.algebra Y).app _ w')).1,
    (algebraEdge ψ).edge = (dgPoints.algebra Y).app _ g.edge →
      ∀ x, γ (ev x) = ev' (CommDGAlgCat.zeroHomologyMap ψ x)) ∧
  ∀ (c : SmoothChartAt Y w) (d : SSet.Edge c.chart.1 w')
    (φ : (algebraOf ((dgPoints.algebra Y).app _ c.chart.1)).1 ⟶
      (algebraOf ((dgPoints.algebra Y).app _ w')).1)
    (hφ : (algebraEdge φ).edge = (dgPoints.algebra Y).app _ d.edge),
    Nonempty (SSet.Edge.CompStruct c.edge g d) →
      ∀ ξ, (A'.1 ⟨c.chart, d, φ, hφ⟩).1 ξ = γ ((A.1 c).1 ξ)

end DerivedGeometry.Prestack

end

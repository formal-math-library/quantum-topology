import Canon.DerivedGeometry.SingularityFunctional

/-!
# Inverse images of points of the singularities

Let `f : Z ⟶ Y` be a map of prestacks.  A point of the singularities of `Y` and a point of `Z` over
the same point of `Y` are a point of `Sing(Y)_Z`, and the singular codifferential `Sing(f)` takes it
to a point of the singularities of `Z`, its inverse image.  For the identity of `Y` this is the base
change of a point of `Sing(Y)` along a map of points of `Y`.

## Main definitions

* `DerivedGeometry.DG.IsCodifferentialValue φ γ B B'`: the singular codifferential of a map of
  affine dg schemes, on points;
* `DerivedGeometry.Prestack.IsPullbackFunctional g γ A A' f`: `A'` is the inverse image of `A`.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite

namespace DerivedGeometry

/-- The point `B'` of `Sing(Z')` with values in `K'` is the value of the singular codifferential of
`φ` at a point of `Sing(Z)_{Z'}` over the point `B` of `Sing(Z)` followed by `γ : K → K'`. -/
def DG.IsCodifferentialValue {k : Type u} [CommRing k] {R R' : CommDGAlgCat.{u} k}
    [Fact (IsSemifree R)] [Fact (IsSemifree R')] (φ : R ⟶ R') {K K' : Type u} [CommRing K]
    [CommRing K'] (γ : K →+* K') {ev : CommDGAlgCat.zeroHomology R →+* K}
    {ev' : CommDGAlgCat.zeroHomology R' →+* K'} (B : singularityFunctionals ev)
    (B' : singularityFunctionals ev') : Prop :=
  ∃ x : SingularityRingAlong φ →+* K', (∀ r, x (algebraMap _ _ r) = ev' r) ∧
    (∀ ξ, x (singularityProjection φ (SymmetricAlgebra.ι _ _ ξ)) = γ (B.1 ξ)) ∧
      ∀ ξ', x (singularCodifferential φ (SymmetricAlgebra.ι _ _ ξ')) = B'.1 ξ'

namespace Prestack

variable {k : Type u} [CommRing k] {Y Z : Prestack k} {w y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
  {w' : (dgPoints Z : SSet.{u + 1}) _⦋0⦌} {K K' : Type u} [CommRing K] [CommRing K']
  {ev : CommDGAlgCat.zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w)).1 →+* K}
  {ev' : CommDGAlgCat.zeroHomology (algebraOf ((dgPoints.algebra Z).app _ w')).1 →+* K'}

/-- Let `f : Z ⟶ Y` be a map of prestacks, `A` a point of the singularities of `Y` over `w` with
values in `K`, and `w'` a point of `Z` whose image in `Y` lies over `w` along `g` and `γ : K → K'`.
Then `A` and `w'` give a point of `Sing(Y)_Z` with values in `K'`, and `A'` is the *inverse image* of
`A` if it is the value of the singular codifferential `Sing(f) : Sing(Y)_Z → Sing(Z)` there: for each
affine smooth over `Y` and each affine smooth over `Z` through which the points pass and each map
between them over `f`, it is the value of the singular codifferential of that map.

See more: arinkin-gaitsgory-singular-support p.76
Convention: Sing(f) is given by its values on points, as a relation, for any prestacks over any ring, quasi-smooth or not. Where no such affines are met (never on Artin stacks with affine diagonal) every `A'` is an inverse image of `A`. If no `f` is named it is the identity of `Y`, and `A'` is the base change of `A` along `g`, `γ`. -/
def IsPullbackFunctional (g : SSet.Edge w y) (γ : K →+* K') (A : singularityFibre Y w ev)
    (A' : singularityFibre Z w' ev') (f : Z ⟶ Y := by exact 𝟙 _)
    (hf : y = (dgPointsMap f).app _ w' := by rfl) : Prop :=
  let g' : SSet.Edge w ((dgPointsMap f).app _ w') := g.ofEq rfl hf
  CarriesEvaluation g' γ ev ev' ∧
  ∀ (v : PointAbove Y w ev) (v' : PointAbove Z w' ev')
    (h : SSet.Edge v.point ((dgPointsMap f).app _ v'.point)) (δ : v.value →+* v'.value)
    (d : SSet.Edge w ((dgPointsMap f).app _ v'.point)),
    Nonempty (SSet.Edge.CompStruct v.edge h d) →
      Nonempty (SSet.Edge.CompStruct g' (v'.edge.map (dgPointsMap f)) d) →
        (∀ x, δ (algebraMap K v.value x) = algebraMap K' v'.value (γ x)) →
          CarriesEvaluation h δ v.eval v'.eval →
    ∀ (c : SmoothChartAt Y v.point) (c' : SmoothChartAt Z v'.point)
      (e : SSet.Edge c.chart.1 ((dgPointsMap f).app _ c'.chart.1))
      (d' : SSet.Edge c.chart.1 ((dgPointsMap f).app _ v'.point)),
      Nonempty (SSet.Edge.CompStruct c.edge h d') →
        Nonempty (SSet.Edge.CompStruct e (c'.edge.map (dgPointsMap f)) d') →
          DG.IsCodifferentialValue (edgeMap e) δ (A.1 v c) (A'.1 v' c')

end Prestack

end DerivedGeometry

end

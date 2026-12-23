import Canon.DerivedGeometry.DG.AlgebraOf
import Canon.DerivedGeometry.DG.ModuleObjects
import Canon.DerivedGeometry.DG.SingularityLocus
import Canon.DerivedGeometry.DG.ZeroHomologyMap
import Canon.DerivedGeometry.SupportedCoherent
import Canon.Lemmas.DerivedGeometry.DG.EdgeMaps

/-!
# Points of the singularities with values in a ring

Over a point `x` of `Spec H₀(R)` with values in `K` a point of the singularities of `R` is a
functional on the classes of degree two, semilinear over evaluation at `x`.  For a prestack a
point of the singularities over a point with values in `K` is such a functional for each `K`-algebra
and each affine smooth over the prestack through which the point passes over that algebra,
compatible with base change and with the smooth maps between these affines.

## Main definitions

* `DerivedGeometry.DG.singularityFunctionals ev`: the functionals at a point;
* `DerivedGeometry.DG.functionalPoint ev A`: the point of the singularities of a functional;
* `DerivedGeometry.Prestack.singularityFibre Y w ev`: the compatible families of functionals.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite

namespace DerivedGeometry

namespace DG

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k} [Fact (IsSemifree R)] {K : Type u}
  [CommRing K] (ev : CommDGAlgCat.zeroHomology R →+* K)

/-- The functionals on the classes of degree two at the point `ev` of `Spec H₀(R)` with values in
`K`: additive maps to `K` that are semilinear over `ev`. They are the points with values in `K` over
`ev` of the spectrum of the singularity ring (`DG.singularityFunctionalsEquiv`).

See more: arinkin-gaitsgory-singular-support p.76
Convention: these are the points with values in K of the spectrum of the singularity ring over the given point, by the universal property of the symmetric algebra. R is not asked to be quasi-smooth, and k is any commutative ring, where the source has an algebraically closed field of characteristic zero. -/
def singularityFunctionals : Submodule K (DegreeTwoClass R →+ K) where
  carrier := {A | ∀ r ξ, A (r • ξ) = ev r * A ξ}
  add_mem' hA hB r ξ := by simp [hA r ξ, hB r ξ, mul_add]
  zero_mem' r ξ := by simp
  smul_mem' c A hA r ξ := by simp [hA r ξ, mul_left_comm]

variable [IsDomain K]

/-- The point of the singularities of `R` of a functional at `ev`.  Here `K` is any domain, not only
a field, and the point is the image of the generic point of `Spec K`.

See more: arinkin-gaitsgory-singular-support p.76
Convention: R is not asked to be quasi-smooth, and k is any commutative ring, where the source has an algebraically closed field of characteristic zero. -/
def functionalPoint (A : singularityFunctionals ev) : PrimeSpectrum (SingularityRing R) :=
  letI : Algebra (CommDGAlgCat.zeroHomology R) K := ev.toAlgebra
  ⟨RingHom.ker (SymmetricAlgebra.lift
      ({ toFun := A.1
         map_add' := map_add A.1
         map_smul' := A.2 } : DegreeTwoClass R →ₗ[CommDGAlgCat.zeroHomology R] K)).toRingHom,
    RingHom.ker_isPrime _⟩

end DG

namespace Prestack

variable {k : Type u} [CommRing k] (Y : Prestack k) (w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌)
  {K : Type u} [CommRing K]
  (ev : CommDGAlgCat.zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w)).1 →+* K)

/-- The ways in which `w` passes through an affine smooth over `Y`: a smooth dg point, an edge
from it to `w` and a map of dg algebras giving the map of that edge.

See more: arinkin-gaitsgory-singular-support p.76
Convention: Y is any prestack over any commutative ring k, where the source has a quasi-smooth Artin stack over an algebraically closed field of characteristic zero. -/
structure SmoothChartAt where
  /-- The affine smooth over `Y`. -/
  chart : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌
  /-- The edge to the point. -/
  edge : SSet.Edge chart.1 w
  /-- The map of dg algebras. -/
  map : (algebraOf ((dgPoints.algebra Y).app _ chart.1)).1 ⟶
    (algebraOf ((dgPoints.algebra Y).app _ w)).1
  /-- It is the map of the edge. -/
  map_edge : (algebraEdge map).edge = (dgPoints.algebra Y).app _ edge.edge

variable {Y w}

/-- Evaluation at the point of the chart through which `w` passes.

See more: arinkin-gaitsgory-singular-support p.76
Convention: Y is any prestack over any commutative ring k, where the source has a quasi-smooth Artin stack over an algebraically closed field of characteristic zero. -/
def SmoothChartAt.eval (c : SmoothChartAt Y w) :
    CommDGAlgCat.zeroHomology (algebraOf ((dgPoints.algebra Y).app _ c.chart.1)).1 →+* K :=
  ev.comp (CommDGAlgCat.zeroHomologyMap c.map).toRingHom

/-- The map of dg algebras of an edge `g`: the only one whose edge is the edge of algebras of `g`. -/
def edgeMap {w w' : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (g : SSet.Edge w w') :
    (algebraOf ((dgPoints.algebra Y).app _ w)).1 ⟶ (algebraOf ((dgPoints.algebra Y).app _ w')).1 :=
  (existsUnique_algebraMap (g.map (dgPoints.algebra Y))).choose

/-- `γ` carries the values at the point `ev` of `w` to those at the point `ev'` of `w'` along the
edge `g`. -/
def CarriesEvaluation {w' : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} {K' : Type u} [CommRing K']
    (g : SSet.Edge w w') (γ : K →+* K')
    (ev : CommDGAlgCat.zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w)).1 →+* K)
    (ev' : CommDGAlgCat.zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w')).1 →+* K') : Prop :=
  ∀ x, γ (ev x) = ev' (CommDGAlgCat.zeroHomologyMap (edgeMap g) x)

/-- Functionals `B` on the affines through which `w` passes and `B'` on those through which `w'`
passes *agree along* `g : w → w'` and `γ : K → K'` if `B'` is `B` followed by `γ` on related classes
along each smooth map of these affines over `g`. -/
def AgreeAlong {w' : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} {K' : Type u} [CommRing K']
    {ev : CommDGAlgCat.zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w)).1 →+* K}
    {ev' : CommDGAlgCat.zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w')).1 →+* K'}
    (g : SSet.Edge w w') (γ : K →+* K')
    (B : ∀ c : SmoothChartAt Y w, DG.singularityFunctionals (c.eval ev))
    (B' : ∀ c : SmoothChartAt Y w', DG.singularityFunctionals (c.eval ev')) : Prop :=
  ∀ (c : SmoothChartAt Y w) (c' : SmoothChartAt Y w') (e : SSet.Edge c.chart c'.chart)
    (d : SSet.Edge c.chart.1 w'),
    let f : SSet.Edge c.chart.1 c'.chart.1 := e.map (smoothPoints Y).ι
    Nonempty (SSet.Edge.CompStruct c.edge g d) → Nonempty (SSet.Edge.CompStruct f c'.edge d) →
      ∀ ξ ξ', DG.singularCodifferential (edgeMap f) (SymmetricAlgebra.ι _ _ ξ') =
          DG.singularityProjection (edgeMap f) (SymmetricAlgebra.ι _ _ ξ) →
        (B' c').1 ξ' = γ ((B c).1 ξ)

variable (Y w)

/-- The points over the point `ev` of `w`: a `K`-algebra, an affine over that of `w` and a point of
it with values in the `K`-algebra that lies over `ev`. -/
def PointAbove : Type (u + 1) :=
  (K' : CommAlgCat.{u} K) × (w' : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) × (g : SSet.Edge w w') ×
    { ev' : CommDGAlgCat.zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w')).1 →+* K' //
      CarriesEvaluation g (algebraMap K K') ev ev' }

section PointAbove

variable {Y w ev} (v : PointAbove Y w ev)

/-- The `K`-algebra of values of a point over `ev`. -/
abbrev PointAbove.value : CommAlgCat.{u} K := v.1

/-- The affine of a point over `ev`. -/
abbrev PointAbove.point : (dgPoints Y : SSet.{u + 1}) _⦋0⦌ := v.2.1

/-- The map to the affine of `w`. -/
abbrev PointAbove.edge : SSet.Edge w v.point := v.2.2.1

/-- Evaluation at a point over `ev`. -/
abbrev PointAbove.eval :
    CommDGAlgCat.zeroHomology (algebraOf ((dgPoints.algebra Y).app _ v.point)).1 →+* v.value :=
  v.2.2.2.1

end PointAbove

/-- A functional on the classes of degree two for each point over `ev` with values in a `K`-algebra
and each affine smooth over `Y` through which it passes. -/
def FunctionalsAbove : Type (u + 1) := ∀ (v : PointAbove Y w ev) (c : SmoothChartAt Y v.point),
    DG.singularityFunctionals (c.eval v.eval)

instance : AddCommGroup (FunctionalsAbove Y w ev) := Pi.addCommGroup

instance : Module K (FunctionalsAbove Y w ev) := Pi.module _ _ _

/-- The families of functionals that are compatible with the maps of points over `ev` and with the
smooth maps of the affines through which they pass. -/
def compatibleFunctionals : Submodule K (FunctionalsAbove Y w ev) where
  carrier := {A | ∀ (v v' : PointAbove Y w ev) (g : SSet.Edge v.point v'.point)
    (γ : v.value →ₐ[K] v'.value), Nonempty (SSet.Edge.CompStruct v.edge g v'.edge) →
      CarriesEvaluation g γ v.eval v'.eval → AgreeAlong g γ (A v) (A v')}
  add_mem' hA hB v v' g γ t h c c' e d t₁ t₂ ξ ξ' hξ :=
    (congrArg₂ (· + ·) (hA v v' g γ t h c c' e d t₁ t₂ ξ ξ' hξ)
      (hB v v' g γ t h c c' e d t₁ t₂ ξ ξ' hξ)).trans (map_add γ _ _).symm
  zero_mem' _ _ _ γ _ _ _ _ _ _ _ _ _ _ _ := (map_zero γ).symm
  smul_mem' r _ hA v v' g γ t h c c' e d t₁ t₂ ξ ξ' hξ :=
    (congrArg (r • ·) (hA v v' g γ t h c c' e d t₁ t₂ ξ ξ' hξ)).trans (map_smul γ r _).symm

/-- The points with values in `K` of the stack `Sing(Y)` of singularities of `Y` over the point `ev`
of `w`: a functional on the classes of degree two for each point over `ev` with values in a
`K`-algebra and each affine smooth over `Y` through which it passes, compatible with the maps of
these points and the smooth maps of these affines. Over a Noetherian ring `k` that contains `ℚ`, on
a quasi-smooth stack they are the functionals of any one affine through which the point passes
(`DerivedGeometry.Prestack.IsQuasiSmoothStack.bijective_singularityFibre_chart`); those of a
quasi-smooth affine `Spec R` of finite type are the functionals of `R`
(`DerivedGeometry.Prestack.nonempty_singularityFibre_spec_equiv`).

The steps of geometric Langlands do not depend on the affines left out: on the stacks there, these
are the compatible families of functionals on all affines smooth over the stack
(`LanglandsSpectral.isFormedFromAllSmooth_localSystems`,
`LanglandsSpectral.isFormedFromAllSmooth_localSystems_parabolic`,
`DerivedGeometry.Prestack.isFormedFromAllSmooth_pathFibreProduct`).

See more: arinkin-gaitsgory-singular-support p.76
Convention: the stack Sing(Y) and its affine map to the stack Y are given by their points, over each point ev with values in K, by descent from the affines smooth over Y; of these only the ones whose fibre products with all affines over Y are affine are used, which are all of them when Y has affine diagonal. A point that passes through no such affine over any K-algebra (none on an Artin stack with affine diagonal) gets the default value 0. Y is any prestack over any commutative ring k, where the source has a quasi-smooth Artin stack over an algebraically closed field of characteristic zero. -/
@[ext]
structure singularityFibre : Type (u + 1) where
  /-- The functionals. -/
  functional : FunctionalsAbove Y w ev
  /-- They are compatible. -/
  compatible : functional ∈ compatibleFunctionals Y w ev

instance : AddCommGroup (singularityFibre Y w ev) where
  add A B := ⟨A.1 + B.1, add_mem A.2 B.2⟩
  zero := ⟨0, zero_mem _⟩
  neg A := ⟨-A.1, neg_mem A.2⟩
  nsmul n A := ⟨n • A.1, nsmul_mem A.2 n⟩
  zsmul n A := ⟨n • A.1, zsmul_mem A.2 n⟩
  add_assoc _ _ _ := singularityFibre.ext (add_assoc _ _ _)
  zero_add _ := singularityFibre.ext (zero_add _)
  add_zero _ := singularityFibre.ext (add_zero _)
  neg_add_cancel _ := singularityFibre.ext (neg_add_cancel _)
  add_comm _ _ := singularityFibre.ext (add_comm _ _)
  nsmul_zero _ := singularityFibre.ext (zero_nsmul _)
  nsmul_succ _ _ := singularityFibre.ext (succ_nsmul _ _)
  zsmul_zero' _ := singularityFibre.ext (zero_zsmul _)
  zsmul_succ' _ _ := singularityFibre.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := singularityFibre.ext (SubNegMonoid.zsmul_neg' _ _)

instance : Module K (singularityFibre Y w ev) where
  smul r A := ⟨r • A.1, Submodule.smul_mem _ r A.2⟩
  one_smul _ := singularityFibre.ext (one_smul _ _)
  mul_smul _ _ _ := singularityFibre.ext (mul_smul _ _ _)
  smul_zero _ := singularityFibre.ext (smul_zero _)
  smul_add _ _ _ := singularityFibre.ext (smul_add _ _ _)
  add_smul _ _ _ := singularityFibre.ext (add_smul _ _ _)
  zero_smul _ := singularityFibre.ext (zero_smul _ _)

/-- A point `A` of `Sing(Y)` with values in `K` *lies in* the subset `N` of `Sing(Y)` if it takes
all points of `Spec K` to `N`: for each point over `ev` with values in a domain and each affine `Z`
smooth over `Y` through which it passes, its point of `Sing(Z)` is in the inverse image of `N`.

See more: arinkin-gaitsgory-singular-support p.77
Convention: of the notions of 8.2.3 this is the subset of Sing(Z) that one of Sing(Y) gives on each Z, by its points; the category with that support is another notion. Any subset is allowed; the affines Z are those whose fibre products with all affines over Y are affine, which are all affines smooth over Y when Y has affine diagonal; a point that passes through no Z over any extension (on an Artin stack with affine diagonal there is none) lies in every one. Y is any prestack over any commutative ring k, where the source has a quasi-smooth Artin stack over an algebraically closed field of characteristic zero. -/
def LiesInCondition (N : SupportCondition Y) (A : singularityFibre Y w ev) : Prop :=
  ∀ (v : PointAbove Y w ev) [IsDomain v.value] (c : SmoothChartAt Y v.point),
    DG.functionalPoint (c.eval v.eval) (A.1 v c) ∈ N c.chart

/-- The *zero section* `{0}` of `Sing(Y)`: the union of the images of the zero sections of the
singularities of the affines smooth over `Y`.

See more: arinkin-gaitsgory-singular-support p.77
Convention: this is the subset {0} of Sing(Y), the category with that support being another notion. Y is any prestack over any commutative ring k, where the source has a quasi-smooth Artin stack over an algebraically closed field of characteristic zero. -/
def zeroSectionCondition : SupportCondition Y :=
  .ofCharts fun y => DG.zeroSectionLocus (algebraOf ((smoothPoints.algebra Y).app _ y)).1

end Prestack

end DerivedGeometry

end

/-
Local neighbourhoods, defect spheres and defect bordisms in every dimension.
-/
import Canon.Geometry.Manifold.Stratified.Oriented.Collared
import Canon.Geometry.Manifold.Stratified.Oriented.Cone

/-!
# Defect bordisms

The local models of defects are defined by recursion on the dimension. In dimension one they are
the oriented line, without or with a signed point at the origin. In dimension `n + 1` they are
the products with the line of the models of dimension `n`, and the cones over the defect spheres
of dimension `n`, with either sign at the cone point. A defect sphere is a stratified sphere
looking everywhere like a local model. The objects and morphisms of the category of defect
bordisms are the closed manifolds and the classes of bordisms with these local properties.

## Main definitions

* `OrientedStratified.localNeighbourhoods n`: the local models of dimension `n + 1`.
* `OrientedStratified.defectSphereSet n`: the defect spheres of dimension `n + 1`.
* `OrientedStratified.IsDefectObject M`: `M` is an object of defect bordisms.
* `OrientedStratified.IsDefectMorphism f`: the class `f` of bordisms is a morphism of defect
  bordisms.
-/

open Set Filter Topology TopologicalSpace SignedModel

noncomputable section

namespace OrientedStratified

namespace Stratification

variable {n : ℕ} {X : Type} [TopologicalSpace X]

/-- Some model in `N` is isomorphic, as an oriented stratified manifold, to an open neighbourhood
of `x`. -/
def IsModelledAt {C : ∀ j, Set (Fin j → ℝ)} (N : Set (Stratification C n (Euc n)))
    (S : Stratification C n X) (x : X) : Prop :=
  ∃ T ∈ N, ∃ f : Euc n → X,
    IsOpenEmbedding f ∧ x ∈ range f ∧ ∀ y, T.IsOrientedIsoAt S f y

/-- The strata of top dimension carry the orientation of the manifold: near each point their
charts are restrictions of oriented charts of the manifold. -/
def IsTopOriented {C : ∀ j, Set (Fin j → ℝ)} (S : Stratification C n X) : Prop :=
  ∀ e ∈ (S.strataAtlas n).charts, ∀ x ∈ e.source,
    ∃ d ∈ S.orientation.charts, (x : X) ∈ d.source ∧ ∀ᶠ y : S.stratum n in 𝓝 x, d y = e y

/-- The orientation is that of the unit sphere as the boundary of the ball: a frame of it
followed by the outward direction is positive. -/
def IsSphereOriented (S : Stratification fullSpace n (UnitSphere n)) : Prop :=
  ∀ p : UnitSphere n × (univ : Set ℝ), S.prodLine.orientation.IsIsoAt (eucAtlas (n + 1) _)
    (fun q => Real.exp q.2.1 • (q.1 : Euc (n + 1))) p

end Stratification

/-- The step from the models of dimension `n + 1` and spheres modelled on them to the models of
dimension `n + 2`: products with the line, and cones with either sign. -/
def nextModels {n : ℕ} (N : Set (Stratification fullSpace (n + 1) (Euc (n + 1))))
    (P : Set (Stratification fullSpace (n + 1) (UnitSphere (n + 1)))) :
    Set (Stratification fullSpace (n + 2) (Euc (n + 2))) :=
  Stratification.lineCylinder '' N ∪ {T | ∃ S ∈ P, ∃ ε, T = S.cone ε}

/-- The stratified manifolds on the standard sphere of dimension `n + 1` that are modelled at
every point on `N`; for circles there is no such condition. -/
def modelledSphereSet : (n : ℕ) → Set (Stratification fullSpace (n + 1) (Euc (n + 1))) →
    Set (Stratification fullSpace (n + 1) (UnitSphere (n + 1)))
  | 0, _ => {S | S.IsFrontierFinite univ ∧ S.IsSphereOriented ∧ S.IsTopOriented}
  | _ + 1, N => {S | S.IsFrontierFinite univ ∧ S.IsSphereOriented ∧ ∀ x, S.IsModelledAt N x}

/-- The local neighbourhoods of dimension `n + 1`. For `n = 0` there are three: the oriented
line, and the line with the origin as a `0`-stratum of sign `+` or `-`. In the next dimension
they are the products of the previous ones with the line, each stratum oriented by its own frame
followed by the direction of the line, and the open cones over the defect spheres, whose cone
point at the origin is a `0`-stratum with either sign.

See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.8
See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.9
See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.8
See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.9

Convention: the source's n is n + 1; the intervals (-1,1) and the open balls are identified with lines and Euclidean spaces preserving orientation and origin, and n-strata carry the orientation of the manifold as on p.6 of the source. -/
def localNeighbourhoods : (n : ℕ) → Set (Stratification fullSpace (n + 1) (Euc (n + 1)))
  | 0 => {pointedLine ∅ (empty_subset _) 1, pointedLine {0} Subset.rfl 1,
      pointedLine {0} Subset.rfl (-1)}
  | n + 1 => nextModels (localNeighbourhoods n) (modelledSphereSet n (localNeighbourhoods n))

/-- The defect spheres of dimension `n + 1`: the stratified manifolds on the standard oriented
sphere that are, for dimension two and more, isomorphic near every point to a local
neighbourhood, so that as bordisms from nothing to nothing they are defect bordisms; every
stratified circle whose arcs carry the orientation of the circle is one, if it has finitely many
strata.

See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.8
See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.9

Convention: the sphere is oriented as the boundary of the ball, the outward vector last in a frame; strata of top dimension carry the orientation of the manifold as on p.6 of the source. -/
def defectSphereSet (n : ℕ) : Set (Stratification fullSpace (n + 1) (UnitSphere (n + 1))) :=
  modelledSphereSet n (localNeighbourhoods n)

/-- A closed stratified manifold of dimension `n` is an object of the category of defect
bordisms of dimension `n + 1`: each of its points has an open neighbourhood isomorphic to a local
neighbourhood of dimension `n`; for `n = 0` the objects are the closed stratified manifolds whose
points carry the orientation of the manifold as their signs.

See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.9
See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.8
See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.6

Convention: charts are asked to exist, no system of them is chosen; in dimension zero the signs of the points are the orientation of the manifold, as on p.6 of the source. -/
def IsDefectObject : {n : ℕ} → Closed.{0} n → Prop
  | 0, M => M.strat.IsTopOriented
  | m + 1, M => ∀ x, M.strat.IsModelledAt (localNeighbourhoods m) x

/-- A bordism is one of defects: each interior point has an open neighbourhood isomorphic to a
local neighbourhood of its dimension; in dimension one the open strata are oriented by it. -/
def Bord.IsDefect : {n : ℕ} → {M N : Closed.{0} n} → Bord M N → Prop
  | 0, _, _, W => W.strat.IsTopOriented
  | m + 1, _, _, W =>
    ∀ x ∈ W.strat.interior,
      W.strat.IsModelledAt (Stratification.toHalf '' localNeighbourhoods (m + 1)) x

/-- A morphism of stratified bordisms from `M` to `N`: a class of bordisms up to equivalence. This is
one set of morphisms of the category on the pages cited; its composition, identities and symmetric
monoidal structure are `OrientedStratified.stratifiedCategory` and
`OrientedStratified.stratifiedSymmetricCategory`.

See more: carqueville-meusburger-schaumann-3d-defect-tqft p.7
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.8
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.9
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.9
See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.8 -/
def Bord.Class {n : ℕ} (M N : Closed.{0} n) : Type 1 :=
  Quot (Bord.Equiv (M := M) (N := N))

/-- A morphism of stratified bordisms of dimension `n + 1` is a morphism of defect bordisms when
its two objects are objects of defect bordisms and a representative has an open neighbourhood of
each interior point isomorphic to a local neighbourhood; in dimension one the morphisms are those
with a representative whose open strata carry its orientation.

See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.9
See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.8
See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.6

Convention: equivalences do not compare the orientations of the manifolds, so one representative is asked to have the property; in dimension one top strata carry the orientation of the manifold, as on p.6 of the source. -/
def IsDefectMorphism {n : ℕ} {M N : Closed.{0} n} (f : Bord.Class M N) : Prop :=
  IsDefectObject M ∧ IsDefectObject N ∧ ∃ W : Bord M N, Quot.mk _ W = f ∧ W.IsDefect

end OrientedStratified

end

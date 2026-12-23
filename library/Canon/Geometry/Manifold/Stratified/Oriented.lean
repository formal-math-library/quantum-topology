/-
Oriented stratified manifolds, with and without boundary.
-/
import Canon.Geometry.Manifold.SignedAtlas.Operations

/-!
# Oriented stratified manifolds

A stratification of an oriented topological manifold `X` of dimension `n` is an increasing family
of subsets `F 0 ⊆ F 1 ⊆ …` with `F n = X`. The difference `F j \ F (j - 1)` (with `F (-1) = ∅`)
is a smooth oriented manifold of dimension `j`; its connected components are the `j`-strata. The
orientation of an `n`-stratum is a choice of its own.

An orientation and a smooth structure are recorded together as a maximal atlas of signed charts
(`SignedModel`). This way a `0`-stratum is a point with a sign and needs no separate treatment.

## Main definitions

* `OrientedStratified.Stratification C n X`: the filtration, the orientation of `X` and the
  oriented smooth structures of the differences, modelled on the full or on the half spaces.
* `OrientedStratified.Stratification.IsFrontierFinite`: the frontier and finiteness conditions for
  the filtration induced on a subspace.
* `OrientedStratified.Stratification.IsIsoAt`: near a point a map is an orientation-preserving
  diffeomorphism between strata.
* `OrientedStratified.Mfd n`: a stratified manifold of dimension `n` without boundary.
* `OrientedStratified.MfdWithBoundary n`: a stratified manifold with boundary of dimension `n`.
-/

open Set Filter Topology TopologicalSpace SignedModel

noncomputable section

universe u

namespace OrientedStratified

/-- The points of step `j` of the increasing family `F` that lie in no earlier step. -/
def stratumOf {X : Type*} (F : ℕ → Set X) (j : ℕ) : Set X :=
  {x | x ∈ F j ∧ ∀ i < j, x ∉ F i}

/-- The model sets of manifolds without boundary. -/
def fullSpace (j : ℕ) : Set (Fin j → ℝ) := univ

/-- A filtration of an oriented topological `n`-manifold, with or without boundary, by subspaces
whose successive differences are smooth manifolds of the dimension of their index, each component
of them with an orientation of its own. The manifold is Hausdorff and second countable and is
modelled on `C n`, where `C` is either the family of the full spaces `ℝ^j`, for manifolds without
boundary, or that of the half spaces, for manifolds with boundary. The frontier and finiteness
conditions are stated separately (`IsFrontierFinite`), since for a manifold with boundary they
are required of the interior and of the boundary; `Mfd` and `MfdWithBoundary` add them.

See more: standard textbooks

Convention: the notion is a manifold, with or without boundary, filtered by oriented smooth manifolds; nothing relates the closures or the number of the strata. -/
structure Stratification (C : ∀ j, Set (Fin j → ℝ)) (n : ℕ) (X : Type u) [TopologicalSpace X]
    where
  /-- The steps `F j` of the filtration; `F j = X` for `j ≥ n`. -/
  skeleton : ℕ → Set X
  monotone : Monotone skeleton
  skeleton_top : skeleton n = univ
  /-- The topological manifold structure of `X` with its orientation. -/
  orientation : MaximalAtlas (degreeGroupoid (C n)) X
  /-- The smooth structure of `F j \ F (j - 1)` with the orientation of each of its components. -/
  strataAtlas : ∀ j, MaximalAtlas (smoothGroupoid (C j)) (stratumOf skeleton j)
  [t2Space : T2Space X]
  [secondCountableTopology : SecondCountableTopology X]
  /-- The models are those of manifolds without boundary or those of manifolds with boundary. -/
  isModel : C = fullSpace ∨ C = halfSpace

/-- The points that a chart of the atlas sends to the interior of the model set. -/
def interiorPoints {j : ℕ} {C : Set (Fin j → ℝ)} {G : StructureGroupoid (SignedModel C)}
    {X : Type*} [TopologicalSpace X] (a : MaximalAtlas G X) : Set X :=
  {x | ∃ e ∈ a.charts, x ∈ e.source ∧ ((e x).2 : Fin j → ℝ) ∈ interior C}

namespace Stratification

variable {C : ∀ j, Set (Fin j → ℝ)} {n : ℕ} {X Y Z : Type u} [TopologicalSpace X]
  [TopologicalSpace Y] [TopologicalSpace Z]

/-- The difference `F j \ F (j - 1)`, the union of the `j`-strata. -/
abbrev stratum (S : Stratification C n X) (j : ℕ) : Set X := stratumOf S.skeleton j

/-- The interior of the manifold. -/
def interior (S : Stratification C n X) : Set X := interiorPoints S.orientation

/-- The strata of the filtration induced on `U`: the components of the differences inside `U`. -/
def strataIn (S : Stratification C n X) (U : Set X) : Set (Set X) :=
  {T | ∃ j, ∃ x ∈ S.stratum j ∩ U, T = connectedComponentIn (S.stratum j ∩ U) x}

/-- On `U`, a stratum meeting the closure of another lies in that closure, and there are only
finitely many strata. -/
def IsFrontierFinite (S : Stratification C n X) (U : Set X) : Prop :=
  (∀ A ∈ S.strataIn U, ∀ B ∈ S.strataIn U, (A ∩ closure B).Nonempty → A ⊆ closure B) ∧
    (S.strataIn U).Finite

/-- Near `x` the map `f` respects the filtrations and, on the stratum of `x`, is a diffeomorphism
onto an open piece of a stratum, preserving the orientations of the strata. -/
def IsIsoAt (S : Stratification C n X) (S' : Stratification C n Y) (f : X → Y) (x : X) : Prop :=
  (∀ᶠ y in 𝓝 x, ∀ j, f y ∈ S'.skeleton j ↔ y ∈ S.skeleton j) ∧
    ∀ j (hx : x ∈ S.stratum j), ∃ φ : S.stratum j → S'.stratum j,
      (∀ᶠ y in 𝓝 ⟨x, hx⟩, (φ y : Y) = f y) ∧
        (S.strataAtlas j).IsIsoAt (S'.strataAtlas j) φ ⟨x, hx⟩

/-- Near `x` the map `f` is an isomorphism of stratified manifolds that also preserves the
orientation of the manifold. -/
def IsOrientedIsoAt (S : Stratification C n X) (S' : Stratification C n Y) (f : X → Y) (x : X) :
    Prop :=
  S.orientation.IsIsoAt S'.orientation f x ∧ S.IsIsoAt S' f x

end Stratification

/-- A stratified manifold without boundary of dimension `n`: an oriented topological manifold
with a filtration by subspaces, not required to be closed, whose successive differences are
smooth manifolds of the dimension of their index with every component oriented by choice, for
the top dimension independently of the manifold; strata meeting the closure of a stratum lie in
that closure, and there are finitely many strata.

See more: carqueville-meusburger-schaumann-3d-defect-tqft p.7

Convention: manifolds are Hausdorff and second countable; smooth structures and orientations are maximal atlases of signed charts, so that a 0-stratum carries a sign and the sign of a chart times the sign of a Jacobian is kept by changes of coordinates. -/
structure Mfd (n : ℕ) where
  /-- The set of points. -/
  carrier : Type u
  [topologicalSpace : TopologicalSpace carrier]
  [t2Space : T2Space carrier]
  [secondCountableTopology : SecondCountableTopology carrier]
  /-- The filtration and the orientations. -/
  strat : Stratification fullSpace n carrier
  isFrontierFinite : strat.IsFrontierFinite univ

instance {n : ℕ} (M : Mfd.{u} n) : TopologicalSpace M.carrier := M.topologicalSpace

instance {n : ℕ} (M : Mfd.{u} n) : T2Space M.carrier := M.t2Space

instance {n : ℕ} (M : Mfd.{u} n) : SecondCountableTopology M.carrier := M.secondCountableTopology

/-- A stratified manifold with boundary of dimension `n`: an oriented topological manifold with
boundary and a filtration such that the interior with the induced filtration is a stratified
manifold, every difference of steps is a smooth manifold with boundary that is neat (its boundary
is its trace on the boundary of the manifold, and each component reaches the interior) with
oriented components, and the boundary with the induced filtration has the frontier and
finiteness properties. Its strata are then the boundaries of the strata, one dimension lower.

See more: carqueville-meusburger-schaumann-3d-defect-tqft p.8
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.9

Convention: the boundary strata are the boundaries of the strata and get their orientations as such, with the outward vector last in a frame; boundary charts have a non-negative last coordinate. -/
structure MfdWithBoundary (n : ℕ) where
  /-- The set of points. -/
  carrier : Type u
  [topologicalSpace : TopologicalSpace carrier]
  [t2Space : T2Space carrier]
  [secondCountableTopology : SecondCountableTopology carrier]
  /-- The filtration and the orientations. -/
  strat : Stratification halfSpace n carrier
  interior_isFrontierFinite : strat.IsFrontierFinite strat.interior
  neat : ∀ j (x : strat.stratum j),
    x ∈ interiorPoints (strat.strataAtlas j) ↔ (x : carrier) ∈ strat.interior
  meets_interior : ∀ T ∈ strat.strataIn univ, (T ∩ strat.interior).Nonempty
  boundary_isFrontierFinite : strat.IsFrontierFinite (strat.interior)ᶜ

instance {n : ℕ} (M : MfdWithBoundary.{u} n) : TopologicalSpace M.carrier := M.topologicalSpace

instance {n : ℕ} (M : MfdWithBoundary.{u} n) : T2Space M.carrier := M.t2Space

instance {n : ℕ} (M : MfdWithBoundary.{u} n) : SecondCountableTopology M.carrier :=
  M.secondCountableTopology

end OrientedStratified

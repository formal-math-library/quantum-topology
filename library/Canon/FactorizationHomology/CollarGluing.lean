/-
Collar-gluings of manifolds: maps to the interval `[-1, 1]` that are bundles over its interior.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.FiberBundle.Trivialization

/-!
# Collar-gluings

A collar-gluing presents a manifold `M` as the union of two open pieces that overlap in a
collar, a product of a manifold of one dimension less with an open interval.  Following Ayala
and Francis, the presentation is recorded by a single real function `f` on `M`: the pieces are
`f ⁻¹' [-1, 1)` and `f ⁻¹' (-1, 1]`, and the collar is `f ⁻¹' (-1, 1)`.

## Main definition

* `FactorizationHomology.IsCollarGluing n f`: the continuous function `f : M → ℝ` is a
  collar-gluing of the `n`-manifold `M`.

Its ingredient carries its name:

* `FactorizationHomology.IsCollarGluing.IsManifold d X`: the space `X` is a topological
  manifold of dimension `d`.
-/

namespace FactorizationHomology

/-- The space `X` is a topological manifold of dimension `d`, without boundary: it is a
Hausdorff space with a countable basis of its topology, and it has an atlas of charts with
values in the Euclidean space `ℝ^d`, so that every point of `X` has an open neighbourhood
homeomorphic to an open subset of `ℝ^d`. -/
def IsCollarGluing.IsManifold (d : ℕ) (X : Type*) [TopologicalSpace X] : Prop :=
  T2Space X ∧ SecondCountableTopology X ∧ Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin d)) X)

/-- The continuous real function `f` on the space `M` is a *collar-gluing* of `M`, a manifold
of dimension `n`:

* `M` is a topological manifold of dimension `n`;
* `f` takes its values in the closed interval `[-1, 1]`;
* the restriction `f ⁻¹' (-1, 1) → (-1, 1)` of `f` over the open interval is a bundle of
  manifolds of dimension `n - 1`: the level set `f ⁻¹' {0}` is a topological manifold of
  dimension `n - 1`, and every point of `(-1, 1)` lies in the base set of a local
  trivialisation of the restricted map whose fibre is this level set.

The two pieces that are glued are `f ⁻¹' [-1, 1)` and `f ⁻¹' (-1, 1]`; they overlap in the
collar `f ⁻¹' (-1, 1)`.

See more: ayala-francis-factorization-homology p.18
Convention: the case without tangential structure, B = BTop(n), in which a B-framing is no datum; a manifold is Hausdorff, second countable and locally Euclidean, and a finite good cover is not asked of it; the fibre of the bundle is the level set over 0 (the base is connected, so every fibre is homeomorphic to it); the dimension n - 1 is truncated at 0, and for n = 0 the manifold is discrete and its collar is empty. -/
def IsCollarGluing (n : ℕ) {M : Type*} [TopologicalSpace M] (f : C(M, ℝ)) : Prop :=
  IsCollarGluing.IsManifold n M ∧
  (∀ x, f x ∈ Set.Icc (-1 : ℝ) 1) ∧
  IsCollarGluing.IsManifold (n - 1) (f ⁻¹' {(0 : ℝ)}) ∧
  ∀ t : Set.Ioo (-1 : ℝ) 1,
    ∃ e : Bundle.Trivialization (f ⁻¹' {(0 : ℝ)}) ((Set.Ioo (-1 : ℝ) 1).restrictPreimage f),
      t ∈ e.baseSet

end FactorizationHomology

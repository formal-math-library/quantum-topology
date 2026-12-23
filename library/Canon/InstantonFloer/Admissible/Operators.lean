/-
The operators μ(surface) and μ(point) on the instanton homology of an admissible bundle.
-/
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Canon.InstantonFloer.Admissible.Complex
import Canon.InstantonFloer.Admissible.FibreSurface
import Canon.InstantonFloer.Admissible.UniversalClass

/-!
# The operators `μ`

A form of degree `k` on the moduli space of parametrised trajectories of index `k` is integrated
through a countable family of parametrisations which covers the moduli space once, with the signs of
the coherent orientations; the integral does not depend on the family.  A class of degree `k` on the
irreducible connections gives an operator on the chains: its entries are the integrals of the class,
pulled back to the moduli spaces by restriction to the time `0`.

## Main definitions

* `InstantonFloer.Admissible.IsSignedIntegral`: integrals through parametrised pieces.
* `InstantonFloer.Admissible.operatorOfEntries`: operators with given entries.
* `InstantonFloer.Admissible.TrajectoryForm A k`: the `k`-forms on spaces of trajectories.
* `InstantonFloer.Admissible.OrientationData.IsParametrisation`: a parametrised piece of a moduli
  space.
* `InstantonFloer.Admissible.OrientationData.IsModuliIntegral`: the integral over a moduli space.
* `InstantonFloer.Admissible.OrientationData.mu`: the operator `μ(R)` on homology.
* `InstantonFloer.Admissible.OrientationData.muPoint`: the operator `μ(point)` on homology.
-/

open scoped Manifold ContDiff
open Set Module MeasureTheory
open InstantonWeb

noncomputable section

namespace InstantonFloer.Admissible

/-- The number `r` is the integral over the set `T` of the form `Ω`, computed in a countable family
of parametrised pieces: `P V φ v σ` says that `φ` on the open set `V` is a piece of `T`, and that
`v s` is a basis of sign `σ s` of the tangent space at `φ s`.  Each point of `T` is the image of
exactly one point of the measurable sets `K n`, the form is evaluated on the basis and multiplied by
its sign, and the sum of the integrals converges absolutely. -/
def IsSignedIntegral {X Y : Type*} {k : ℕ} (T : Set X)
    (P : Set (EuclideanSpace ℝ (Fin k)) → (EuclideanSpace ℝ (Fin k) → X) →
      (EuclideanSpace ℝ (Fin k) → Fin k → Y) → (EuclideanSpace ℝ (Fin k) → ℤ) → Prop)
    (Ω : X → (Fin k → Y) → ℝ) (r : ℝ) : Prop :=
  ∃ (V K : ℕ → Set (EuclideanSpace ℝ (Fin k))) (φ : ℕ → EuclideanSpace ℝ (Fin k) → X)
    (v : ℕ → EuclideanSpace ℝ (Fin k) → Fin k → Y) (σ : ℕ → EuclideanSpace ℝ (Fin k) → ℤ),
    let f n s := σ n s * Ω (φ n s) (v n s)
    (∀ n, P (V n) (φ n) (v n) (σ n) ∧ K n ⊆ V n ∧ MeasurableSet (K n)) ∧
      (∀ B ∈ T, ∃! p : ℕ × EuclideanSpace ℝ (Fin k), p.2 ∈ K p.1 ∧ φ p.1 p.2 = B) ∧
      (∀ n, IntegrableOn (f n) (K n)) ∧ Summable (fun n => ∫ s in K n, |f n s|) ∧
      r = ∑' n, ∫ s in K n, f n s

open Classical in
/-- The operator on combinations of generators whose entry from `x` to `y` is the number `r` with
`E x y r`, and `0` if there is none. In the operators of surfaces and of points there is exactly one
such number: `InstantonFloer.Admissible.OrientationData.exists_integrals_mu` and
`InstantonFloer.Admissible.OrientationData.exists_integrals_muPoint`. -/
def operatorOfEntries {G : Type*} (E : G → G → ℝ → Prop) : (G →₀ ℂ) →ₗ[ℂ] (G →₀ ℂ) :=
  operatorOfMatrix fun x y => if h : ∃ r, E x y r then (h.choose : ℂ) else 0

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The `k`-forms on spaces of trajectories: at each path of connections an alternating `k`-linear
form on the tangent vectors, which are paths of pairs of a section and a one-form. -/
abbrev TrajectoryForm (A : BifoldAtlas 3 I M (∅ : Set M)) (k : ℕ) : Type _ :=
  (ℝ → FrameOneForm A) → FramePairPath A [⋀^Fin k]→ₗ[ℝ] ℝ

variable [IsManifold I ∞ M] {o : Manifold.Orientation I M} {w : Set M} {a : FloerData o w}

namespace OrientationData

variable (d : OrientationData a)

/-- The map `φ` on the open set `V` parametrises a piece of the moduli space of trajectories of
index `k` from `x` to `y`: it is injective and smooth, and at each point its partial derivatives,
moved to tangent vectors by infinitesimal gauge transformations, are a basis `v` of the tangent
space, of sign `σ`. -/
def IsParametrisation (x y : a.CriticalClass) {k : ℕ} (V : Set (EuclideanSpace ℝ (Fin k)))
    (φ : EuclideanSpace ℝ (Fin k) → ℝ → FrameOneForm a.atlas)
    (v : EuclideanSpace ℝ (Fin k) → Fin k → FramePairPath a.atlas)
    (σ : EuclideanSpace ℝ (Fin k) → ℤ) : Prop :=
  IsOpen V ∧ InjOn φ V ∧ (∀ i μ, ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin k) × ℝ × Coord 3 =>
      φ q.1 q.2.1 i q.2.2 μ) (V ×ˢ univ ×ˢ a.atlas.domain i)) ∧
    ∀ s ∈ V, φ s ∈ d.trajectories x y k ∧ d.IsFrameSign x y (φ s) (v s) (σ s) ∧
      ∀ j, ∃ ξ : ℝ → FrameZeroForm a.atlas, (∀ t, (d.rep x).bundle.IsZeroForm (ξ t)) ∧
        (∀ i, ContDiffOn ℝ ∞ (fun q : ℝ × Coord 3 => ξ q.1 i q.2) (univ ×ˢ a.atlas.domain i)) ∧
        ∀ t i, ∀ r ∈ a.atlas.domain i, (v s j t).1 i r = deriv (fun t' => ξ t' i r) t ∧
          ∀ μ, (v s j t).2 i r μ = covDeriv (φ s t) (ξ t) i r μ +
            fderiv ℝ (fun s' => φ s' t i r μ) s (EuclideanSpace.single j 1)

/-- The number `r` is the integral of the `k`-form `Ω` over the moduli space of trajectories of
index `k` from `x` to `y`. For `k` from 1 to 4 the moduli space is an oriented manifold of dimension
`k`, and this is the integral over the manifold:
`InstantonFloer.Admissible.OrientationData.exists_moduliManifold`. A form has at most one integral
(`FurtherProofs.InstantonKnot.Official.eq_of_isModuliIntegral`).

See more: standard textbooks
Convention: the integral is through parametrisations, on tangent vectors that satisfy the linearised equation and its gauge condition; the orientation is that of the coherent orientations, so there is no integral where these are not defined. -/
def IsModuliIntegral (x y : a.CriticalClass) {k : ℕ} (Ω : TrajectoryForm a.atlas k) (r : ℝ) :
    Prop :=
  IsSignedIntegral (d.trajectories x y k) (d.IsParametrisation x y) (fun B v => Ω B v) r

/-- The number `r` is the integral over the moduli space, mapped to connections by restriction to
the time `0`, of the class on the irreducible connections with the values `V`: that of some form
which takes these values, where the trajectory `B` goes to `B 0` and the tangent vector `v` to the
one-form in `v 0`. -/
def IsClassIntegral (x y : a.CriticalClass) {k : ℕ}
    (V : FrameOneForm a.atlas → (Fin k → FrameOneForm a.atlas) → ℝ → Prop) (r : ℝ) : Prop :=
  ∃ Ω : TrajectoryForm a.atlas k, (∀ B v f, V (B 0) (fun l => (v l 0).2) f → Ω B v = f) ∧
    d.IsModuliIntegral x y Ω r

/-- The operator on the chains of a class of degree `k` with the values `V x` on the bundle of the
generator `x`: the entry from `x` to `y` is the integral of the class over the moduli space, and `0`
where there is none. -/
def capOperator {k : ℕ}
    (V : a.CriticalClass → FrameOneForm a.atlas → (Fin k → FrameOneForm a.atlas) → ℝ → Prop) :
    (a.CriticalClass →₀ ℂ) →ₗ[ℂ] (a.CriticalClass →₀ ℂ) :=
  operatorOfEntries fun x y => d.IsClassIntegral x y (V x)

variable [T2Space M] [CompactSpace M]

/-- The operator `μ(R)` on `I_*(M)_w` of the closed oriented surface `R` in `M`: the cap product
with the class `μ(R) = -(1/4) p₁ / [R]` of degree two on the irreducible connections. For closed `M`
the integrals exist, and their matrix gives the operator:
`InstantonFloer.Admissible.OrientationData.exists_integrals_mu`. Every closed oriented surface in
`M` is a regular fibre of a map to the circle, the form in which `R` is given, and its operator does
not depend on the map: `InstantonFloer.Admissible.OrientationData.existsUnique_mu`.

See more: kronheimer-mrowka-knots-sutures-excision p.39 ; kronheimer-mrowka-knots-sutures-excision p.40 ; standard
Convention: on `I_*(M)_w` alone, of degree `-2`; the surface is a regular fibre of a map to the circle, as every closed oriented one in `M` is, and its class a Chern-Weil form; `0` replaces missing integrals, infinite columns and operators that do not keep cycles and boundaries: never for closed connected `M`. -/
def mu (R : FibreSurface I M) : d.homology →ₗ[ℂ] d.homology :=
  d.inducedMap (d.capOperator fun x => IsSurfaceClassValue a.metric (d.rep x).bundle o R)

/-- The operator `μ(y)` on `I_*(M)_w` of a point `y` of the connected manifold `M`: the cap product
with the class `μ(y) = -(1/4) p₁ / [y]` of degree four on the irreducible connections. For closed
`M` the integrals exist, and their matrix gives the operator:
`InstantonFloer.Admissible.OrientationData.exists_integrals_muPoint`. It commutes with the operators
of all surfaces (`InstantonFloer.Admissible.OrientationData.commute_muPoint`).

See more: kronheimer-mrowka-knots-sutures-excision p.39 ; kronheimer-mrowka-knots-sutures-excision p.40 ; standard
Convention: `M` is connected, as in the source, so all points have one class; its Chern-Weil form is averaged over the volume; degree `-4`, the same as `4` modulo `8`; `0` replaces missing integrals, infinite columns and operators that do not keep cycles and boundaries, none of which occur. -/
def muPoint : d.homology →ₗ[ℂ] d.homology :=
  d.inducedMap (d.capOperator fun x => IsPointClassValue a.metric (d.rep x).bundle o)

end OrientationData

end InstantonFloer.Admissible

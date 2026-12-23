/-
Configuration space integrals of trivalent graphs in three-manifolds.
-/
import Canon.Jacobi.Diagram
import Canon.Jacobi.KnotIntegral
import Canon.Manifold.ChartFrame
import Canon.Manifold.Propagator
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Configuration space integrals of trivalent graphs

Let `M` be a closed oriented three-manifold, `η` a propagator on it — a closed two-form on the
pairs of distinct points off a point at infinity, with `ι*η = -η` for the exchange `ι` and the
boundary values of `Manifold.IsPropagator` for a framing standard at infinity — and `D` a
trivalent graph without loops, with named vertices and a cyclic order of the half-edges at each
vertex.  The integral of `D` is

`I(D; η) = ∫_{C_V(M)} ∧_e p_e*η`

over the configurations of distinct points of `M`, one for each vertex.  The orientation is that
of Kuperberg and Thurston: give one of the three coordinates of each point to each half-edge at
its vertex, in the cyclic order, and list the half-edges edge by edge, each tail before its head.
So the wedge product is evaluated on the positive frames of the factors, the vector `(v, i)` in
the place of the half-edge `(v, i)`.  As `η` is antisymmetric the result does not depend on the
choice of tails.

## Main definitions

* `Jacobi.Diagram.slotPair`: the pairing of the slots `(v, i)` of a graph without legs.
* `Jacobi.Diagram.tailSlots`: one half of every edge.
* `Jacobi.Diagram.edgeWedge`: the value of a wedge product of one form for each edge.
* `Jacobi.Diagram.configurationDensity`: the value of `∧_e p_e*η` on frames of the factors.
* `Jacobi.Diagram.IsIntegralOverConfigurations`: the integral of a form of top degree.
* `Jacobi.Diagram.IsConfigurationIntegral`: the number `I(D; η)`.
-/

open MeasureTheory Module
open scoped Manifold ContDiff

noncomputable section

namespace Jacobi.Diagram

variable {V : Type*} {m : ℕ}

/-- The pairing of the slots of a graph without legs. -/
def slotPair (D : Diagram V Empty) : Equiv.Perm (V × Fin 3) :=
  ((Equiv.sumEmpty (V × Fin 3) Empty).symm.trans D.pair).trans (Equiv.sumEmpty (V × Fin 3) Empty)

/-- The chosen tails: of the two slots of an edge, the one that comes first in the order by
vertex and then slot. -/
def tailSlots (D : Diagram (Fin m) Empty) : Finset (Fin m × Fin 3) :=
  Finset.univ.filter fun h => toLex h < toLex (D.slotPair h)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The value at the configuration `x` of the wedge product over the edges of the pull-backs of
the forms `η h`, one for each edge with tail `h`, on the tangent vectors `w` of the space of
configurations taken edge by edge: if `h₁, h₂, …` are the tails and `h₁', h₂', …` their partners,
on the list `w h₁, w h₁', w h₂, w h₂', …`.  It is the sum over the permutations `σ` of the
half-edges, with their signs, of the products over the edges of `η h (w (σ h), w (σ h'))`, divided
by `2` to the number of edges; the term of the identity pairs the two half-edges of each edge. -/
def edgeWedge (D : Diagram (Fin m) Empty)
    (η : Fin m × Fin 3 → (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ)
    (x : Fin m → M) (w : Fin m × Fin 3 → Fin m → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ((2 : ℝ) ^ D.tailSlots.card)⁻¹ * ∑ σ : Equiv.Perm (Fin m × Fin 3),
    ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ h ∈ D.tailSlots,
      η h (x h.1, x (D.slotPair h).1)
        ![(w (σ h) h.1, w (σ h) (D.slotPair h).1),
          (w (σ (D.slotPair h)) h.1, w (σ (D.slotPair h)) (D.slotPair h).1)]

/-- The component in the factor of the vertex `t` of the frame vector `a`, which is a vector in
the factor of the vertex `a.1`. -/
def slotVector (t : Fin m) (u : Fin m × Fin 3 → EuclideanSpace ℝ (Fin 3)) (a : Fin m × Fin 3) :
    EuclideanSpace ℝ (Fin 3) :=
  if a.1 = t then u a else 0

/-- The value at the configuration `x` of the wedge product over the edges of the pull-backs of
`η` on the frame `u`, the vector `u (v, i)` being tangent to the factor of `v`. -/
def configurationDensity (D : Diagram (Fin m) Empty)
    (η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ)
    (x : Fin m → M) (u : Fin m × Fin 3 → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  D.edgeWedge (fun _ => η) x fun a t => slotVector t u a

/-- The frame of coordinate vectors of the charts at `c` at the configuration `x`. -/
def configurationChartFrame (c x : Fin m → M) (a : Fin m × Fin 3) : EuclideanSpace ℝ (Fin 3) :=
  tangentCoordChange (𝓡 3) (c a.1) (x a.1) (x a.1) (EuclideanSpace.single a.2 1)

/-- The product over the factors of the signs of the coordinate frames for the orientation. -/
def configurationSign (o : Manifold.Orientation (𝓡 3) M) (c x : Fin m → M) : ℝ :=
  ∏ v, Manifold.frameSign (o.toFun (x v))
    fun i => configurationChartFrame c x (v, Fin.cast finrank_euclideanSpace_fin i)

/-- The integrand in the charts at `c`, weighted by the functions `ρ`, at the coordinates `y` of
a configuration, of the form of top degree on configurations whose values on frames of the
factors are given by `F`. -/
def weightedIntegrand (o : Manifold.Orientation (𝓡 3) M)
    (F : (Fin m → M) → (Fin m × Fin 3 → EuclideanSpace ℝ (Fin 3)) → ℝ)
    (ρ : M → M → ℝ) (c : Fin m → M) (y : Fin m → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (∏ v, ρ (c v) ((extChartAt (𝓡 3) (c v)).symm (y v))) *
    configurationSign o c (fun v => (extChartAt (𝓡 3) (c v)).symm (y v)) *
      F (fun v => (extChartAt (𝓡 3) (c v)).symm (y v))
        (configurationChartFrame c fun v => (extChartAt (𝓡 3) (c v)).symm (y v))

/-- The integrand of `I(D; η)` in the charts at `c`, weighted by the functions `ρ`, at the
coordinates `y` of a configuration. -/
def configurationIntegrand (o : Manifold.Orientation (𝓡 3) M) (D : Diagram (Fin m) Empty)
    (η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ)
    (ρ : M → M → ℝ) (c : Fin m → M) (y : Fin m → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  weightedIntegrand o (D.configurationDensity η) ρ c y

/-- The coordinates, in the charts at `c`, of the configurations of distinct points. -/
def configurationChartDomain (c : Fin m → M) : Set (Fin m → EuclideanSpace ℝ (Fin 3)) :=
  {y | (∀ v, y v ∈ (extChartAt (𝓡 3) (c v)).target) ∧
    Function.Injective fun v => (extChartAt (𝓡 3) (c v)).symm (y v)}

/-- The number `r` is the integral over the configurations of `m` distinct points of the form of
top degree `F`: for every smooth partition of unity subordinate to the charts the integrals over
the products of charts converge absolutely and add up to `r`. -/
def IsIntegralOverConfigurations [T2Space M] [CompactSpace M] (o : Manifold.Orientation (𝓡 3) M)
    (F : (Fin m → M) → (Fin m × Fin 3 → EuclideanSpace ℝ (Fin 3)) → ℝ) (r : ℝ) : Prop :=
  ∀ ρ : SmoothPartitionOfUnity M (𝓡 3) M Set.univ,
    ρ.IsSubordinate (fun c => (chartAt (EuclideanSpace ℝ (Fin 3)) c).source) →
      (∀ c : Fin m → M, IntegrableOn (weightedIntegrand o F (fun a b => ρ a b) c)
        (configurationChartDomain c)) ∧
      ∑ᶠ c : Fin m → M, ∫ y in configurationChartDomain c,
        weightedIntegrand o F (fun a b => ρ a b) c y = r

/-- The number `r` is the configuration space integral `I(D; η) = ∫ ∧_e p_e*η` of the trivalent
graph `D`, with vertex set `Fin m` and no loop, for a propagator `η` of the closed oriented
three-manifold `(M, o)`, over configurations of `m` distinct points of `M`:

* `η` is a propagator (`Manifold.IsPropagator`) for some point at infinity `e 0` and some framing
  of its complement standard there;
* no edge joins a vertex to itself, so the form is only read at distinct points;
* for every smooth partition of unity subordinate to the charts, the integrals over products of
  charts, weighted by the products of its functions, converge absolutely and add up to `r`.

The space is oriented by the vertex orientations and the edges as by Kuperberg and Thurston, so
the product of `r` with the class of `D` is independent of the labellings.  The tail of an edge
is its slot that comes first by vertex and slot.  The entry leaves orientation and edge
directions open.

See more: ohtsuki-problems-invariants p.60
See more: standard textbooks
See more: ohtsuki-problems-invariants p.58
Convention: oriented as in p.58 note 14 (one coordinate to each half-edge by the cyclic orders, listed edge by edge), not by the product (theta: -1); ω is any propagator for some point at infinity and framing; a graph with a loop has no integral; absolutely convergent; the first slot is the tail. -/
def IsConfigurationIntegral [T2Space M] [CompactSpace M] (o : Manifold.Orientation (𝓡 3) M)
    (D : Diagram (Fin m) Empty)
    (η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ) (r : ℝ) : Prop :=
  (∃ e s τ, Manifold.IsPropagator o e s τ η) ∧ D.IsLoopFree ∧
    IsIntegralOverConfigurations o (D.configurationDensity η) r

end Jacobi.Diagram

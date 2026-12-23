/-
Zero surgery of a branched cover along the lift of the branch knot.
-/
import Canon.AlgebraicTopology.SingularChain
import Canon.Knot.Basic
import Canon.Knot.SmoothCyclicBranchedCover
import Canon.Manifold.Orientation.Euclidean
import Canon.Manifold.Orientation.Sphere
import Canon.AlgebraicTopology.SingularChainComplex
import Canon.AlgebraicTopology.SingularCohomology.Kronecker
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Zero surgery along the lift of a knot

For the cyclic cover `p : M → S³` branched along a knot `K`, the lift of `K` is the preimage of
`K`, one circle, and has a tube whose longitude bounds away from it.  Regluing the tube with
meridian and longitude exchanged gives the closed manifold `N`; it contains the complement of
the lift, hence the meridian of the lift.

## Main definitions

* `Knot.IsZeroSurgeryOfLift K o p oN`: `p` is a cyclic branched cover along `K` and `(N, oN)` is
  this surgery.
* `Knot.IsLiftMeridian K o p oN f μ`: `μ` is the class of the meridian of the lift in this
  surgery, seen there through the inclusion `f` of the complement of the lift.
-/

open scoped Manifold ContDiff Topology
open CategoryTheory Simplicial Opposite AlgebraicTopology Metric Set

noncomputable section

namespace Knot

namespace IsZeroSurgeryOfLift

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The singular `1`-simplex that runs once counterclockwise along a loop, from its value
at `1`. -/
def circleSimplex (γ : C(Circle, X)) : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌ :=
  TopCat.toSSetObj₁Equiv.symm
    (TopCat.ofHom ⟨fun t : TopCat.I => γ (Circle.exp (2 * Real.pi * t.down)), by fun_prop⟩)

/-- The image of an integral singular chain under a continuous map. -/
def chainImage (f : C(X, Y)) {k : ℕ} (c : singularChain X k) : singularChain Y k :=
  Finsupp.mapDomain ((TopCat.toSSet.map (TopCat.ofHom f)).app (op ⦋k⦌)) c

/-- The class in `H₁(X; ℤ)` of an integral singular `1`-chain that is a cycle. -/
def chainClass (c : singularChain X 1) :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of X) :=
  cycleClass ℤ (singularChainComplexB ℤ X) 1 ((singularChainLinearEquivFinsupp ℤ X 1).symm c)

variable {M N : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- The chart `ν` is a 0-framed tube around the preimage of `K` in `M`: its core lifts the
parametrisation of `K` and is all of the preimage inside the tube, core direction and disc give
the orientation of `M`, and a longitude bounds in the complement of the core. -/
def IsZeroFramedTube (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (o : Manifold.Orientation (𝓡 3) M) (p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (ν : PartialDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) (Circle × ℂ) M ∞) : Prop :=
  ν.source = univ ×ˢ ball (0 : ℂ) 1 ∧
    (∀ s : ℝ, p (ν (Circle.exp s, 0)) = K 0 s) ∧
    (∀ s : ℝ, (Manifold.Orientation.euclidean 3).PreservesAt o
      (fun y : EuclideanSpace ℝ (Fin 3) => ν (Circle.exp (y 0), (y 1 : ℂ) + y 2 * Complex.I))
      (EuclideanSpace.single (0 : Fin 3) s)) ∧
    (∀ q ∈ ν.source, q.2 ≠ 0 → p (ν q) ∉ K.carrier) ∧
    ∃ (γ : C(Circle, ↥((p ⁻¹' K.carrier)ᶜ))) (c : singularChain ↥((p ⁻¹' K.carrier)ᶜ) 2),
      (∀ u, (γ u : M) = ν (u, (2 : ℂ)⁻¹)) ∧
        singularChainBoundary _ 2 c = Finsupp.single (circleSimplex γ) 1

/-- The oriented manifold `(N, oN)` is the 0-framed surgery of `M` along the core of the tube
`ν`: `ψ` identifies the complement of the core with that of a circle in `N`, preserving
orientation, and near that circle `(u, s v)` in the tube goes to `(s u, v)` in a new solid
torus, for `|u| = |v| = 1` and `0 < s < 1`. -/
def IsZeroSurgery (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (o : Manifold.Orientation (𝓡 3) M) (p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (ν : PartialDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) (Circle × ℂ) M ∞)
    (oN : Manifold.Orientation (𝓡 3) N) (ψ : PartialDiffeomorph (𝓡 3) (𝓡 3) M N ∞) : Prop :=
  T2Space N ∧ CompactSpace N ∧ ψ.source = (p ⁻¹' K.carrier)ᶜ ∧
    ∃ ν' : PartialDiffeomorph ((𝓘(ℝ, ℂ)).prod (𝓡 1)) (𝓡 3) (ℂ × Circle) N ∞,
      ν'.source = ball (0 : ℂ) 1 ×ˢ univ ∧ ψ.target = (ν' '' ({0} ×ˢ univ))ᶜ ∧
        (∀ x ∈ ψ.source, o.PreservesAt oN ψ x) ∧
        ∀ (u v : Circle) (s : ℝ), s ∈ Ioo (0 : ℝ) 1 →
          ψ (ν (u, s • (v : ℂ))) = ν' (s • (u : ℂ), v)

end IsZeroSurgeryOfLift

open IsZeroSurgeryOfLift

/-- For the cyclic cover `p : M → S³` branched along the knot `K`, the oriented 3-manifold
`(N, oN)` is the **0-surgery of `M` along the lift of `K`**, the circle over `K`: that circle,
oriented as `K`, has a tube with a longitude that bounds in its complement, and `N` is got by
regluing it so that this longitude bounds a disc.

See more: livingston-survey-knot-concordance p.9
Convention: the source's `M_q` is the argument `p`, a cyclic branched cover of the sphere along `K` of some positive degree `q`, which `p` determines (`degree_unique`), the source taking a prime power, and `o` its lifted orientation, which core and disc of the tube give; `oN` extends the orientation of the complement of the lift. -/
def IsZeroSurgeryOfLift {M N : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (o : Manifold.Orientation (𝓡 3) M) (p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (oN : Manifold.Orientation (𝓡 3) N) : Prop :=
  (∃ q, 0 < q ∧ IsSmoothCyclicBranchedCover q K o p) ∧
    ∃ (ν : PartialDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) (Circle × ℂ) M ∞)
      (ψ : PartialDiffeomorph (𝓡 3) (𝓡 3) M N ∞),
      IsZeroFramedTube K o p ν ∧ IsZeroSurgery K o p ν oN ψ

/-- In the 0-surgery `(N, oN)` of `M` along the lift of `K` the class `μ ∈ H₁(N; ℤ)` is the
**meridian of the lift**: the class of the circle that links the lift positively once, which lies
in the complement of the lift and so in `N`, through the inclusion `f` that the surgery gives.

See more: livingston-survey-knot-concordance p.9
Convention: the inclusion `f` of the complement of the lift is named, as it is through it that the characters of `M` and the meridian are read in the surgery; the positive side is that of `o`. -/
def IsLiftMeridian {M N : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (o : Manifold.Orientation (𝓡 3) M) (p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (oN : Manifold.Orientation (𝓡 3) N) (f : C(↥((p ⁻¹' K.carrier)ᶜ), N))
    (μ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of N)) : Prop :=
  (∃ q, 0 < q ∧ IsSmoothCyclicBranchedCover q K o p) ∧
    ∃ (ν : PartialDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) (Circle × ℂ) M ∞)
      (ψ : PartialDiffeomorph (𝓡 3) (𝓡 3) M N ∞) (γ : C(Circle, ↥((p ⁻¹' K.carrier)ᶜ))),
      IsZeroFramedTube K o p ν ∧ IsZeroSurgery K o p ν oN ψ ∧ (∀ x, f x = ψ x) ∧
        (∀ v, (γ v : M) = ν (1, (2 : ℂ)⁻¹ * v)) ∧
        μ = chainClass (chainImage f (Finsupp.single (circleSimplex γ) 1))

end Knot

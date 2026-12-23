/-
Whitney disks between two subsets of a topological space, and their homotopy classes.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Homotopy.Basic

/-!
# Whitney disks

Let `Tα` and `Tβ` be subsets of a topological space `X`, and let `x` and `y` be points of `X`; in
Heegaard Floer homology `X` is a symmetric product of a surface, `Tα` and `Tβ` are the two tori
of a Heegaard diagram and `x`, `y` are points of `Tα ∩ Tβ`.  A Whitney disk from `x` to `y` is a
continuous map of the closed unit disk of the complex plane into `X` that sends `-i` to `x`, `i`
to `y`, the boundary arc of non-negative real part into `Tα` and the boundary arc of
non-positive real part into `Tβ`.  Two Whitney disks from `x` to `y` lie in the same class when
they are homotopic through Whitney disks from `x` to `y`.

## Main definitions

* `HeegaardFloer.IsWhitneyDisk Tα Tβ x y u`: the map `u` is a Whitney disk from `x` to `y`.
* `HeegaardFloer.WhitneyClass Tα Tβ x y`: the set `π₂(x, y)` of homotopy classes of Whitney
  disks from `x` to `y`.
-/

namespace HeegaardFloer

variable {X : Type*} [TopologicalSpace X]

/-- The continuous map `u` of the closed unit disk of the complex plane into `X` is a *Whitney
disk from `x` to `y`* for the pair of subsets `Tα`, `Tβ`: it sends `-i` to `x` and `i` to `y`,
every point of the unit circle with non-negative real part into `Tα`, and every point of the unit
circle with non-positive real part into `Tβ`.

See more: ozsvath-szabo-holomorphic-disks p.11 ; ozsvath-szabo-holomorphic-disks p.12
Convention: `X` is any topological space and `Tα`, `Tβ` any subsets (the sources take a symmetric product of a surface and the two tori of a Heegaard diagram); `Tα` is carried by the arc of non-negative real part, as in Ozsváth–Szabó. -/
def IsWhitneyDisk (Tα Tβ : Set X) (x y : X) (u : C(Metric.closedBall (0 : ℂ) 1, X)) : Prop :=
  (∀ z : Metric.closedBall (0 : ℂ) 1, (z : ℂ) = -Complex.I → u z = x) ∧
    (∀ z : Metric.closedBall (0 : ℂ) 1, (z : ℂ) = Complex.I → u z = y) ∧
    (∀ z : Metric.closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → 0 ≤ (z : ℂ).re → u z ∈ Tα) ∧
    ∀ z : Metric.closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → (z : ℂ).re ≤ 0 → u z ∈ Tβ

/-- The set `π₂(x, y)` of *homotopy classes of Whitney disks* from `x` to `y` for the pair of
subsets `Tα`, `Tβ`: the quotient of the set of Whitney disks from `x` to `y` in which two disks
are identified when one can be deformed into the other by a homotopy all of whose stages are
Whitney disks from `x` to `y`.

See more: ozsvath-szabo-knot-invariants p.8 ; ozsvath-szabo-genus-bounds p.14 ; entries p.10266
Convention: plain homotopy classes in every case, a homotopy keeping every stage a Whitney disk from `x` to `y`; the further identification that Ozsváth–Szabó's first paper makes for a surface of genus two (classes that agree after splicing a sphere) is not made. `X` is any topological space and `Tα`, `Tβ` any subsets (the sources take a symmetric product of a surface and the two tori of a Heegaard diagram). -/
def WhitneyClass (Tα Tβ : Set X) (x y : X) : Type _ :=
  Quot fun u v : {u : C(Metric.closedBall (0 : ℂ) 1, X) // IsWhitneyDisk Tα Tβ x y u} =>
    ContinuousMap.HomotopicWith u.1 v.1 (IsWhitneyDisk Tα Tβ x y)

end HeegaardFloer

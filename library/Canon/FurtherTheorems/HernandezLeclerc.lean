/-
Cluster variables and simple modules attached to almost positive roots.
-/
import Canon.Cluster.BipartiteMatrix
import Canon.QuantumGroup.HernandezLeclerc.MonoidalCategorification
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Cluster variables and simple modules attached to almost positive roots

Let `C` be a Cartan datum of simply laced finite type on `Fin n` with a bipartition of its diagram,
`I₀` one of the two parts.  Hernandez and Leclerc attach to every almost positive root `β` a
cluster variable `x[β]` of a cluster algebra `𝒜` and a simple module `S(β)` of the category `C_1`,
and compare `𝒜` with the Grothendieck ring of `C_1` by an isomorphism `ι`.  Elements of the root
lattice are given by their coefficients on the simple roots.

## Main definitions

* `FurtherTheorems.HernandezLeclerc.almostPositiveRoots C`: the almost positive roots.
* `FurtherTheorems.HernandezLeclerc.HasDenominatorVector x d z`: `d` is the denominator vector of `z`
  with respect to the cluster `x`.
* `FurtherTheorems.HernandezLeclerc.initialSeed A I₀`: the initial seed of the cluster algebra `𝒜`.
* `FurtherTheorems.HernandezLeclerc.IsRootVariable A I₀ β z`: `z` is the cluster variable `x[β]`.
* `FurtherTheorems.HernandezLeclerc.IsRootModule C q I₀ β V`: `V` is the simple module `S(β)`.
* `FurtherTheorems.HernandezLeclerc.IsFundamentalIso C q I₀ Φ`: `Φ` is the isomorphism `ι`.
-/

noncomputable section

namespace FurtherTheorems.HernandezLeclerc

open Cluster SkewSymmetrizableSeed QuantumGroup QuantumGroup.QuantumAffine

/-- The **almost positive roots** `Φ_{≥ -1}` of a Cartan datum: its positive roots and the
negatives of its simple roots.

See more: hernandez-leclerc-cluster-algebras-quantum p.12
See more: fomin-zelevinsky-cluster-algebras-ii p.7
Convention: a root is given by its coefficients on the simple roots, so the negative of a simple root is the negative of a unit vector; stated for every Cartan datum, the sources' case being finite type. -/
def almostPositiveRoots {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) :
    Set (I → ℤ) :=
  C.positiveRoots ∪ Set.range fun i => -Pi.single i 1

/-- The integer vector `d` is the **denominator vector** of the element `z` with respect to the
extended cluster `x`: `z` is a quotient `N(x) / ∏ x k ^ d k`, the product over the exchangeable
labels `k`, with a polynomial `N` that is divisible by no exchangeable variable.

See more: fomin-shapiro-thurston-triangulated-surfaces p.28
See more: fomin-zelevinsky-cluster-algebras-ii p.7
Convention: geometric type, frozen variables not inverted: `N` has integer coefficients and may contain the frozen variables, of which nothing is asked; the members of `x` are meant to be algebraically independent. -/
def HasDenominatorVector {F : Type*} [Field F] {m : ℕ} {ex : Finset (Fin m)} (x : Fin m → F)
    (d : ex → ℤ) (z : F) : Prop :=
  ∃ N : MvPolynomial (Fin m) ℤ, (∀ k : ex, ¬ MvPolynomial.X (k : Fin m) ∣ N) ∧
    z = MvPolynomial.eval₂ (Int.castRingHom F) x N / ∏ k : ex, x k ^ d k

section Cluster

variable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (I₀ : Finset (Fin n))

/-- The initial seed `(x, B̃)` of the cluster algebra `𝒜` of Hernandez and Leclerc: the `2 n`
indeterminates of a field of rational functions, the last `n` of them frozen, and the exchange
matrix of the bipartite quiver with a frozen copy of its vertices.

See more: hernandez-leclerc-cluster-algebras-quantum p.13
Convention: labels start at `0`; stated for every square matrix and every set of vertices, the source's case being a Cartan matrix of type `A`, `D`, `E` and a part of a bipartition of its diagram. -/
def initialSeed : (Fin (n + n) → FractionRing (MvPolynomial (Fin (n + n)) ℚ)) ×
    Matrix (Fin (n + n)) (mutableLabels n) ℤ :=
  (fun u => algebraMap (MvPolynomial (Fin (n + n)) ℚ) _ (MvPolynomial.X u),
    hernandezLeclercMatrix A I₀)

/-- The element `z` is the cluster variable `x[β]` of the cluster algebra `𝒜` of Hernandez and
Leclerc: a cluster variable with denominator vector `β` with respect to the initial cluster.

See more: hernandez-leclerc-cluster-algebras-quantum p.13
Convention: stated for every vector `β` of integers, the source's case being an almost positive root, for which there is exactly one such variable; frozen variables have denominator vector `0`, which is no root. -/
def IsRootVariable (β : Fin n → ℤ) (z : FractionRing (MvPolynomial (Fin (n + n)) ℚ)) : Prop :=
  z ∈ clusterVariables (initialSeed A I₀) ∧
    HasDenominatorVector (initialSeed A I₀).1 (fun k => β (mutableVertex k)) z

end Cluster

/-- The module `V` is the simple module `S(β)` of Hernandez and Leclerc: its Drinfeld polynomials
are `(1 - q^(3 ξ_i) u)^(β i)` at the vertices `i` with `β i ≥ 0` and `(1 - q^(2 - ξ_i) u)^(-β i)` at
those with `β i ≤ 0`.  So `S(α_i)` and `S(-α_i)` are the fundamental modules with parameters
`q^(3 ξ_i)` and `q^(2 - ξ_i)`, and `S(β)` for a positive root `β` has the products of the
polynomials of the `S(α_i)`, each as often as `α_i` occurs in `β`.

See more: hernandez-leclerc-cluster-algebras-quantum p.12
Convention: `ξ_i` is `0` on `I₀` and `1` elsewhere; stated for every vector `β` of integers, the source's case being an almost positive root. -/
def IsRootModule {I : Type} [DecidableEq I] (C : CartanDatum I) (q : ℂˣ) (I₀ : Finset I)
    (β : I → ℤ) (V : TypeOneModule C q) : Prop :=
  IsSimpleModule (QuantumAffine C q) V ∧ ∃ v : V, IsHighestLWeightVector C q V (fun i =>
    (1 - Polynomial.C ((q ^ (3 * bipartiteHeight I₀ i) : ℂˣ) : ℂ) * Polynomial.X) ^ (β i).toNat *
      (1 - Polynomial.C ((q ^ (2 - bipartiteHeight I₀ i) : ℂˣ) : ℂ) * Polynomial.X) ^
        (-β i).toNat) v

/-- The map `Φ` is the isomorphism `ι` of Hernandez and Leclerc: it identifies the cluster algebra
`𝒜` with the Grothendieck ring of the category `C_1`, and it takes the cluster variables `x[α_i]`
and `x[-α_i]` to the classes of the fundamental modules `S(α_i)` and `S(-α_i)`.

See more: hernandez-leclerc-cluster-algebras-quantum p.14
Convention: stated for every Cartan datum, every set `I₀` of vertices and every `q`, the source's case being a simple Lie algebra of type `A`, `D`, `E`, a part of a bipartition of its diagram and `q` not a root of unity; there `ι` exists and is unique. -/
def IsFundamentalIso {n : ℕ} (C : CartanDatum (Fin n)) (q : ℂˣ) (I₀ : Finset (Fin n))
    (Φ : clusterSubring (initialSeed C.cartan I₀) →+ RepGroup C q) : Prop :=
  IsClassRingIso C q (IsInCategoryC C q (bipartiteHeight I₀) 1) Φ ∧
    ∀ (i : Fin n) (s : ℤˣ), ∃ (a : clusterSubring (initialSeed C.cartan I₀))
      (V : TypeOneModule C q), IsRootVariable C.cartan I₀ (Pi.single i (s : ℤ)) a ∧
        IsRootModule C q I₀ (Pi.single i (s : ℤ)) V ∧ Φ a = RepGroup.of C q V

end FurtherTheorems.HernandezLeclerc

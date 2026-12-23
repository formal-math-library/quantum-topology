/-
The Blanchfield pairing of a knot, by intersections in the infinite cyclic covering.
-/
import Canon.AlgebraicTopology.SingularChain
import Canon.Geometry.Manifold.SmoothSingularChains
import Canon.Knot.Complement
import Canon.Knot.LinkingNumber
import Canon.Lemmas.SingularHomology.ChainModule
import Canon.Topology.Covering.DeckHomology
import Canon.Topology.InfiniteCyclicCovering
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Localization.FractionRing

/-!
# The Blanchfield pairing of a knot

Let `K` be an oriented knot in the unit sphere `S³` of `ℝ⁴`, `p : E → S³ ∖ K` its infinite cyclic
covering and `t` the covering transformation of a positive meridian.  Let `Λ = ℤ[T;T⁻¹]` act on
`H = H₁(E; ℤ)` through `t`.  For classes `a`, `b` one takes a cycle `α` in `a`, a cycle `β` in
`b`, a nonzero `Δ` in `Λ` and a 2-chain `c` with `∂c = Δ β`, in general position with respect to
the translates of `α`.  The value of the Blanchfield pairing is the class in `ℚ(T) / Λ` of
`(∑ₖ (α · tᵏ c) Tᵏ) / Δ̄`.

Intersection numbers are sums of local signs at transversal points.  The covering map carries
such a point to a transversal point in `S³`, so the sign is read downstairs, where `S³` is
oriented as the boundary of the ball, outward normal first.

## Main definitions

* `Knot.IsLinkingNumberCovering K p t`: the infinite cyclic covering of the linking number, with
  the covering transformation of a positive meridian.
* `Knot.IsBlanchfieldValue h a b q`: for such a covering `h`, the value of the pairing on the
  classes `a`, `b` is `q`.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology LaurentPolynomial Metric
open scoped Manifold

noncomputable section

namespace Knot

/-- The map `p` is the **infinite cyclic covering** of the complement of the knot `K` associated
with the linking number with `K`, and `t` is the covering transformation of a positively
oriented meridian: the pair is an infinite cyclic covering with generating transformation `t`,
and a lift of a knot `J` of the complement ends at the translate by `t ^ lk(K, J)` of its start.
A meridian is such a `J`, of linking number `1` when it is positive.

See more: borodzik-zarzycki-real-seifert-forms p.10
See more: meilhan-linking-number-milnor p.2
Convention: characterised, not constructed; loops are tested on knots of the complement, which represent every homology class; the complement stands for the exterior; linking number `Knot.Link.sphereLinkingNumber`, the sphere oriented outward normal first. -/
def IsLinkingNumberCovering (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    {E : Type} [TopologicalSpace E] (p : E → K.complement) (t : E ≃ₜ E) : Prop :=
  IsInfiniteCyclicCovering p t ∧
    ∀ L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2, (∀ s, L 0 s = K 0 s) →
      ∀ γ : ℝ → E, Continuous γ →
        (∀ s, (p (γ s) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = L 1 s) →
          γ (2 * Real.pi) = (t ^ L.sphereLinkingNumber 0 1) (γ 0)

variable {E : Type} [TopologicalSpace E]

/-- The composite with `p : E → ℝ⁴` of a singular simplex of `E`, in the coordinates
`x ↦ (1 - ∑ xᵢ, x)` of the standard simplex, extended by zero outside it.  The vertex `0` is the
origin and the vertices `1, …, m` are the unit vectors, in this order. -/
def simplexInCoordinates (p : E → EuclideanSpace ℝ (Fin 4)) {m : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of E)) _⦋m⦌) (x : Fin m → ℝ) : EuclideanSpace ℝ (Fin 4) :=
  open Classical in
  if h : Fin.cons (1 - ∑ i, x i) x ∈ stdSimplex ℝ (Fin (m + 1)) then
    p (TopCat.toSSetObjEquiv (TopCat.of E) (op ⦋m⦌) σ ⟨_, h⟩)
  else 0

/-- The determinant of the frame at a common point of a 1-simplex `σ` and a 2-simplex `τ`, both
read in `ℝ⁴` through `p`: the position vector, the velocity of `σ`, and the two partial
derivatives of `τ`, in this order.  For a map into the unit sphere it is positive when the last
three are a positive frame of the sphere oriented outward normal first. -/
def crossingDet (p : E → EuclideanSpace ℝ (Fin 4))
    (σ : (TopCat.toSSet.obj (TopCat.of E)) _⦋1⦌) (τ : (TopCat.toSSet.obj (TopCat.of E)) _⦋2⦌)
    (x : stdSimplex ℝ (Fin 2)) (y : stdSimplex ℝ (Fin 3)) : ℝ :=
  (Matrix.of ![(p (TopCat.toSSetObjEquiv (TopCat.of E) (op ⦋1⦌) σ x)).ofLp,
    (fderiv ℝ (simplexInCoordinates p σ) (Fin.tail x.1) (Pi.single 0 1)).ofLp,
    (fderiv ℝ (simplexInCoordinates p τ) (Fin.tail y.1) (Pi.single 0 1)).ofLp,
    (fderiv ℝ (simplexInCoordinates p τ) (Fin.tail y.1) (Pi.single 1 1)).ofLp]).det

/-- The triples `(k, x, y)` with `σ x = tᵏ (τ y)`: the common points of a 1-simplex and the
translates of a 2-simplex. -/
def translateMeetings (t : E ≃ₜ E) (σ : (TopCat.toSSet.obj (TopCat.of E)) _⦋1⦌)
    (τ : (TopCat.toSSet.obj (TopCat.of E)) _⦋2⦌) :
    Set (ℤ × stdSimplex ℝ (Fin 2) × stdSimplex ℝ (Fin 3)) :=
  {z | TopCat.toSSetObjEquiv (TopCat.of E) (op ⦋1⦌) σ z.2.1 =
    (t ^ z.1) (TopCat.toSSetObjEquiv (TopCat.of E) (op ⦋2⦌) τ z.2.2)}

/-- The 2-chain `c` is in **general position** with respect to the translates of the 1-chain `α`:
the simplices of both become smooth after composition with `p`, a simplex of `α` meets the
translates of a simplex of `c` in finitely many points, and each such point is interior to both
simplices and transversal.  In particular `α` misses every translate of `∂c`. -/
def InGeneralPosition (p : E → EuclideanSpace ℝ (Fin 4)) (t : E ≃ₜ E)
    (α : singularChain E 1) (c : singularChain E 2) : Prop :=
  (∀ σ ∈ α.support, Manifold.IsSmoothOnSimplex 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
    (EuclideanSpace ℝ (Fin 4)) 1
    fun x => p (TopCat.toSSetObjEquiv (TopCat.of E) (op ⦋1⦌) σ x)) ∧
  (∀ τ ∈ c.support, Manifold.IsSmoothOnSimplex 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
    (EuclideanSpace ℝ (Fin 4)) 2
    fun y => p (TopCat.toSSetObjEquiv (TopCat.of E) (op ⦋2⦌) τ y)) ∧
  ∀ σ ∈ α.support, ∀ τ ∈ c.support,
    (translateMeetings t σ τ).Finite ∧ ∀ z ∈ translateMeetings t σ τ,
      (∀ i, 0 < z.2.1.1 i) ∧ (∀ i, 0 < z.2.2.1 i) ∧ crossingDet p σ τ z.2.1 z.2.2 ≠ 0

/-- The equivariant intersection number `∑ₖ (α · tᵏ c) Tᵏ` of a 1-chain and a 2-chain in general
position, extended bilinearly from simplices: every common point of `σ` and `tᵏ τ` counts the
sign of its frame, the 1-chain first, at the power `Tᵏ`. -/
def intersectionPolynomial (p : E → EuclideanSpace ℝ (Fin 4)) (t : E ≃ₜ E)
    (α : singularChain E 1) (c : singularChain E 2) : ℤ[T;T⁻¹] :=
  α.sum fun σ m => c.sum fun τ n => ∑ᶠ z ∈ translateMeetings t σ τ,
    C (m * n * (SignType.sign (crossingDet p σ τ z.2.1 z.2.2) : ℤ)) * T z.1

/-- The action of a Laurent polynomial on chains, `T` acting through the homeomorphism `t`. -/
def polynomialTranslate (t : E ≃ₜ E) {n : ℕ} (f : ℤ[T;T⁻¹]) (β : singularChain E n) :
    singularChain E n :=
  f.coeff.sum fun k m => m • Finsupp.mapDomain
    ((TopCat.toSSet.map (TopCat.ofHom ((t ^ k : E ≃ₜ E) : C(E, E)))).app (op ⦋n⦌)) β

/-- The class in `ℚ(T) / Λ` of `P / Δ̄`, the value read off an intersection polynomial `P` and a
multiplier `Δ`, where `Δ̄` is `Δ` with `T` replaced by `T⁻¹`.  It is used for `Δ ≠ 0`. -/
def pairingFraction (P Δ : ℤ[T;T⁻¹]) :
    FractionRing ℤ[T;T⁻¹] ⧸
      LinearMap.range (Algebra.linearMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹])) :=
  Submodule.Quotient.mk (algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) P /
    algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (invert Δ))

/-- The element `q` of `ℚ(T) / Λ` is the value of the **Blanchfield pairing** of the knot `K` on
the classes `a` and `b` of the Alexander module `H₁(E; ℤ)`, where `p : E → S³ ∖ K` is the
infinite cyclic covering of the linking number, that is the universal abelian covering, and `t`
its covering transformation of a positive meridian: there are a 1-cycle `α` in `a`, a 1-cycle `β`
in `b` with `p α` and `p β` disjoint, a nonzero `Δ` in `Λ` and a 2-chain `c` with `∂c = Δ β`, in
general position with respect to the translates of `α`, such that `q` is the class of
`(∑ₖ (α · tᵏ c) Tᵏ) / Δ̄`.

See more: borodzik-zarzycki-real-seifert-forms p.10
See more: friedl-powell-calculation-blanchfield-pairings p.4
Convention: linear in the first variable; a relation, existence and independence being theorems; the universal abelian covering is any `Knot.IsLinkingNumberCovering`; general position is transversality at interior points of smooth simplices; signs: sphere oriented outward normal first, cycle first. -/
def IsBlanchfieldValue {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {p : E → K.complement} {t : E ≃ₜ E} (hcov : IsLinkingNumberCovering K p t)
    (a b : t.DeckHomology hcov.1)
    (q : FractionRing ℤ[T;T⁻¹] ⧸
      LinearMap.range (Algebra.linearMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]))) : Prop :=
  ∃ (α β : singularChain E 1) (Δ : ℤ[T;T⁻¹]) (c : singularChain E 2),
    singularChainBoundary E 1 α = 0 ∧
    cycleClass ℤ (singularChainComplexB ℤ E) 1 ((singularChainLinearEquivFinsupp ℤ E 1).symm α)
      = a ∧
    singularChainBoundary E 1 β = 0 ∧
    cycleClass ℤ (singularChainComplexB ℤ E) 1 ((singularChainLinearEquivFinsupp ℤ E 1).symm β)
      = b ∧
    (∀ σ ∈ α.support, ∀ ρ ∈ β.support,
      Disjoint (p '' Set.range (TopCat.toSSetObjEquiv (TopCat.of E) (op ⦋1⦌) σ))
        (p '' Set.range (TopCat.toSSetObjEquiv (TopCat.of E) (op ⦋1⦌) ρ))) ∧
    Δ ≠ 0 ∧ singularChainBoundary E 2 c = polynomialTranslate t Δ β ∧
    InGeneralPosition (fun e => ((p e : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4))) t α c ∧
    q = pairingFraction (intersectionPolynomial (fun e =>
      ((p e : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4))) t α c) Δ

end Knot

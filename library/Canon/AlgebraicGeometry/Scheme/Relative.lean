import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.Over
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.CategoryTheory.Comma.Over.Pullback
import Mathlib.Topology.JacobsonSpace
import Mathlib.Topology.KrullDimension

universe u

open CategoryTheory Limits TopologicalSpace

namespace AlgebraicGeometry.Scheme

/-- The twist `^σX` of an `R`-scheme `X` by a ring automorphism `σ` of `R`: the base extension of
`X` along `σ^* = Spec σ : Spec R ⟶ Spec R`, as a functor on `R`-schemes (it also twists
`R`-morphisms). Since `σ^*` is an isomorphism, `^σX ≅ X` as abstract schemes, though in general not
as `R`-schemes. The usual case is `R = k` a field; any commutative ring is allowed here.
Original citation: Poonen (2017), Rational points on varieties, §2.2.
See more: Achinger, Fundamental groups in algebraic geometry, §3.3, paragraph after (3.3.1).
Catalogue: nt-con-twist-of-a-k-scheme-by-a-field-automorphism. -/
noncomputable def twist {R : Type u} [CommRing R] (σ : R ≃+* R) :
    Over (Spec (.of R)) ⥤ Over (Spec (.of R)) :=
  Over.pullback (Spec.map (CommRingCat.ofHom (σ : R →+* R)))

/-- The degree `[κ(x) : k]` of a point `x` of a `k`-scheme `f : X ⟶ Spec k`: the dimension of the
residue field `κ(x)` over `k`, where `k → κ(x)` is the ring map whose `Spec` is
`Spec κ(x) ⟶ X ⟶ Spec k`. The sources define it for closed points of `k`-varieties, where it is
finite; for other points (`κ(x)/k` infinite) the value is `0` (`Module.finrank` convention).
Original citation: Poonen (2017), Rational points on varieties, Definition 2.4.4.
See more: Mustaţă, Zeta functions in algebraic geometry, §2.2.
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p. 93.
See more: Poonen, Lectures on rational points on curves (2006), Definition 2.2.1.
Catalogue: nt-def-degree-of-a-closed-point. -/
noncomputable def pointDegree {K : Type u} [Field K] {X : Scheme.{u}} (f : X ⟶ Spec (.of K))
    (x : X) : ℕ :=
  letI := (Spec.preimage (X.fromSpecResidueField x ≫ f)).hom.toAlgebra
  Module.finrank K (X.residueField x)

/-- A scheme `X` is local if it has exactly one closed point `x`, and `x` lies in the closure of
`{y}` for every `y ∈ X`. The empty scheme is not local (it has no closed point).
Original citation: Poonen, Rational Points on Varieties, Remark 3.2.10.
See more: Stacks Project, chapter Brauer Groups; Gille, Introduction to reductive group schemes over
rings.
Catalogue: nt-def-local-scheme. -/
def IsLocal (X : Scheme.{u}) : Prop :=
  ∃ x : X, closedPoints X = {x} ∧ ∀ y : X, x ∈ closure ({y} : Set X)

end AlgebraicGeometry.Scheme

/-- The dimension of a topological space `X` at a point `x`:
`dim_x X = inf { dim U : U an open neighbourhood of x }`, with `dim = topologicalKrullDim`.
Every open neighbourhood is nonempty, so `dim_x X ≥ 0`.
Original citation: Poonen (2017), Rational points on varieties, Definition 3.3.6.
See more: Stacks Project, Tag 0054; [EGA IV1, Chapter 0, 14.1.2].
Catalogue: nt-def-krull-dimension-of-a-topological-space. -/
noncomputable def topologicalKrullDimAt (X : Type*) [TopologicalSpace X] (x : X) :
    WithBot ℕ∞ :=
  ⨅ (U : Opens X) (_ : x ∈ U), topologicalKrullDim U

/-- The relative dimension of a continuous map `f : X → S` at `x ∈ X`:
`dim_x f = dim_x f⁻¹(f(x))`, the dimension at `x` of the fibre through `x` (subspace topology).
Original citation: Poonen (2017), Rational points on varieties, Definition 3.3.11.
See more: Stacks Project, Tag 02NI.
Catalogue: nt-def-relative-dimension. -/
noncomputable def ContinuousMap.relKrullDimAt {X S : Type*} [TopologicalSpace X]
    [TopologicalSpace S] (f : C(X, S)) (x : X) : WithBot ℕ∞ :=
  topologicalKrullDimAt (f ⁻¹' {f x}) ⟨x, rfl⟩

import Mathlib.AlgebraicGeometry.Properties
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Sheaves.LocalPredicate
import Canon.Topology.Covering.FiniteCovering

open CategoryTheory AlgebraicGeometry
open scoped Topology

namespace AlgebraicGeometry.Scheme

variable {R : Type} [CommRing R] [Algebra R ℂ]

/-- The complex points `X(ℂ)` of a scheme `X` over `R`, for a fixed `R`-algebra structure on `ℂ`
(e.g. `R = ℂ`, or `R = k ⊆ ℂ`): morphisms `Spec ℂ → X` over `Spec R`. This is the underlying set
of `X^an` and of `X_cx`. Regime: a standard treatment assumes `X` a variety over `ℂ`; here `X` is any
scheme over any commutative ring `R` with an `R`-algebra structure on `ℂ`; recovered by taking
`R = ℂ` and `s` the structure morphism of a `ℂ`-variety `X`.
Original citation: Poonen, Rational Points on Varieties, p. 77.
See more: Anschütz, Lecture notes on étale cohomology, 3.24.
Original citation: Milne, Lectures on Étale Cohomology, §21.
See more: Achinger, Fundamental groups in algebraic geometry, §1.4.
Catalogue: nt-con-analytification.
Catalogue: nt-not-x-an-and-x-cx-the-complex-analytic-and-topological-incarnati. -/
def ComplexPoints (X : Scheme.{0}) (s : X ⟶ Spec (.of R)) : Type :=
  {p : Spec (.of ℂ) ⟶ X // p ≫ s = Spec.map (CommRingCat.ofHom (algebraMap R ℂ))}

namespace ComplexPoints

variable {X : Scheme.{0}} {s : X ⟶ Spec (.of R)}

/-- The value `f(p) ∈ ℂ` of a regular function `f` on `U` at a complex point `p` lying in `U`.
Regime: a standard treatment assumes `X` a variety over `ℂ`; here `X` is any scheme over any commutative
ring `R` with an `R`-algebra structure on `ℂ`; recovered by taking `R = ℂ` and `s` the structure
morphism of a `ℂ`-variety `X`.
Original citation: Poonen, Rational Points on Varieties, p. 77.
See more: Anschütz, Lecture notes on étale cohomology, 3.24.
Catalogue: nt-con-analytification. -/
noncomputable def eval {U : X.Opens} (f : Γ(X, U)) (p : ComplexPoints X s)
    (h : ⊤ ≤ p.1 ⁻¹ᵁ U) : ℂ :=
  (p.1.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (.of ℂ)).hom).hom f

/-- The complex (analytic) topology on `X(ℂ)`: the coarsest topology in which each `U(ℂ)` is
open and each regular function on `U` is continuous on `U(ℂ)`. For `X` locally of finite type it
is the topology induced by the embeddings of affine pieces into `ℂⁿ`; this is `X_cx`.
Original citation: Poonen, Rational Points on Varieties, p. 77.
See more: Anschütz, Lecture notes on étale cohomology, 3.24.
Original citation: Milne, Lectures on Étale Cohomology, §21.
See more: Achinger, Fundamental groups in algebraic geometry, §1.4 (X(C), analytic topology);
Definitions 3.1.1, 3.1.2.
Catalogue: nt-con-analytification.
Catalogue: nt-not-x-an-and-x-cx-the-complex-analytic-and-topological-incarnati. -/
instance : TopologicalSpace (ComplexPoints X s) :=
  .generateFrom {W : Set (ComplexPoints X s) | ∃ (U : X.Opens) (f : Γ(X, U)) (V : Set ℂ),
    IsOpen V ∧ W = {p : ComplexPoints X s | ∃ h : ⊤ ≤ p.1 ⁻¹ᵁ U, eval f p h ∈ V}}

/-- Functions on an open `W ⊆ X(ℂ)` of the form `φ(f₁, …, fₙ)` with `fᵢ` regular on one open `U`
and `φ` holomorphic near the values: the prelocal predicate whose sheafification is the
structure sheaf of `X^an`. Stated for reduced `X` only: for non-reduced `X` the structure sheaf
of `X^an` has nilpotents, which `ℂ`-valued functions do not see.
Original citation: Milne, Lectures on Étale Cohomology, §21.
See more: Achinger, Fundamental groups in algebraic geometry, §1.4 (X(C), analytic topology);
Definitions 3.1.1, 3.1.2.
Catalogue: nt-con-analytification. -/
def analyticPrelocal [AlgebraicGeometry.IsReduced X] :
    TopCat.PrelocalPredicate fun _ : TopCat.of (ComplexPoints X s) ↦ ℂ where
  pred {W} g := ∃ (U : X.Opens) (n : ℕ) (f : Fin n → Γ(X, U)) (φ : (Fin n → ℂ) → ℂ),
    ∀ p : W, ∃ h : ⊤ ≤ p.1.1 ⁻¹ᵁ U,
      AnalyticAt ℂ φ (fun i ↦ eval (f i) p.1 h) ∧ g p = φ (fun i ↦ eval (f i) p.1 h)
  res i _ := fun ⟨U, n, f, φ, H⟩ ↦ ⟨U, n, f, φ, fun p ↦ H ⟨p.1, i.le p.2⟩⟩

/-- The sheaf of holomorphic functions on `X(ℂ)`, for reduced `X` (e.g. a reduced variety):
`X^an` is `X(ℂ)` with this sheaf, the analytic structure sheaf being a sheaf of `ℂ`-valued
functions. This is a sheaf of types: the pointwise ring structure of Milne's sheaf of rings is
not bundled, and that `X^an` is a complex manifold for nonsingular `X` is not stated here. For
non-reduced `X` the analytification is not this sheaf and is not defined here; the instance
argument records that restriction and is not used by the construction.
Original citation: Poonen, Rational Points on Varieties, p. 77.
See more: Anschütz, Lecture notes on étale cohomology, 3.24.
Original citation: Milne, Lectures on Étale Cohomology, §21.
See more: Achinger, Fundamental groups in algebraic geometry, §1.4.
Catalogue: nt-con-analytification.
Catalogue: nt-not-x-an-and-x-cx-the-complex-analytic-and-topological-incarnati. -/
@[nolint unusedArguments]
def analyticSheaf [AlgebraicGeometry.IsReduced X] :
    TopCat.Sheaf (Type) (TopCat.of (ComplexPoints X s)) :=
  TopCat.subsheafToTypes (analyticPrelocal (s := s)).sheafify

/-- A map `φ : ℂ → X(ℂ)` is holomorphic: continuous, and every regular function pulls back to a
function holomorphic near each point where it is defined. For `X` reduced and locally of finite
type over `ℂ` this is a morphism `ℂ → X^an` of complex spaces; that equivalence is not stated
here. Only maps out of `ℂ` are covered, and `X` is not required to be smooth or a variety.
Regime: a standard treatment assumes `V` a smooth variety over a subfield `k` of `ℂ`; here `X` is any scheme
over any commutative ring `R` with an `R`-algebra structure on `ℂ`; recovered by taking `R = k`
with its inclusion into `ℂ` and `X` a smooth `k`-variety.
Original citation: Poonen, Rational Points on Varieties, Remark 8.6.14.
See more: Achinger, Fundamental groups in algebraic geometry, Definition 3.1.2; Javanpeykar and
Kamenova, Demailly's notion of algebraic hyperbolicity, arXiv:1807.03665, §1.
Catalogue: nt-def-brody-hyperbolic. -/
def IsHolomorphicMap (φ : ℂ → ComplexPoints X s) : Prop :=
  Continuous φ ∧ ∀ (U : X.Opens) (f : Γ(X, U)) (z : ℂ), ⊤ ≤ (φ z).1 ⁻¹ᵁ U →
    ∃ ψ : ℂ → ℂ, AnalyticAt ℂ ψ z ∧ ∀ᶠ w in 𝓝 z, ∃ h : ⊤ ≤ (φ w).1 ⁻¹ᵁ U, eval f (φ w) h = ψ w

end ComplexPoints

/-- `X` over `R`, for a fixed `R`-algebra structure on `ℂ` (the usual case: `R` a subfield of `ℂ`), is
Brody hyperbolic: every holomorphic map `ℂ → X(ℂ)` is constant. A standard treatment takes `X` a smooth
variety; neither smoothness nor finite type is imposed here, nor that `R` is a field or embeds in
`ℂ`: statements supply them. A scheme with no complex point is Brody hyperbolic.
Regime: a standard treatment assumes `V` a smooth variety over a subfield `k` of `ℂ`; here `X` is any scheme
over any commutative ring `R` with an `R`-algebra structure on `ℂ`; recovered by taking `R = k`
with its inclusion into `ℂ` and `X` a smooth `k`-variety.
Original citation: Poonen, Rational Points on Varieties, Remark 8.6.14.
See more: Achinger, Fundamental groups in algebraic geometry, Definition 3.1.2; Javanpeykar and
Kamenova, Demailly's notion of algebraic hyperbolicity, arXiv:1807.03665, §1.
Catalogue: nt-def-brody-hyperbolic. -/
def IsBrodyHyperbolic {X : Scheme.{0}} (s : X ⟶ Spec (.of R)) : Prop :=
  ∀ φ : ℂ → ComplexPoints X s, ComplexPoints.IsHolomorphicMap φ → ∃ p, φ = fun _ ↦ p

/-- `FEt_{X^an}`: the finite étale covers of `X^an`, realised as the finite covering spaces of
`X(ℂ)` (covering maps with finite fibres, and maps over `X(ℂ)`). A standard treatment may name the notion
without defining it. A finite étale analytic cover is determined, with its analytic structure, by
its underlying finite topological covering; that equivalence is used here, not stated. The objects
carry no analytic structure, and this category is Poonen's `FCovers_{X(ℂ)}` by definition, so the
second functor of his Theorem 3.5.41 is the identity. Defined for every scheme `X` over `R`; the
usual setting takes `X` a variety over `ℂ`.
Original citation: Poonen, Rational Points on Varieties, p. 77.
See more: Anschütz, Lecture notes on étale cohomology, 3.24.
Catalogue: nt-con-category-of-finite-tale-covers-of-the-analytic-space-x-an. -/
abbrev AnalyticFiniteEtaleCover {X : Scheme.{0}} (s : X ⟶ Spec (.of R)) :=
  TopCat.FiniteCovering (TopCat.of (ComplexPoints X s))

end AlgebraicGeometry.Scheme

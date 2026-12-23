import Canon.LambdaLattice.PrincipalGraph

/-!
# Strongly amenable λ-lattices

Popa calls a standard invariant strongly amenable when its principal graph is amenable and its
core is ergodic: the two model algebras built from the invariant, the closures of the unions
`⋃ j, A 0 j` and `⋃ j, A 1 j` in the representation given by the trace, are factors. For the
weak closure of an algebra with a faithful tracial state to be a factor means that the tracial
state is extremal, and this is a condition on the union itself: a positive trace on the union that
is dominated by the given trace is a multiple of it. That is the form used here, so that no
completion is needed.

## Main definition

* `LambdaLattice.IsStronglyAmenable`: amenable with ergodic core.
-/

namespace LambdaLattice

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]

/-- The union over `j` of the algebras `A i j` of a λ-lattice. The algebras `A i j` increase with
`j`, so the star-subalgebra that they generate is their union. -/
def core (L : LambdaLattice 𝔄) (i : ℕ) : StarSubalgebra ℂ 𝔄 :=
  ⨆ j, L.alg i j

/-- The trace of the λ-lattice `L` is extremal on the star-subalgebra `S`: every linear functional
`φ` on `S` with `φ (x * y) = φ (y * x)` whose value at each `star x * x` is a real number between
`0` and `tr (star x * x)` is a scalar multiple of the restriction of the trace to `S`. -/
def IsExtremalOn (L : LambdaLattice 𝔄) (S : StarSubalgebra ℂ 𝔄) : Prop :=
  ∀ φ : S →ₗ[ℂ] ℂ, (∀ x y : S, φ (x * y) = φ (y * x)) →
    (∀ x : S, ∃ r ∈ Set.Icc (0 : ℝ) (L.tr (star x * x : 𝔄)).re, φ (star x * x) = r) →
    ∃ c : ℂ, ∀ x : S, φ x = c * L.tr x

/-- A λ-lattice is strongly amenable when it is amenable, that is, the square of the norm of its
principal graph is `λ⁻¹`, and its core is ergodic: the trace is extremal on the union of the
algebras `A 0 j` and on the union of the algebras `A 1 j`. An inclusion of hyperfinite factors
of type II₁ of finite index is strongly amenable when its standard invariant is.

See more: standard textbooks
Convention: ergodicity of the core, the factoriality of the weak closures of the two unions in the representation of the trace, is stated as extremality of the trace on the unions. -/
def IsStronglyAmenable (L : LambdaLattice 𝔄) : Prop :=
  L.IsAmenable ∧ L.IsExtremalOn (L.core 0) ∧ L.IsExtremalOn (L.core 1)

end LambdaLattice

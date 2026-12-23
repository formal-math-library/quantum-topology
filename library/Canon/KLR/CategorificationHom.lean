import Canon.KLR.GrothendieckRing
import Canon.KLR.GraphCartanDatum
import Canon.QuantumGroup.LusztigIntegralForm

/-!
# The homomorphism `γ` from Lusztig's integral form to the Grothendieck ring of the algebras `R(ν)`

Let `G` be a graph with vertex set `I` and `k` a field. Khovanov and Lauda compare Lusztig's
integral form `A_f` of the algebra `f` of the graph, the subalgebra over `ℤ[q, q⁻¹]` generated
by the divided powers `θ_i^(a)`, with the Grothendieck ring `K₀(R) = ⨁_ν K₀(R(ν))` of the
algebras `R(ν)` of the graph over `k`: the homomorphism `γ` of algebras over `ℤ[q, q⁻¹]` sends a
product `θ_{i₁}^(a₁) ⋯ θ_{i_r}^(a_r)` of divided powers to the class of the projective module
of the sequence `i₁^(a₁) … i_r^(a_r)`.

## Main definitions

* `KLRAlgebra.IsGamma G k γ`: the ring homomorphism `γ` from `A_f` to `K₀(R)` is this
  homomorphism.
-/

universe u v

open scoped DirectSum

namespace KLRAlgebra

open QuantumGroup

variable {I : Type u} [DecidableEq I]

/-- The homomorphism `γ : A_f → K₀(R)` of Khovanov and Lauda, as a property of a ring
homomorphism `γ` from Lusztig's integral form `A_f` of the algebra `f` of the graph `G` to the
Grothendieck ring `K₀(R) = ⨁_ν K₀(R(ν))` of the algebras `R(ν)` of `G` over the field `k`. The
property says that `γ` is a homomorphism of algebras over `ℤ[q, q⁻¹]`: it sends `q x` to
`q γ(x)`, where `q` is the variable of `ℚ(q)` and acts on `K₀(R)` by the shift of the grading
up by one. And it says that `γ` sends every product `θ_{i₁}^(a₁) ⋯ θ_{i_r}^(a_r)` of divided
powers of the generators of `f` to the class `[P_θ]` of the graded projective module of the
sequence `i₁^(a₁) … i_r^(a_r)`, a class in the summand `K₀(R(ν))` for
`ν = a₁ i₁ + ⋯ + a_r i_r`.

See more: khovanov-lauda-i p.3
See more: khovanov-lauda-i p.37
See more: khovanov-lauda-i p.38
See more: khovanov-lauda-i p.37
See more: khovanov-lauda-i p.3
Convention: `γ` is given by the property that characterises it; its existence, its uniqueness and its compatibility with the comultiplications are theorems, not clauses. Laurent polynomials in `q` act on `A_f` as `laurentSubalgebra ℤ ℚ` in `ℚ(q)`, on `K₀(R)` as `LaurentPolynomial ℤ`, `q` as `T`. -/
def IsGamma (G : SimpleGraph I) (k : Type v) [Field k]
    (γ : LusztigAlgebraB.integralForm (graphCartanDatum G) →+*
      ⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν) : Prop :=
  (∀ x y : LusztigAlgebraB.integralForm (graphCartanDatum G),
    (y : LusztigAlgebraB (graphCartanDatum G)) =
      (RatFunc.X : RatFunc ℚ) • (x : LusztigAlgebraB (graphCartanDatum G)) →
    γ y = (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • γ x) ∧
  ∀ (w : List (I × ℕ)) (x : LusztigAlgebraB.integralForm (graphCartanDatum G)),
    (x : LusztigAlgebraB (graphCartanDatum G)) = (w.map fun p => dividedPowerB
      (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      (LusztigAlgebraB.theta (graphCartanDatum G) p.1) p.2).prod →
    γ x = K0.divClass (graphForm G) (graphDatum G) w

end KLRAlgebra

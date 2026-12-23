/-
The factorization of a wide edge.
-/
import Canon.KhovanovRozansky.Resolution
import Canon.MatrixFactorization.Tensor

/-!
# The factorization `C_t` of a wide edge

A wide edge `t` of a resolution of a link diagram meets four oriented edges, `1` and `2` at one
of its ends and `3` and `4` at the other, with the variables `x₁`, `x₂`, `x₃`, `x₄`.  Over the
polynomial ring in the variables of all the oriented edges, with every variable in degree `2`,
Khovanov and Rozansky write the potential `w_t = x₁ⁿ⁺¹ + x₂ⁿ⁺¹ - x₃ⁿ⁺¹ - x₄ⁿ⁺¹` of the wide edge
as `(x₁ + x₂ - x₃ - x₄) u₁ + (x₁ x₂ - x₃ x₄) u₂` and attach to `t` the tensor product of the two
factorizations of rank one that these two products give.

* `KhovanovRozansky.wideEdgeFactorization n i₁ i₂ i₃ i₄`: the factorization `C_t`.
-/

open MatrixFactorization

namespace KhovanovRozansky

variable {ι : Type}

/-- The factorization `C_t` of a wide edge `t` with the oriented edges `1`, `2` at one end and
`3`, `4` at the other, over the polynomial ring `R` in the variables `xⱼ` of the oriented edges,
each of degree `2`.  It is the tensor product over `R` of the factorization `R → R → R` whose
first map is the multiplication by `x₁ + x₂ - x₃ - x₄` and whose second map is the multiplication
by `u₁`, and of the factorization `R → R → R` whose first map is the multiplication by
`x₁ x₂ - x₃ x₄` and whose second map is the multiplication by `u₂`.  Here `u₁` is the quotient of
`x₁ⁿ⁺¹ + x₂ⁿ⁺¹ - g(x₃ + x₄, x₁ x₂)` by `x₁ + x₂ - x₃ - x₄` and `u₂` is the quotient of
`g(x₃ + x₄, x₁ x₂) - x₃ⁿ⁺¹ - x₄ⁿ⁺¹` by `x₁ x₂ - x₃ x₄`, for the polynomial `g` in two variables
with `g(x + y, x y) = xⁿ⁺¹ + yⁿ⁺¹`.  It is a factorization of the potential
`w_t = x₁ⁿ⁺¹ + x₂ⁿ⁺¹ - x₃ⁿ⁺¹ - x₄ⁿ⁺¹` of the wide edge.

See more: khovanov-rozansky-matrix-factorizations-i p.7
See more: khovanov-rozansky-matrix-factorizations-i p.6
Convention: the modules are graded so that both maps of each factor have degree `n + 1`: the middle copies of `R` are `R{n - 1}` and `R{n - 3}`, the outer ones `R`, with no further shift; the four edges are any elements of the index type, distinct or not. -/
noncomputable def wideEdgeFactorization (n : ℕ) (i₁ i₂ i₃ i₄ : ι) :
    GradedFactorization ι n (crossingPotential n i₁ i₂ i₃ i₄) :=
  ((koszul n (MvPolynomial.X i₁ + MvPolynomial.X i₂ - MvPolynomial.X i₃ - MvPolynomial.X i₄)
      (wideEdgeU₁ n (MvPolynomial.X i₁) (MvPolynomial.X i₂) (MvPolynomial.X i₃)
        (MvPolynomial.X i₄)) 2
      ((((HasDegree.X i₁).add (HasDegree.X i₂)).sub (HasDegree.X i₃)).sub (HasDegree.X i₄))
      ((hasDegree_wideEdgeU₁ n i₁ i₂ i₃ i₄).congr (by ring))).tensor
    (koszul n (MvPolynomial.X i₁ * MvPolynomial.X i₂ - MvPolynomial.X i₃ * MvPolynomial.X i₄)
      (wideEdgeU₂ n (MvPolynomial.X i₁) (MvPolynomial.X i₂) (MvPolynomial.X i₃)
        (MvPolynomial.X i₄)) 4
      ((((HasDegree.X i₁).mul (HasDegree.X i₂)).sub
        ((HasDegree.X i₃).mul (HasDegree.X i₄))).congr (by ring))
      ((hasDegree_wideEdgeU₂ n i₁ i₂ i₃ i₄).congr (by ring)))).ofEq
    (by
      unfold crossingPotential
      rw [← wideEdge_potential n (MvPolynomial.X i₁ : MvPolynomial ι ℚ) (MvPolynomial.X i₂)
        (MvPolynomial.X i₃) (MvPolynomial.X i₄)]
      ring)

end KhovanovRozansky

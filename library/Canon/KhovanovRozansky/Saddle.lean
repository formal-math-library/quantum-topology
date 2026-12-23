import Canon.KhovanovRozansky.Resolution
import Canon.Lemmas.KhovanovRozansky.Saddle

/-!
# The homomorphism of a saddle cobordism

Khovanov and Rozansky attach to the saddle cobordism between the two ways of joining four marked
points by two arcs a homomorphism `η` between the factorizations of the two pairs of arcs; it
reverses parity and has degree `n - 1`, so it is written as a homomorphism into the target
shifted in parity and in degree.

## Main definitions

* `KhovanovRozansky.saddleSource`, `KhovanovRozansky.saddleTargetArcs`,
  `KhovanovRozansky.saddleTarget`: the factorizations `C(N₀)`, `C(N₁)` and `C(N₁)⟨1⟩{1 - n}`.
* `KhovanovRozansky.saddleMap`: the homomorphism `η : C(N₀) → C(N₁)⟨1⟩{1 - n}`.
-/

open MatrixFactorization

namespace KhovanovRozansky

/-- The polynomial `e(x, y, z)`: one half of the sum of the monomials `xᵃ yᵇ zᶜ` over all natural
numbers `a`, `b`, `c` with `a + b + c = n - 1`, written as a sum over `a < n` and `b < n - a`
with `c = n - 1 - a - b`. For `n = 0` the sum is empty. -/
noncomputable def saddlePoly (n : ℕ) (x y z : MvPolynomial (Fin 4) ℚ) : MvPolynomial (Fin 4) ℚ :=
  MvPolynomial.C (1 / 2) * ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range (n - a),
    x ^ a * y ^ b * z ^ (n - 1 - a - b)

/-- The pair of matrices `(η₀, η₁)` of the saddle homomorphism for the polynomial `r`, in the
four variables `x₁ = X 0`, …, `x₄ = X 3`: with `e_{ijk} = e(xᵢ, xⱼ, xₖ)`, the first matrix has
the rows `e₁₂₃ + e₁₂₄ + (x₄ - x₃) r, 1` and `-e₁₃₄ - e₂₃₄ + (x₁ - x₂) r, 1`, and the second the
rows `-1, 1` and `-e₁₂₃ - e₂₃₄ + (x₁ - x₄) r, -e₁₃₄ - e₁₂₄ + (x₃ - x₂) r`. -/
noncomputable def saddleMatrices (n : ℕ) (r : MvPolynomial (Fin 4) ℚ) :
    Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 4) ℚ)
      × Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 4) ℚ) :=
  (!![saddlePoly n (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2)
        + saddlePoly n (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 3)
        + (MvPolynomial.X 3 - MvPolynomial.X 2) * r, 1;
      -saddlePoly n (MvPolynomial.X 0) (MvPolynomial.X 2) (MvPolynomial.X 3)
        - saddlePoly n (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.X 3)
        + (MvPolynomial.X 0 - MvPolynomial.X 1) * r, 1],
    !![-1, 1;
      -saddlePoly n (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2)
        - saddlePoly n (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.X 3)
        + (MvPolynomial.X 0 - MvPolynomial.X 3) * r,
      -saddlePoly n (MvPolynomial.X 0) (MvPolynomial.X 2) (MvPolynomial.X 3)
        - saddlePoly n (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 3)
        + (MvPolynomial.X 2 - MvPolynomial.X 1) * r])

/-- The factorization `C(N₀)` of the two arcs `a₁` from `x₄` to `x₁` and `a₂` from `x₂` to `x₃`,
over the polynomial ring in `x₁ = X 0`, …, `x₄ = X 3`: the factorization of the oriented
resolution with the marks `x₁`, `x₃` on its outgoing ends and `x₂`, `x₄` on its incoming ones.
Its even part has the basis `∅, a₁a₂` and its odd part the basis `a₁, a₂`. -/
noncomputable def saddleSource (n : ℕ) :
    GradedFactorization (Fin 4) n (crossingPotential n 0 2 1 3) :=
  resolutionZero n 0 2 1 3

/-- The factorization `C(N₁)` of the two arcs `b₁` from `x₂` to `x₁` and `b₂` from `x₄` to `x₃`:
the factorization of the oriented resolution with the marks `x₁`, `x₃` on its outgoing ends and
`x₄`, `x₂` on its incoming ones, given by the same matrices and degrees, and written over the
potential of `C(N₀)`, which is the same polynomial. Its even part has the basis `∅, b₁b₂` and its
odd part the basis `b₁, b₂`. -/
noncomputable def saddleTargetArcs (n : ℕ) :
    GradedFactorization (Fin 4) n (crossingPotential n 0 2 1 3) :=
  GradedFactorization.ofMatrix ![0, 2 - 2 * (n : ℤ)] ![1 - (n : ℤ), 1 - n]
    (resolutionZeroMatrices n (MvPolynomial.X 0) (MvPolynomial.X 2) (MvPolynomial.X 3)
      (MvPolynomial.X 1)).1
    (resolutionZeroMatrices n (MvPolynomial.X 0) (MvPolynomial.X 2) (MvPolynomial.X 3)
      (MvPolynomial.X 1)).2
    (hasDegree_resolutionZeroMatrices_fst n _ _ _ _) (hasDegree_resolutionZeroMatrices_snd n _ _ _ _)
    ((resolutionZeroMatrices_snd_mul_fst n _ _ _ _).trans (by unfold crossingPotential; ring_nf))
    ((resolutionZeroMatrices_fst_mul_snd n _ _ _ _).trans (by unfold crossingPotential; ring_nf))

/-- The factorization `C(N₁)⟨1⟩`: the module, the basis and the degrees of `C(N₁)`, with the
parity of every basis element raised by one and the differential replaced by its negative, so
that its even part is the odd part of `C(N₁)` and its odd part the even part of `C(N₁)`. -/
noncomputable def saddleTargetShifted (n : ℕ) :
    GradedFactorization (Fin 4) n (crossingPotential n 0 2 1 3) where
  carrier := (saddleTargetArcs n).carrier
  Gen := (saddleTargetArcs n).Gen
  basis := (saddleTargetArcs n).basis
  parity g := (saddleTargetArcs n).parity g + 1
  deg := (saddleTargetArcs n).deg
  d := -(saddleTargetArcs n).d
  d_graded := by
    intro g h
    refine ⟨fun hne => ?_, by simpa using ((saddleTargetArcs n).d_graded g h).2.neg⟩
    have h0 := ((saddleTargetArcs n).d_graded g h).1 fun e => hne (congrArg (· + 1) e)
    simp [h0]
  d_sq m := by simp [(saddleTargetArcs n).d_sq]

/-- The factorization `C(N₁)⟨1⟩{1 - n}`: the factorization of the two arcs `b₁`, `b₂` shifted in
parity, with all degrees raised by `1 - n`. Its even part has the basis `b₁, b₂`, the second
summand of its module, and its odd part the basis `∅, b₁b₂`, the first summand. -/
noncomputable def saddleTarget (n : ℕ) :
    GradedFactorization (Fin 4) n (crossingPotential n 0 2 1 3) :=
  (saddleTargetShifted n).gradingShift (1 - n)

/-- The homomorphism `η : C(N₀) → C(N₁)⟨1⟩{1 - n}` of the saddle cobordism from the pair of arcs
`N₀`, from `x₄` to `x₁` and from `x₂` to `x₃`, to the pair of arcs `N₁`, from `x₂` to `x₁` and
from `x₄` to `x₃`, for a polynomial `r` homogeneous of degree `2 (n - 2)`, each variable having
degree `2`. On the even part of `C(N₀)`, with basis `∅, a₁a₂`, it is the matrix `η₀` with values
in the even part of the target, with basis `b₁, b₂`; on the odd part, with basis `a₁, a₂`, it is
the matrix `η₁` with values in the odd part of the target, with basis `∅, b₁b₂`.

See more: khovanov-rozansky-matrix-factorizations-i p.95
See more: khovanov-rozansky-matrix-factorizations-i p.96
See more: khovanov-rozansky-matrix-factorizations-i p.97
See more: khovanov-rozansky-matrix-factorizations-i p.96
See more: khovanov-rozansky-matrix-factorizations-i p.97
Convention: the variables `x₁, …, x₄` are `X 0, …, X 3`; the polynomials `e_{ijk}` carry a factor `1 / 2`, with which `η` commutes with the differentials (how this compares with the printed formula is unchecked); for `n = 0`, outside the source, they are `0`. -/
noncomputable def saddleMap (n : ℕ) (r : MvPolynomial (Fin 4) ℚ)
    (hr : HasDegree r (2 * (n : ℤ) - 4)) : saddleSource n ⟶ saddleTarget n :=
  ⟨Matrix.toLin' (Matrix.fromBlocks 0 (saddleMatrices n r).2 (saddleMatrices n r).1 0),
    isGradedMap_toLin'_fromBlocks_shift (Sum.elim ![0, 2 - 2 * (n : ℤ)] ![1 - (n : ℤ), 1 - n])
      (fun g => Sum.elim ![0, 2 - 2 * (n : ℤ)] ![1 - (n : ℤ), 1 - n] g + (1 - n)) _ _
      (hasDegree_saddleShape_fst n (e := saddlePoly n) (κ := 1)
        (fun _ _ _ hx hy hz => hasDegree_C_mul_tripleGeomSum n (1 / 2) hx hy hz) HasDegree.one hr
        (HasDegree.X 0) (HasDegree.X 1) (HasDegree.X 2) (HasDegree.X 3))
      (hasDegree_saddleShape_snd n (e := saddlePoly n) (κ := 1)
        (fun _ _ _ hx hy hz => hasDegree_C_mul_tripleGeomSum n (1 / 2) hx hy hz) HasDegree.one hr
        (HasDegree.X 0) (HasDegree.X 1) (HasDegree.X 2) (HasDegree.X 3)),
    toLin'_fromBlocks_comp_neg
      (saddleShape_snd_mul n (saddlePoly n) (MvPolynomial.C (1 / 2)) 1 two_mul_C_half
        (fun _ _ _ => rfl) r _ _ _ _)
      (saddleShape_fst_mul n (saddlePoly n) (MvPolynomial.C (1 / 2)) 1 two_mul_C_half
        (fun _ _ _ => rfl) r _ _ _ _)⟩

end KhovanovRozansky

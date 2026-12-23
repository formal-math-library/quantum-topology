import Canon.MatrixFactorization.Koszul
import Canon.MatrixFactorization.Operations
import Canon.MatrixFactorization.OfMatrix
import Canon.Lemmas.KhovanovRozansky.Degree

/-!
# The factorizations of an arc, of a circle and of the resolutions of a crossing

Khovanov and Rozansky attach to an arc between two marks a Koszul factorization of rank one, to a
circle without marks the cohomology ring of a projective space placed in odd parity, and to each
of the two resolutions of a crossing a factorization of rank two.

## Main definitions

* `KhovanovRozansky.arcFactorizationB`: the factorization `L^i_j` of an arc from the mark `j` to
  the mark `i`.
* `KhovanovRozansky.circleFactorizationB`: the factorization `A⟨1⟩` of a circle without marks,
  over `ℚ`; `KhovanovRozansky.loopFactor` extends its scalars to the variables at other marks.
* `KhovanovRozansky.resolutionZero`, `KhovanovRozansky.resolutionOne`: the factorizations of the
  oriented resolution `Γ⁰` of a crossing and of the resolution `Γ¹` with a wide edge.
-/

open MatrixFactorization

namespace KhovanovRozansky

variable {ι : Type}

/-- The factorization `L^i_j` of an arc oriented from the mark `j` to the mark `i`: the Koszul
factorization `R → R{1 - n} → R` of the potential `xᵢⁿ⁺¹ - xⱼⁿ⁺¹` whose first map is multiplication
by `π_{ij}` and whose second map is multiplication by `xᵢ - xⱼ`.

See more: khovanov-rozansky-matrix-factorizations-i p.49
See more: khovanov-rozansky-matrix-factorizations-i p.46 -/
noncomputable def arcFactorizationB (n : ℕ) (i j : ι) :
    GradedFactorization ι n
      ((MvPolynomial.X i : MvPolynomial ι ℚ) ^ (n + 1) - MvPolynomial.X j ^ (n + 1)) :=
  (koszul n (arcPoly n (MvPolynomial.X i) (MvPolynomial.X j))
    (MvPolynomial.X i - MvPolynomial.X j) (2 * n)
    (hasDegree_arcPoly n (HasDegree.X i) (HasDegree.X j))
    (((HasDegree.X i).sub (HasDegree.X j)).congr (by ring))).ofEq
      (by rw [arcPoly_mul_sub])

/-- The factorization `A⟨1⟩` of an oriented circle without marks, a 2-periodic complex of graded
rational vector spaces.  There are no variables, so the ground ring is the polynomial ring in no
variables, which is `ℚ`, and the potential is `0`.  The space is the algebra `A = ℚ[X]/(Xⁿ)`, on
the basis `1, X, …, Xⁿ⁻¹`, all of it in parity `1`, with `Xⁱ` in degree `2 i + 1 - n`, and the
differential is zero.

See more: khovanov-rozansky-matrix-factorizations-i p.46
See more: khovanov-rozansky-matrix-factorizations-i p.40
Convention: `ℚ` is written as the polynomial ring in the variables of the empty type; for `n = 0`, outside the source's range `n ≥ 1`, the complex is zero. -/
noncomputable def circleFactorizationB (n : ℕ) : GradedFactorization Empty n 0 :=
  GradedFactorization.zeroDifferential Empty n (Fin n) (fun _ => 1)
    (fun i => 2 * (i : ℤ) + 1 - n)

/-- The factor that a loop without marks contributes to a tensor product over the polynomial ring
in the variables `ι` of the marks elsewhere: `A⟨1⟩` with the scalars extended from `ℚ` to that
ring, on the same basis with the same parities and degrees and with zero differential. -/
noncomputable def loopFactor (ι : Type) (n : ℕ) : GradedFactorization ι n 0 :=
  GradedFactorization.zeroDifferential ι n (Fin n) (circleFactorizationB n).parity
    (circleFactorizationB n).deg

/-- The potential of a crossing, and of a wide edge, with marks `i₁`, `i₂` on the outgoing and
`i₃`, `i₄` on the incoming strands: `x₁ⁿ⁺¹ + x₂ⁿ⁺¹ - x₃ⁿ⁺¹ - x₄ⁿ⁺¹`. -/
noncomputable def crossingPotential (n : ℕ) (i₁ i₂ i₃ i₄ : ι) : MvPolynomial ι ℚ :=
  MvPolynomial.X i₁ ^ (n + 1) + MvPolynomial.X i₂ ^ (n + 1) - MvPolynomial.X i₃ ^ (n + 1)
    - MvPolynomial.X i₄ ^ (n + 1)

/-- The factorization `C(Γ⁰)` of the oriented resolution of a crossing, with marks `i₁`, `i₂` on
the outgoing strands and `i₃`, `i₄` on the incoming ones, the arcs running from `i₄` to `i₁` and
from `i₃` to `i₂`. It is given by the matrices `P₀`, `P₁` in a basis `1, ab` of the even part, of
degrees `0` and `2 - 2 n`, and a basis `a, b` of the odd part, of degrees `1 - n` and `1 - n`;
this is the matrix form of the tensor product of the factorizations of the two arcs.

See more: khovanov-rozansky-matrix-factorizations-i p.50
See more: khovanov-rozansky-matrix-factorizations-i p.51 -/
noncomputable def resolutionZero (n : ℕ) (i₁ i₂ i₃ i₄ : ι) :
    GradedFactorization ι n (crossingPotential n i₁ i₂ i₃ i₄) :=
  GradedFactorization.ofMatrix ![0, 2 - 2 * (n : ℤ)] ![1 - (n : ℤ), 1 - n]
    (resolutionZeroMatrices n (MvPolynomial.X i₁) (MvPolynomial.X i₂) (MvPolynomial.X i₃)
      (MvPolynomial.X i₄)).1
    (resolutionZeroMatrices n (MvPolynomial.X i₁) (MvPolynomial.X i₂) (MvPolynomial.X i₃)
      (MvPolynomial.X i₄)).2
    (hasDegree_resolutionZeroMatrices_fst n _ _ _ _) (hasDegree_resolutionZeroMatrices_snd n _ _ _ _)
    ((resolutionZeroMatrices_snd_mul_fst n _ _ _ _).trans (by unfold crossingPotential; ring_nf))
    ((resolutionZeroMatrices_fst_mul_snd n _ _ _ _).trans (by unfold crossingPotential; ring_nf))

/-- The factorization `C(Γ¹)` of the resolution of a crossing with a wide edge, with marks `i₁`,
`i₂` on the outgoing edges and `i₃`, `i₄` on the incoming ones: the factorization of the wide
edge, the Koszul factorization of the pairs `(u₁, x₁ + x₂ - x₃ - x₄)` and `(u₂, x₁ x₂ - x₃ x₄)`
with the grading shifted down by `1`. It is given by the matrices `Q₁`, `Q₂` in a basis of the
even part of degrees `-1` and `3 - 2 n` and a basis of the odd part of degrees `-n` and `2 - n`.

See more: khovanov-rozansky-matrix-factorizations-i p.49
See more: khovanov-rozansky-matrix-factorizations-i p.51 -/
noncomputable def resolutionOne (n : ℕ) (i₁ i₂ i₃ i₄ : ι) :
    GradedFactorization ι n (crossingPotential n i₁ i₂ i₃ i₄) :=
  (GradedFactorization.ofMatrix ![0, 4 - 2 * (n : ℤ)] ![1 - (n : ℤ), 3 - n]
    (resolutionOneMatrices n (MvPolynomial.X i₁) (MvPolynomial.X i₂) (MvPolynomial.X i₃)
      (MvPolynomial.X i₄)).1
    (resolutionOneMatrices n (MvPolynomial.X i₁) (MvPolynomial.X i₂) (MvPolynomial.X i₃)
      (MvPolynomial.X i₄)).2
    (hasDegree_resolutionOneMatrices_fst n _ _ _ _) (hasDegree_resolutionOneMatrices_snd n _ _ _ _)
    ((resolutionOneMatrices_snd_mul_fst n _ _ _ _).trans (by unfold crossingPotential; ring_nf))
    ((resolutionOneMatrices_fst_mul_snd n _ _ _ _).trans (by unfold crossingPotential; ring_nf))).gradingShift
      (-1)

end KhovanovRozansky

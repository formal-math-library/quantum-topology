/-
The big cell of `GL₃` in coordinates.
-/
import Canon.Lemmas.AlgebraicGroup.GLThree.Torus

/-!
# The big cell of `GL₃` in coordinates

The big cell `U⁻ T U⁺` of `GL₃` has the coordinate ring `k[ℤ³][y_r : r a root]`. Its comorphism
`bigCell k` sends the generic matrix to the product `L D U` of a lower unitriangular matrix, the
diagonal matrix of the characters `e₁, e₂, e₃` and an upper unitriangular matrix
(`bigCell_x`).
-/

noncomputable section

open HopfAlgebra TensorProduct RootPairingExamples

namespace HopfAlgebra.GLThree

variable (k : Type) [CommRing k]

/-- The coordinate ring `k[ℤ³][y_r]` of the big cell `U⁻ × T × U⁺` of `GL₃`. -/
abbrev LG := MvPolynomial (Fin 6) (AddMonoidAlgebra k XG)

/-- The comorphism of the big cell of `GL₃`: the product of the root subgroups of the negative
roots `-α, -β, -(α + β)`, the torus and the root subgroups of the positive roots
`α, β, α + β`. -/
abbrev bigCell : GL3 k →ₐ[k] LG k :=
  bigCellMap (torusGL3 k : GL3 k →ₐ[k] AddMonoidAlgebra k XG) (rootHomGL3 k) [3, 4, 5] [0, 1, 2]

/-- The character `χ` as a function on the big cell. -/
abbrev cs (χ : XG) : LG k := MvPolynomial.C (AddMonoidAlgebra.single χ 1)

variable {k}

/-- On the big cell of `GL₃`, the functions `cs k χ` and `cs k (-χ)` of a character and of its
negative are inverse to each other. -/
lemma cs_mul_neg (χ : XG) : cs k χ * cs k (-χ) = 1 := by
  rw [← map_mul, single_mul_neg, map_one]

variable (k) in
/-- The generic matrix of the big cell, `L D U` with `L = (1 0 0; y₃ 1 0; y₅ y₄ 1)`,
`D = diag(e₁, e₂, e₃)` and `U = (1 y₀ y₀y₁ + y₂; 0 1 y₁; 0 0 1)`. -/
def bigCellMatrix : Fin 3 → Fin 3 → LG k :=
  ![![cs k (e 0), cs k (e 0) * MvPolynomial.X 0,
      cs k (e 0) * (MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 2)],
    ![MvPolynomial.X 3 * cs k (e 0), MvPolynomial.X 3 * cs k (e 0) * MvPolynomial.X 0 + cs k (e 1),
      MvPolynomial.X 3 * cs k (e 0) * (MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 2) +
        cs k (e 1) * MvPolynomial.X 1],
    ![MvPolynomial.X 5 * cs k (e 0),
      MvPolynomial.X 5 * cs k (e 0) * MvPolynomial.X 0 + MvPolynomial.X 4 * cs k (e 1),
      MvPolynomial.X 5 * cs k (e 0) * (MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 2) +
        MvPolynomial.X 4 * cs k (e 1) * MvPolynomial.X 1 + cs k (e 2)]]

/-- The big cell of `GL₃` in coordinates: the generic matrix goes to `L D U`. -/
lemma bigCell_x (i j : Fin 3) : bigCell k (x i j) = bigCellMatrix k i j := by
  simp only [bigCell, bigCellMap, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one]
  change ((_ * _ * _ : Points k (GL3 k) (LG k)).val.ofConv) (x i j) = _
  simp only [mul_val, Fin.sum_univ_three, rootPoint_rootHomGL3_x, torusPoint_torusGL3_x]
  fin_cases i <;> fin_cases j <;>
    simp [elementary, pos, bigCellMatrix, e] <;> ring1

end HopfAlgebra.GLThree

import Canon.BorderedFloer.TorusAlgebra

/-!
# Tests for the torus algebra
-/

namespace BorderedFloer.TorusAlgebraTest

open BorderedFloer TorusAlgebra

/-- The idempotents are orthogonal and sum to one. -/
theorem idempotents :
    ι 0 * ι 0 = ι 0 ∧ ι 1 * ι 1 = ι 1 ∧ ι 0 * ι 1 = 0 ∧ ι 1 * ι 0 = 0 ∧ ι 0 + ι 1 = 1 ∧
      ι 0 ≠ 0 ∧ ι 1 ≠ 0 := by decide +kernel

/-- The idempotents at the two ends of the six Reeb elements. -/
theorem ends :
    ι 0 * ρ {1} * ι 1 = ρ {1} ∧ ι 1 * ρ {2} * ι 0 = ρ {2} ∧ ι 0 * ρ {3} * ι 1 = ρ {3} ∧
      ι 0 * ρ {1, 2} * ι 0 = ρ {1, 2} ∧ ι 1 * ρ {2, 3} * ι 1 = ρ {2, 3} ∧
      ι 0 * ρ {1, 2, 3} * ι 1 = ρ {1, 2, 3} := by decide +kernel

/-- The four products of Reeb elements that do not vanish. -/
theorem products :
    ρ {1} * ρ {2} = ρ {1, 2} ∧ ρ {2} * ρ {3} = ρ {2, 3} ∧ ρ {1} * ρ {2, 3} = ρ {1, 2, 3} ∧
      ρ {1, 2} * ρ {3} = ρ {1, 2, 3} ∧ ρ {1} * ρ {2} * ρ {3} = ρ {1, 2, 3} := by decide +kernel

/-- The relations of the quiver, and other products that vanish. -/
theorem relations :
    ρ {2} * ρ {1} = 0 ∧ ρ {3} * ρ {2} = 0 ∧ ρ {1} * ρ {3} = 0 ∧ ρ {3} * ρ {1} = 0 ∧
      ρ {2, 3} * ρ {2} = 0 ∧ ρ {1, 2} * ρ {1} = 0 ∧ ρ {1, 2} * ρ {1, 2} = 0 ∧
      ρ {2, 3} * ρ {2, 3} = 0 := by decide +kernel

/-- The six Reeb elements and the two idempotents are a basis. -/
theorem basis (a : TorusAlgebra) :
    a = (if (e₀ a) = 1 then ι 0 else 0) + (if (e₁ a) = 1 then ι 1 else 0) +
      (if (r₁ a) = 1 then ρ {1} else 0) + (if (r₂ a) = 1 then ρ {2} else 0) +
      (if (r₃ a) = 1 then ρ {3} else 0) + (if (r₁₂ a) = 1 then ρ {1, 2} else 0) +
      (if (r₂₃ a) = 1 then ρ {2, 3} else 0) + (if (r₁₂₃ a) = 1 then ρ {1, 2, 3} else 0) := by
  rw [← ofCoeffs_coeff a]
  simp only [e₀_ofCoeffs, e₁_ofCoeffs, r₁_ofCoeffs, r₂_ofCoeffs, r₃_ofCoeffs, r₁₂_ofCoeffs,
    r₂₃_ofCoeffs, r₁₂₃_ofCoeffs]
  generalize (e₀ a) = x₀, e₁ a = x₁, r₁ a = y₁, r₂ a = y₂, r₃ a = y₃, r₁₂ a = y₁₂, r₂₃ a = y₂₃,
    (r₁₂₃ a) = y₁₂₃
  revert x₀ x₁ y₁ y₂ y₃ y₁₂ y₂₃ y₁₂₃
  decide +kernel

/-- The algebra has characteristic two. -/
theorem add_self : ∀ a : TorusAlgebra, a + a = 0 := fun a => by
  simp [add_def, zero_def, CharTwo.add_self_eq_zero]

/-- The six Reeb elements are different and not zero. -/
theorem reeb_injective :
    ([ρ {1}, ρ {2}, ρ {3}, ρ {1, 2}, ρ {2, 3}, ρ {1, 2, 3}, 0] : List TorusAlgebra).Nodup := by
  decide +kernel

/-- Runs that meet the label of the base point, or are not runs, give nothing. -/
theorem no_other_reeb :
    ρ {0} = 0 ∧ ρ {1, 3} = 0 ∧ ρ {0, 1} = 0 ∧ ρ {3, 0} = 0 ∧
      ρ {0, 1, 2, 3} = 0 := by decide +kernel

/-- The empty set names the unit, the label of an edge without Reeb chord. -/
theorem rho_empty : ρ ∅ = 1 ∧ ρ ∅ = ι 0 + ι 1 ∧ ρ ∅ * ρ {1, 2} = ρ {1, 2} := by decide +kernel

/-- The unit is the sum of the idempotents, so a Reeb element is fixed by it. -/
theorem unit_mul : 1 * ρ {2} = ρ {2} ∧ ρ {2} * 1 = ρ {2} ∧ (1 : TorusAlgebra) ≠ ι 0 := by decide +kernel

/-- In the one-strand diagrams the Reeb element of a run is the matrix unit of its ends, and an
idempotent is the sum of the two diagrams at a matched pair. -/
theorem matrix_units :
    (ρ {1}).1 = Matrix.single 0 1 1 ∧ (ρ {2}).1 = Matrix.single 1 2 1 ∧
      (ρ {3}).1 = Matrix.single 2 3 1 ∧ (ρ {1, 2}).1 = Matrix.single 0 2 1 ∧
      (ρ {2, 3}).1 = Matrix.single 1 3 1 ∧ (ρ {1, 2, 3}).1 = Matrix.single 0 3 1 ∧
      (ι 0).1 = Matrix.single 0 0 1 + Matrix.single 2 2 1 ∧
      (ι 1).1 = Matrix.single 1 1 1 + Matrix.single 3 3 1 := by decide +kernel

/-- A matrix is in the torus algebra exactly when it is a combination of the eight elements: the
longest chord is one, a chord against the order and one of two matched idempotent diagrams are
not. -/
theorem mem_torusSubalgebra_examples :
    (Matrix.single 0 3 1 : Matrix (Fin 4) (Fin 4) (ZMod 2)) ∈ torusSubalgebra ∧
      (Matrix.single 1 0 1 : Matrix (Fin 4) (Fin 4) (ZMod 2)) ∉ torusSubalgebra ∧
      (Matrix.single 0 0 1 : Matrix (Fin 4) (Fin 4) (ZMod 2)) ∉ torusSubalgebra ∧
      (Matrix.single 1 1 1 + Matrix.single 3 3 1 : Matrix (Fin 4) (Fin 4) (ZMod 2)) ∈
        torusSubalgebra :=
  ⟨matrix_units.2.2.2.2.2.1 ▸ (ρ {1, 2, 3}).2,
    fun h => absurd (h.1 1 0 (by decide)) (by decide +kernel),
    fun h => absurd h.2.1 (by decide +kernel),
    matrix_units.2.2.2.2.2.2.2 ▸ (ι 1).2⟩

/-- The product of the algebra is that of matrices: `E₀₁E₁₂ = E₀₂` is `ρ₁ρ₂ = ρ₁₂`. -/
theorem products_torusSubalgebra :
    (Matrix.single 0 1 1 * Matrix.single 1 2 1 : Matrix (Fin 4) (Fin 4) (ZMod 2)) =
        Matrix.single 0 2 1 ∧
      Matrix.single 0 2 1 ∈ torusSubalgebra ∧
      (ρ {1} * ρ {2}).1 = (ρ {1}).1 * (ρ {2}).1 :=
  ⟨by decide +kernel, (ρ {1, 2}).2 |> fun h => by
    rwa [show (ρ {1, 2}).1 = Matrix.single 0 2 1 from matrix_units.2.2.2.1] at h, rfl⟩

/-- The product of the grading group of quadruples `(m; a, b, c)`, written with `2m` in place of
`m` so that all entries are integers. -/
def doubledGradingMul (g h : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ :=
  (g.1 + h.1 + (g.2.1 * h.2.2.1 - g.2.2.1 * h.2.1) + (g.2.2.1 * h.2.2.2 - g.2.2.2 * h.2.2.1),
    g.2.1 + h.2.1, g.2.2.1 + h.2.2.1, g.2.2.2 + h.2.2.2)

/-- The grading of the Reeb element of a run, with `2m` in place of `m`: `m = -1/2` and the
multiplicities of the three regions. -/
def doubledGrading (S : Finset (ZMod 4)) : ℤ × ℤ × ℤ × ℤ :=
  (-1, if 1 ∈ S then 1 else 0, if 2 ∈ S then 1 else 0, if 3 ∈ S then 1 else 0)

/-- The six runs. -/
def runs : List (Finset (ZMod 4)) := [{1}, {2}, {3}, {1, 2}, {2, 3}, {1, 2, 3}]

/-- The values `(-1/2; 1, 0, 0)`, `(-1/2; 0, 1, 0)` and `(-1/2; 0, 0, 1)` at `ρ₁, ρ₂, ρ₃` grade the
algebra: a product of two Reeb elements that does not vanish is a Reeb element, of the product
grading. -/
theorem products_graded :
    ∀ S ∈ runs, ∀ T ∈ runs, ρ S * ρ T ≠ 0 →
      ∃ U ∈ runs, ρ S * ρ T = ρ U ∧
        doubledGrading U = doubledGradingMul (doubledGrading S) (doubledGrading T) := by
  decide +kernel

/-- The grading forbids the products in the wrong order: no element has the grading of `ρ₂ρ₁` or
of `ρ₃ρ₂`. -/
theorem products_reversed_ungraded :
    ∀ U ∈ runs, doubledGrading U ≠ doubledGradingMul (doubledGrading {2}) (doubledGrading {1}) ∧
      doubledGrading U ≠ doubledGradingMul (doubledGrading {3}) (doubledGrading {2}) := by
  decide +kernel

end BorderedFloer.TorusAlgebraTest

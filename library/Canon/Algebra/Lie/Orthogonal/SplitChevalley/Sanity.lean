import Canon.Algebra.Lie.Orthogonal.SplitChevalley

namespace TypeBOneChevalleySanity

open Matrix LieAlgebra.Orthogonal

/-- The basis vector `v` (index `inr (inl 0)`) of the vector module of split `so_3` over `ℚ`.

See more: Chmutov, Duzhin, Mostovoy, Introduction to Vassiliev knot invariants, Appendix A.1.1,
pdf pp. 463–464.
Catalogue: qt-con-vector-representation-of-so-n-as-a-link-colour. -/
abbrev vecV : Unit ⊕ Fin 1 ⊕ Fin 1 → ℚ := Pi.single (Sum.inr (Sum.inl 0)) 1

/-- The basis vector `u` (index `inl ()`) of the vector module of split `so_3` over `ℚ`.

See more: Chmutov, Duzhin, Mostovoy, Introduction to Vassiliev knot invariants, Appendix A.1.1,
pdf pp. 463–464.
Catalogue: qt-con-vector-representation-of-so-n-as-a-link-colour. -/
abbrev vecU : Unit ⊕ Fin 1 ⊕ Fin 1 → ℚ := Pi.single (Sum.inl ()) 1

/-- The basis vector `v'` (index `inr (inr 0)`) of the vector module of split `so_3` over `ℚ`.

See more: Chmutov, Duzhin, Mostovoy, Introduction to Vassiliev knot invariants, Appendix A.1.1,
pdf pp. 463–464.
Catalogue: qt-con-vector-representation-of-so-n-as-a-link-colour. -/
abbrev vecV' : Unit ⊕ Fin 1 ⊕ Fin 1 → ℚ := Pi.single (Sum.inr (Sum.inr 0)) 1

/-- A mis-reading fails: with the coroot normalised to weight `1` on `v` (`diag(0; 1; -1)`, the
vector module read as having highest weight `ϖ_1`), the relation `[e, f] = h` does not hold.
See more: Chmutov, Duzhin, Mostovoy, Introduction to Vassiliev knot invariants, Appendix A.1.1,
pdf pp. 463–464.
Catalogue: qt-con-vector-representation-of-so-n-as-a-link-colour. -/
theorem not_weight_one :
    soThreeE ℚ * soThreeF ℚ - soThreeF ℚ * soThreeE ℚ ≠
      diagonal (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => -1))) := by
  intro h
  have := congrFun (congrFun h (Sum.inr (Sum.inl 0))) (Sum.inr (Sum.inl 0))
  simp [soThreeE, soThreeF, mul_apply] at this

section SoFive

/-- The basis vector with index `a` of the vector module `ℚ⁵` of split `so_5`.

See more: Chmutov, Duzhin, Mostovoy, Introduction to Vassiliev knot invariants, Appendix A.1.1,
pdf pp. 463–464.
Catalogue: qt-con-vector-representation-of-so-n-as-a-link-colour. -/
abbrev vec5 (a : Unit ⊕ Fin 2 ⊕ Fin 2) : Unit ⊕ Fin 2 ⊕ Fin 2 → ℚ := Pi.single a 1

/-- The four further root vectors of split `so_5` have the weights of the roots `ε_0 = α_0 + α_1`,
`ε_0 + ε_1 = α_0 + 2α_1` and their negatives: `(⟨β, h_0⟩, ⟨β, h_1⟩) = (1, 0), (0, 2), (-1, 0),
(0, -2)`.
See more: Chmutov, Duzhin, Mostovoy, Introduction to Vassiliev knot invariants, Appendix A.1.1,
pdf pp. 463–464.
Catalogue: qt-con-vector-representation-of-so-n-as-a-link-colour. -/
theorem so5_root_weights :
    soFiveH ℚ 0 * soFiveX ℚ - soFiveX ℚ * soFiveH ℚ 0 = soFiveX ℚ ∧
      soFiveH ℚ 1 * soFiveX ℚ - soFiveX ℚ * soFiveH ℚ 1 = 0 ∧
      soFiveH ℚ 0 * soFiveX2 ℚ - soFiveX2 ℚ * soFiveH ℚ 0 = 0 ∧
      soFiveH ℚ 1 * soFiveX2 ℚ - soFiveX2 ℚ * soFiveH ℚ 1 = (2 : ℚ) • soFiveX2 ℚ ∧
      soFiveH ℚ 0 * soFiveY ℚ - soFiveY ℚ * soFiveH ℚ 0 = -soFiveY ℚ ∧
      soFiveH ℚ 1 * soFiveY2 ℚ - soFiveY2 ℚ * soFiveH ℚ 1 = (-2 : ℚ) • soFiveY2 ℚ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [soFiveH, soFiveX, soFiveX2, soFiveY, soFiveY2, mul_apply, Fintype.sum_sum_type,
      Matrix.single_apply, Fin.sum_univ_two] <;> norm_num

/-- A mis-reading fails: split `so_5` is not simply laced, so the short-root Serre relation needs
the exponent `2`: `⁅e_1, ⁅e_1, e_0⁆⁆ ≠ 0` (an `A_2`-type relation would say `= 0`).
See more: Chmutov, Duzhin, Mostovoy, Introduction to Vassiliev knot invariants, Appendix A.1.1,
pdf pp. 463–464.
Catalogue: qt-con-vector-representation-of-so-n-as-a-link-colour. -/
theorem so5_serre_exponent :
    soFiveE ℚ 1 * (soFiveE ℚ 1 * soFiveE ℚ 0 - soFiveE ℚ 0 * soFiveE ℚ 1) -
      (soFiveE ℚ 1 * soFiveE ℚ 0 - soFiveE ℚ 0 * soFiveE ℚ 1) * soFiveE ℚ 1 ≠ 0 := by
  intro h
  have := congrFun (congrFun h (.inr (.inl 0))) (.inr (.inr 1))
  simp [soFiveE, mul_apply, Fintype.sum_sum_type, Matrix.single_apply, Fin.sum_univ_two] at this

end SoFive

end TypeBOneChevalleySanity

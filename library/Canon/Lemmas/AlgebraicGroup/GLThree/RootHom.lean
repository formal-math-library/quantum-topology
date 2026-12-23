/-
The root subgroups of `GL₃` are root homomorphisms.
-/
import Canon.Lemmas.AlgebraicGroup.GLThree.Torus

/-!
# The root subgroups of `GL₃` are root homomorphisms

For each of the six roots `e_a - e_b` of `GL₃` the one-parameter subgroup `y ↦ 1 + y E_{ab}`
(`rootHomGL3 k r`) is a root homomorphism for the diagonal torus: it is a closed immersion of the
additive group, it is additive, and the torus acts on it through the root
(`HopfAlgebra.IsRootHom`).
-/

noncomputable section

open HopfAlgebra TensorProduct RootPairingExamples

namespace HopfAlgebra.GLThree

variable {k : Type} [CommRing k]

/-- The one-parameter subgroup `y ↦ 1 + y E_{ab}` of `GL₃` is a root homomorphism for the root
`e_a - e_b` of the diagonal torus. -/
theorem isRootHom_gl3 (r : Fin 6) :
    IsRootHom (torusGL3 k : GL3 k →ₐ[k] AddMonoidAlgebra k XG) (gl3.root r)
      (rootHomGL3 k r) := by
  refine ⟨fun p => ⟨Polynomial.aeval (x (pos r).1 (pos r).2) p, ?_⟩, ?_, ?_⟩
  · rw [← Polynomial.aeval_algHom_apply, rootHomGL3_x]
    have hX : elementary (pos r) (Polynomial.X : Polynomial k) (pos r).1 (pos r).2 =
        Polynomial.X := by
      fin_cases r <;> simp [elementary, pos]
    rw [hX]
    exact Polynomial.aeval_X_left_apply p
  · refine point_ext fun i j => ?_
    simp only [mul_val, Fin.sum_univ_three, rootPoint_rootHomGL3_x]
    fin_cases r <;> fin_cases i <;> fin_cases j <;> simp [elementary, pos] <;> ring1
  · rw [mul_inv_eq_iff_eq_mul]
    refine point_ext fun i j => ?_
    have hα : universalTorusPoint k XG (Multiplicative.ofAdd (gl3.root r)) *
        universalTorusPoint k XG (Multiplicative.ofAdd (e (pos r).2)) =
        universalTorusPoint k XG (Multiplicative.ofAdd (e (pos r).1)) := by
      rw [← map_mul, ← ofAdd_add, gl3_root_eq, sub_add_cancel]
    simp only [mul_val, Fin.sum_univ_three, rootPoint_rootHomGL3_x, torusPoint_torusGL3_x]
    fin_cases r <;> fin_cases i <;> fin_cases j <;>
      simp [elementary, pos] at hα ⊢ <;>
      first | ring1 | linear_combination Polynomial.X * hα | linear_combination -Polynomial.X * hα

end HopfAlgebra.GLThree

/-
The trace on the Lie algebra of the circle group.
-/
import Canon.Geometry.Manifold.ChernSimons.Action

/-!
# The trace on `u(1)`

`ComplementaryLemmas.circleTrace`: the Lie algebra `u(1) = iℝ` of complex numbers as `1 × 1` matrices, with
the one generator `i`, for which `Tr(i i) = -1`.
-/

open ChernSimons

noncomputable section

attribute [local instance] LieRing.ofAssociativeRing

namespace ComplementaryLemmas

/-- The trace on `u(1) = iℝ`, written as `ℝ`. -/
def circleTrace : GaugeTrace ℝ (Fin 1) where
  form := -LinearMap.mul ℝ ℝ
  basis := Module.Basis.singleton (Fin 1) ℝ
  exists_realisation := by
    refine ⟨1, { toFun := fun x ↦ Matrix.of fun _ _ ↦ x * Complex.I
                 map_add' := fun x y ↦ by ext; simp [add_mul]
                 map_smul' := fun x y ↦ by ext; simp [mul_assoc]
                 map_lie' := fun {x y} ↦ by
                  ext
                  simp [LieRing.of_associative_ring_bracket, Matrix.mul_apply, mul_comm] }, ?_, ?_⟩
    · refine (linearIndependent_subsingleton_index_iff _).2 fun i h ↦ ?_
      simpa using congrFun (congrFun h 0) 0
    · intro x y
      simp only [LinearMap.neg_apply, LinearMap.mul_apply', Complex.ofReal_neg, Complex.ofReal_mul,
        LieHom.coe_mk, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply,
        Finset.univ_unique, Finset.sum_const, Finset.card_singleton, one_smul]
      linear_combination (-x * y : ℂ) * Complex.I_mul_I
  isOrthonormal := ⟨fun _ ↦ Or.inr (by simp), fun i j h ↦ (h (Subsingleton.elim i j)).elim⟩

end ComplementaryLemmas

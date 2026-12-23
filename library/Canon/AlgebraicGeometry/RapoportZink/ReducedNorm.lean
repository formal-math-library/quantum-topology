import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Determinants and reduced norms as polynomial functions

The determinant condition on the points of a local model compares two polynomial functions on an
order: the determinant of the action on a projective module, and a polynomial fixed beforehand. In
the case of a central simple algebra acting on itself the polynomial is the reduced norm.
-/

open TensorProduct

universe u

namespace ComplementaryLemmas

section Determinant

variable {R : Type u} [CommRing R] {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] {r m : ℕ}

/-- The endomorphisms `g_1, …, g_m` of an `R`-module `M`, projective of rank `r`, have the
polynomial `P` as their *determinant form*: for all elements `c_1, …, c_m` of an `R`-algebra `A` the
determinant of `∑ c_i g_i` on `A ⊗ M` is `P(c_1, …, c_m)`. Since `A ⊗ M` need not be free, the
determinant is read off from the `r`-th exterior power of `A ⊗ M`, on which an endomorphism acts as
multiplication by its determinant. -/
def HasDeterminantForm (r : ℕ) (g : Fin m → Module.End R M) (P : MvPolynomial (Fin m) R) : Prop :=
  ∀ (A : Type u) [CommRing A] [Algebra R A] (c : Fin m → A),
    exteriorPower.map r (∑ i, c i • (g i).baseChange A : Module.End A (A ⊗[R] M)) =
      MvPolynomial.eval c (P.map (algebraMap R A)) • LinearMap.id

/-- Conjugate families of endomorphisms have the same determinant form. -/
theorem HasDeterminantForm.of_equiv {g : Fin m → Module.End R M} {P : MvPolynomial (Fin m) R}
    (h : HasDeterminantForm r g P) {g' : Fin m → Module.End R N} (e : N ≃ₗ[R] M)
    (he : ∀ i x, e (g' i x) = g i (e x)) : HasDeterminantForm r g' P := by
  intro A _ _ c
  let E : A ⊗[R] N ≃ₗ[A] A ⊗[R] M := e.baseChange R A _ _
  have h' : (∑ i, c i • (g' i).baseChange A : Module.End A (A ⊗[R] N)) =
      E.symm.toLinearMap ∘ₗ (∑ i, c i • (g i).baseChange A) ∘ₗ E.toLinearMap := by
    refine LinearMap.ext fun y => E.injective ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
    refine Finset.sum_congr rfl fun i _ => congrArg (c i • ·) ?_
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul a x => exact congrArg (a ⊗ₜ[R] ·) (he i x)
    | add y z hy hz => simp only [map_add, hy, hz]
  rw [h', exteriorPower.map_comp, exteriorPower.map_comp, h A c, LinearMap.smul_comp,
    LinearMap.id_comp, LinearMap.comp_smul, ← exteriorPower.map_comp, LinearEquiv.symm_comp,
    exteriorPower.map_id]

/-- The determinant form of a base change is the base change of the determinant form. -/
theorem HasDeterminantForm.baseChange {g : Fin m → Module.End R M} {P : MvPolynomial (Fin m) R}
    (h : HasDeterminantForm r g P) (S : Type u) [CommRing S] [Algebra R S] :
    HasDeterminantForm r (fun i => (g i).baseChange S) (P.map (algebraMap R S)) := by
  intro A _ _ c
  let : Algebra R A := Algebra.compHom A (algebraMap R S)
  have : IsScalarTower R S A := IsScalarTower.of_algebraMap_eq' rfl
  let E : A ⊗[S] (S ⊗[R] M) ≃ₗ[A] A ⊗[R] M := AlgebraTensorModule.cancelBaseChange R S A A M
  have h' : (∑ i, c i • ((g i).baseChange S).baseChange A : Module.End A (A ⊗[S] (S ⊗[R] M))) =
      E.symm.toLinearMap ∘ₗ (∑ i, c i • (g i).baseChange A) ∘ₗ E.toLinearMap := by
    refine LinearMap.ext fun y => E.injective ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
    refine Finset.sum_congr rfl fun i _ => congrArg (c i • ·) ?_
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul a x =>
      induction x using TensorProduct.induction_on with
      | zero => simp only [map_zero, tmul_zero]
      | tmul s x =>
        simp only [E, LinearMap.baseChange_tmul, AlgebraTensorModule.cancelBaseChange_tmul]
      | add y z hy hz => simp only [map_add, tmul_add, hy, hz]
    | add y z hy hz => simp only [map_add, hy, hz]
  rw [h', exteriorPower.map_comp, exteriorPower.map_comp, h A c, LinearMap.smul_comp,
    LinearMap.id_comp, LinearMap.comp_smul, ← exteriorPower.map_comp, LinearEquiv.symm_comp,
    exteriorPower.map_id, MvPolynomial.map_map]
  rfl

end Determinant

/-- `P` is the *reduced norm form* of the elements `b_1, …, b_m` of the `O`-algebra `D`: over the
algebraic closure of the fraction field of `O` there is an isomorphism of `D` with a matrix algebra
`M_n` under which the determinant of `∑ X_i b_i` is `P(X_1, …, X_m)`. Such a `P` is unique, whatever
the isomorphism (`ComplementaryLemmas.IsReducedNormForm.unique`). It exists if `O` is integrally closed and
`D` is an order in a central simple algebra of degree `n`. -/
def IsReducedNormForm (O : Type*) {D : Type*} [CommRing O] [IsDomain O] [Ring D] [Algebra O D]
    (n : ℕ) {m : ℕ} (b : Fin m → D) (P : MvPolynomial (Fin m) O) : Prop :=
  ∃ u : AlgebraicClosure (FractionRing O) ⊗[O] D ≃ₐ[AlgebraicClosure (FractionRing O)]
      Matrix (Fin n) (Fin n) (AlgebraicClosure (FractionRing O)),
    P.map (algebraMap O (AlgebraicClosure (FractionRing O))) =
      (∑ i, (MvPolynomial.X i : MvPolynomial (Fin m) (AlgebraicClosure (FractionRing O))) •
        (u (1 ⊗ₜ b i)).map MvPolynomial.C).det

end ComplementaryLemmas

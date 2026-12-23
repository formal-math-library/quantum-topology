/-
Extending the coefficients of modules over the crossed product.
-/
import Canon.DAHA.RankOne.InducedModule
import Canon.Lemmas.DAHA.RankOne.PolynomialsInX
import Canon.Lemmas.Skein.QuantumTorus

/-!
# Extension of coefficients of modules over the crossed product

For an algebra `S` over `R` in which `q'` is the image of `q`, the crossed product over `S` acts
on `S ⊗ N` for every module `N` over the crossed product over `R`.

## Main results

* `DAHA.RankOne.exists_isCoefficientExtension`
-/

open Skein
open scoped TensorProduct

noncomputable section

namespace DAHA.RankOne

section Operators

variable {R : Type*} [CommRing R] {q : Rˣ} {S : Type*} [CommRing S] [Algebra R S] {q' : Sˣ}
  (N : Type*) [AddCommGroup N] [Module R N] [Module (CrossedProduct R q) N]
  [IsScalarTower R (CrossedProduct R q) N]

variable (S q) in
/-- The crossed product over `R` acting on `S ⊗ N`. -/
def extendedOperator : CrossedProduct R q →ₐ[R] Module.End S (S ⊗[R] N) :=
  (Module.End.baseChangeHom R S N).comp (Algebra.lsmul R R N)

/-- An element of the crossed product over `R` acts on the second factor. -/
theorem extendedOperator_tmul (a : CrossedProduct R q) (r : S) (x : N) :
    extendedOperator q S N a (r ⊗ₜ[R] x) = r ⊗ₜ[R] (a • x) :=
  LinearMap.baseChange_tmul _ _ _

variable (hq : (q' : S) = algebraMap R S (q : R))
include hq

/-- The powers of the new parameter. -/
theorem coe_zpow_eq (n : ℤ) : ((q' ^ n : Sˣ) : S) = algebraMap R S ((q ^ n : Rˣ) : R) := by
  have h : q' = Units.map (algebraMap R S).toMonoidHom q := Units.ext hq
  rw [h, ← map_zpow]
  rfl

variable (q') in
/-- The quantum torus over `S` acting on `S ⊗ N`. -/
def extendedTorus : QuantumTorus S q' detForm →ₐ[S] Module.End S (S ⊗[R] N) :=
  QuantumTorus.lift (fun v => extendedOperator q S N (ofTorus q (QuantumTorus.e q detForm v)))
    (fun a b => by
      rw [← map_mul, ← map_mul, QuantumTorus.e_mul_e, map_smul, map_smul, coe_zpow_eq hq,
        algebraMap_smul])
    (by rw [QuantumTorus.e_zero, map_one, map_one])

variable (q') in
/-- The crossed product over `S` acting on `S ⊗ N`. -/
def extendedAction : CrossedProduct S q' →ₐ[S] Module.End S (S ⊗[R] N) :=
  SkewMonoidAlgebra.liftNCAlgHom (extendedTorus q' N hq)
    ((extendedOperator q S N : CrossedProduct R q →* Module.End S (S ⊗[R] N)).comp
      (SkewMonoidAlgebra.of (QuantumTorus R q detForm) (Multiplicative (ZMod 2))))
    fun {x y} => by
      have key : ∀ v : ℤ × ℤ,
          extendedTorus q' N hq (y • QuantumTorus.e q' detForm v) *
              extendedOperator q S N (SkewMonoidAlgebra.single y 1) =
            extendedOperator q S N (SkewMonoidAlgebra.single y 1) *
              extendedTorus q' N hq (QuantumTorus.e q' detForm v) := by
        intro v
        rcases ((by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) y.toAdd) with h | h
        · obtain rfl : y = 1 := h
          rw [one_smul, ← SkewMonoidAlgebra.one_def, map_one, mul_one, one_mul]
        · obtain rfl : y = Multiplicative.ofAdd 1 := h
          rw [show Multiplicative.ofAdd (1 : ZMod 2) • QuantumTorus.e q' detForm v =
            QuantumTorus.sigma q' detForm (QuantumTorus.e q' detForm v) from rfl,
            QuantumTorus.sigma_e, extendedTorus, QuantumTorus.lift_e, QuantumTorus.lift_e,
            ← map_mul, ← map_mul]
          congr 1
          show SkewMonoidAlgebra.single 1 _ * SkewMonoidAlgebra.single _ 1 =
            SkewMonoidAlgebra.single _ 1 * SkewMonoidAlgebra.single 1 _
          rw [SkewMonoidAlgebra.single_mul_single, SkewMonoidAlgebra.single_mul_single, one_mul,
            mul_one, one_smul, mul_one, one_mul,
            show Multiplicative.ofAdd (1 : ZMod 2) • QuantumTorus.e q detForm v =
              QuantumTorus.sigma q detForm (QuantumTorus.e q detForm v) from rfl,
            QuantumTorus.sigma_e]
      induction (Submodule.eq_top_iff'.1 (QuantumTorus.span_e (q := q') (ω := detForm)) x)
        using Submodule.span_induction with
      | mem x hx => obtain ⟨v, rfl⟩ := hx; exact key v
      | zero => simp
      | add a b _ _ ha hb =>
        simp only [smul_add, map_add, add_mul, mul_add, ha, hb]
      | smul r a _ ha =>
        rw [smul_comm y r a, map_smul (extendedTorus q' N hq), map_smul (extendedTorus q' N hq),
            smul_mul_assoc, ha, mul_smul_comm]

/-- The monomials of the quantum torus over `S` act through those over `R`. -/
theorem extendedAction_ofTorus (v : ℤ × ℤ) (r : S) (x : N) :
    extendedAction q' N hq (ofTorus q' (QuantumTorus.e q' detForm v)) (r ⊗ₜ[R] x) =
      r ⊗ₜ[R] (ofTorus q (QuantumTorus.e q detForm v) • x) := by
  show (SkewMonoidAlgebra.liftNC _ _ (SkewMonoidAlgebra.single 1 _) :
    Module.End S (S ⊗[R] N)) _ = _
  rw [SkewMonoidAlgebra.liftNC_single, map_one]
  show (extendedTorus q' N hq (QuantumTorus.e q' detForm v) * 1) (r ⊗ₜ[R] x) = _
  rw [mul_one, extendedTorus, QuantumTorus.lift_e, extendedOperator_tmul]

/-- The involution over `S` acts through that over `R`. -/
theorem extendedAction_s (r : S) (x : N) :
    extendedAction q' N hq (s q') (r ⊗ₜ[R] x) = r ⊗ₜ[R] (s q • x) := by
  show (SkewMonoidAlgebra.liftNC _ _
    (SkewMonoidAlgebra.single _ (1 : QuantumTorus S q' detForm)) :
    Module.End S (S ⊗[R] N)) _ = _
  rw [SkewMonoidAlgebra.liftNC_single]
  show (extendedTorus q' N hq 1 * extendedOperator q S N (s q)) (r ⊗ₜ[R] x) = _
  rw [map_one, one_mul, extendedOperator_tmul]

end Operators

/-- Every module over the crossed product has an extension of coefficients. -/
theorem exists_isCoefficientExtension.{u, v, w} {R : Type u} [CommRing R] {q : Rˣ} {S : Type v}
    [CommRing S] [Algebra R S] {q' : Sˣ} (N : Type w) [AddCommGroup N] [Module R N]
    [Module (CrossedProduct R q) N] [IsScalarTower R (CrossedProduct R q) N]
    (hq : (q' : S) = algebraMap R S (q : R)) :
    ∃ (N' : Type max v w) (_ : AddCommGroup N') (_ : Module (CrossedProduct S q') N')
      (_ : Module S N') (_ : Module R N') (_ : IsScalarTower S (CrossedProduct S q') N')
      (_ : IsScalarTower R S N') (ψ : N →ₗ[R] N'),
      @IsCoefficientExtension R _ q S _ _ q' N N' _ _ _ _ _ _ _ _ _ _ ψ := by
  let _ : Module (CrossedProduct S q') (S ⊗[R] N) :=
    Module.compHom _ (extendedAction q' N hq).toRingHom
  have ht : IsScalarTower S (CrossedProduct S q') (S ⊗[R] N) :=
    ⟨fun r a x => by
      show extendedAction q' N hq (r • a) x = r • extendedAction q' N hq a x
      rw [map_smul]
      rfl⟩
  refine ⟨S ⊗[R] N, inferInstance, inferInstance, inferInstance, inferInstance, ht, inferInstance,
    TensorProduct.mk R S N 1, TensorProduct.isBaseChange R N S, fun x => ?_, fun x => ?_,
    fun x => ?_, hq.symm⟩
  · exact (extendedAction_ofTorus N hq (1, 0) 1 x).symm
  · exact (extendedAction_ofTorus N hq (0, 1) 1 x).symm
  · exact (extendedAction_s N hq 1 x).symm

end DAHA.RankOne

end

/-
Coproducts of chord diagrams and the change of coefficients.
-/
import Canon.Lemmas.StrandChord.BaseChange
import Canon.Lemmas.StrandChord.GroupLikeSeries
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# The coproduct of chord diagrams and a change of coefficients

The change of coefficients commutes with the coproduct, and so does the map that applies a
`ℚ`-linear form `ρ` to the coefficients, read on the tensor square as `ρ` of the product of the
two coefficients.

## Main statements

* `FiniteTypeFoundations.comul_baseChange`
* `FiniteTypeFoundations.comul_coeffRetract`
-/

open scoped TensorProduct

namespace FiniteTypeFoundations

open StrandChord StrandChord.ChordAlgebra

variable {R : Type*} [CommRing R] [Algebra ℚ R] {ι : Type*} [DecidableEq ι]

/-- The combination of diagrams with coefficients in `R` as an element of `R ⊗ A` over `ℚ`. -/
noncomputable def toTensor : ChordAlgebra R ι →ₗ[R] R ⊗[ℚ] ChordAlgebra ℚ ι :=
  liftLinear R (fun D => (1 : R) ⊗ₜ[ℚ] of ℚ ι D) fun T hT => by
    rw [← TensorProduct.tmul_add, ← TensorProduct.tmul_add, of_isFourTermQuad ℚ hT]

/-- The value on the class of a diagram. -/
theorem toTensor_of (D : Diagram ι) : toTensor (R := R) (of R ι D) = 1 ⊗ₜ[ℚ] of ℚ ι D :=
  liftLinear_of R _ _ D

/-- The map that applies `ρ` to the products of the coefficients on the tensor square. -/
noncomputable def tensorRetract (ρ : R →ₗ[ℚ] ℚ) :
    ChordAlgebra R ι ⊗[R] ChordAlgebra R ι →+ ChordAlgebra ℚ ι ⊗[ℚ] ChordAlgebra ℚ ι :=
  (((TensorProduct.lid ℚ _).toLinearMap.comp (ρ.rTensor _)).toAddMonoidHom.comp
    (TensorProduct.AlgebraTensorModule.distribBaseChange ℚ R (ChordAlgebra ℚ ι)
      (ChordAlgebra ℚ ι)).symm.toLinearMap.toAddMonoidHom).comp
    (TensorProduct.map toTensor toTensor).toAddMonoidHom

/-- The value on multiples of diagrams. -/
theorem tensorRetract_smul_of_tmul (ρ : R →ₗ[ℚ] ℚ) (c c' : R) (D E : Diagram ι) :
    tensorRetract ρ ((c • of R ι D) ⊗ₜ[R] (c' • of R ι E)) =
      ρ (c * c') • (of ℚ ι D ⊗ₜ[ℚ] of ℚ ι E) := by
  simp [tensorRetract, toTensor_of, TensorProduct.smul_tmul', mul_comm]

/-- Applying `ρ` to the coefficients commutes with the coproduct. -/
theorem comul_coeffRetract (ρ : R →ₗ[ℚ] ℚ) (x : ChordAlgebra R ι) :
    comul ℚ ι (coeffRetract ρ x) = tensorRetract ρ (comul R ι x) := by
  induction x using induction_smul_of with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | smul_of c D =>
    rw [coeffRetract_smul_of, map_smul, map_smul, comul_of, comul_of, Finset.smul_sum,
      Finset.smul_sum, map_sum]
    refine Finset.sum_congr rfl fun C _ => ?_
    have h := tensorRetract_smul_of_tmul ρ c 1 (Diagram.ofRaw C)
      (Diagram.ofRaw (D.chords \ C))
    rw [one_smul, mul_one, ← TensorProduct.smul_tmul'] at h
    exact h.symm

/-- The change of coefficients on the tensor square. -/
noncomputable def tensorBaseChange :
    ChordAlgebra ℚ ι ⊗[ℚ] ChordAlgebra ℚ ι →+ ChordAlgebra R ι ⊗[R] ChordAlgebra R ι :=
  TensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun a => AddMonoidHom.mk'
        (fun b => baseChange (algebraMap ℚ R) a ⊗ₜ[R] baseChange (algebraMap ℚ R) b)
        fun b b' => by rw [map_add, TensorProduct.tmul_add])
      fun a a' => by
        ext b
        simp [TensorProduct.add_tmul])
    fun r a b => by
      simp only [AddMonoidHom.mk'_apply, baseChange_smul, TensorProduct.smul_tmul]

/-- The value on a tensor. -/
theorem tensorBaseChange_tmul (a b : ChordAlgebra ℚ ι) :
    tensorBaseChange (R := R) (a ⊗ₜ[ℚ] b) =
      baseChange (algebraMap ℚ R) a ⊗ₜ[R] baseChange (algebraMap ℚ R) b :=
  rfl

/-- The change of coefficients commutes with the coproduct. -/
theorem comul_baseChange (x : ChordAlgebra ℚ ι) :
    comul R ι (baseChange (algebraMap ℚ R) x) = tensorBaseChange (comul ℚ ι x) := by
  induction x using induction_smul_of with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | smul_of c D =>
    rw [baseChange_smul_of, map_smul, map_smul, comul_of, comul_of, Finset.smul_sum,
      Finset.smul_sum, map_sum]
    refine Finset.sum_congr rfl fun C _ => ?_
    simp only [TensorProduct.smul_tmul', tensorBaseChange_tmul, baseChange_smul, baseChange_of]

/-- A factor with rational coefficients comes out on the right. -/
theorem tensorRetract_tmul_baseChange (ρ : R →ₗ[ℚ] ℚ) (x : ChordAlgebra R ι)
    (y : ChordAlgebra ℚ ι) :
    tensorRetract ρ (x ⊗ₜ[R] baseChange (algebraMap ℚ R) y) = coeffRetract ρ x ⊗ₜ[ℚ] y := by
  induction x using induction_smul_of with
  | zero => simp
  | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]
  | smul_of c D =>
    induction y using induction_smul_of with
    | zero => simp
    | add a b ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb]
    | smul_of q E =>
      rw [baseChange_smul_of, tensorRetract_smul_of_tmul, coeffRetract_smul_of, mul_comm,
        ← Algebra.smul_def, map_smul, TensorProduct.smul_tmul_smul, smul_eq_mul, mul_comm]

/-- A factor with rational coefficients comes out on the left. -/
theorem tensorRetract_baseChange_tmul (ρ : R →ₗ[ℚ] ℚ) (x : ChordAlgebra ℚ ι)
    (y : ChordAlgebra R ι) :
    tensorRetract ρ (baseChange (algebraMap ℚ R) x ⊗ₜ[R] y) = x ⊗ₜ[ℚ] coeffRetract ρ y := by
  induction y using induction_smul_of with
  | zero => simp
  | add a b ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb]
  | smul_of c D =>
    induction x using induction_smul_of with
    | zero => simp
    | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]
    | smul_of q E =>
      rw [baseChange_smul_of, tensorRetract_smul_of_tmul, coeffRetract_smul_of,
        ← Algebra.smul_def, map_smul, TensorProduct.smul_tmul_smul, smul_eq_mul]

/-- Applying `ρ` to the coefficients keeps the degree. -/
theorem coeffRetract_mem_degreePart (ρ : R →ₗ[ℚ] ℚ) {d : ℕ} {x : ChordAlgebra R ι}
    (hx : x ∈ degreePart R ι d) : coeffRetract ρ x ∈ degreePart ℚ ι d := by
  unfold degreePart at hx ⊢
  obtain ⟨l, hl, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination R).1 hx
  rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun D hD => ?_
  rw [coeffRetract_smul_of]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨D, hl hD, rfl⟩)

end FiniteTypeFoundations

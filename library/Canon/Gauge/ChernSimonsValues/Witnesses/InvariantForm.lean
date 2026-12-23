/-
A compact group of complex matrices preserves a positive definite Hermitian form.
-/
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-!
# The invariant Hermitian form of a compact group of matrices

A compact group `G` of invertible complex matrices preserves a positive definite Hermitian form,
the average of the forms `(h⁻¹)ᴴ h⁻¹` over the group for its Haar measure
(`Gauge.exists_forall_conjTranspose_mul_mul_eq`).
-/

open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
open MeasureTheory

noncomputable section

namespace Gauge

variable {n : ℕ}

/-- Conjugation `X ↦ aᴴ X a` of matrices, a continuous real linear map. -/
def conjTransposeMulMulCLM (a : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => a.conjTranspose * X * a
      map_add' := fun X Y => by rw [mul_add, add_mul]
      map_smul' := fun c X => by simp }

/-- The conjugate transpose of matrices, a continuous real linear map. -/
def conjTransposeCLM : Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.conjTranspose
      map_add' := Matrix.conjTranspose_add
      map_smul' := fun c X => by simp [Matrix.conjTranspose_smul] }

/-- The value `xᴴ X x` of the Hermitian form of a matrix `X` at a vector `x`, a continuous real
linear map of `X`. -/
def quadraticCLM (x : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => star x ⬝ᵥ (X.mulVec x)
      map_add' := fun X Y => by rw [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun c X => by
        rw [Matrix.smul_mulVec, dotProduct_smul]
        rfl }

/-- The Hermitian square of a vector is the sum of the squares of the norms of its
coordinates. -/
theorem star_dotProduct_self (v : Fin n → ℂ) :
    star v ⬝ᵥ v = ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.conj_mul']
  push_cast
  rfl

/-- The Hermitian form of `Bᴴ B` at `x` is the sum of the squares of the norms of the
coordinates of `B x`. -/
theorem quadraticCLM_conjTranspose_mul_self (x : Fin n → ℂ) (B : Matrix (Fin n) (Fin n) ℂ) :
    quadraticCLM x (B.conjTranspose * B) = ((∑ i, ‖(B.mulVec x) i‖ ^ 2 : ℝ) : ℂ) := by
  rw [← star_dotProduct_self, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec]
  rfl

/-- **An invariant Hermitian form.**  A compact group `G` of matrices preserves a positive
definite Hermitian form: there is a positive definite matrix `P` with `uᴴ P u = P` for every
invertible `u` that lies in `G` together with its inverse. -/
theorem exists_forall_conjTranspose_mul_mul_eq (G : Submonoid (Matrix (Fin n) (Fin n) ℂ))
    (hG : IsCompact (G : Set (Matrix (Fin n) (Fin n) ℂ))) :
    ∃ P : Matrix (Fin n) (Fin n) ℂ, P.PosDef ∧
      ∀ u ∈ G.units, (u : Matrix (Fin n) (Fin n) ℂ).conjTranspose * P * u = P := by
  have hc : CompactSpace G.units := isCompact_iff_compactSpace.mp (Submonoid.units_isCompact hG)
  borelize ↥G.units
  have hcomplete : CompleteSpace (Matrix (Fin n) (Fin n) ℂ) := FiniteDimensional.complete ℂ _
  let μ : Measure G.units := Measure.haar
  let F : G.units → Matrix (Fin n) (Fin n) ℂ := fun h =>
    (((h⁻¹ : G.units) : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ).conjTranspose *
      (((h⁻¹ : G.units) : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ)
  have hval : Continuous fun h : G.units =>
      (((h⁻¹ : G.units) : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) :=
    Units.continuous_val.comp (continuous_subtype_val.comp continuous_inv)
  have hF : Continuous F := (Continuous.matrix_conjTranspose hval).mul hval
  have hFint : Integrable F μ :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F)
  have hinv : ∀ u ∈ G.units,
      (u : Matrix (Fin n) (Fin n) ℂ).conjTranspose * (∫ h, F h ∂μ) * u = ∫ h, F h ∂μ := by
    intro u hu
    have h1 : (u : Matrix (Fin n) (Fin n) ℂ).conjTranspose * (∫ h, F h ∂μ) * u =
        ∫ h, conjTransposeMulMulCLM (u : Matrix (Fin n) (Fin n) ℂ) (F h) ∂μ :=
      ((conjTransposeMulMulCLM (u : Matrix (Fin n) (Fin n) ℂ)).integral_comp_comm hFint).symm
    have h2 : ∀ h : G.units, conjTransposeMulMulCLM (u : Matrix (Fin n) (Fin n) ℂ) (F h) =
        F ((⟨u, hu⟩ : G.units)⁻¹ * h) := by
      intro h
      show (u : Matrix (Fin n) (Fin n) ℂ).conjTranspose * F h * u = _
      simp only [F, mul_inv_rev, inv_inv, Subgroup.coe_mul, Units.val_mul,
        Matrix.conjTranspose_mul]
      simp only [mul_assoc]
    rw [h1, integral_congr_ae (Filter.Eventually.of_forall h2)]
    exact integral_mul_left_eq_self F _
  refine ⟨∫ h, F h ∂μ, Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_, hinv⟩
  · show (∫ h, F h ∂μ).conjTranspose = ∫ h, F h ∂μ
    have h1 : (∫ h, F h ∂μ).conjTranspose = ∫ h, conjTransposeCLM (F h) ∂μ :=
      (conjTransposeCLM.integral_comp_comm hFint).symm
    rw [h1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
    show (F h).conjTranspose = F h
    simp only [F, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  · intro x hx
    let g : G.units → ℝ := fun h => ∑ i, ‖((((h⁻¹ : G.units) : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
      Matrix (Fin n) (Fin n) ℂ).mulVec x) i‖ ^ 2
    have hg : Continuous g := by
      refine continuous_finsetSum _ fun i _ => ?_
      exact ((continuous_apply i).comp
        (Continuous.matrix_mulVec hval continuous_const)).norm.pow 2
    have hgint : Integrable g μ :=
      hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
    have hgpos : ∀ h, 0 < g h := by
      intro h
      have hne : (((h⁻¹ : G.units) : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
          Matrix (Fin n) (Fin n) ℂ).mulVec x ≠ 0 := by
        intro h0
        exact hx ((Matrix.mulVec_injective_iff_isUnit.mpr (Units.isUnit _))
          (h0.trans (Matrix.mulVec_zero _).symm))
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
      exact lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hi) 2)
        (Finset.single_le_sum (f := fun i => ‖((((h⁻¹ : G.units) :
          (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ).mulVec x) i‖ ^ 2)
          (fun j _ => by positivity) (Finset.mem_univ i))
    have h1 : star x ⬝ᵥ (∫ h, F h ∂μ).mulVec x = ∫ h, quadraticCLM x (F h) ∂μ :=
      ((quadraticCLM x).integral_comp_comm hFint).symm
    have h2 : ∀ h, quadraticCLM x (F h) = ((g h : ℝ) : ℂ) := fun h =>
      quadraticCLM_conjTranspose_mul_self x _
    rw [h1, integral_congr_ae (Filter.Eventually.of_forall h2), integral_complex_ofReal,
      Complex.zero_lt_real, integral_pos_iff_support_of_nonneg (fun h => (hgpos h).le) hgint]
    have hsupp : Function.support g = Set.univ :=
      Set.eq_univ_of_forall fun h => (hgpos h).ne'
    rw [hsupp]
    exact isOpen_univ.measure_pos μ Set.univ_nonempty

end Gauge

end

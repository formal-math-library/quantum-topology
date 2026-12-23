/-
The Gaussian normalisation under a change of coordinates.
-/
import Canon.FieldTheory.BVBFV.GaussianPushforward
import Canon.Lemmas.Inertia.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.FieldSimp

/-!
# The Gaussian normalisation under a change of coordinates

The signature is invariant under congruence.  A linear change `P` of coordinates which preserves the degrees therefore changes the
integral by `|det P₀|⁻¹ |det P₁|`, for the blocks of even and of odd degree: the inverse of the
change of the half-density.

## Main results

* `BVBFV.signature_congr`
* `BVBFV.gaussianNormalisation_reindex`
* `BVBFV.gaussianNormalisation_congr`
-/

open Matrix

noncomputable section

namespace BVBFV

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The signature does not see the names of the coordinates. -/
theorem signature_submatrix_equiv (A : Matrix ι ι ℝ) (e : κ ≃ ι) :
    Matrix.signature (A.submatrix e e) = Matrix.signature A := by
  unfold Matrix.signature Matrix.posInertia Matrix.negInertia
  rw [show A.submatrix e e = Matrix.reindex e.symm e.symm A from rfl, Matrix.charpoly_reindex]

/-- **Sylvester's law of inertia** for the signature of the Gaussian integral. -/
theorem signature_congr {A : Matrix ι ι ℝ} (hA : A.IsSymm) {P : Matrix ι ι ℝ}
    (hP : P.det ≠ 0) : Matrix.signature (Pᵀ * A * P) = Matrix.signature A := by
  exact Matrix.IsHermitian.signature_congr (isHermitian_iff_isSymm.2 hA) P hP.isUnit

omit [DecidableEq ι] in
/-- The block of a product whose left factor preserves a part of the coordinates. -/
theorem submatrix_mul_of_preserves_left (A B : Matrix ι ι ℝ) (p : ι → Prop) [DecidablePred p]
    (hA : ∀ i k, p i → A i k ≠ 0 → p k) :
    (A * B).submatrix (fun i : {i // p i} => i.1) (fun i : {i // p i} => i.1) =
      A.submatrix (fun i : {i // p i} => i.1) (fun i : {i // p i} => i.1) *
        B.submatrix (fun i : {i // p i} => i.1) (fun i : {i // p i} => i.1) := by
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  rw [← Finset.sum_subtype (Finset.univ.filter p) (by simp) fun k => A i.1 k * B k j.1]
  exact (Finset.sum_filter_of_ne fun k _ h => hA i.1 k i.2 (left_ne_zero_of_mul h)).symm

omit [DecidableEq ι] in
/-- The block of a product whose right factor preserves a part of the coordinates. -/
theorem submatrix_mul_of_preserves_right (A B : Matrix ι ι ℝ) (p : ι → Prop) [DecidablePred p]
    (hB : ∀ k j, p j → B k j ≠ 0 → p k) :
    (A * B).submatrix (fun i : {i // p i} => i.1) (fun i : {i // p i} => i.1) =
      A.submatrix (fun i : {i // p i} => i.1) (fun i : {i // p i} => i.1) *
        B.submatrix (fun i : {i // p i} => i.1) (fun i : {i // p i} => i.1) := by
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  rw [← Finset.sum_subtype (Finset.univ.filter p) (by simp) fun k => A i.1 k * B k j.1]
  exact (Finset.sum_filter_of_ne fun k _ h => hB k j.1 j.2 (right_ne_zero_of_mul h)).symm

variable {m m' : ℕ}

/-- The Gaussian normalisation does not see the order of the coordinates. -/
theorem gaussianNormalisation_reindex (σ : Fin m' ≃ Fin m) (deg : Fin m → ℤ)
    (q : Matrix (Fin m) (Fin m) ℝ) (ħ : ℝ) :
    gaussianNormalisation (deg ∘ σ) (q.submatrix σ σ) ħ = gaussianNormalisation deg q ħ := by
  let τ₀ : {r // Even ((deg ∘ σ) r)} ≃ {r // Even (deg r)} := σ.subtypeEquiv fun r => Iff.rfl
  let τ₁ : {r // Odd ((deg ∘ σ) r)} ≃ {r // Odd (deg r)} := σ.subtypeEquiv fun r => Iff.rfl
  have e₀ : (q.submatrix σ σ).submatrix (fun r : {r // Even ((deg ∘ σ) r)} => r.1) (fun r : {r // Even ((deg ∘ σ) r)} => r.1) =
      (q.submatrix (fun r : {r // Even (deg r)} => r.1) (fun r : {r // Even (deg r)} => r.1)).submatrix τ₀ τ₀ := rfl
  have e₁ : (q.submatrix σ σ).submatrix (fun r : {r // Odd ((deg ∘ σ) r)} => r.1) (fun r : {r // Odd ((deg ∘ σ) r)} => r.1) =
      (q.submatrix (fun r : {r // Odd (deg r)} => r.1) (fun r : {r // Odd (deg r)} => r.1)).submatrix τ₁ τ₁ := rfl
  unfold gaussianNormalisation
  rw [e₀, e₁, signature_submatrix_equiv, Matrix.det_submatrix_equiv_self,
    Matrix.det_submatrix_equiv_self, Fintype.card_congr τ₀, Fintype.card_congr τ₁]

/-- **The change of the Gaussian normalisation** under a change `P` of coordinates preserving
the degrees, for a graded symmetric quadratic form. -/
theorem gaussianNormalisation_congr (deg : Fin m → ℤ) {q P : Matrix (Fin m) (Fin m) ℝ}
    (hsymm : ∀ r s, q r s = koszulSign ℝ (deg r) (deg s) * q s r)
    (hP : ∀ r s, P r s ≠ 0 → deg r = deg s) (hdet : P.det ≠ 0) (ħ : ℝ) :
    gaussianNormalisation deg (Pᵀ * q * P) ħ *
        ((|(P.submatrix (fun r : {r // Even (deg r)} => r.1) (fun r : {r // Even (deg r)} => r.1)).det| /
          |(P.submatrix (fun r : {r // Odd (deg r)} => r.1) (fun r : {r // Odd (deg r)} => r.1)).det| : ℝ) : ℂ) =
      gaussianNormalisation deg q ħ := by
  set P₀ := P.submatrix (fun r : {r // Even (deg r)} => r.1) (fun r : {r // Even (deg r)} => r.1) with hP₀
  set P₁ := P.submatrix (fun r : {r // Odd (deg r)} => r.1) (fun r : {r // Odd (deg r)} => r.1) with hP₁
  set q₀ := q.submatrix (fun r : {r // Even (deg r)} => r.1) (fun r : {r // Even (deg r)} => r.1) with hq₀
  set q₁ := q.submatrix (fun r : {r // Odd (deg r)} => r.1) (fun r : {r // Odd (deg r)} => r.1) with hq₁
  have hblock : P.det = P₀.det * P₁.det := by
    rw [twoBlockTriangular_det P (fun r => Even (deg r))
      fun i hi j hj => by_contra fun h => hi (hP i j h ▸ hj)]
    have hd : (toSquareBlockProp P fun r => ¬Even (deg r)).det = P₁.det :=
      (Matrix.det_submatrix_equiv_self (Equiv.subtypeEquivRight fun r => Int.not_even_iff_odd)
        P₁)
    have hd' : (toSquareBlockProp P fun r => Even (deg r)).det = P₀.det :=
      congrArg Matrix.det (Matrix.ext fun _ _ => rfl)
    rw [hd, hd']
  have h₀ : P₀.det ≠ 0 := left_ne_zero_of_mul (hblock ▸ hdet)
  have h₁ : P₁.det ≠ 0 := right_ne_zero_of_mul (hblock ▸ hdet)
  have hT : ∀ p : ℤ → Prop, ∀ i k, p (deg i) → Pᵀ i k ≠ 0 → p (deg k) :=
    fun p i k hi h => (hP k i h).symm ▸ hi
  have hR : ∀ p : ℤ → Prop, ∀ k j, p (deg j) → P k j ≠ 0 → p (deg k) :=
    fun p k j hj h => (hP k j h).symm ▸ hj
  have e₀ : (Pᵀ * q * P).submatrix (fun r : {r // Even (deg r)} => r.1) (fun r : {r // Even (deg r)} => r.1) =
      P₀ᵀ * q₀ * P₀ := by
    rw [submatrix_mul_of_preserves_right _ _ _ (hR _),
      submatrix_mul_of_preserves_left _ _ _ (hT _)]
    rfl
  have e₁ : (Pᵀ * q * P).submatrix (fun r : {r // Odd (deg r)} => r.1) (fun r : {r // Odd (deg r)} => r.1) =
      P₁ᵀ * q₁ * P₁ := by
    rw [submatrix_mul_of_preserves_right _ _ _ (hR _),
      submatrix_mul_of_preserves_left _ _ _ (hT _)]
    rfl
  have hsymm₀ : q₀.IsSymm := by
    refine Matrix.IsSymm.ext fun i j => ?_
    show q j.1 i.1 = q i.1 j.1
    rw [hsymm i.1 j.1, koszulSign, Int.negOnePow_even _ (i.2.mul_right _)]
    simp
  have hs (M A : Matrix {r // Even (deg r)} {r // Even (deg r)} ℝ) :
      Real.sqrt |(Aᵀ * M * A).det| = |A.det| * Real.sqrt |M.det| := by
    rw [det_mul, det_mul, det_transpose, abs_mul, abs_mul,
      show |A.det| * |M.det| * |A.det| = |A.det| ^ 2 * |M.det| by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (abs_nonneg _)]
  have hs₁ : Real.sqrt |(P₁ᵀ * q₁ * P₁).det| = |P₁.det| * Real.sqrt |q₁.det| := by
    rw [det_mul, det_mul, det_transpose, abs_mul, abs_mul,
      show |P₁.det| * |q₁.det| * |P₁.det| = |P₁.det| ^ 2 * |q₁.det| by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (abs_nonneg _)]
  unfold gaussianNormalisation
  rw [e₀, e₁, hs, hs₁, signature_congr hsymm₀ h₀, mul_inv, ← hq₀, ← hq₁]
  have a₀ : ((|P₀.det| : ℝ) : ℂ) ≠ 0 := by exact_mod_cast abs_ne_zero.2 h₀
  have a₁ : ((|P₁.det| : ℝ) : ℂ) ≠ 0 := by exact_mod_cast abs_ne_zero.2 h₁
  push_cast
  field_simp

end BVBFV

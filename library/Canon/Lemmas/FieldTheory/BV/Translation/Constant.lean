/-
Derivatives of arrays with a constant field or a constant matrix in the first place.
-/
import Canon.Lemmas.FieldTheory.BV.Insertion.Affine
import Canon.Lemmas.FieldTheory.BV.SlotDerivative
import Canon.Lemmas.FurtherTheory.BV.PlaneDeRham
import Canon.Lemmas.FurtherTheory.BVFields.MulVec

/-!
# Constant fields and constant matrices

On a trivial bundle over `ℝⁿ` a constant field and a constant matrix are the simplest coefficients
of an affine vector field.  They commute with the derivatives along the axes.

## Main definitions

* `BVTheory.matrixOp`: multiplication by a constant matrix.

## Main results

* `BVTheory.isFieldOperator_matrixOp`: it is an operator on the fields.
* `BVTheory.slotDeriv_applyFirst_matrixOp`, `BVTheory.slotDeriv_insertField`
-/

open scoped Manifold ContDiff Matrix
open FurtherTheory.BVExamples FurtherNotions.PolyDifferential

noncomputable section

namespace BVTheory

variable {n N k l : ℕ} {deg : Fin N → ℤ}

/-- Multiplication by a constant matrix, as an operator on fields. -/
def matrixOp {E : FieldBundle n (Rn n)} (A : Matrix (Fin E.size) (Fin E.size) ℝ) : FieldOp E :=
  fun u x => A *ᵥ u x

/-- A matrix of one degree is an operator of that degree on the fields of a trivial bundle. -/
theorem isFieldOperator_matrixOp {d : ℤ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : ∀ a b, deg b + d ≠ deg a → A a b = 0) :
    IsFieldOperator d (matrixOp A : FieldOp (euclideanBundle n deg)) where
  isDiffOp := ⟨0, FurtherTheory.BV.isDiffOpOfOrder_mulVec fun _ _ => contMDiff_const⟩
  apply_projectField u _ := by rw [projectField_euclideanBundle]
  projectField_apply u _ := projectField_euclideanBundle _ _
  apply_eq_zero u _ a x h := show ∑ b, A a b * u x b = 0 from Finset.sum_eq_zero fun b _ => by
    by_cases hb : deg b + d = deg a
    · rw [h x b hb, mul_zero]
    · rw [hA a b hb, zero_mul]

variable {E : FieldBundle n (Rn n)}

theorem matrixOp_zero (A : Matrix (Fin E.size) (Fin E.size) ℝ) : matrixOp A 0 = 0 :=
  funext fun _ => Matrix.mulVec_zero A

/-- The derivative in one place after a constant matrix in the first place. -/
theorem slotDeriv_applyFirst_matrixOp (A : Matrix (Fin E.size) (Fin E.size) ℝ) (j : Fin (1 + l))
    (v : Rn n) {s : Kernel E (1 + l)} (hs : ContDiff ℝ ∞ s) (y : Fin (1 + l) → Rn n)
    (γ : Fin (1 + l) → Fin E.size) :
    slotDeriv j v (applyFirst (linearInsertion (matrixOp A) 1) s) y γ =
      ∑ b, A (γ (Fin.castAdd l 0)) b *
        slotDeriv j v s y (Fin.append (fun _ : Fin 1 => b) (γ ∘ Fin.natAdd 1)) := by
  let L : ((Fin (1 + l) → Fin E.size) → ℝ) →L[ℝ] (Fin (1 + l) → Fin E.size) → ℝ :=
    ContinuousLinearMap.pi fun γ => ∑ b, A (γ (Fin.castAdd l 0)) b •
      ContinuousLinearMap.proj (Fin.append (fun _ : Fin 1 => b) (γ ∘ Fin.natAdd 1))
  have h : applyFirst (linearInsertion (matrixOp A) 1) s = L ∘ s := by
    funext y γ
    have hy : Fin.append (fun _ : Fin 1 => y (Fin.castAdd l 0)) (y ∘ Fin.natAdd 1) = y :=
      funext fun j => Fin.addCases (fun j => by
        rw [Fin.append_left, Subsingleton.elim j 0]) (fun j => by rw [Fin.append_right]; rfl) j
    rw [applyFirst_eq]
    show ∑ b, A (γ (Fin.castAdd l 0)) b * s (Fin.append (fun _ : Fin 1 => y (Fin.castAdd l 0))
      (y ∘ Fin.natAdd 1)) (Fin.append (fun _ : Fin 1 => b) (γ ∘ Fin.natAdd 1)) = _
    rw [hy]
    simp [L]
  rw [h, slotDeriv, (L.hasFDerivAt.comp y ((hs.differentiable (by simp)) y).hasFDerivAt).fderiv]
  simp [L, slotDeriv]

/-- The derivatives of an array with a constant field in front. -/
theorem slotDeriv_insertField (g : Fin E.size → ℝ) (v : Rn n) {s : Kernel E k}
    (hs : ContDiff ℝ ∞ s) :
    slotDeriv (Fin.castAdd k 0) v (insertField (fun _ => g) s) = 0 ∧
      ∀ j : Fin k, slotDeriv (Fin.natAdd 1 j) v (insertField (fun _ => g) s) =
        insertField (fun _ => g) (slotDeriv j v s) := by
  let L : ((Fin k → Fin E.size) → ℝ) →L[ℝ] (Fin (1 + k) → Fin E.size) → ℝ :=
    ContinuousLinearMap.pi fun γ => g (γ (Fin.castAdd k 0)) •
      ContinuousLinearMap.proj (γ ∘ Fin.natAdd 1)
  let R : (Fin (1 + k) → Rn n) →L[ℝ] Fin k → Rn n :=
    ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (Fin.natAdd 1 j)
  have h : ∀ (j : Fin (1 + k)) y, slotDeriv j v (insertField (fun _ => g) s) y =
      L (fderiv ℝ s (R y) (R (Pi.single j v))) := fun j y => by
    rw [slotDeriv, show insertField (fun _ => g) s = L ∘ s ∘ R from rfl,
      (L.hasFDerivAt.comp y (((hs.differentiable (by simp)) (R y)).hasFDerivAt.comp y
        R.hasFDerivAt)).fderiv]
    rfl
  refine ⟨funext fun y => ?_, fun j => funext fun y => ?_⟩
  · rw [h, show R (Pi.single (Fin.castAdd k 0) v) = 0 from funext fun i => by
      simp [R, Fin.ext_iff], map_zero, map_zero]
    rfl
  · rw [h, show R (Pi.single (Fin.natAdd 1 j) v) = Pi.single j v from funext fun i => by
      simp [R, Pi.single_apply, Fin.ext_iff]]
    rfl

end BVTheory

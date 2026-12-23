import Canon.Lemmas.SU2Rep.Goldman

/-!
# The matrix of conjugation on `su(2)`

Conjugation by an element of `SU(2)` in the coordinates `su2CoordLin`: a rotation of `ℝ³`.

## Main definitions

* `Casson.HeegaardSign.adMatrix`

## Main results

* `Casson.HeegaardSign.det_adMatrix`
* `Casson.HeegaardSign.det_one_add_adMatrix`
-/

noncomputable section

open Matrix

namespace Casson.HeegaardSign

/-- Conjugation by `k` on the coordinates of `su(2)`. -/
def adCoords (k : specialUnitaryGroup (Fin 2) ℂ) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun a l := SU2Rep.su2CoordLin l (k.1 * SU2Rep.su2Mat (a 0) (a 1) (a 2) * (k⁻¹).1)
  map_add' a b := by
    funext l
    have h : SU2Rep.su2Mat ((a + b) 0) ((a + b) 1) ((a + b) 2) =
        SU2Rep.su2Mat (a 0) (a 1) (a 2) + SU2Rep.su2Mat (b 0) (b 1) (b 2) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [SU2Rep.su2Mat] <;> ring
    rw [h, mul_add, add_mul, map_add]
    rfl
  map_smul' t a := by
    funext l
    have h : SU2Rep.su2Mat ((t • a) 0) ((t • a) 1) ((t • a) 2) =
        t • SU2Rep.su2Mat (a 0) (a 1) (a 2) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [SU2Rep.su2Mat] <;> ring
    rw [h, Matrix.mul_smul, Matrix.smul_mul, map_smul]
    rfl

/-- The matrix of conjugation by `k` in the coordinates of `su(2)`. -/
def adMatrix (k : specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 3) (Fin 3) ℝ :=
  LinearMap.toMatrix' (adCoords k)

/-- Conjugation in coordinates. -/
theorem adMatrix_mulVec (k : specialUnitaryGroup (Fin 2) ℂ) (a : Fin 3 → ℝ) (l : Fin 3) :
    (adMatrix k *ᵥ a) l =
      SU2Rep.su2CoordLin l (k.1 * SU2Rep.su2Mat (a 0) (a 1) (a 2) * (k⁻¹).1) := by
  rw [adMatrix, LinearMap.toMatrix'_mulVec]
  rfl

/-- Conjugation by a product. -/
theorem adMatrix_mul (k m : specialUnitaryGroup (Fin 2) ℂ) :
    adMatrix (k * m) = adMatrix k * adMatrix m := by
  rw [adMatrix, adMatrix, adMatrix, ← LinearMap.toMatrix'_comp]
  congr 1
  refine LinearMap.ext fun a => funext fun l => ?_
  change _ = SU2Rep.su2CoordLin l (k.1 * SU2Rep.su2Mat (adCoords m a 0) (adCoords m a 1)
    (adCoords m a 2) * (k⁻¹).1)
  rw [show SU2Rep.su2Mat (adCoords m a 0) (adCoords m a 1) (adCoords m a 2) =
      m.1 * SU2Rep.su2Mat (a 0) (a 1) (a 2) * (m⁻¹).1 from
    SU2Rep.su2Mat_su2CoordLin (SU2Rep.conj_mem_su2 m (SU2Rep.su2Mat_mem _ _ _))]
  simp [adCoords, mul_assoc]

/-- Conjugation by the identity. -/
theorem adMatrix_one : adMatrix 1 = 1 := by
  rw [adMatrix, ← LinearMap.toMatrix'_id]
  congr 1
  exact LinearMap.ext fun a => funext fun l => by
    simp [adCoords, SU2Rep.su2CoordLin_su2Mat]

/-- The entries of conjugation by `k`, in the real and imaginary parts of the first row of `k`. -/
theorem adMatrix_eq (k : specialUnitaryGroup (Fin 2) ℂ) :
    let p := (k.1 0 0).re; let q := (k.1 0 0).im; let r := (k.1 0 1).re; let s := (k.1 0 1).im
    adMatrix k = !![p ^ 2 + q ^ 2 - r ^ 2 - s ^ 2, 2 * (q * r - p * s),
      2 * (q * s + p * r); 2 * (q * r + p * s), p ^ 2 - q ^ 2 + r ^ 2 - s ^ 2,
      2 * (r * s - p * q); 2 * (q * s - p * r), 2 * (r * s + p * q),
      p ^ 2 - q ^ 2 - r ^ 2 + s ^ 2] := by
  intro p q r s
  obtain ⟨h11, h10, -⟩ := SU2Rep.su2_normal_form k
  ext l m
  rw [show adMatrix k l m = (adMatrix k *ᵥ Pi.single m 1) l by rw [mulVec_single_one]; rfl,
    adMatrix_mulVec]
  fin_cases l <;> fin_cases m <;>
    simp [SU2Rep.su2CoordLin_zero, SU2Rep.su2CoordLin_one, SU2Rep.su2CoordLin_two,
      SU2Rep.su2Mat, SU2Rep.coe_inv, Matrix.mul_apply, star_apply, h11, h10, p, q, r, s] <;>
    ring

/-- The inverse conjugation is the transpose. -/
theorem adMatrix_transpose (k : specialUnitaryGroup (Fin 2) ℂ) :
    (adMatrix k)ᵀ = adMatrix k⁻¹ := by
  obtain ⟨h11, h10, -⟩ := SU2Rep.su2_normal_form k
  rw [adMatrix_eq, adMatrix_eq]
  ext l m
  fin_cases l <;> fin_cases m <;>
    simp [SU2Rep.coe_inv, star_apply, h10] <;> ring

/-- Conjugation is orthogonal. -/
theorem transpose_adMatrix_mul_self (k : specialUnitaryGroup (Fin 2) ℂ) :
    (adMatrix k)ᵀ * adMatrix k = 1 := by
  rw [adMatrix_transpose, ← adMatrix_mul, inv_mul_cancel, adMatrix_one]

/-- Conjugation is orthogonal, from the other side. -/
theorem adMatrix_mul_transpose_self (k : specialUnitaryGroup (Fin 2) ℂ) :
    adMatrix k * (adMatrix k)ᵀ = 1 := by
  rw [adMatrix_transpose, ← adMatrix_mul, mul_inv_cancel, adMatrix_one]

/-- The sum of the squares of the coordinates of an element of `SU(2)` is one. -/
theorem sq_add_sq_of_su2 (k : specialUnitaryGroup (Fin 2) ℂ) :
    (k.1 0 0).re ^ 2 + (k.1 0 0).im ^ 2 + (k.1 0 1).re ^ 2 + (k.1 0 1).im ^ 2 = 1 := by
  obtain ⟨-, -, hn⟩ := SU2Rep.su2_normal_form k
  rw [← hn, Complex.normSq_apply, Complex.normSq_apply]
  ring

/-- Conjugation keeps the orientation and the volume of `su(2)`. -/
theorem det_adMatrix (k : specialUnitaryGroup (Fin 2) ℂ) : (adMatrix k).det = 1 := by
  have key : (adMatrix k).det = ((k.1 0 0).re ^ 2 + (k.1 0 0).im ^ 2 + (k.1 0 1).re ^ 2 +
      (k.1 0 1).im ^ 2) ^ 3 := by
    rw [adMatrix_eq, det_fin_three]
    simp
    ring
  rw [key, sq_add_sq_of_su2, one_pow]

/-- One plus conjugation by `k` has determinant eight times the square of half the trace. -/
theorem det_one_add_adMatrix (k : specialUnitaryGroup (Fin 2) ℂ) :
    (1 + adMatrix k).det = 8 * (k.1 0 0).re ^ 2 := by
  set N := (k.1 0 0).re ^ 2 + (k.1 0 0).im ^ 2 + (k.1 0 1).re ^ 2 + (k.1 0 1).im ^ 2 with hN
  have key : (N • (1 : Matrix (Fin 3) (Fin 3) ℝ) + adMatrix k).det =
      8 * (k.1 0 0).re ^ 2 * N ^ 2 := by
    rw [hN, adMatrix_eq, det_fin_three]
    simp
    ring
  rwa [hN, sq_add_sq_of_su2, one_smul, one_pow, mul_one] at key

end Casson.HeegaardSign

end

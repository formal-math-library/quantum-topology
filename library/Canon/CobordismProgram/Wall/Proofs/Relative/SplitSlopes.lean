import Canon.CobordismGeneral.Generation.Proofs.Slopes.Exists
import Canon.CobordismProgram.Wall.Proofs.Relative.Hyperplane

/-!
# Slopes which do not change along the collar

Where the Hessian splits off the last vector, positive, a nonpositive vector has a nonzero and
nonpositive part in the hyperplane of the first vectors and every framing row and kernel vector
lies there.  So a differential of the times with a slope condition of the steps keeps it when it
is read on that part, and then it does not change along the last vector.

## Main definitions

* `CobordismProgram.Relative.flatPart n`: the part in the hyperplane of the first vectors.

## Main results

* `CobordismProgram.Relative.exists_flat_isMorseSlope`, `exists_flat_isBirthSlope`.
-/

open Set Matrix
open CobordismGeneral (CriticalData)
open CobordismGeneral.CriticalData (IsTimed)
open CobordismGeneral.Generation (Coord rowDir exists_isMorseSlope exists_isBirthSlope)

noncomputable section

namespace CobordismProgram.Relative

variable {n k : ℕ}

/-- The part of a vector in the hyperplane of the first ones. -/
def flatPart (n : ℕ) : Coord (n + 1) →L[ℝ] Coord (n + 1) :=
  ContinuousLinearMap.id ℝ _ -
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)).smulRight
      (Pi.single (Fin.last n) 1 : Coord (n + 1))

/-- It forgets the last coordinate. -/
theorem flatPart_apply (u : Coord (n + 1)) :
    flatPart n u = u - u (Fin.last n) • (Pi.single (Fin.last n) 1 : Coord (n + 1)) :=
  rfl

@[simp]
theorem flatPart_apply_last (u : Coord (n + 1)) : flatPart n u (Fin.last n) = 0 := by
  simp [flatPart_apply]

/-- It kills the last vector. -/
theorem flatPart_single_last :
    flatPart n (Pi.single (Fin.last n) 1 : Coord (n + 1)) = 0 := by
  simp [flatPart_apply]

/-- A vector with last coordinate zero is its own part. -/
theorem flatPart_eq_self {u : Coord (n + 1)} (h : u (Fin.last n) = 0) : flatPart n u = u := by
  simp [flatPart_apply, h]

/-- A product with a vector in the hyperplane reads the part there. -/
theorem dotProduct_flatPart {w : Coord (n + 1)} (h : w (Fin.last n) = 0) (u : Coord (n + 1)) :
    w ⬝ᵥ flatPart n u = w ⬝ᵥ u := by
  simp [flatPart_apply, dotProduct_sub, h]

variable {J : CriticalData (n + 1)}

/-- **The part of a nonpositive vector in the hyperplane is nonzero and nonpositive.** -/
theorem IsWallSplit.flatPart_nonpos (hJ : J.IsRegular) (h : IsWallSplit J) {u : Coord (n + 1)}
    (hu : u ≠ 0) (hneg : J.hessian u u ≤ 0) :
    flatPart n u ≠ 0 ∧ J.hessian (flatPart n u) (flatPart n u) ≤ 0 := by
  set e : Coord (n + 1) := Pi.single (Fin.last n) 1 with he
  set w := flatPart n u
  have hu' : u = w + u (Fin.last n) • e := by simp [w, flatPart_apply, he]
  have hdec : J.hessian u u = J.hessian w w + u (Fin.last n) ^ 2 * J.hessian e e := by
    have h₀ : J.hessian e w = 0 := h.1 w (flatPart_apply_last u)
    conv_lhs => rw [hu', hJ.hessian_eq]
    simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul]
    simp only [← hJ.hessian_eq, hJ.symm w e, h₀]
    ring
  refine ⟨fun hw ↦ ?_, ?_⟩
  · have hl : u (Fin.last n) ≠ 0 := fun hl ↦ hu (by rw [hu', hw, hl, zero_smul, add_zero])
    rw [hdec, hw, hJ.hessian_eq 0 0, zero_dotProduct, zero_add] at hneg
    exact (mul_pos (by positivity) h.2.1).not_ge hneg
  · nlinarith [mul_nonneg (sq_nonneg (u (Fin.last n))) h.2.1.le]

/-- A negative projection of split data has values in the hyperplane. -/
theorem IsWallSplit.mulVec_apply_last (hJ : J.IsRegular) (h : IsWallSplit J) {r : ℕ}
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hM : CobordismGeneral.IsNegativeProjection J.hessianMatrix r M) (v : Coord (n + 1)) :
    (M *ᵥ v) (Fin.last n) = 0 := by
  rw [← one_mul ((M *ᵥ v) (Fin.last n)), ← single_dotProduct, dotProduct_mulVec,
    ← mulVec_transpose, hM.transpose_eq, h.mulVec_single_last hJ hM, zero_dotProduct]

/-- **Morse slopes which vanish along the last vector.** -/
theorem exists_flat_isMorseSlope (hJ : J.IsRegular) (h : IsWallSplit J)
    (hb : J.IsBeforeBirths k) :
    ∃ T : Coord (n + 1) →L[ℝ] Coord (n + 1), T (Pi.single (Fin.last n) 1) = 0 ∧
      CriticalData.IsMorseSlope { J with slope := T } k := by
  obtain ⟨T, hT⟩ := exists_isMorseSlope hJ hb
  refine ⟨T.comp (flatPart n), by simp [flatPart_single_last], fun hk P hP u hu hneg ↦ ?_⟩
  obtain ⟨hw, hwneg⟩ := h.flatPart_nonpos hJ hu hneg
  refine (hT hk P hP _ hw hwneg).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [dotProduct_flatPart (h.mulVec_apply_last hJ hP _)]
  rfl

/-- **Birth slopes which vanish along the last vector.** -/
theorem exists_flat_isBirthSlope (hJ : J.IsRegular) (h : IsWallSplit J)
    (hb : J.IsAllowed (k + 1)) :
    ∃ T : Coord (n + 1) →L[ℝ] Coord (n + 1), T (Pi.single (Fin.last n) 1) = 0 ∧
      CriticalData.IsBirthSlope { J with slope := T } k := by
  obtain ⟨T, hT⟩ := exists_isBirthSlope hJ hb
  refine ⟨T.comp (flatPart n), by simp [flatPart_single_last],
    fun hk hn P v hP hPv hv hker ↦ ?_⟩
  obtain ⟨h₁, h₂⟩ := hT hk hn P v hP hPv hv hker
  have hv0 : v (Fin.last n) = 0 := by
    rw [← hPv]
    exact h.mulVec_apply_last hJ hP v
  refine ⟨fun u hu hneg ht ↦ ?_, ?_⟩
  · obtain ⟨hw, hwneg⟩ := h.flatPart_nonpos hJ hu hneg
    have ht' : IsTimed J hk P (flatPart n u) := fun i hi ↦ by
      rw [dotProduct_flatPart (h.mulVec_apply_last hJ hP _)]
      exact ht i hi
    refine (h₁ _ hw hwneg ht').trans_eq ?_
    simp only [CriticalData.birthPairing, dotProduct_flatPart (h.mulVec_apply_last hJ hP _),
      dotProduct_flatPart hv0, ContinuousLinearMap.comp_apply]
  · simpa [flatPart_eq_self hv0] using h₂

end CobordismProgram.Relative

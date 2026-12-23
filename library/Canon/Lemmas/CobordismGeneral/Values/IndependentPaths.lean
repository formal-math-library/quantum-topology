import Canon.Lemmas.Matrix.DetPosConnected
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Components of the spaces of independent tuples of vectors

Any `k < n` independent vectors of `ℝⁿ` are joined to the first `k` coordinate vectors through
independent ones, and `n` independent vectors to the coordinate vectors or to their image under
the reflection of one coordinate, by the sign of the determinant.

## Main definitions

* `CobordismGeneral.Values.independentTuples k n`, `coordinateTuple h`.

## Main results

* `CobordismGeneral.Values.joinedIn_coordinateTuple`
* `CobordismGeneral.Values.joinedIn_coordinateTuple_or_update`
-/

open Matrix Set

namespace CobordismGeneral.Values

variable {k n : ℕ}

/-- The independent tuples of `k` vectors of `ℝⁿ`. -/
def independentTuples (k n : ℕ) : Set (Fin k → Fin n → ℝ) := {B | LinearIndependent ℝ B}

/-- The first `k` coordinate vectors. -/
noncomputable def coordinateTuple (h : k ≤ n) : Fin k → Fin n → ℝ :=
  fun i ↦ Pi.single (i.castLE h) 1

/-- Chosen rows of a matrix with nonzero determinant are independent. -/
theorem rows_mem_independentTuples {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.det ≠ 0) (h : k ≤ n) :
    (fun i ↦ M (i.castLE h)) ∈ independentTuples k n :=
  ((linearIndependent_rows_iff_isUnit.2 ((M.isUnit_iff_isUnit_det).2 hM.isUnit)).comp _
    (Fin.castLE_injective h) :)

/-- Independent vectors are the first rows of an invertible matrix. -/
theorem exists_det_ne_zero_of_independent : ∀ (d k : ℕ) (h : k + d = n) (B : Fin k → Fin n → ℝ),
    B ∈ independentTuples k n →
      ∃ M : Matrix (Fin n) (Fin n) ℝ,
        M.det ≠ 0 ∧ ∀ i : Fin k, M (i.castLE (by omega)) = B i := by
  intro d
  induction d with
  | zero =>
    intro k h B hB
    obtain rfl : k = n := by omega
    refine ⟨Matrix.of B, ?_, fun i ↦ rfl⟩
    have hu : IsUnit (Matrix.of B) := linearIndependent_rows_iff_isUnit.1 hB
    exact ((Matrix.of B).isUnit_iff_isUnit_det.1 hu).ne_zero
  | succ d ih =>
    intro k h B hB
    obtain ⟨v, hv⟩ := exists_linearIndependent_snoc_of_lt_finrank hB
      (by rw [Module.finrank_fin_fun]; omega)
    obtain ⟨M, hM, hMB⟩ := ih (k + 1) (by omega) (Fin.snoc B v) hv
    refine ⟨M, hM, fun i ↦ ?_⟩
    have := hMB i.castSucc
    rwa [Fin.snoc_castSucc] at this

/-- The first rows of two matrices of positive determinant are joined through independent
tuples. -/
theorem joinedIn_rows {M : Matrix (Fin n) (Fin n) ℝ} (hM : 0 < M.det) (h : k ≤ n) :
    JoinedIn (independentTuples k n) (fun i ↦ M (i.castLE h)) (coordinateTuple h) := by
  have hj : JoinedIn (DetPos (Fin n)) M 1 := Matrix.joinedIn_detPos_one hM
  have hc : Continuous fun A : Matrix (Fin n) (Fin n) ℝ ↦ fun i : Fin k ↦ A (i.castLE h) :=
    continuous_pi fun i ↦ continuous_apply (i.castLE h)
  have h1 : (fun i : Fin k ↦ (1 : Matrix (Fin n) (Fin n) ℝ) (i.castLE h)) = coordinateTuple h :=
    funext fun i ↦ funext fun j ↦ by
      simp [coordinateTuple, Matrix.one_apply, Pi.single_apply, eq_comm]
  rw [← h1]
  refine (hj.map hc).mono ?_
  rintro _ ⟨A, hA, rfl⟩
  exact rows_mem_independentTuples (ne_of_gt hA) h

/-- **Fewer than `n` independent vectors of `ℝⁿ` are joined to the coordinate vectors.** -/
theorem joinedIn_coordinateTuple (h : k < n) {B : Fin k → Fin n → ℝ}
    (hB : B ∈ independentTuples k n) :
    JoinedIn (independentTuples k n) B (coordinateTuple h.le) := by
  obtain ⟨M, hM, hMB⟩ := exists_det_ne_zero_of_independent (n - k) k (by omega) B hB
  obtain hlt | hgt := lt_or_gt_of_ne hM
  · let M' := M.updateRow ⟨k, h⟩ ((-1 : ℝ) • M ⟨k, h⟩)
    have hd : 0 < M'.det := by
      rw [det_updateRow_smul, updateRow_eq_self]
      linarith
    have e : (fun i : Fin k ↦ M' (i.castLE h.le)) = B := funext fun i ↦ by
      rw [← hMB i]
      exact updateRow_ne fun e ↦ (Nat.ne_of_lt i.isLt) (congrArg Fin.val e)
    exact e ▸ joinedIn_rows hd h.le
  · exact (funext hMB : (fun i : Fin k ↦ M (i.castLE h.le)) = B) ▸ joinedIn_rows hgt h.le

/-- **`n` independent vectors of `ℝⁿ` are joined to the coordinate vectors or to these with one
of them reversed.** -/
theorem joinedIn_coordinateTuple_or_update (i₀ : Fin n) {B : Fin n → Fin n → ℝ}
    (hB : B ∈ independentTuples n n) :
    JoinedIn (independentTuples n n) B (coordinateTuple le_rfl) ∨
      JoinedIn (independentTuples n n) B
        (Function.update (coordinateTuple le_rfl) i₀ (-coordinateTuple le_rfl i₀)) := by
  obtain ⟨M, hM, hMB⟩ := exists_det_ne_zero_of_independent 0 n rfl B hB
  obtain rfl : Matrix.of B = M := funext fun i ↦ (hMB i).symm
  obtain hlt | hgt := lt_or_gt_of_ne hM
  · right
    let f : (Fin n → Fin n → ℝ) → Fin n → Fin n → ℝ := fun A ↦ Function.update A i₀ (-A i₀)
    have hf : Continuous f := continuous_id.update i₀ (continuous_apply i₀).neg
    have hd : 0 < (Matrix.of (f B)).det := by
      have : Matrix.of (f B) = (Matrix.of B).updateRow i₀ ((-1 : ℝ) • Matrix.of B i₀) := by
        rw [neg_one_smul]
        rfl
      rw [this, det_updateRow_smul, updateRow_eq_self]
      linarith
    have hj := ((joinedIn_rows hd le_rfl).map hf).mono (V := independentTuples n n) ?_
    · refine cast ?_ hj
      congr 1
      funext i j
      simp only [f, Function.update_apply, Fin.castLE_rfl, id_eq]
      split_ifs <;> simp [*]
    · rintro _ ⟨A, hA, rfl⟩
      have hA' : LinearIndependent ℝ A := hA
      show LinearIndependent ℝ (f A)
      convert hA'.units_smul (fun i ↦ if i = i₀ then (-1 : ℝˣ) else 1) using 1
      funext i
      by_cases hi : i = i₀ <;> simp [f, hi]
  · exact .inl (joinedIn_rows hgt le_rfl)

end CobordismGeneral.Values

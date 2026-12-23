/-
Tests for dual flags, the outer involution and relative positions.
-/
import Canon.FockGoncharov.HigherTeichmuller.FlagDuality
import Canon.Lemmas.FockGoncharov.DualFlag
import Canon.Lemmas.FockGoncharov.FlagMinor
import Mathlib.Tactic

/-!
# Tests for duality and relative position of flags
-/

namespace FockGoncharov.FlagDualitySanity

open HigherTeichmuller Matrix
open scoped MatrixGroups

variable {K : Type*} [Field K] {m : ℕ}

/-- The outer involution is an involution. -/
theorem contragredient_twice (A : PGL(m, K)) : contragredient (contragredient A) = A :=
  contragredient_contragredient A

/-- It is the inverse of the transpose, not the transpose or the inverse: a unipotent upper
triangular matrix goes to the lower triangular one with the opposite entry. -/
theorem contragredient_unipotent (t : ℚ) :
    contragredient (ProjGenLinGroup.mk
        (GeneralLinearGroup.mkOfDetNeZero !![1, t; 0, 1] (by simp [det_fin_two_of]))) =
      ProjGenLinGroup.mk
        (GeneralLinearGroup.mkOfDetNeZero !![1, 0; -t, 1] (by simp [det_fin_two_of])) := by
  rw [contragredient_mk]
  refine congrArg _ (Units.ext ?_)
  show (((GeneralLinearGroup.mkOfDetNeZero !![1, t; 0, 1] (by simp [det_fin_two_of]))⁻¹ :
    GL (Fin 2) ℚ).1)ᵀ = !![1, 0; -t, 1]
  rw [Matrix.coe_units_inv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [GeneralLinearGroup.mkOfDetNeZero, Matrix.inv_def, Matrix.adjugate_fin_two, det_fin_two]

/-- For `m = 2` the involution is inner: the conjugation by `(0 1; -1 0)`. -/
theorem contragredient_two (A : PGL(2, K)) :
    contragredient A = ProjGenLinGroup.mk
      (GeneralLinearGroup.mkOfDetNeZero (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) K)
        (by simp [det_fin_two_of])) * A * (ProjGenLinGroup.mk
      (GeneralLinearGroup.mkOfDetNeZero (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) K)
        (by simp [det_fin_two_of])))⁻¹ := by
  induction A using ProjGenLinGroup.induction_on with
  | mk g =>
    set w : GL (Fin 2) K :=
      GeneralLinearGroup.mkOfDetNeZero (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) K)
        (by simp [det_fin_two_of]) with hw
    rw [contragredient_mk, eq_mul_inv_iff_mul_eq, ← map_mul, ← map_mul]
    have hd : (g : Matrix (Fin 2) (Fin 2) K).det ≠ 0 := g.det_ne_zero
    have key : contragredientGL g * w * GeneralLinearGroup.scalar (Fin 2)
        (Units.mk0 _ hd) = w * g := by
      refine Units.ext ?_
      simp only [Units.val_mul]
      show ((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)ᵀ * !![0, 1; -1, 0] *
        Matrix.scalar (Fin 2) (g : Matrix (Fin 2) (Fin 2) K).det =
          !![0, 1; -1, 0] * (g : Matrix (Fin 2) (Fin 2) K)
      rw [Matrix.coe_units_inv, Matrix.inv_def, Matrix.adjugate_fin_two]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Ring.inverse_eq_inv'] <;>
        field_simp
    refine (ProjGenLinGroup.mk (n := Fin 2) (R := K)).map_mul _ _ |>.symm.trans ?_
    rw [← key, map_mul, map_mul, ProjGenLinGroup.mk_scalar, mul_one, map_mul]

/-- For `m = 3` it is outer: no conjugation of `PGL₃(ℚ)` is equal to it. -/
theorem contragredient_three_outer :
    ¬ ∃ x : PGL(3, ℚ), ∀ A : PGL(3, ℚ), contragredient A = x * A * x⁻¹ := by
  rintro ⟨x, hx⟩
  induction x using ProjGenLinGroup.induction_on with
  | mk y =>
    let g : GL (Fin 3) ℚ := GeneralLinearGroup.mkOfDetNeZero (diagonal ![1, 1, 2])
      (by simp [Fin.prod_univ_three])
    have h := hx (ProjGenLinGroup.mk g)
    rw [contragredient_mk, ← map_inv, ← map_mul, ← map_mul] at h
    have hc : (contragredientGL g)⁻¹ * (y * g * y⁻¹) ∈ Subgroup.center (GL (Fin 3) ℚ) :=
      QuotientGroup.eq.1 h
    rw [GeneralLinearGroup.center_eq_range_scalar] at hc
    obtain ⟨u, hu⟩ := hc
    have e : contragredientGL g * GeneralLinearGroup.scalar (Fin 3) u = y * g * y⁻¹ := by
      rw [hu, mul_inv_cancel_left]
    have hg : (g : Matrix (Fin 3) (Fin 3) ℚ) = diagonal ![1, 1, 2] := rfl
    have hg' : (contragredientGL g : Matrix (Fin 3) (Fin 3) ℚ) = diagonal ![1, 1, 1 / 2] := by
      show ((g⁻¹ : GL (Fin 3) ℚ) : Matrix (Fin 3) (Fin 3) ℚ)ᵀ = _
      rw [Matrix.coe_units_inv, hg, Matrix.inv_diagonal, diagonal_transpose]
      congr 1
      refine (Ring.inverse_unit (⟨![1, 1, 2], ![1, 1, 1 / 2], ?_, ?_⟩ : (Fin 3 → ℚ)ˣ)) <;>
        funext i <;> fin_cases i <;> norm_num
    have em : diagonal ![1, 1, (1 / 2 : ℚ)] * Matrix.scalar (Fin 3) (u : ℚ) =
        (y : Matrix (Fin 3) (Fin 3) ℚ) * diagonal ![1, 1, 2] *
          ((y⁻¹ : GL (Fin 3) ℚ) : Matrix (Fin 3) (Fin 3) ℚ) := by
      rw [← hg', ← hg]
      exact congrArg (fun z : GL (Fin 3) ℚ => (z : Matrix (Fin 3) (Fin 3) ℚ)) e
    have hy : (y : Matrix (Fin 3) (Fin 3) ℚ).det *
        (((y⁻¹ : GL (Fin 3) ℚ) : Matrix (Fin 3) (Fin 3) ℚ)).det = 1 := by
      rw [← Matrix.det_mul, Units.mul_inv, det_one]
    have ed := congrArg Matrix.det em
    rw [det_mul, det_mul, det_mul] at ed
    have ep := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℚ => (M + 1).det) em
    have ec : (y : Matrix (Fin 3) (Fin 3) ℚ) * diagonal ![1, 1, 2] *
          ((y⁻¹ : GL (Fin 3) ℚ) : Matrix (Fin 3) (Fin 3) ℚ) + 1 =
        (y : Matrix (Fin 3) (Fin 3) ℚ) * (diagonal ![1, 1, 2] + 1) *
          ((y⁻¹ : GL (Fin 3) ℚ) : Matrix (Fin 3) (Fin 3) ℚ) := by
      rw [Matrix.mul_add, Matrix.add_mul, mul_one, Units.mul_inv]
    have es : Matrix.scalar (Fin 3) (u : ℚ) = diagonal fun _ => (u : ℚ) := rfl
    rw [ec, det_mul, det_mul, mul_right_comm (y : Matrix (Fin 3) (Fin 3) ℚ).det, hy, one_mul]
      at ep
    rw [mul_right_comm (y : Matrix (Fin 3) (Fin 3) ℚ).det, hy, one_mul] at ed
    rw [es, diagonal_mul_diagonal, ← diagonal_one, diagonal_add, diagonal_add, det_diagonal,
      det_diagonal, Fin.prod_univ_three, Fin.prod_univ_three] at ep
    rw [es, det_diagonal, det_diagonal, det_diagonal, Fin.prod_univ_three, Fin.prod_univ_three,
      Fin.prod_univ_three] at ed
    simp at ed ep
    have h97 : (u : ℚ) = 154 / 97 := by nlinarith
    rw [h97] at ed
    norm_num at ed

/-- The involution `*` of the source for `m = 3`, the contragredient followed by the conjugation
by the lift of `w₀`, carries the simple root subgroup `x₁` to `x₂` and preserves the pinning. -/
theorem contragredient_star_three (t : ℚ) :
    let w : GL (Fin 3) ℚ := GeneralLinearGroup.mkOfDetNeZero !![0, 0, 1; 0, -1, 0; 1, 0, 0]
      (by simp [det_fin_three])
    ProjGenLinGroup.mk w * contragredient (ProjGenLinGroup.mk
        (GeneralLinearGroup.mkOfDetNeZero !![1, t, 0; 0, 1, 0; 0, 0, 1] (by simp [det_fin_three]))) *
        (ProjGenLinGroup.mk w)⁻¹ =
      ProjGenLinGroup.mk
        (GeneralLinearGroup.mkOfDetNeZero !![1, 0, 0; 0, 1, t; 0, 0, 1] (by simp [det_fin_three]))
    := by
  intro w
  rw [contragredient_mk, mul_inv_eq_iff_eq_mul, ← map_mul, ← map_mul]
  refine congrArg _ (Units.ext ?_)
  have hA : (((GeneralLinearGroup.mkOfDetNeZero !![1, t, 0; 0, 1, 0; 0, 0, 1]
      (by simp [det_fin_three]) : GL (Fin 3) ℚ)⁻¹ : GL (Fin 3) ℚ) : Matrix (Fin 3) (Fin 3) ℚ) =
        !![1, -t, 0; 0, 1, 0; 0, 0, 1] := by
    rw [Matrix.coe_units_inv]
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [GeneralLinearGroup.mkOfDetNeZero, Matrix.mul_apply, Fin.sum_univ_three]
  simp only [Units.val_mul]
  show (w : Matrix (Fin 3) (Fin 3) ℚ) * (((GeneralLinearGroup.mkOfDetNeZero _ _)⁻¹ :
    GL (Fin 3) ℚ) : Matrix (Fin 3) (Fin 3) ℚ)ᵀ = _
  rw [hA]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [w, GeneralLinearGroup.mkOfDetNeZero, Matrix.mul_apply, Fin.sum_univ_three]

/-- The dual flag exists and is unique. -/
theorem existsUnique_dual (F : Flag K m) : ∃! F', IsDualFlag F F' :=
  existsUnique_isDualFlag F

/-- Duality carries the action to the contragredient action. -/
theorem dual_smul {F G : Flag K m} (h : IsDualFlag F G) (A : PGL(m, K)) :
    IsDualFlag (A • F) (contragredient A • G) :=
  h.smul A

/-- The dual of the standard flag is the reversed standard flag. -/
theorem dual_standard :
    IsDualFlag ((1 : GL (Fin m) K) : Flag K m) (permGL Fin.revPerm : GL (Fin m) K) := by
  simpa using isDualFlag_contragredientGL (1 : GL (Fin m) K)

/-- The isotropic line of `(ℤ/2)²` is its own dual, as it is orthogonal to itself. -/
theorem dual_isotropic [Fact (Nat.Prime 2)] (g : GL (Fin 2) (ZMod 2))
    (hg : (g : Matrix (Fin 2) (Fin 2) (ZMod 2)) = !![1, 0; 1, 1]) :
    IsDualFlag (g : Flag (ZMod 2) 2) g := by
  refine (isDualFlag_mk_iff g g).2 fun i j hij => ?_
  obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := ⟨Fin.ext (by simp; omega), Fin.ext (by simp; omega)⟩
  rw [hg]
  simp [Matrix.mul_apply, Fin.sum_univ_two]
  rfl

/-- A non-example: for `m ≥ 2` the standard flag is not its own dual. -/
theorem not_dual_self (hm : 2 ≤ m) :
    ¬ IsDualFlag ((1 : GL (Fin m) K) : Flag K m) ((1 : GL (Fin m) K)) := by
  intro h
  have := (isDualFlag_mk_iff 1 1).1 h ⟨0, by omega⟩ ⟨0, by omega⟩ (by show 0 + 0 + 1 < m; omega)
  simp at this

/-- A flag is in position `1` with itself and in no other position. -/
theorem position_self_iff (F : Flag K m) (w : Equiv.Perm (Fin m)) :
    HasRelativePosition F F w ↔ w = 1 := by
  refine ⟨?_, fun h => h ▸ hasRelativePosition_self F⟩
  rintro ⟨g, a, rfl, ha, e⟩
  obtain rfl : a = g * permGL w := Units.ext (e.trans (mul_permGL g w).symm)
  have hb : permGL (K := K) w ∈ borelUpper m K := by
    have h := QuotientGroup.eq.1 ha.symm
    rwa [← mul_assoc, inv_mul_cancel, one_mul] at h
  have hle : ∀ j, w j ≤ j := fun j => le_of_not_gt fun hlt => by
    have := hb (show id j < id (w j) from hlt)
    rw [show ((permGL w : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) (w j) j =
      (1 : Matrix (Fin m) (Fin m) K) (w j) (w j) from rfl, Matrix.one_apply_eq] at this
    exact one_ne_zero this
  refine Equiv.ext fun j => ?_
  rw [Equiv.Perm.coe_one, id_eq]
  by_contra hne
  have hsum : ∑ j, ((w j : Fin m) : ℕ) < ∑ j : Fin m, (j : ℕ) :=
    Finset.sum_lt_sum (fun i _ => hle i)
      ⟨j, Finset.mem_univ j, lt_of_le_of_ne (hle j) fun e => hne (Fin.ext e)⟩
  exact hsum.ne (Equiv.sum_comp w fun j : Fin m => (j : ℕ))

/-- The position of the reversed pair is the inverse. -/
theorem position_swap {F G : Flag K m} {w : Equiv.Perm (Fin m)} (h : HasRelativePosition F G w) :
    HasRelativePosition G F w⁻¹ := by
  obtain ⟨g, a, rfl, rfl, e⟩ := h
  exact ⟨a, g, rfl, rfl, by ext i j; simp [e]⟩

/-- The position does not change under the group. -/
theorem position_smul {F G : Flag K m} {w : Equiv.Perm (Fin m)} (h : HasRelativePosition F G w)
    (A : PGL(m, K)) : HasRelativePosition (A • F) (A • G) w :=
  h.smul A

/-- The standard flag and the flag spanned by `e (w 0), e (w 1), …` are in position `w`; for
`w` the longest element these are the standard flag and its opposite. -/
theorem position_standard (w : Equiv.Perm (Fin m)) :
    HasRelativePosition ((1 : GL (Fin m) K) : Flag K m) (permGL w : GL (Fin m) K) w :=
  ⟨1, permGL w, rfl, rfl, by simp [permGL]⟩

/-- In position `w` to the standard flag the line of the second flag lies in the span of the
first `w 0 + 1` coordinate vectors: the order of the indices is not that of `w⁻¹`. -/
theorem position_first_line {G : Flag K m} {w : Equiv.Perm (Fin m)}
    (h : HasRelativePosition ((1 : GL (Fin m) K) : Flag K m) G w) (hm : 0 < m) (i : Fin m)
    (hi : w ⟨0, hm⟩ < i) : flagFrame G ⟨0, hm⟩ i = 0 := by
  obtain ⟨g, a, hg, rfl, e⟩ := h
  have hb : g ∈ borelUpper m K := by
    have := QuotientGroup.eq.1 hg.symm
    rwa [inv_one, one_mul] at this
  obtain ⟨b, hb', hf⟩ := flagFrame_mk a
  rw [hf, transpose_apply, Units.val_mul, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  rcases eq_or_ne l ⟨0, hm⟩ with rfl | hl
  · rw [e, submatrix_apply, id_eq, hb (show id (w ⟨0, hm⟩) < id i from hi), zero_mul]
  · rw [hb' (show id (⟨0, hm⟩ : Fin m) < id l from
      Nat.pos_of_ne_zero fun e' => hl (Fin.ext e')), mul_zero]

/-- The line `e 2` is not in the position of the cycle `c` with `c 0 = 1` to the standard flag;
it is in that of `c⁻¹`. -/
theorem not_position_inverse :
    ¬ HasRelativePosition ((1 : GL (Fin 3) ℚ) : Flag ℚ 3)
      (permGL (finRotate 3)⁻¹ : GL (Fin 3) ℚ) (finRotate 3) := fun h => by
  have h0 := position_first_line h (by norm_num) 2 (by decide)
  obtain ⟨b, hb, hf⟩ := flagFrame_mk (permGL (K := ℚ) (finRotate 3)⁻¹)
  rw [hf, transpose_apply, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_three] at h0
  have h1 : (b : Matrix (Fin 3) (Fin 3) ℚ) 1 0 = 0 := hb (by decide)
  have h2 : (b : Matrix (Fin 3) (Fin 3) ℚ) 2 0 = 0 := hb (by decide)
  have hd := HigherTeichmuller.diagProd_ne_zero hb 1
  have hc : ((permGL (finRotate 3)⁻¹ : GL (Fin 3) ℚ) : Matrix (Fin 3) (Fin 3) ℚ) 2 0 = 1 := by
    decide +kernel
  have h00 : (b : Matrix (Fin 3) (Fin 3) ℚ) 0 0 = 0 := by
    simpa [h1, h2, hc] using h0
  exact hd (Finset.prod_eq_zero (Finset.mem_univ 0) (by simpa using h00))

/-- The same non-example by its matrix: the flag spanned successively by `e 2, e 0, e 1` is not in
the position of the cycle `0 ↦ 1 ↦ 2 ↦ 0` to the standard flag. -/
theorem not_position_inverse_matrix :
    ¬ HasRelativePosition ((1 : GL (Fin 3) ℚ) : Flag ℚ 3)
      ((GeneralLinearGroup.mkOfDetNeZero !![0, 1, 0; 0, 0, 1; 1, 0, 0]
        (by simp [det_fin_three]) : GL (Fin 3) ℚ) : Flag ℚ 3) (finRotate 3) := by
  rw [show (GeneralLinearGroup.mkOfDetNeZero !![0, 1, 0; 0, 0, 1; 1, 0, 0]
        (by simp [det_fin_three]) : GL (Fin 3) ℚ) = permGL (finRotate 3)⁻¹ from Units.ext (by decide +kernel)]
  exact not_position_inverse

end FockGoncharov.FlagDualitySanity

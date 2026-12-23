import Mathlib.LinearAlgebra.Projectivization.Action
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The cross-ratio of four points of the projective line

The cross-ratio `r⁺` of Fock and Goncharov is normalised so that the points `∞, -1, 0, t` have the
cross-ratio `t`. It is invariant under `PGL₂`, which acts simply transitively on the triples of
different points.

## Main definitions and statements

* `FockGoncharov.AtlasSanity.pointCrossRatio`: the cross-ratio.
* `FockGoncharov.AtlasSanity.pointCrossRatio_smul`: it is invariant.
* `FockGoncharov.AtlasSanity.exists_smul_eq_points`,
  `FockGoncharov.AtlasSanity.eq_of_smul_eq_points`: the action on triples.
-/

open Matrix Projectivization
open scoped MatrixGroups LinearAlgebra.Projectivization

namespace FockGoncharov.AtlasSanity

variable {K : Type*} [Field K]

/-- The area form of the plane. -/
def area (v w : Fin 2 → K) : K :=
  v 0 * w 1 - v 1 * w 0

/-- The cross-ratio `r⁺` of four points of the projective line, the formula (9.7) of the source on
vectors that represent them. -/
noncomputable def pointCrossRatio (A B C D : ℙ K (Fin 2 → K)) : K :=
  area A.rep B.rep * area C.rep D.rep / (area A.rep D.rep * area B.rep C.rep)

/-- The point at infinity of the projective line. -/
def infinityPoint (K : Type*) [Field K] : ℙ K (Fin 2 → K) :=
  mk K ![1, 0] (by simp)

/-- The point `z` of the projective line. -/
def linePoint (z : K) : ℙ K (Fin 2 → K) :=
  mk K ![z, 1] (by simp)

/-- The area form is skew-symmetric. -/
theorem area_comm (v w : Fin 2 → K) : area w v = -area v w := by
  simp only [area]
  ring

/-- The area form is bilinear. -/
theorem area_smul_smul (s t : K) (v w : Fin 2 → K) :
    area (s • v) (t • w) = s * t * area v w := by
  simp only [area, Pi.smul_apply, smul_eq_mul]
  ring

/-- The Plücker relation. -/
theorem area_plucker (a b c d : Fin 2 → K) :
    area a b * area c d - area a c * area b d + area a d * area b c = 0 := by
  simp only [area]
  ring

/-- Two points are different when the vectors chosen for them are independent. -/
theorem area_rep_ne_zero_iff {A B : ℙ K (Fin 2 → K)} : area A.rep B.rep ≠ 0 ↔ A ≠ B := by
  rw [← linearIndependent_pair_iff_ne, ← isUnit_iff_ne_zero]
  have h := (linearIndependent_rows_iff_isUnit (A := Matrix.of ![A.rep, B.rep])).trans
    (isUnit_iff_isUnit_det _)
  rw [det_fin_two] at h
  simpa [area, mul_comm] using h.symm

/-- Two points are different when vectors that represent them are independent. -/
theorem area_ne_zero_iff {a b : Fin 2 → K} (ha : a ≠ 0) (hb : b ≠ 0) :
    area a b ≠ 0 ↔ mk K a ha ≠ mk K b hb := by
  obtain ⟨s, hs⟩ := exists_smul_eq_mk_rep K a ha
  obtain ⟨t, ht⟩ := exists_smul_eq_mk_rep K b hb
  rw [← area_rep_ne_zero_iff, ← hs, ← ht, Units.smul_def, Units.smul_def, area_smul_smul]
  simp

/-- The cross-ratio on any vectors that represent the points. -/
theorem pointCrossRatio_mk {a b c d : Fin 2 → K} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hd : d ≠ 0) : pointCrossRatio (mk K a ha) (mk K b hb) (mk K c hc) (mk K d hd) =
      area a b * area c d / (area a d * area b c) := by
  obtain ⟨ta, ea⟩ := exists_smul_eq_mk_rep K a ha
  obtain ⟨tb, eb⟩ := exists_smul_eq_mk_rep K b hb
  obtain ⟨tc, ec⟩ := exists_smul_eq_mk_rep K c hc
  obtain ⟨td, ed⟩ := exists_smul_eq_mk_rep K d hd
  rw [pointCrossRatio, ← ea, ← eb, ← ec, ← ed]
  simp only [Units.smul_def, area_smul_smul]
  have h : (ta * tb * tc * td : K) ≠ 0 := by simp
  rw [← mul_div_mul_left _ (area a d * area b c) h]
  congr 1 <;> ring

/-- The normalisation of the cross-ratio. -/
theorem pointCrossRatio_infinity (t : K) :
    pointCrossRatio (infinityPoint K) (linePoint (-1)) (linePoint 0) (linePoint t) = t := by
  rw [infinityPoint, linePoint, linePoint, linePoint, pointCrossRatio_mk]
  simp [area]

/-- A point is determined by its cross-ratio with `∞, -1, 0`. -/
theorem eq_linePoint {P : ℙ K (Fin 2 → K)} {t : K} (ht : t ≠ 0)
    (h : pointCrossRatio (infinityPoint K) (linePoint (-1)) (linePoint 0) P = t) :
    P = linePoint t := by
  induction P using Projectivization.ind with | _ v hv
  rw [infinityPoint, linePoint, linePoint, pointCrossRatio_mk] at h
  have e : v 0 / v 1 = t := by simpa [area] using h
  have h1 : v 1 ≠ 0 := fun h1 => ht (by rw [← e, h1, div_zero])
  rw [linePoint, mk_eq_mk_iff']
  refine ⟨v 1, funext fun i => ?_⟩
  fin_cases i
  · simp [← e, mul_div_cancel₀ _ h1]
  · simp

/-- A projective transformation multiplies the area form by its determinant. -/
theorem area_smul_of_GL (g : GL (Fin 2) K) (v w : Fin 2 → K) :
    area (g • v) (g • w) = (g : Matrix (Fin 2) (Fin 2) K).det * area v w := by
  simp only [area, Units.smul_def, Matrix.smul_eq_mulVec, mulVec, dotProduct, Fin.sum_univ_two,
    det_fin_two]
  ring

/-- The cross-ratio is invariant under projective transformations. -/
theorem pointCrossRatio_smul (g : PGL(2, K)) (A B C D : ℙ K (Fin 2 → K)) :
    pointCrossRatio (g • A) (g • B) (g • C) (g • D) = pointCrossRatio A B C D := by
  obtain ⟨g, rfl⟩ := ProjGenLinGroup.mk_surjective g
  induction A using Projectivization.ind with | _ a ha
  induction B using Projectivization.ind with | _ b hb
  induction C using Projectivization.ind with | _ c hc
  induction D using Projectivization.ind with | _ d hd
  have hg : (g : Matrix (Fin 2) (Fin 2) K).det ≠ 0 :=
    ((isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero
  simp only [PGL.mk_smul_mk, pointCrossRatio_mk, area_smul_of_GL]
  rw [← mul_div_mul_left _ (area a d * area b c) (mul_ne_zero hg hg)]
  congr 1 <;> ring

/-- Counted from the next point, the cross-ratio is inverted. -/
theorem pointCrossRatio_shift (A B C D : ℙ K (Fin 2 → K)) :
    pointCrossRatio B C D A = (pointCrossRatio A B C D)⁻¹ := by
  rw [pointCrossRatio, pointCrossRatio, inv_div, area_comm A.rep D.rep, area_comm A.rep B.rep,
    neg_mul, mul_neg, neg_div_neg_eq, mul_comm (area B.rep C.rep)]

/-- The cross-ratio can be counted from either of two opposite points. -/
theorem pointCrossRatio_shift_shift (A B C D : ℙ K (Fin 2 → K)) :
    pointCrossRatio C D A B = pointCrossRatio A B C D := by
  rw [pointCrossRatio_shift, pointCrossRatio_shift, inv_inv]

/-- The change of the cross-ratio when the second point is replaced. -/
theorem pointCrossRatio_replace (A B B' C D : ℙ K (Fin 2 → K)) (hAB : A ≠ B) (hBC : B ≠ C) :
    pointCrossRatio A B' C D = pointCrossRatio A B C D * -pointCrossRatio A B' C B := by
  have h1 := area_rep_ne_zero_iff.2 hAB
  have h2 := area_rep_ne_zero_iff.2 hBC
  simp only [pointCrossRatio, area_comm B.rep C.rep]
  field_simp

/-- The replacement of the second point by itself. -/
theorem neg_pointCrossRatio_self (A B C : ℙ K (Fin 2 → K)) (hAB : A ≠ B) (hBC : B ≠ C) :
    -pointCrossRatio A B C B = 1 := by
  have h1 := area_rep_ne_zero_iff.2 hAB
  have h2 := area_rep_ne_zero_iff.2 hBC
  simp only [pointCrossRatio, area_comm B.rep C.rep]
  field_simp

/-- The cross-ratio with the second and the third point exchanged, by the Plücker relation. -/
theorem neg_pointCrossRatio_follow (A B C D : ℙ K (Fin 2 → K)) (hAD : A ≠ D) (hBC : B ≠ C) :
    -pointCrossRatio B D A C = 1 + pointCrossRatio A B C D := by
  have h := area_plucker A.rep B.rep C.rep D.rep
  have h1 := area_rep_ne_zero_iff.2 hAD
  have h2 := area_rep_ne_zero_iff.2 hBC
  simp only [pointCrossRatio, area_comm A.rep D.rep]
  field_simp
  linear_combination -h

/-- The cross-ratio with the first and the second point exchanged, by the Plücker relation. -/
theorem neg_pointCrossRatio_precede (A B C D : ℙ K (Fin 2 → K)) (hAB : A ≠ B) (hCD : C ≠ D) :
    -pointCrossRatio C D B A = (1 + (pointCrossRatio A B C D)⁻¹)⁻¹ := by
  have h := area_plucker A.rep B.rep C.rep D.rep
  have h1 := area_rep_ne_zero_iff.2 hAB
  have h2 := area_rep_ne_zero_iff.2 hCD
  have e : 1 + (pointCrossRatio A B C D)⁻¹ =
      area A.rep C.rep * area B.rep D.rep / (area A.rep B.rep * area C.rep D.rep) := by
    rw [pointCrossRatio, inv_div]
    field_simp
    linear_combination h
  rw [e, inv_div, pointCrossRatio, area_comm A.rep B.rep, area_comm A.rep C.rep,
    area_comm B.rep D.rep, neg_mul_neg, mul_neg, neg_div, neg_neg, mul_comm (area C.rep D.rep)]

/-- The image of a point under a projective transformation, on vectors. -/
theorem mk_smul_mk_eq (g : GL (Fin 2) K) {v w : Fin 2 → K} (hv : v ≠ 0) (hw : w ≠ 0) (a : K)
    (h : ∀ i, a * w i = (g : Matrix (Fin 2) (Fin 2) K) i 0 * v 0 +
      (g : Matrix (Fin 2) (Fin 2) K) i 1 * v 1) :
    ProjGenLinGroup.mk g • mk K v hv = mk K w hw := by
  rw [PGL.mk_smul_mk, mk_eq_mk_iff']
  refine ⟨a, funext fun i => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, h, Units.smul_def, Matrix.smul_eq_mulVec, mulVec, dotProduct,
    Fin.sum_univ_two]

/-- Three different points are the images of `∞, -1, 0`. -/
theorem exists_smul_eq_points {A B C : ℙ K (Fin 2 → K)} (hAB : A ≠ B) (hBC : B ≠ C)
    (hAC : A ≠ C) :
    ∃ g : PGL(2, K), g • infinityPoint K = A ∧ g • linePoint (-1) = B ∧ g • linePoint 0 = C := by
  induction A using Projectivization.ind with | _ a ha
  induction B using Projectivization.ind with | _ b hb
  induction C using Projectivization.ind with | _ c hc
  rw [← area_ne_zero_iff] at hAB hBC hAC
  refine ⟨ProjGenLinGroup.mk (GeneralLinearGroup.mkOfDetNeZero
    !![-area b c * a 0, area a b * c 0; -area b c * a 1, area a b * c 1] ?_),
    mk_smul_mk_eq _ _ _ (-area b c) fun i => ?_, mk_smul_mk_eq _ _ _ (area a c) fun i => ?_,
    mk_smul_mk_eq _ _ _ (area a b) fun i => ?_⟩
  · have e : (!![-area b c * a 0, area a b * c 0; -area b c * a 1, area a b * c 1]).det =
        -(area b c * area a b * area a c) := by
      rw [det_fin_two_of]
      simp only [area]
      ring
    rw [e]
    exact neg_ne_zero.2 (mul_ne_zero (mul_ne_zero hBC hAB) hAC)
  · fin_cases i <;> simp [GeneralLinearGroup.mkOfDetNeZero]
  · fin_cases i <;> simp [GeneralLinearGroup.mkOfDetNeZero, area] <;> ring
  · fin_cases i <;> simp [GeneralLinearGroup.mkOfDetNeZero]

/-- Only the identity fixes the points `∞, -1, 0`. -/
theorem eq_one_of_smul_eq {g : PGL(2, K)} (h0 : g • infinityPoint K = infinityPoint K)
    (h1 : g • linePoint (-1 : K) = linePoint (-1)) (h2 : g • linePoint (0 : K) = linePoint 0) :
    g = 1 := by
  obtain ⟨g, rfl⟩ := ProjGenLinGroup.mk_surjective g
  rw [infinityPoint, PGL.mk_smul_mk, mk_eq_mk_iff'] at h0
  rw [linePoint, PGL.mk_smul_mk, mk_eq_mk_iff'] at h1 h2
  obtain ⟨s, hs⟩ := h0
  obtain ⟨t, ht⟩ := h1
  obtain ⟨u, hu⟩ := h2
  have e : ∀ (v : Fin 2 → K) (i : Fin 2), (g • v) i = g.1 i 0 * v 0 + g.1 i 1 * v 1 := by
    intro v i
    rw [Units.smul_def, Matrix.smul_eq_mulVec, mulVec, dotProduct, Fin.sum_univ_two]
  have hs1 := congrFun hs 1
  have ht0 := congrFun ht 0
  have ht1 := congrFun ht 1
  have hu0 := congrFun hu 0
  rw [e] at hs1 ht0 ht1 hu0
  simp only [Pi.smul_apply, smul_eq_mul, cons_val_zero, cons_val_one, mul_zero, mul_one, mul_neg,
    add_zero, zero_add] at hs1 ht0 ht1 hu0
  rw [← hu0, add_zero, neg_inj] at ht0
  rw [← hs1, neg_zero, zero_add] at ht1
  have hd : g.1.det ≠ 0 := ((isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero
  rw [det_fin_two, ← hu0, ← ht0, ← ht1, zero_mul, sub_zero] at hd
  rw [ProjGenLinGroup.mk_eq_one, GeneralLinearGroup.center_eq_range_scalar]
  refine ⟨Units.mk0 t (left_ne_zero_of_mul hd), ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [← ht0, ← ht1, ← hs1, ← hu0]

/-- A projective transformation is determined by the images of `∞, -1, 0`. -/
theorem eq_of_smul_eq_points {g g' : PGL(2, K)} (h0 : g • infinityPoint K = g' • infinityPoint K)
    (h1 : g • linePoint (-1 : K) = g' • linePoint (-1))
    (h2 : g • linePoint (0 : K) = g' • linePoint 0) : g = g' := by
  refine (inv_mul_eq_one.1 (eq_one_of_smul_eq (g := g'⁻¹ * g) ?_ ?_ ?_)).symm
  · rw [mul_smul, h0, inv_smul_smul]
  · rw [mul_smul, h1, inv_smul_smul]
  · rw [mul_smul, h2, inv_smul_smul]

end FockGoncharov.AtlasSanity

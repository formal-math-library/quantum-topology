import Canon.CobordismGeneral.Generation.Proofs.Models.MorseStraight
import Canon.CobordismProgram.Wall.Proofs.Collar.Patches

/-!
# Quadratic data split along the hyperplane of the wall

Quadratic data are split along the wall when the rows do not see the last coordinate vector and
this vector is orthogonal for the form to the hyperplane and positive.  The standard models of
framings in the hyperplane are of this kind, and so are all stages of the path of such Morse data
to their standard models.

## Main definitions

* `CobordismProgram.Models.wallCoeff X p`: the value of the form on the last coordinate vector.
* `CobordismProgram.Models.IsWallData X`: the condition.

## Main results

* `IsWallData.form_eq`, `IsWallData.exists_abs_last_le`: the last coordinate splits off and is
  bounded over compact parameters.
* `CobordismProgram.Models.isWallData_standardMorse`, `IsWallData.toStandard`.
-/

open Set Matrix Canon Canon.Bordism CobordismLow
open CobordismGeneral.Generation (Coord FramingSpace QuadraticData framingRows frameProjection
  standardMorse modelForm modelForm_self_apply framingForm_apply standardRows_apply morseRow
  timedRow timedRow_apply_row timedRow_apply_untimed stepPhase stepPhase_mem
  frameProjection_eq_zero_of_rows)
open CobordismProgram.Collar (wallCoords wallCoords_last)
open scoped Matrix unitInterval

noncomputable section

-- The forms are valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismProgram.Models

variable {n c : ℕ} {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q] {k : Fin (n + 1) → ℕ}
  {θ : ∀ r, Fin (k r + 1) →o Fin 2}

/-- The value of the form on the last coordinate vector. -/
def wallCoeff (X : QuadraticData n P k) : C(P, ℝ) :=
  ⟨fun p ↦ X.form p (Pi.single (Fin.last n) 1) (Pi.single (Fin.last n) 1),
    (X.form.continuous.clm_apply continuous_const).clm_apply continuous_const⟩

/-- The rows kill the last coordinate vector, which is positive and orthogonal for the form to
the hyperplane of the others. -/
structure IsWallData (X : QuadraticData n P k) : Prop where
  /-- The rows do not see the last vector. -/
  rows_single : ∀ p, X.rows p (Pi.single (Fin.last n) 1) = 0
  /-- Paired with it the form reads the last coordinate. -/
  form_left : ∀ p v, X.form p (Pi.single (Fin.last n) 1) v = wallCoeff X p * v (Fin.last n)
  /-- In either order. -/
  form_right : ∀ p v, X.form p v (Pi.single (Fin.last n) 1) = wallCoeff X p * v (Fin.last n)
  /-- The vector is positive. -/
  coeff_pos : ∀ p, 0 < wallCoeff X p

namespace IsWallData

variable {X : QuadraticData n P k} (h : IsWallData X)
include h

/-- The rows are those of the coordinates on the wall. -/
theorem rows_eq (p : P) (u : Coord (n + 1)) : X.rows p (wallCoords u) = X.rows p u := by
  have e : u = wallCoords u + u (Fin.last n) • (Pi.single (Fin.last n) 1 : Coord (n + 1)) :=
    funext fun r ↦ by
      rcases eq_or_ne r (Fin.last n) with rfl | hr
      · simp [wallCoords_last]
      · simp [wallCoords, hr]
  conv_rhs => rw [e]
  simp [h.rows_single]

/-- The form is that of the wall plus a multiple of the square of the last coordinate. -/
theorem form_eq (p : P) (u : Coord (n + 1)) :
    X.form p u u =
      X.form p (wallCoords u) (wallCoords u) + wallCoeff X p * u (Fin.last n) ^ 2 := by
  have e : u = wallCoords u + u (Fin.last n) • (Pi.single (Fin.last n) 1 : Coord (n + 1)) :=
    funext fun r ↦ by
      rcases eq_or_ne r (Fin.last n) with rfl | hr
      · simp [wallCoords_last]
      · simp [wallCoords, hr]
  conv_lhs => rw [e]
  simp [h.form_left, h.form_right, wallCoords_last, sq]
  ring

/-- Pairing with the last vector in both orders. -/
theorem form_add_single (p : P) (u : Coord (n + 1)) :
    X.form p u (Pi.single (Fin.last n) 1) + X.form p (Pi.single (Fin.last n) 1) u =
      2 * wallCoeff X p * u (Fin.last n) := by
  rw [h.form_left, h.form_right]
  ring

omit h in
/-- Over compact parameters the last coordinate is bounded over the box. -/
theorem exists_abs_last_le [CompactSpace P] [T2Space P] (hX : X.IsAdmissible θ) :
    ∃ R, ∀ q, X.times q ∈ X.grid.span q.2 → |q.1 (Fin.last n)| ≤ R := by
  let K : Set (Coord (n + 1) × P) :=
    {z | ∀ r, X.grid.lo r 0 z.2 ≤ z.1 r ∧ z.1 r ≤ X.grid.hi r (Fin.last _) z.2}
  obtain ⟨a, ha⟩ := (isCompact_range (f := fun p : P ↦ fun r : Fin (n + 1) ↦
    max |X.grid.lo r 0 p| |X.grid.hi r (Fin.last _) p|) (by fun_prop)).isBounded.exists_norm_le
  have hK : IsCompact K := by
    refine ((isCompact_closedBall (0 : Coord (n + 1)) a).prod isCompact_univ).of_isClosed_subset
      ?_ fun z hz ↦ ⟨mem_closedBall_zero_iff.2 ?_, trivial⟩
    · have e : K = ⋂ r, ({z | X.grid.lo r 0 z.2 ≤ z.1 r} ∩
          {z | z.1 r ≤ X.grid.hi r (Fin.last _) z.2} : Set (Coord (n + 1) × P)) :=
        Set.ext fun z ↦ by simp [K]
      rw [e]
      exact isClosed_iInter fun r ↦ (isClosed_le (by fun_prop) (by fun_prop)).inter
        (isClosed_le (by fun_prop) (by fun_prop))
    · refine (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (ha _ (mem_range_self z.2)))).2
        fun r ↦ le_trans ?_ ((norm_le_pi_norm _ r).trans (ha _ (mem_range_self z.2)))
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_of_le_left (abs_nonneg _))]
      exact abs_le_max_abs_abs (hz r).1 (hz r).2
  obtain ⟨R, hR⟩ := hX.exists_norm_le hK
  exact ⟨R, fun q hq ↦ (norm_le_pi_norm q.1 _).trans
    (hR q fun r ↦ ⟨(hq r).1.le, (hq r).2.le⟩)⟩

omit h in
/-- Data agreeing at parameters have the same factor. -/
theorem wallCoeff_congr {Y : QuadraticData n Q k} {p : P} {q : Q} (e : X.SameAt p Y q) :
    wallCoeff X p = wallCoeff Y q :=
  congrArg (fun H : Coord (n + 1) →L[ℝ] Coord (n + 1) →L[ℝ] ℝ ↦
    H (Pi.single (Fin.last n) 1) (Pi.single (Fin.last n) 1)) e.form_eq

end IsWallData

/-- A framing in the hyperplane has no products with the last coordinate vector. -/
theorem framingRows_single_last {B : Fin c → Coord (n + 1)} (hB : ∀ i, B i (Fin.last n) = 0) :
    framingRows B (Pi.single (Fin.last n) 1) = 0 :=
  funext fun i ↦ by
    simp [CobordismGeneral.Generation.framingRows_apply, dotProduct, Pi.single_apply, hB i]

variable (B : C(P, FramingSpace c (n + 1))) (hB : ∀ p i, (B p).1 i (Fin.last n) = 0)
include hB

/-- The standard rows of a framing in the hyperplane kill the last coordinate vector. -/
theorem standardRows_single_last (p : P) :
    CobordismGeneral.Generation.standardRows B p (Pi.single (Fin.last n) 1) = 0 := by
  rw [standardRows_apply, morseRow]
  split_ifs with hc
  · refine funext fun j ↦ ?_
    by_cases hj : (j : ℕ) + c < n
    · exact timedRow_apply_untimed _ _ hj
    · rw [timedRow_apply_row (B p).1 _ (i := (⟨(j : ℕ) + c - n, by omega⟩ : Fin c))
        (by simp only; omega)]
      exact congrFun (framingRows_single_last (hB p)) _
  · rfl

/-- The standard form of a framing in the hyperplane reads the last coordinate on the last
vector. -/
theorem modelForm_single_last (p : P) (v : Coord (n + 1)) :
    modelForm B c p (Pi.single (Fin.last n) 1) v = v (Fin.last n) ∧
      modelForm B c p v (Pi.single (Fin.last n) 1) = v (Fin.last n) := by
  have h0 := framingRows_single_last (hB p)
  have h1 := frameProjection_eq_zero_of_rows h0
  rw [modelForm_self_apply]
  have key : CobordismGeneral.Generation.framingForm (B p).1 (Pi.single (Fin.last n) 1) v =
      v (Fin.last n) := by
    rw [framingForm_apply, h0, h1]
    simp
  exact ⟨key, (CobordismGeneral.Generation.framingForm_comm _ _ _).trans key⟩

/-- **The standard models of framings in the hyperplane are split along the wall.** -/
theorem isWallData_standardMorse : IsWallData (standardMorse θ B) := by
  have hc : ∀ p, wallCoeff (standardMorse θ B) p = 1 := fun p ↦
    ((modelForm_single_last B hB p _).1).trans (Pi.single_eq_same _ _)
  exact
    { rows_single := standardRows_single_last B hB
      form_left := fun p v ↦ by
        rw [hc, one_mul]; exact (modelForm_single_last B hB p v).1
      form_right := fun p v ↦ by
        rw [hc, one_mul]; exact (modelForm_single_last B hB p v).2
      coeff_pos := fun p ↦ by rw [hc]; exact one_pos }

variable {B}

/-- **So are all stages on the way to the standard models.** -/
theorem IsWallData.toStandard {X : QuadraticData n P k} (h : IsWallData X)
    (hX : X.IsMorseData B θ) : IsWallData hX.toStandard := by
  have hform : ∀ (q : P × I) u v, hX.toStandard.form q u v =
      (1 - stepPhase 2 q.2) * X.form q.1 u v + stepPhase 2 q.2 * modelForm B c q.1 u v :=
    fun _ _ _ ↦ rfl
  have hc : ∀ q : P × I, wallCoeff hX.toStandard q =
      (1 - stepPhase 2 q.2) * wallCoeff X q.1 + stepPhase 2 q.2 := fun q ↦ by
    refine (hform q _ _).trans ?_
    rw [(modelForm_single_last B hB q.1 _).1, Pi.single_eq_same, mul_one]
    rfl
  refine
    { rows_single := fun q ↦ ?_
      form_left := fun q v ↦ ?_
      form_right := fun q v ↦ ?_
      coeff_pos := fun q ↦ ?_ }
  · show (1 - stepPhase 1 q.2) • X.rows q.1 _ +
      stepPhase 1 q.2 • CobordismGeneral.Generation.standardRows B q.1 _ = 0
    rw [h.rows_single, standardRows_single_last B hB, smul_zero, smul_zero, add_zero]
  · rw [hform, h.form_left, (modelForm_single_last B hB q.1 v).1, hc]
    ring
  · rw [hform, h.form_right, (modelForm_single_last B hB q.1 v).2, hc]
    ring
  · rw [hc]
    obtain ⟨h₀, h₁⟩ := stepPhase_mem 2 q.2
    rcases h₀.lt_or_eq with h2 | h2
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (h.coeff_pos _).le) h2
    · simpa [← h2] using h.coeff_pos q.1

end CobordismProgram.Models

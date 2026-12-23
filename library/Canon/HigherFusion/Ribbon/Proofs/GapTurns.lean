import Canon.HigherFusion.Ribbon.Truncation

/-!
# The full turn in the gap of a cell

A cell with a single gap in each of the first two directions has a rectangle for its strands,
whatever its intervals in the last direction are.  Over an operator that keeps the rectangle and a
map of the parameters to the interval of parameters of the full turn, the rectangle turns by the
full turn in its affine coordinates.  These pictures are natural in the operators on either side:
in particular a cell of one step restricts to the turns of its two levels.

## Main definitions

* `HigherFusion.KeepsGap w`: the operator `w` keeps the rectangle of a cell with one gap.
* `HigherFusion.gapTurn w hw τ`: the picture of the turn.

## Main results

* `HigherFusion.operator_comp_gapTurn`, `HigherFusion.gapTurn_comp_operator`: naturality.
* `HigherFusion.gapTurn_const`: over a vertex of the interval it is the operator.
* `HigherFusion.gapTurn_squareBox`: on the cell of one point it is the full turn.
-/

open scoped ContDiff Matrix Real

open CategoryTheory HigherBord

noncomputable section

namespace HigherFusion

namespace Cell

variable (J : Cell)

/-- The centre of the first gap in a direction. -/
def gapMedian (i : Fin 3) (s : ExtSimplex J.dim) : ℝ :=
  ((J.I i).b 0 s + (J.I i).a (Fin.last _) s) / 2

/-- Half the width of the gap between the outer intervals in a direction. -/
def gapExtent (i : Fin 3) (s : ExtSimplex J.dim) : ℝ :=
  ((J.I i).a (Fin.last _) s - (J.I i).b 0 s) / 2

/-- The gap of a direction with two intervals has positive width. -/
theorem gapRadius_pos {i : Fin 3} (h : J.len i = 1) (s : ExtSimplex J.dim) :
    0 < J.gapExtent i s :=
  div_pos (sub_pos.2 (J.separated i (Fin.lt_def.2 (by simp [h])) s)) two_pos

/-- The centre of a gap is continuous in the parameter. -/
theorem continuous_gapCentre (i : Fin 3) : Continuous (J.gapMedian i) :=
  ((continuous_of_isSmooth ((J.I i).smooth_b 0)).add
    (continuous_of_isSmooth ((J.I i).smooth_a _))).div_const 2

/-- The radius of a gap is continuous in the parameter. -/
theorem continuous_gapRadius (i : Fin 3) : Continuous (J.gapExtent i) :=
  ((continuous_of_isSmooth ((J.I i).smooth_a _)).sub
    (continuous_of_isSmooth ((J.I i).smooth_b 0))).div_const 2

/-- The coordinates of the square of a point of the rectangle. -/
def toSquare (y : Fin 3 → ℝ) (s : ExtSimplex J.dim) : Fin 3 → ℝ :=
  ![(y 0 - J.gapMedian 0 s) / J.gapExtent 0 s, (y 1 - J.gapMedian 1 s) / J.gapExtent 1 s, y 2]

/-- The point of the rectangle with given coordinates of the square. -/
def ofSquare (q : Fin 3 → ℝ) (s : ExtSimplex J.dim) : Fin 3 → ℝ :=
  ![J.gapMedian 0 s + J.gapExtent 0 s * q 0, J.gapMedian 1 s + J.gapExtent 1 s * q 1, q 2]

/-- The turn of the rectangle by an angle. -/
def turnGap (y : Fin 3 → ℝ) (s : ExtSimplex J.dim) (α : ℝ) : Fin 3 → ℝ :=
  J.ofSquare (turnSquare (J.toSquare y s) α) s

/-- The derivative of the turn of the rectangle. -/
def turnGapMatrix (y : Fin 3 → ℝ) (s : ExtSimplex J.dim) (α : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![J.gapExtent 0 s, J.gapExtent 1 s, 1] * turnMatrix (J.toSquare y s) α *
    Matrix.diagonal ![(J.gapExtent 0 s)⁻¹, (J.gapExtent 1 s)⁻¹, 1]

/-- The derivative of the turn, moved in a straight line to the rotation. -/
def turnGapFrame (y : Fin 3 → ℝ) (s : ExtSimplex J.dim) (α t : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  (1 - t) • J.turnGapMatrix y s α + t • axisMatrix α

variable {J}

/-- A coordinate between the intervals of a direction, in the coordinates of the square. -/
theorem mem_gap_iff_toSquare {i : Fin 3} (h : J.len i = 1) (u : ℝ) (s : ExtSimplex J.dim) :
    u ∈ Set.Ioo ((J.I i).b 0 s) ((J.I i).a (Fin.last _) s) ↔
      (u - J.gapMedian i s) / J.gapExtent i s ∈ Set.Ioo (-1 : ℝ) 1 := by
  have hr := J.gapRadius_pos h s
  rw [Set.mem_Ioo, Set.mem_Ioo, lt_div_iff₀ hr, div_lt_iff₀ hr]
  simp only [gapMedian, gapExtent]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- The strand region of a cell with one gap is the rectangle times the range of the last
direction. -/
theorem mem_tubeSpace_iff (h0 : J.len 0 = 1) (h1 : J.len 1 = 1) {x : SpacePoint J.dim} :
    x ∈ J.tubeSpace ↔ J.toSquare x.1 x.2 0 ∈ Set.Ioo (-1 : ℝ) 1 ∧
      J.toSquare x.1 x.2 1 ∈ Set.Ioo (-1 : ℝ) 1 ∧
        x.1 2 ∈ Set.Ioo ((J.I 2).a 0 x.2) ((J.I 2).b (Fin.last _) x.2) := by
  have key : ∀ i, J.len i = 1 → (((J.I i).a 0 x.2 < x.1 i ∧
      x.1 i < (J.I i).b (Fin.last _) x.2) ∧ ¬ J.InSlab i x ↔
        x.1 i ∈ Set.Ioo ((J.I i).b 0 x.2) ((J.I i).a (Fin.last _) x.2)) := by
    intro i hi
    constructor
    · rintro ⟨⟨ha, hb⟩, hn⟩
      exact ⟨not_le.1 fun h => hn ⟨0, ha.le, h⟩, not_le.1 fun h => hn ⟨_, h, hb.le⟩⟩
    · rintro ⟨ha, hb⟩
      refine ⟨⟨((J.I i).lt 0 _).trans ha, hb.trans ((J.I i).lt _ _)⟩, fun ⟨j, hj, hj'⟩ => ?_⟩
      have hjl : j = 0 ∨ j = Fin.last _ := by
        simp only [Fin.ext_iff, Fin.val_zero, Fin.val_last]
        omega
      rcases hjl with rfl | rfl
      · exact (ha.trans_le hj').false
      · exact (hj.trans_lt hb).false
  have k0 := (key 0 h0).trans (mem_gap_iff_toSquare h0 (x.1 0) x.2)
  have k1 := (key 1 h1).trans (mem_gap_iff_toSquare h1 (x.1 1) x.2)
  refine ⟨fun h => ⟨k0.1 ⟨h.1 0, h.2.1⟩, k1.1 ⟨h.1 1, h.2.2⟩, h.1 2⟩,
    fun ⟨q0, q1, q2⟩ => ⟨fun i => ?_, (k0.2 q0).2, (k1.2 q1).2⟩⟩
  fin_cases i
  exacts [(k0.2 q0).1, (k1.2 q1).1, q2]

/-- The coordinates of the square of a point built from them. -/
theorem toSquare_ofSquare (h0 : J.len 0 = 1) (h1 : J.len 1 = 1) (q : Fin 3 → ℝ)
    (s : ExtSimplex J.dim) : J.toSquare (J.ofSquare q s) s = q := by
  have := (J.gapRadius_pos h0 s).ne'
  have := (J.gapRadius_pos h1 s).ne'
  ext i
  fin_cases i <;> simp [toSquare, ofSquare] <;> field_simp

/-- A point of the rectangle is built from its coordinates of the square. -/
theorem ofSquare_toSquare (h0 : J.len 0 = 1) (h1 : J.len 1 = 1) (y : Fin 3 → ℝ)
    (s : ExtSimplex J.dim) : J.ofSquare (J.toSquare y s) s = y := by
  have := (J.gapRadius_pos h0 s).ne'
  have := (J.gapRadius_pos h1 s).ne'
  ext i
  fin_cases i <;> simp [toSquare, ofSquare] <;> field_simp <;> ring

/-- A turn keeps the strand region. -/
theorem turnGap_mem (h0 : J.len 0 = 1) (h1 : J.len 1 = 1) {x : SpacePoint J.dim}
    (hx : x ∈ J.tubeSpace) (α : ℝ) :
    ((J.turnGap x.1 x.2 α, x.2) : SpacePoint J.dim) ∈ J.tubeSpace := by
  refine (mem_tubeSpace_iff h0 h1).2 ?_
  rw [turnGap, toSquare_ofSquare h0 h1]
  exact ⟨planeToSquare_mem _, planeToSquare_mem _, ((mem_tubeSpace_iff h0 h1).1 hx).2.2⟩

/-- Turning by an angle and then by another is turning by their sum. -/
theorem turnGap_turnGap (h0 : J.len 0 = 1) (h1 : J.len 1 = 1) (y : Fin 3 → ℝ)
    (s : ExtSimplex J.dim) (α β : ℝ) :
    J.turnGap (J.turnGap y s α) s β = J.turnGap y s (β + α) := by
  rw [turnGap, turnGap, toSquare_ofSquare h0 h1, turnSquare_turnSquare, turnGap]

/-- A whole number of turns fixes the strand region. -/
theorem turnGap_eq_self (h0 : J.len 0 = 1) (h1 : J.len 1 = 1) {x : SpacePoint J.dim}
    (hx : x ∈ J.tubeSpace) {α : ℝ} (hc : Real.cos α = 1) (hs : Real.sin α = 0) :
    J.turnGap x.1 x.2 α = x.1 := by
  obtain ⟨q0, q1, -⟩ := (mem_tubeSpace_iff h0 h1).1 hx
  have e : turnSquare (J.toSquare x.1 x.2) α = turnSquare (J.toSquare x.1 x.2) 0 := by
    ext i
    fin_cases i <;> simp [turnSquare, turnedPlane, hc, hs]
  rw [turnGap, e, turnSquare_zero q0 q1, ofSquare_toSquare h0 h1]

/-- The derivative of a whole number of turns is the identity. -/
theorem turnGapMatrix_eq_one (h0 : J.len 0 = 1) (h1 : J.len 1 = 1) {x : SpacePoint J.dim}
    (hx : x ∈ J.tubeSpace) {α : ℝ} (hc : Real.cos α = 1) (hs : Real.sin α = 0) :
    J.turnGapMatrix x.1 x.2 α = 1 := by
  obtain ⟨q0, q1, -⟩ := (mem_tubeSpace_iff h0 h1).1 hx
  have e : turnMatrix (J.toSquare x.1 x.2) α = 1 := by
    have e0 := planeToSquareDeriv_mul q0
    have e1 := planeToSquareDeriv_mul q1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [turnMatrix, turnedPlane, hc, hs, e0, e1]
  rw [turnGapMatrix, e, mul_one, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  ext i
  fin_cases i <;> simp [(J.gapRadius_pos h0 x.2).ne', (J.gapRadius_pos h1 x.2).ne']

/-- The turn of the rectangle has the stated derivative. -/
theorem hasFDerivAt_turnGap (h0 : J.len 0 = 1) (h1 : J.len 1 = 1) {x : SpacePoint J.dim}
    (hx : x ∈ J.tubeSpace) (α : ℝ) :
    HasFDerivAt (fun y => J.turnGap y x.2 α)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (J.turnGapMatrix x.1 x.2 α))) x.1 := by
  obtain ⟨q0, q1, -⟩ := (mem_tubeSpace_iff h0 h1).1 hx
  have hA : HasFDerivAt (fun y => J.toSquare y x.2) (LinearMap.toContinuousLinearMap
      (Matrix.toLin' (Matrix.diagonal
        ![(J.gapExtent 0 x.2)⁻¹, (J.gapExtent 1 x.2)⁻¹, 1]))) x.1 := by
    rw [hasFDerivAt_pi']
    intro i
    fin_cases i
    · refine (((hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 3) x.1).sub_const _).mul_const
        (J.gapExtent 0 x.2)⁻¹).congr_fderiv ?_
      ext v
      simp [Matrix.mulVec_diagonal]
    · refine (((hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 3) x.1).sub_const _).mul_const
        (J.gapExtent 1 x.2)⁻¹).congr_fderiv ?_
      ext v
      simp [Matrix.mulVec_diagonal]
    · refine (hasFDerivAt_apply (2 : Fin 3) x.1).congr_fderiv ?_
      ext v
      simp [Matrix.mulVec_diagonal]
  have hB : ∀ q, HasFDerivAt (fun q => J.ofSquare q x.2) (LinearMap.toContinuousLinearMap
      (Matrix.toLin' (Matrix.diagonal ![J.gapExtent 0 x.2, J.gapExtent 1 x.2, 1]))) q := by
    intro q
    rw [hasFDerivAt_pi']
    intro i
    fin_cases i
    · refine (((hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 3) q).const_mul
        (J.gapExtent 0 x.2)).const_add _).congr_fderiv ?_
      ext v
      simp [Matrix.mulVec_diagonal]
    · refine (((hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 3) q).const_mul
        (J.gapExtent 1 x.2)).const_add _).congr_fderiv ?_
      ext v
      simp [Matrix.mulVec_diagonal]
    · refine (hasFDerivAt_apply (2 : Fin 3) q).congr_fderiv ?_
      ext v
      simp [Matrix.mulVec_diagonal]
  refine ((hB _).comp x.1 ((hasFDerivAt_turnSquare q0 q1 α).comp x.1 hA)).congr_fderiv ?_
  ext v
  simp [turnGapMatrix, Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Along the straight line the determinant stays positive on the strand region. -/
theorem det_turnGapFrame_pos (h0 : J.len 0 = 1) (h1 : J.len 1 = 1) {x : SpacePoint J.dim}
    (hx : x ∈ J.tubeSpace) (α : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 < (J.turnGapFrame x.1 x.2 α t).det := by
  obtain ⟨q0, q1, -⟩ := (mem_tubeSpace_iff h0 h1).1 hx
  have hc := planeToSquareDeriv_pos (turnedPlane (J.toSquare x.1 x.2) α 0)
  have hc' := planeToSquareDeriv_pos (turnedPlane (J.toSquare x.1 x.2) α 1)
  have hd := squareToPlaneDeriv_pos q0
  have hd' := squareToPlaneDeriv_pos q1
  have hr := J.gapRadius_pos h0 x.2
  have hr' := J.gapRadius_pos h1 x.2
  set p := planeToSquareDeriv (turnedPlane (J.toSquare x.1 x.2) α 0)
  set p' := planeToSquareDeriv (turnedPlane (J.toSquare x.1 x.2) α 1)
  set q := squareToPlaneDeriv (J.toSquare x.1 x.2 0)
  set q' := squareToPlaneDeriv (J.toSquare x.1 x.2 1)
  set r := J.gapExtent 0 x.2
  set r' := J.gapExtent 1 x.2
  have hp : ∀ a : ℝ, 0 < a → 0 < (1 - t) * a + t := fun a ha => by
    rcases ht.1.lt_or_eq with h | h
    · linarith [mul_nonneg (sub_nonneg.2 ht.2) ha.le]
    · simpa [← h] using ha
  have e : (J.turnGapFrame x.1 x.2 α t).det =
      ((1 - t) * (r * p * q * r⁻¹) + t) * ((1 - t) * (r' * p' * q' * r'⁻¹) + t) *
          Real.cos α ^ 2 +
        ((1 - t) * (r * p * q' * r'⁻¹) + t) * ((1 - t) * (r' * p' * q * r⁻¹) + t) *
          Real.sin α ^ 2 := by
    rw [Matrix.det_fin_three]
    simp [turnGapFrame, turnGapMatrix, turnMatrix, axisMatrix, Matrix.mul_diagonal,
      Matrix.diagonal_mul, p, p', q, q', r, r']
    ring
  rw [e]
  have A := mul_pos (hp (r * p * q * r⁻¹) (by positivity))
    (hp (r' * p' * q' * r'⁻¹) (by positivity))
  have B := mul_pos (hp (r * p * q' * r'⁻¹) (by positivity))
    (hp (r' * p' * q * r⁻¹) (by positivity))
  rcases eq_or_ne (Real.cos α) 0 with h | h
  · have : Real.sin α ^ 2 = 1 := by nlinarith [Real.sin_sq_add_cos_sq α]
    rw [h, this]
    linarith
  · exact add_pos_of_pos_of_nonneg (mul_pos A (sq_pos_iff.2 h))
      (mul_nonneg B.le (sq_nonneg _))

end Cell

/-- An operator between cells with one gap in each of the first two directions that keeps these
gaps. -/
structure KeepsGap {J K : BoxCell} (w : J ⟶ K) : Prop where
  /-- The source has two intervals in each of the first two directions. -/
  len_source : ∀ i : Fin 3, i ≠ 2 → J.cell.len i = 1
  /-- So has the target. -/
  len_target : ∀ i : Fin 3, i ≠ 2 → K.cell.len i = 1
  /-- The left ends of the gaps agree. -/
  left_eq : ∀ i : Fin 3, i ≠ 2 → ∀ s,
    (J.cell.I i).b 0 s = (K.cell.I i).b 0 (ExtSimplex.map w.1.1 s)
  /-- The right ends of the gaps agree. -/
  right_eq : ∀ i : Fin 3, i ≠ 2 → ∀ s,
    (J.cell.I i).a (Fin.last _) s = (K.cell.I i).a (Fin.last _) (ExtSimplex.map w.1.1 s)

namespace KeepsGap

variable {J K N : BoxCell} {w : J ⟶ K} {w' : K ⟶ N}

/-- Operators that keep the gaps compose. -/
protected theorem comp (hw : KeepsGap w) (hw' : KeepsGap w') : KeepsGap (w ≫ w') where
  len_source := hw.len_source
  len_target := hw'.len_target
  left_eq i hi s := by
    refine (hw.left_eq i hi s).trans ((hw'.left_eq i hi _).trans (congrArg _ ?_))
    exact (ExtSimplex.map_comp (w.1.1 : _ → _) (w'.1.1 : _ → _) s).symm
  right_eq i hi s := by
    refine (hw.right_eq i hi s).trans ((hw'.right_eq i hi _).trans (congrArg _ ?_))
    exact (ExtSimplex.map_comp (w.1.1 : _ → _) (w'.1.1 : _ → _) s).symm

/-- The coordinates of the square agree. -/
theorem toSquare_eq (hw : KeepsGap w) (y : Fin 3 → ℝ) (s : ExtSimplex J.cell.dim) :
    K.cell.toSquare y (ExtSimplex.map w.1.1 s) = J.cell.toSquare y s := by
  simp only [Cell.toSquare, Cell.gapMedian, Cell.gapExtent, hw.left_eq 0 (by decide),
    hw.left_eq 1 (by decide), hw.right_eq 0 (by decide), hw.right_eq 1 (by decide)]

/-- The points built from coordinates of the square agree. -/
theorem ofSquare_eq (hw : KeepsGap w) (q : Fin 3 → ℝ) (s : ExtSimplex J.cell.dim) :
    K.cell.ofSquare q (ExtSimplex.map w.1.1 s) = J.cell.ofSquare q s := by
  simp only [Cell.ofSquare, Cell.gapMedian, Cell.gapExtent, hw.left_eq 0 (by decide),
    hw.left_eq 1 (by decide), hw.right_eq 0 (by decide), hw.right_eq 1 (by decide)]

/-- The turns agree. -/
theorem turnGap_eq (hw : KeepsGap w) (y : Fin 3 → ℝ) (s : ExtSimplex J.cell.dim) (α : ℝ) :
    K.cell.turnGap y (ExtSimplex.map w.1.1 s) α = J.cell.turnGap y s α := by
  rw [Cell.turnGap, hw.ofSquare_eq, hw.toSquare_eq, Cell.turnGap]

/-- The derivatives of the turns agree. -/
theorem turnGapMatrix_eq (hw : KeepsGap w) (y : Fin 3 → ℝ) (s : ExtSimplex J.cell.dim) (α : ℝ) :
    K.cell.turnGapMatrix y (ExtSimplex.map w.1.1 s) α = J.cell.turnGapMatrix y s α := by
  simp only [Cell.turnGapMatrix, hw.toSquare_eq, Cell.gapExtent, hw.left_eq 0 (by decide),
    hw.left_eq 1 (by decide), hw.right_eq 0 (by decide), hw.right_eq 1 (by decide)]

/-- The strand region of the source goes to that of the target. -/
theorem map_tubeSpace (hw : KeepsGap w) {x : SpacePoint J.cell.dim} (hx : x ∈ J.cell.tubeSpace) :
    ((x.1, ExtSimplex.map w.1.1 x.2) : SpacePoint K.cell.dim) ∈ K.cell.tubeSpace := by
  have h := (Cell.mem_tubeSpace_iff (hw.len_source 0 (by decide))
    (hw.len_source 1 (by decide))).1 hx
  refine (Cell.mem_tubeSpace_iff (hw.len_target 0 (by decide))
    (hw.len_target 1 (by decide))).2 ⟨?_, ?_, ?_⟩
  · rw [hw.toSquare_eq]
    exact h.1
  · rw [hw.toSquare_eq]
    exact h.2.1
  · exact CellOperator.map_box w x hx.1 2

/-- The set of the tube of the operator is the whole strand region. -/
theorem tube_U (hw : KeepsGap w) : (CellOperator.tube w).U = J.cell.tubeSpace :=
  Set.Subset.antisymm (CellOperator.tube w).subset fun _ hx => ⟨hx.1, hw.map_tubeSpace hx⟩

end KeepsGap

/-- The angle of the turn at a time given by a map of the parameters. -/
def angleAlong {l : ℕ} (τ : Fin (l + 1) →o Fin 2) : C(ExtSimplex l, ℝ) :=
  ⟨fun s => turnAngle (ExtSimplex.map τ s),
    continuous_turnAngle.comp' (ExtSimplex.continuous_map _)⟩

/-- A pullback of the time turns by the pulled back angle. -/
theorem angleAlong_comp {l m : ℕ} (τ : Fin (l + 1) →o Fin 2) (f : Fin (m + 1) →o Fin (l + 1))
    (s : ExtSimplex m) : angleAlong (τ.comp f) s = angleAlong τ (ExtSimplex.map f s) :=
  congrArg turnAngle (ExtSimplex.map_comp (f : _ → _) (τ : _ → _) s)

/-- The angle at a vertex of the interval. -/
theorem angleAlong_const {l : ℕ} (v : Fin 2) (s : ExtSimplex l) :
    angleAlong (OrderHom.const (Fin (l + 1)) v) s = turnAngle (ExtSimplex.vertex v) := by
  refine congrArg turnAngle (Subtype.ext (funext fun j => ?_))
  change ExtSimplex.pushforward (fun _ => v) s.1 j = Pi.single (M := fun _ => ℝ) v 1 j
  rcases eq_or_ne j v with rfl | h
  · simp [ExtSimplex.pushforward, s.2]
  · simp [ExtSimplex.pushforward, h, Ne.symm h]

variable {J K : BoxCell} (w : J ⟶ K) (τ : Fin (J.cell.dim + 1) →o Fin 2)

/-- The map of the turn of the gap. -/
def gapTurnMap : SpacePoint J.cell.dim → Fin 3 → ℝ :=
  J.cell.tubeSpace.indicator fun x => J.cell.turnGap x.1 x.2 (angleAlong τ x.2)

/-- On the strand region the map is the turn. -/
theorem gapTurnMap_of_mem {x : SpacePoint J.cell.dim} (hx : x ∈ J.cell.tubeSpace) :
    gapTurnMap τ x = J.cell.turnGap x.1 x.2 (angleAlong τ x.2) :=
  Set.indicator_of_mem hx _

variable {w}

/-- The derivative of the turn of the gap. -/
theorem spaceJacobian_gapTurnMap (hw : KeepsGap w) {x : SpacePoint J.cell.dim}
    (hx : x ∈ J.cell.tubeSpace) :
    spaceJacobian (gapTurnMap τ) x = J.cell.turnGapMatrix x.1 x.2 (angleAlong τ x.2) := by
  have he : (fun y => gapTurnMap τ (y, x.2)) =ᶠ[nhds x.1]
      fun y => J.cell.turnGap y x.2 (angleAlong τ x.2) :=
    Filter.eventually_of_mem ((J.cell.isOpen_tubeSpace.preimage
      (continuous_id.prodMk continuous_const)).mem_nhds hx) fun y hy => gapTurnMap_of_mem τ hy
  rw [spaceJacobian, he.fderiv_eq, (Cell.hasFDerivAt_turnGap (hw.len_source 0 (by decide))
    (hw.len_source 1 (by decide)) hx _).fderiv]
  exact LinearMap.toMatrix'_toLin' _

/-- The turn of the gap is smooth on the strand region. -/
theorem contDiffOn_gapTurnMap (hw : KeepsGap w) :
    ContDiffOn ℝ ∞ (fun v => gapTurnMap τ (spaceRetract v))
      (spaceRetract ⁻¹' J.cell.tubeSpace) := by
  have hg : ∀ {g : ExtSimplex J.cell.dim → ℝ}, ExtSimplex.IsSmooth g → ContDiff ℝ ∞
      fun v : (Fin 3 → ℝ) × (Fin (J.cell.dim + 1) → ℝ) => g (retractToSimplex v.2) := by
    rintro g ⟨G, hG, hGg⟩
    exact (funext fun v : (Fin 3 → ℝ) × (Fin (J.cell.dim + 1) → ℝ) =>
      hGg (retractToSimplex v.2)) ▸
        hG.comp ((contDiff_retractToSimplex _).comp contDiff_snd)
  intro v hv
  obtain ⟨h0, h1, -⟩ := (Cell.mem_tubeSpace_iff (hw.len_source 0 (by decide))
    (hw.len_source 1 (by decide))).1 (Set.mem_preimage.1 hv)
  have hc : ∀ i, ContDiffAt ℝ ∞ (fun u : (Fin 3 → ℝ) × (Fin (J.cell.dim + 1) → ℝ) =>
      J.cell.gapMedian i (retractToSimplex u.2)) v := fun i =>
    (((hg ((J.cell.I i).smooth_b 0)).add (hg ((J.cell.I i).smooth_a _))).div_const 2).contDiffAt
  have hr : ∀ i, ContDiffAt ℝ ∞ (fun u : (Fin 3 → ℝ) × (Fin (J.cell.dim + 1) → ℝ) =>
      J.cell.gapExtent i (retractToSimplex u.2)) v := fun i =>
    (((hg ((J.cell.I i).smooth_a _)).sub (hg ((J.cell.I i).smooth_b 0))).div_const 2).contDiffAt
  have hα : ContDiffAt ℝ ∞ (fun u : (Fin 3 → ℝ) × (Fin (J.cell.dim + 1) → ℝ) =>
      angleAlong τ (retractToSimplex u.2)) v :=
    (hg ⟨fun c => -(2 * π * ExtSimplex.pushforward τ c 1),
      (contDiff_const.mul ((contDiff_apply ℝ ℝ (1 : Fin (1 + 1))).comp
        (ExtSimplex.pushforward _).contDiff)).neg, fun _ => rfl⟩).contDiffAt
  have hq : ∀ i : Fin 3, i ≠ 2 →
      ((spaceRetract v).1 i - J.cell.gapMedian i (spaceRetract v).2) /
        J.cell.gapExtent i (spaceRetract v).2 ∈ Set.Ioo (-1 : ℝ) 1 →
      ContDiffAt ℝ ∞ (fun u : (Fin 3 → ℝ) × (Fin (J.cell.dim + 1) → ℝ) =>
        squareToPlane ((u.1 i - J.cell.gapMedian i (retractToSimplex u.2)) /
          J.cell.gapExtent i (retractToSimplex u.2))) v := fun i hi hm =>
    (Real.contDiffAt_tan.2 (cos_pos_of_mem_square hm).ne').comp v
      (contDiffAt_const.mul ((((contDiff_apply ℝ ℝ i).comp contDiff_fst).contDiffAt.sub
        (hc i)).div (hr i) (J.cell.gapRadius_pos (hw.len_source i hi) _).ne'))
  have hT : ∀ {g : (Fin 3 → ℝ) × (Fin (J.cell.dim + 1) → ℝ) → ℝ}, ContDiffAt ℝ ∞ g v →
      ContDiffAt ℝ ∞ (fun u => planeToSquare (g u)) v := fun h =>
    contDiffAt_const.mul (Real.contDiff_arctan.contDiffAt.comp v h)
  have key : ContDiffAt ℝ ∞ (fun u : (Fin 3 → ℝ) × (Fin (J.cell.dim + 1) → ℝ) =>
      J.cell.turnGap u.1 (retractToSimplex u.2) (angleAlong τ (retractToSimplex u.2))) v := by
    refine contDiffAt_pi.2 fun i => ?_
    fin_cases i
    · exact (hc 0).add ((hr 0).mul (hT
        (((Real.contDiff_cos.contDiffAt.comp v hα).mul (hq 0 (by decide) h0)).sub
          ((Real.contDiff_sin.contDiffAt.comp v hα).mul (hq 1 (by decide) h1)))))
    · exact (hc 1).add ((hr 1).mul (hT
        (((Real.contDiff_sin.contDiffAt.comp v hα).mul (hq 0 (by decide) h0)).add
          ((Real.contDiff_cos.contDiffAt.comp v hα).mul (hq 1 (by decide) h1)))))
    · exact ((contDiff_apply ℝ ℝ (2 : Fin 3)).comp contDiff_fst).contDiffAt
  exact key.contDiffWithinAt.congr (fun u hu => gapTurnMap_of_mem τ hu) (gapTurnMap_of_mem τ hv)

/-- A compact part of the box turns into a compact part of the box of the target. -/
theorem exists_compact_gapTurn (hw : KeepsGap w) {L : Set (SpacePoint J.cell.dim)}
    (hL : L ⊆ boxFamily J.cell.I) (hLc : IsCompact L) :
    ∃ L' ⊆ boxFamily K.cell.I, IsCompact L' ∧ ∀ x ∈ J.cell.tubeSpace, x ∈ L →
      ((gapTurnMap τ x, ExtSimplex.map w.1.1 x.2) : SpacePoint K.cell.dim) ∈ L' := by
  let f : ℝ × ℝ × SpacePoint J.cell.dim → SpacePoint K.cell.dim := fun p =>
    (J.cell.ofSquare ![p.1, p.2.1, p.2.2.1 2] p.2.2.2, ExtSimplex.map w.1.1 p.2.2.2)
  have hf : Continuous f := by
    refine (continuous_pi fun i => ?_).prodMk
      ((ExtSimplex.continuous_map _).comp' (by fun_prop))
    have c := fun i => (J.cell.continuous_gapCentre i).comp'
      (f := fun p : ℝ × ℝ × SpacePoint J.cell.dim => p.2.2.2) (by fun_prop)
    have r := fun i => (J.cell.continuous_gapRadius i).comp'
      (f := fun p : ℝ × ℝ × SpacePoint J.cell.dim => p.2.2.2) (by fun_prop)
    fin_cases i <;> simp [Cell.ofSquare]
    · exact (c 0).add ((r 0).mul continuous_fst)
    · exact (c 1).add ((r 1).mul (by fun_prop))
    · fun_prop
  refine ⟨f '' (Set.Icc (-1) 1 ×ˢ Set.Icc (-1) 1 ×ˢ L), ?_,
    (isCompact_Icc.prod (isCompact_Icc.prod hLc)).image hf, fun x hx hxL => ?_⟩
  · rintro _ ⟨⟨a, b, x⟩, ⟨ha, hb, hx⟩, rfl⟩ i
    have hab : ∀ j : Fin 3, j ≠ 2 → ∀ c ∈ Set.Icc (-1 : ℝ) 1,
        (J.cell.I j).b 0 x.2 ≤ J.cell.gapMedian j x.2 + J.cell.gapExtent j x.2 * c ∧
          J.cell.gapMedian j x.2 + J.cell.gapExtent j x.2 * c ≤
            (J.cell.I j).a (Fin.last _) x.2 := fun j hj c hc => by
      have := J.cell.gapRadius_pos (hw.len_source j hj) x.2
      simp only [Cell.gapMedian, Cell.gapExtent] at *
      constructor <;> nlinarith [hc.1, hc.2]
    have hbox : ∀ j : Fin 3, j ≠ 2 → ∀ u, (J.cell.I j).b 0 x.2 ≤ u →
        u ≤ (J.cell.I j).a (Fin.last _) x.2 →
        (K.cell.I j).a 0 (ExtSimplex.map w.1.1 x.2) < u ∧
          u < (K.cell.I j).b (Fin.last _) (ExtSimplex.map w.1.1 x.2) := fun j hj u h₁ h₂ => by
      rw [hw.left_eq j hj] at h₁
      rw [hw.right_eq j hj] at h₂
      exact ⟨((K.cell.I j).lt 0 _).trans_le h₁, h₂.trans_lt ((K.cell.I j).lt _ _)⟩
    fin_cases i
    · exact hbox 0 (by decide) _ (hab 0 (by decide) a ha).1 (hab 0 (by decide) a ha).2
    · exact hbox 1 (by decide) _ (hab 1 (by decide) b hb).1 (hab 1 (by decide) b hb).2
    · exact CellOperator.map_box w x (hL hx) 2
  · let q := turnSquare (J.cell.toSquare x.1 x.2) (angleAlong τ x.2)
    refine ⟨(q 0, q 1, x), ⟨Set.Ioo_subset_Icc_self (planeToSquare_mem _),
      Set.Ioo_subset_Icc_self (planeToSquare_mem _), hxL⟩, Prod.ext ?_ rfl⟩
    rw [gapTurnMap_of_mem τ hx, Cell.turnGap]
    refine congrArg (J.cell.ofSquare · x.2) (funext fun i => ?_)
    fin_cases i <;> rfl

/-- The preimage in a compact part of the box of a compact part of the strand region is
compact. -/
theorem isCompact_gapTurn (hw : KeepsGap w) {L : Set (SpacePoint J.cell.dim)}
    (hL : L ⊆ boxFamily J.cell.I) (hLc : IsCompact L) {W : Set (SpacePoint K.cell.dim)}
    (hW : W ⊆ K.cell.tubeSpace) (hWc : IsCompact W) :
    IsCompact {x ∈ J.cell.tubeSpace |
      x ∈ L ∧ ((gapTurnMap τ x, ExtSimplex.map w.1.1 x.2) : SpacePoint K.cell.dim) ∈ W} := by
  have l0 := hw.len_source 0 (by decide)
  have l1 := hw.len_source 1 (by decide)
  let S : Set (SpacePoint K.cell.dim × ExtSimplex J.cell.dim) :=
    (W ×ˢ (Prod.snd '' L)) ∩ ({p | ExtSimplex.map w.1.1 p.2 = p.1.2} : Set _)
  have hS : IsCompact S := (hWc.prod (hLc.image continuous_snd)).inter_right
    (isClosed_eq ((ExtSimplex.continuous_map _).comp' continuous_snd) (by fun_prop))
  let back : SpacePoint K.cell.dim × ExtSimplex J.cell.dim → SpacePoint J.cell.dim := fun p =>
    (J.cell.turnGap p.1.1 p.2 (-angleAlong τ p.2), p.2)
  have hq : ∀ p ∈ S, J.cell.toSquare p.1.1 p.2 0 ∈ Set.Ioo (-1 : ℝ) 1 ∧
      J.cell.toSquare p.1.1 p.2 1 ∈ Set.Ioo (-1 : ℝ) 1 := fun p hp => by
    obtain ⟨h0, h1, -⟩ := (Cell.mem_tubeSpace_iff (hw.len_target 0 (by decide))
      (hw.len_target 1 (by decide))).1 (hW hp.1.1)
    rw [← hp.2, hw.toSquare_eq] at h0 h1
    exact ⟨h0, h1⟩
  have hback : ContinuousOn back S := by
    refine ContinuousOn.prodMk ?_ continuous_snd.continuousOn
    have hc := fun i => (J.cell.continuous_gapCentre i).comp'
      (continuous_snd (X := SpacePoint K.cell.dim))
    have hr := fun i => (J.cell.continuous_gapRadius i).comp'
      (continuous_snd (X := SpacePoint K.cell.dim))
    have hy : ∀ i : Fin 3, Continuous
        fun p : SpacePoint K.cell.dim × ExtSimplex J.cell.dim => p.1.1 i := fun i => by fun_prop
    have hA : Continuous fun p : SpacePoint K.cell.dim × ExtSimplex J.cell.dim =>
        (J.cell.toSquare p.1.1 p.2, -angleAlong τ p.2) := by
      refine (continuous_pi fun i => ?_).prodMk
        ((angleAlong τ).continuous.comp' continuous_snd).neg
      fin_cases i
      · exact ((hy 0).sub (hc 0)).div (hr 0) fun p => (J.cell.gapRadius_pos l0 p.2).ne'
      · exact ((hy 1).sub (hc 1)).div (hr 1) fun p => (J.cell.gapRadius_pos l1 p.2).ne'
      · exact hy 2
    have ht := continuousOn_turnSquare.comp hA.continuousOn (s := S) fun p hp => hq p hp
    refine continuousOn_pi.2 fun i => ?_
    have hi := fun j : Fin 3 => (continuous_apply j).comp_continuousOn ht
    fin_cases i
    · exact (hc 0).continuousOn.add ((hr 0).continuousOn.mul (hi 0))
    · exact (hc 1).continuousOn.add ((hr 1).continuousOn.mul (hi 1))
    · exact hi 2
  convert (hS.image_of_continuousOn hback).inter_right hLc.isClosed using 1
  ext x
  constructor
  · rintro ⟨hx, hxL, hxW⟩
    refine ⟨⟨(_, x.2), ⟨⟨hxW, x, hxL, rfl⟩, rfl⟩, Prod.ext ?_ rfl⟩, hxL⟩
    change J.cell.turnGap (gapTurnMap τ x) x.2 (-angleAlong τ x.2) = x.1
    rw [gapTurnMap_of_mem τ hx, Cell.turnGap_turnGap l0 l1, neg_add_cancel]
    exact Cell.turnGap_eq_self l0 l1 hx Real.cos_zero Real.sin_zero
  · rintro ⟨⟨p, hp, rfl⟩, hxL⟩
    have hyJ : ((p.1.1, p.2) : SpacePoint J.cell.dim) ∈ J.cell.tubeSpace :=
      (Cell.mem_tubeSpace_iff l0 l1).2 ⟨(hq p hp).1, (hq p hp).2, hL hxL 2⟩
    have hm : back p ∈ J.cell.tubeSpace := Cell.turnGap_mem l0 l1 hyJ _
    refine ⟨hm, hxL, ?_⟩
    convert hp.1.1 using 1
    refine Prod.ext ?_ hp.2
    change gapTurnMap τ (back p) = p.1.1
    rw [gapTurnMap_of_mem τ hm]
    change J.cell.turnGap (J.cell.turnGap p.1.1 p.2 _) p.2 _ = _
    rw [Cell.turnGap_turnGap l0 l1, add_neg_cancel]
    exact Cell.turnGap_eq_self l0 l1 hyJ Real.cos_zero Real.sin_zero

/-- The turn of the gap is a tube. -/
theorem isTubeMap_gapTurn (hw : KeepsGap w) :
    IsTubeMap J.cell K.cell w.1.1 J.cell.tubeSpace (gapTurnMap τ) := by
  have l0 := hw.len_source 0 (by decide)
  have l1 := hw.len_source 1 (by decide)
  have hJ : ∀ x ∈ J.cell.tubeSpace, 0 < (spaceJacobian (gapTurnMap τ) x).det ∧
      gapTurnMap τ x 2 = x.1 2 ∧
        ∀ v, (spaceJacobian (gapTurnMap τ) x *ᵥ v) 2 = v 2 := fun x hx => by
    refine ⟨?_, ?_, fun v => ?_⟩
    · rw [spaceJacobian_gapTurnMap τ hw hx]
      simpa [Cell.turnGapFrame] using
        Cell.det_turnGapFrame_pos l0 l1 hx (angleAlong τ x.2) (t := 0) (by simp)
    · rw [gapTurnMap_of_mem τ hx]
      rfl
    · rw [spaceJacobian_gapTurnMap τ hw hx]
      simp [Cell.turnGapMatrix, turnMatrix, dotProduct, Fin.sum_univ_three, Matrix.mulVec,
        Matrix.mul_diagonal, Matrix.diagonal_mul]
  dsimp only [IsTubeMap]
  refine ⟨J.cell.isOpen_tubeSpace, subset_rfl, fun _ hx => Set.indicator_of_notMem hx _,
    fun x hx => ?_, contDiffOn_gapTurnMap τ hw, fun x hx v => ?_, fun x hx => (hJ x hx).1.le,
    fun x hx h => absurd h (hJ x hx).1.ne', fun x hx h => ?_,
    fun L hL hLc => exists_compact_gapTurn τ hw hL hLc,
    fun L hL hLc W hW hWc => isCompact_gapTurn τ hw hL hLc hW hWc⟩
  · rw [gapTurnMap_of_mem τ hx]
    exact hw.map_tubeSpace (Cell.turnGap_mem l0 l1 hx _)
  · obtain ⟨u, hu⟩ := TubeMap.exists_mulVec_eq (hJ x hx).1.ne' v
    exact ⟨u, congrFun hu 0, congrFun hu 1⟩
  · refine ⟨?_, fun v hv => ((hJ x hx).2.2 v).trans hv, fun v => ?_⟩
    · obtain ⟨j, h⟩ := CellOperator.map_inSlab w 2 x h
      exact ⟨j, by
        change _ ≤ gapTurnMap τ x 2 ∧ gapTurnMap τ x 2 ≤ _
        rw [(hJ x hx).2.1]
        exact h⟩
    · obtain ⟨u, hu⟩ := TubeMap.exists_mulVec_eq (hJ x hx).1.ne' ![v 0, v 1, 0]
      exact ⟨u, ((hJ x hx).2.2 u).symm.trans (congrFun hu 2), congrFun hu 0, congrFun hu 1⟩

/-- The framing of the turn of the gap: straight lines from the derivatives to the rotations. -/
def gapTurnFraming : SpacePoint J.cell.dim → unitInterval → Matrix (Fin 3) (Fin 3) ℝ :=
  J.cell.tubeSpace.indicator fun x t => J.cell.turnGapFrame x.1 x.2 (angleAlong τ x.2) t

/-- On the strand region the framing is the straight line. -/
theorem gapTurnFraming_of_mem {x : SpacePoint J.cell.dim} (hx : x ∈ J.cell.tubeSpace)
    (t : unitInterval) :
    gapTurnFraming τ x t = J.cell.turnGapFrame x.1 x.2 (angleAlong τ x.2) t :=
  congrFun (Set.indicator_of_mem hx
    fun (y : SpacePoint J.cell.dim) (u : unitInterval) =>
      J.cell.turnGapFrame y.1 y.2 (angleAlong τ y.2) u) t

variable (w) in
/-- The picture of the turn of the gap over an operator that keeps it. -/
def gapTurn (hw : KeepsGap w) : PictureCell.mk J.cell ⟶ PictureCell.mk K.cell :=
  ⟨(⟨(w.1.1, J.cell.tubeSpace, gapTurnMap τ), isTubeMap_gapTurn τ hw⟩,
    turnRotations.comp ⟨ExtSimplex.map τ, ExtSimplex.continuous_map _⟩, gapTurnFraming τ), by
    have l0 := hw.len_source 0 (by decide)
    have l1 := hw.len_source 1 (by decide)
    dsimp only [IsFraming]
    refine ⟨fun x hx t => congrFun (Set.indicator_of_notMem hx _) t, ?_, fun x hx => ?_,
      fun x hx t _ => ?_, fun x hx => ?_⟩
    · refine ContinuousOn.congr (f := fun p : SpacePoint J.cell.dim × unitInterval =>
        J.cell.turnGapFrame p.1.1 p.1.2 (angleAlong τ p.1.2) p.2) ?_
        fun p hp => gapTurnFraming_of_mem τ hp.1 p.2
      intro p hp
      obtain ⟨q0, q1, -⟩ := (Cell.mem_tubeSpace_iff l0 l1).1 hp.1
      have hs : ∀ {g : ExtSimplex J.cell.dim → ℝ}, Continuous g →
          ContinuousAt (fun q : SpacePoint J.cell.dim × unitInterval => g q.1.2) p := fun hg =>
        (hg.comp' (continuous_snd.comp' continuous_fst)).continuousAt
      have hS : ∀ i : Fin 3, i ≠ 2 →
          (p.1.1 i - J.cell.gapMedian i p.1.2) / J.cell.gapExtent i p.1.2 ∈
            Set.Ioo (-1 : ℝ) 1 →
          ContinuousAt (fun q : SpacePoint J.cell.dim × unitInterval => squareToPlane
            ((q.1.1 i - J.cell.gapMedian i q.1.2) / J.cell.gapExtent i q.1.2)) p ∧
          ContinuousAt (fun q : SpacePoint J.cell.dim × unitInterval => squareToPlaneDeriv
            ((q.1.1 i - J.cell.gapMedian i q.1.2) / J.cell.gapExtent i q.1.2)) p := by
        intro i hi hm
        have hl : ContinuousAt (fun q : SpacePoint J.cell.dim × unitInterval => π / 2 *
            ((q.1.1 i - J.cell.gapMedian i q.1.2) / J.cell.gapExtent i q.1.2)) p :=
          continuousAt_const.mul (((by fun_prop : Continuous fun q :
            SpacePoint J.cell.dim × unitInterval => q.1.1 i).continuousAt.sub
              (hs (J.cell.continuous_gapCentre i))).div (hs (J.cell.continuous_gapRadius i))
                (J.cell.gapRadius_pos (hw.len_source i hi) _).ne')
        refine ⟨(Real.continuousAt_tan.2 (cos_pos_of_mem_square hm).ne').comp_of_eq hl rfl, ?_⟩
        exact continuousAt_const.mul (continuousAt_const.div
          ((Real.continuous_cos.continuousAt.comp hl).pow 2)
          (pow_ne_zero 2 (cos_pos_of_mem_square hm).ne'))
      have hα := hs (angleAlong τ).continuous
      have hD : ∀ {g : SpacePoint J.cell.dim × unitInterval → ℝ}, ContinuousAt g p →
          ContinuousAt (fun q => planeToSquareDeriv (g q)) p := fun hg =>
        continuousAt_const.mul (continuousAt_const.div
          (continuousAt_const.add (hg.pow 2)) (by positivity))
      have hsin : ContinuousAt (fun q : SpacePoint J.cell.dim × unitInterval =>
          Real.sin (angleAlong τ q.1.2)) p := Real.continuous_sin.continuousAt.comp hα
      have hcos : ContinuousAt (fun q : SpacePoint J.cell.dim × unitInterval =>
          Real.cos (angleAlong τ q.1.2)) p := Real.continuous_cos.continuousAt.comp hα
      have ht : ContinuousAt (fun q : SpacePoint J.cell.dim × unitInterval => (q.2 : ℝ)) p :=
        (continuous_subtype_val.comp' continuous_snd).continuousAt
      obtain ⟨a0, b0⟩ := hS 0 (by decide) q0
      obtain ⟨a1, b1⟩ := hS 1 (by decide) q1
      have c0 := hD ((hcos.mul a0).sub (hsin.mul a1))
      have c1 := hD ((hsin.mul a0).add (hcos.mul a1))
      have r0 := hs (J.cell.continuous_gapRadius 0)
      have r1 := hs (J.cell.continuous_gapRadius 1)
      have n0 := (J.cell.gapRadius_pos l0 p.1.2).ne'
      have n1 := (J.cell.gapRadius_pos l1 p.1.2).ne'
      refine ContinuousAt.continuousWithinAt
        (continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => ?_)
      simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply] at c0 c1
      fin_cases i <;> fin_cases j <;>
        simp [Cell.turnGapFrame, Cell.turnGapMatrix, turnMatrix, turnedPlane, Cell.toSquare,
          axisMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul] <;> fun_prop
    · refine (gapTurnFraming_of_mem τ hx _).trans ?_
      change _ = spaceJacobian (gapTurnMap τ) x
      rw [spaceJacobian_gapTurnMap τ hw hx]
      simp [Cell.turnGapFrame]
    · refine lt_of_lt_of_eq ?_ (congrArg Matrix.det (gapTurnFraming_of_mem τ hx t)).symm
      exact Cell.det_turnGapFrame_pos l0 l1 hx _ t.2
    · refine (gapTurnFraming_of_mem τ hx _).trans ?_
      change J.cell.turnGapFrame x.1 x.2 (angleAlong τ x.2) ((1 : unitInterval) : ℝ) =
        axisMatrix (angleAlong τ x.2)
      simp [Cell.turnGapFrame]⟩

variable {N : BoxCell} {w' : K ⟶ N}

/-- **An operator that keeps the gap, then the turn, is the turn over the composite.** -/
theorem operator_comp_gapTurn (hw : KeepsGap w) (hw' : KeepsGap w')
    (σ : Fin (K.cell.dim + 1) →o Fin 2) :
    BoxCell.toPicture.map w ≫ gapTurn w' σ hw' =
      gapTurn (w ≫ w') (σ.comp w.1.1) (hw.comp hw') := by
  let e := CellOperator.tube (J := J.cell) (K := K.cell) w
  have he : ∀ x ∈ J.cell.tubeSpace, x ∈ e.U ∧
      e.toTarget x = ((x.1, ExtSimplex.map w.1.1 x.2) : SpacePoint K.cell.dim) := fun x hx => by
    have h : x ∈ e.U := hw.tube_U.ge hx
    exact ⟨h, Prod.ext (Set.indicator_of_mem h Prod.fst) rfl⟩
  have hU : (BoxCell.toPicture.map w ≫ gapTurn w' σ hw').tube.U = J.cell.tubeSpace := by
    ext x
    refine ⟨fun h => e.subset h.1, fun h => ⟨(he x h).1, ?_⟩⟩
    exact (he x h).2.symm ▸ hw.map_tubeSpace h
  refine Picture.ext (TubeMap.ext rfl hU (funext fun x => ?_))
    (ContinuousMap.ext fun s => ?_) (funext fun x => funext fun t => ?_)
  · by_cases hx : x ∈ J.cell.tubeSpace
    · refine (TubeMap.compMap_of_mem _ _ (hU.ge hx)).trans ?_
      refine (congrArg (gapTurnMap σ) (he x hx).2).trans ?_
      rw [gapTurnMap_of_mem σ (hw.map_tubeSpace hx)]
      refine Eq.trans ?_ (gapTurnMap_of_mem _ hx).symm
      rw [hw.turnGap_eq, angleAlong_comp]
    · exact ((BoxCell.toPicture.map w ≫ gapTurn w' σ hw').tube.eq_zero x
        fun h => hx (hU.le h)).trans
        ((gapTurn (w ≫ w') (σ.comp w.1.1) (hw.comp hw')).tube.eq_zero x hx).symm
  · change turnRotations (ExtSimplex.map σ (ExtSimplex.map w.1.1 s)) * 1 = _
    rw [mul_one]
    exact congrArg turnRotations (ExtSimplex.map_comp (w.1.1 : _ → _) (σ : _ → _) s).symm
  · by_cases hx : x ∈ J.cell.tubeSpace
    · refine (Picture.compFrame_of_mem _ _ (hU.ge hx) t).trans ?_
      change gapTurnFraming σ (e.toTarget x) t *
        e.U.indicator (1 : SpacePoint _ → unitInterval → Matrix (Fin 3) (Fin 3) ℝ) x t = _
      rw [(he x hx).2, Set.indicator_of_mem (he x hx).1]
      refine (mul_one _).trans ((gapTurnFraming_of_mem σ (hw.map_tubeSpace hx) t).trans ?_)
      refine Eq.trans ?_ (gapTurnFraming_of_mem _ hx t).symm
      rw [Cell.turnGapFrame, Cell.turnGapFrame, hw.turnGapMatrix_eq, angleAlong_comp]
    · exact ((BoxCell.toPicture.map w ≫ gapTurn w' σ hw').frame_eq_zero x
        (fun h => hx (hU.le h)) t).trans
        ((gapTurn (w ≫ w') (σ.comp w.1.1) (hw.comp hw')).frame_eq_zero x hx t).symm

/-- **The turn, then an operator that keeps the gap, is the turn over the composite.** -/
theorem gapTurn_comp_operator (hw : KeepsGap w) (hw' : KeepsGap w') :
    gapTurn w τ hw ≫ BoxCell.toPicture.map w' = gapTurn (w ≫ w') τ (hw.comp hw') := by
  let e := CellOperator.tube (J := K.cell) (K := N.cell) w'
  let f := (gapTurn w τ hw).tube
  have he : ∀ x ∈ J.cell.tubeSpace, f.toTarget x ∈ e.U := fun x hx =>
    hw'.tube_U.ge (f.mapsTo x hx)
  have hU : (gapTurn w τ hw ≫ BoxCell.toPicture.map w').tube.U = J.cell.tubeSpace :=
    Set.ext fun x => ⟨fun h => h.1, fun h => ⟨h, he x h⟩⟩
  refine Picture.ext (TubeMap.ext rfl hU (funext fun x => ?_))
    (ContinuousMap.ext fun s => one_mul _) (funext fun x => funext fun t => ?_)
  · by_cases hx : x ∈ J.cell.tubeSpace
    · exact (TubeMap.compMap_of_mem _ _ (hU.ge hx)).trans
        (Set.indicator_of_mem (he x hx) Prod.fst)
    · exact ((gapTurn w τ hw ≫ BoxCell.toPicture.map w').tube.eq_zero x
        fun h => hx (hU.le h)).trans
        ((gapTurn (w ≫ w') τ (hw.comp hw')).tube.eq_zero x hx).symm
  · by_cases hx : x ∈ J.cell.tubeSpace
    · refine (Picture.compFrame_of_mem _ _ (hU.ge hx) t).trans ?_
      change e.U.indicator (1 : SpacePoint _ → unitInterval → Matrix (Fin 3) (Fin 3) ℝ)
        (f.toTarget x) t * gapTurnFraming τ x t = gapTurnFraming τ x t
      rw [Set.indicator_of_mem (he x hx)]
      exact one_mul _
    · exact ((gapTurn w τ hw ≫ BoxCell.toPicture.map w').frame_eq_zero x
        (fun h => hx (hU.le h)) t).trans
        ((gapTurn (w ≫ w') τ (hw.comp hw')).frame_eq_zero x hx t).symm

/-- **At a vertex of the interval the turn is the operator.** -/
theorem gapTurn_const (hw : KeepsGap w) (v : Fin 2) :
    gapTurn w (OrderHom.const _ v) hw = BoxCell.toPicture.map w := by
  have l0 := hw.len_source 0 (by decide)
  have l1 := hw.len_source 1 (by decide)
  obtain ⟨hc, hn⟩ := turnAngle_vertex v
  have hR : axisMatrix (turnAngle (ExtSimplex.vertex v)) = 1 := by
    simp [axisMatrix, hc, hn, ← Matrix.one_fin_three]
  refine Picture.ext (TubeMap.ext rfl hw.tube_U.symm (funext fun x => ?_))
    (ContinuousMap.ext fun s => ?_) (funext fun x => funext fun t => ?_)
  · by_cases hx : x ∈ J.cell.tubeSpace
    · refine (gapTurnMap_of_mem _ hx).trans ?_
      rw [angleAlong_const]
      exact (Cell.turnGap_eq_self l0 l1 hx hc hn).trans
        (Set.indicator_of_mem (hw.tube_U.ge hx) Prod.fst).symm
    · exact ((gapTurn w (OrderHom.const _ v) hw).tube.eq_zero x hx).trans
        (Set.indicator_of_notMem (fun h => hx (hw.tube_U.le h)) Prod.fst).symm
  · exact Subtype.ext (Subtype.ext ((congrArg axisMatrix (angleAlong_const v s)).trans hR))
  · change gapTurnFraming (OrderHom.const _ v) x t = (CellOperator.tube w).U.indicator
      (1 : SpacePoint _ → unitInterval → Matrix (Fin 3) (Fin 3) ℝ) x t
    rw [hw.tube_U]
    by_cases hx : x ∈ J.cell.tubeSpace
    · rw [gapTurnFraming_of_mem _ hx, Set.indicator_of_mem hx, angleAlong_const]
      simp [Cell.turnGapFrame, Cell.turnGapMatrix_eq_one l0 l1 hx hc hn, hR, ← add_smul]
    · rw [gapTurnFraming, Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]

/-- The operator from the cell of one point over the interval to that over the point. -/
def squareProjection : squareBox 1 ⟶ squareBox 0 :=
  ⟨(OrderHom.const (Fin 2) (0 : Fin 1), fun _ => OrderHom.id), fun _ _ _ => ⟨le_rfl, le_rfl⟩⟩

/-- It keeps the gap. -/
theorem keepsGap_squareProjection : KeepsGap squareProjection where
  len_source i hi := by fin_cases i <;> first | rfl | exact absurd rfl hi
  len_target i hi := by fin_cases i <;> first | rfl | exact absurd rfl hi
  left_eq _ _ _ := rfl
  right_eq _ _ _ := rfl

/-- **On the cell of one point the turn is the full turn.** -/
theorem gapTurn_squareBox :
    gapTurn squareProjection OrderHom.id keepsGap_squareProjection = fullTurnPicture := by
  let I := HigherTangle.standardIntervals 1 1
  have hc : ∀ s : ExtSimplex 1, (I.b 0 s + I.a (Fin.last 1) s) / 2 = 0 := fun s => by
    norm_num [I, HigherTangle.standardIntervals]
  have hr : ∀ s : ExtSimplex 1, (I.a (Fin.last 1) s - I.b 0 s) / 2 = 1 := fun s => by
    norm_num [I, HigherTangle.standardIntervals]
  have hq : ∀ y (s : ExtSimplex 1), (squareCell 1).toSquare y s = y :=
      fun y s => funext fun i => by
    fin_cases i
    · change (y 0 - (I.b 0 s + I.a (Fin.last 1) s) / 2) / ((I.a (Fin.last 1) s - I.b 0 s) / 2) = _
      rw [hc, hr, sub_zero, div_one]
      rfl
    · change (y 1 - (I.b 0 s + I.a (Fin.last 1) s) / 2) / ((I.a (Fin.last 1) s - I.b 0 s) / 2) = _
      rw [hc, hr, sub_zero, div_one]
      rfl
    · rfl
  have hb : ∀ y (s : ExtSimplex 1), (squareCell 1).ofSquare y s = y :=
      fun y s => funext fun i => by
    fin_cases i
    · change (I.b 0 s + I.a (Fin.last 1) s) / 2 + (I.a (Fin.last 1) s - I.b 0 s) / 2 * y 0 = _
      rw [hc, hr, zero_add, one_mul]
      rfl
    · change (I.b 0 s + I.a (Fin.last 1) s) / 2 + (I.a (Fin.last 1) s - I.b 0 s) / 2 * y 1 = _
      rw [hc, hr, zero_add, one_mul]
      rfl
    · rfl
  have hα : ∀ s : ExtSimplex 1, turnAngle (ExtSimplex.map (OrderHom.id (α := Fin 2)) s) =
      turnAngle s := fun s => congrArg turnAngle (ExtSimplex.map_id s)
  have hd : ∀ (s : ExtSimplex 1) (M : Matrix (Fin 3) (Fin 3) ℝ),
      Matrix.diagonal ![(squareCell 1).gapExtent 0 s, (squareCell 1).gapExtent 1 s, 1] * M *
        Matrix.diagonal ![((squareCell 1).gapExtent 0 s)⁻¹,
          ((squareCell 1).gapExtent 1 s)⁻¹, 1] = M := fun s M => by
    have e : ∀ i : Fin 3, i ≠ 2 → (squareCell 1).gapExtent i s = 1 := fun i hi => by
      fin_cases i <;> first | exact hr s | exact absurd rfl hi
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_diagonal, Matrix.diagonal_mul, e 0 (by decide), e 1 (by decide)]
  have hψ : ∀ y (s : ExtSimplex 1), (squareCell 1).turnGap y s
      (turnAngle (ExtSimplex.map (OrderHom.id (α := Fin 2)) s)) = turnSquare y (turnAngle s) :=
    fun y s => by
      rw [hα s]
      exact (hb _ s).trans (congrArg (turnSquare · _) (hq y s))
  have hF : ∀ y (s : ExtSimplex 1) (t : ℝ), (squareCell 1).turnGapFrame y s
      (turnAngle (ExtSimplex.map (OrderHom.id (α := Fin 2)) s)) t = turnFrame y (turnAngle s) t :=
    fun y s t => by
      rw [hα s]
      exact congrArg (fun M => (1 - t) • M + t • axisMatrix (turnAngle s))
        ((hd s _).trans (congrArg (turnMatrix · _) (hq y s)))
  refine Picture.ext (TubeMap.ext rfl rfl (funext fun x => ?_))
    (ContinuousMap.ext fun s => congrArg turnRotations (ExtSimplex.map_id s))
    (funext fun x => funext fun t => ?_)
  · by_cases hx : x ∈ (squareCell 1).tubeSpace
    · refine (gapTurnMap_of_mem (J := squareBox 1) OrderHom.id hx).trans
        (Eq.trans ?_ (fullTurnMap_of_mem hx).symm)
      exact hψ x.1 x.2
    · exact ((gapTurn squareProjection OrderHom.id keepsGap_squareProjection).tube.eq_zero x
        hx).trans (fullTurn.eq_zero x hx).symm
  · by_cases hx : x ∈ (squareCell 1).tubeSpace
    · refine (gapTurnFraming_of_mem (J := squareBox 1) OrderHom.id hx t).trans
        (Eq.trans ?_ (turnFraming_of_mem hx t).symm)
      exact hF x.1 x.2 t
    · exact ((gapTurn squareProjection OrderHom.id keepsGap_squareProjection).frame_eq_zero x
        hx t).trans (fullTurnPicture.frame_eq_zero x hx t).symm

end HigherFusion

end

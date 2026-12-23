import Canon.CobordismGeneral.Generation.Proofs.Classes.Splitting
import Canon.CobordismGeneral.Generation.Proofs.Models.MorseShape
import Canon.CobordismGeneral.Generation.Proofs.Models.Parameters
import Mathlib.Analysis.Convex.Basic

/-!
# The linear data of a birth with a slope

At a birth of the indices `j` and `j + 1` with framing `B`, the last vector `b` of which is
orthogonal to the others, the Hessian splits along the span of the others, is negative on it,
kills `b` and is positive orthogonally to `B`; the first labels project to the first vectors and
the first `j + 1` orient the kernel as `b`; the time before the last takes the value `b ⬝ b` at
`b`; and the timed rows pair positively on the nonpositive cone with the first labels projected
to the span of `B` and with `b` weighed by the cubic coefficient.

When the rows follow the framing and the label `j` is `b` nothing is asked of the cubic
coefficient but to be positive, and no orientation has to be checked.

## Main definitions

* `CobordismGeneral.Generation.alignedRows B L`, `cubicRows B L d`: the rows to pair with.
* `CobordismGeneral.Generation.IsBirthSplitting B H L`, `IsBirthShape B T H L d`.

## Main results

* `IsBirthSplitting.isBirthShape`: data following the framing have the shape.
-/

open Set Matrix

noncomputable section

namespace CobordismGeneral.Generation

variable {n j : ℕ}

/-- The place of a vector of a framing among the labels. -/
abbrev labelIndex (B : FramingSpace j n) (i : Fin j) : Fin n := i.castLE B.le

/-- The first labels projected to the span of a framing, then its last vector. -/
def alignedRows (B : FramingSpace (j + 1) n) (L : Fin n → Coord n) : Fin (j + 1) → Coord n :=
  Fin.snoc (fun i ↦ frameProjection B.1 (L (labelIndex B i.castSucc))) (B.1 (Fin.last j))

/-- The same rows with the last weighed by a coefficient and the square of its length. -/
def cubicRows (B : FramingSpace (j + 1) n) (L : Fin n → Coord n) (d : ℝ) : Fin (j + 1) → Coord n :=
  Fin.snoc (fun i ↦ frameProjection B.1 (L (labelIndex B i.castSucc)))
    ((d * (B.1 (Fin.last j) ⬝ᵥ B.1 (Fin.last j))) • B.1 (Fin.last j))

/-- A row before the last. -/
@[simp]
theorem alignedRows_castSucc (B : FramingSpace (j + 1) n) (L : Fin n → Coord n) (i : Fin j) :
    alignedRows B L i.castSucc = frameProjection B.1 (L (labelIndex B i.castSucc)) :=
  Fin.snoc_castSucc ..

/-- The last row. -/
@[simp]
theorem alignedRows_last (B : FramingSpace (j + 1) n) (L : Fin n → Coord n) :
    alignedRows B L (Fin.last j) = B.1 (Fin.last j) :=
  Fin.snoc_last ..

/-- The rows read only the labels before the last. -/
theorem alignedRows_congr (B : FramingSpace (j + 1) n) {L L' : Fin n → Coord n}
    (h : ∀ i : Fin j, L (labelIndex B i.castSucc) = L' (labelIndex B i.castSucc)) :
    alignedRows B L = alignedRows B L' := by
  simp only [alignedRows, h]

/-- So do the weighed rows. -/
theorem cubicRows_congr (B : FramingSpace (j + 1) n) {L L' : Fin n → Coord n} (d : ℝ)
    (h : ∀ i : Fin j, L (labelIndex B i.castSucc) = L' (labelIndex B i.castSucc)) :
    cubicRows B L d = cubicRows B L' d := by
  simp only [cubicRows, h]

/-- The square of the length of a vector of a framing is positive. -/
theorem dotProduct_self_framing_pos (B : FramingSpace j n) (i : Fin j) :
    0 < B.1 i ⬝ᵥ B.1 i :=
  CriticalData.dotProduct_self_pos (B.2.ne_zero i)

/-- The weighed rows are positive multiples of the rows. -/
theorem exists_cubicRows_eq (B : FramingSpace (j + 1) n) (L : Fin n → Coord n) {d : ℝ}
    (hd : 0 < d) (i : Fin (j + 1)) :
    ∃ a : ℝ, 0 < a ∧ cubicRows B L d i = a • alignedRows B L i := by
  induction i using Fin.lastCases with
  | last =>
    exact ⟨_, mul_pos hd (dotProduct_self_framing_pos B (Fin.last j)), by simp [cubicRows]⟩
  | cast i => exact ⟨1, one_pos, by simp [cubicRows]⟩

/-- The linear data of a birth across its rows: the form splits along the framing and the first
labels project to it. -/
structure IsBirthSplitting (B : FramingSpace (j + 1) n)
    (H : Coord n →L[ℝ] Coord n →L[ℝ] ℝ) (L : Fin n → Coord n) : Prop where
  /-- The last vector is orthogonal to the others. -/
  orth_last : ∀ i : Fin j, B.1 i.castSucc ⬝ᵥ B.1 (Fin.last j) = 0
  /-- The form is symmetric. -/
  symm : ∀ u w, H u w = H w u
  /-- It kills the last vector. -/
  ker : ∀ w, H (B.1 (Fin.last j)) w = 0
  /-- It splits along the span of the others. -/
  orth : ∀ u w, H (frameProjection (initVectors B) u)
    (w - frameProjection (initVectors B) w) = 0
  /-- It is negative on that span. -/
  neg : ∀ u, frameProjection (initVectors B) u ≠ 0 →
    H (frameProjection (initVectors B) u) (frameProjection (initVectors B) u) < 0
  /-- It is positive orthogonally to the framing. -/
  pos : ∀ u, framingRows B.1 u = 0 → u ≠ 0 → 0 < H u u
  /-- The first labels project to the first vectors. -/
  label : ∀ i : Fin j,
    frameProjection (initVectors B) (L (labelIndex B i.castSucc)) = B.1 i.castSucc

/-- The linear data of a birth with rows in the slope condition, `d` being the cubic coefficient
along the time before the last. -/
structure IsBirthShape (B : FramingSpace (j + 1) (n + 1)) (T : Coord (n + 1) →L[ℝ] Coord n)
    (H : Coord (n + 1) →L[ℝ] Coord (n + 1) →L[ℝ] ℝ) (L : Fin (n + 1) → Coord (n + 1))
    (d : ℝ) : Prop extends IsBirthSplitting B H L where
  /-- The cubic coefficient is positive. -/
  cubic_pos : 0 < d
  /-- The first `j + 1` labels orient the kernel as the last vector. -/
  orient : ∃ z, frameProjection B.1 z = z ∧
    (∀ i : Fin j, L (labelIndex B i.castSucc) ⬝ᵥ z = 0) ∧
      0 < B.1 (Fin.last j) ⬝ᵥ z ∧ 0 < L (labelIndex B (Fin.last j)) ⬝ᵥ z
  /-- The time before the last takes the square of the length at the last vector. -/
  row_last : ∀ r : Fin n, (r : ℕ) + 1 = n →
    T (B.1 (Fin.last j)) r = B.1 (Fin.last j) ⬝ᵥ B.1 (Fin.last j)
  /-- The rows pair positively on the nonpositive cone, where those without a time vanish. -/
  slope : ∀ u, u ≠ 0 → H u u ≤ 0 →
    (∀ i : Fin (j + 1), n + i < j + 1 → cubicRows B L d i ⬝ᵥ u = 0) →
      0 < T u ⬝ᵥ timedRow (cubicRows B L d) u

variable {B : FramingSpace (j + 1) n} {H : Coord n →L[ℝ] Coord n →L[ℝ] ℝ}
  {L : Fin n → Coord n}

/-- Products with the vectors before the last. -/
theorem framingRows_initVectors (B : FramingSpace (j + 1) n) (u : Coord n) (i : Fin j) :
    framingRows (initVectors B) u i = B.1 i.castSucc ⬝ᵥ u :=
  rfl

/-- The projection to the vectors before the last fixes them. -/
theorem frameProjection_init_castSucc (B : FramingSpace (j + 1) n) (i : Fin j) :
    frameProjection (initVectors B) (B.1 i.castSucc) = B.1 i.castSucc :=
  frameProjection_framing (linearIndependent_initVectors B) i

namespace IsBirthSplitting

variable (h : IsBirthSplitting B H L)
include h

/-- The projection to the others kills the last vector. -/
theorem frameProjection_init_last :
    frameProjection (initVectors B) (B.1 (Fin.last j)) = 0 :=
  frameProjection_eq_zero_of_rows (funext fun i ↦ by
    rw [framingRows_initVectors]
    exact h.orth_last i)

/-- The projection to the framing adds the part along the last vector. -/
theorem frameProjection_eq (u : Coord n) :
    frameProjection B.1 u = frameProjection (initVectors B) u +
      ((B.1 (Fin.last j) ⬝ᵥ u) / (B.1 (Fin.last j) ⬝ᵥ B.1 (Fin.last j))) • B.1 (Fin.last j) := by
  have hi := linearIndependent_initVectors B
  set b := B.1 (Fin.last j) with hb
  set x := frameProjection (initVectors B) u
  have hD : x - frameProjection B.1 x = 0 := by
    have h₁ : frameProjection B.1 (x - frameProjection B.1 x) = 0 := by
      rw [map_sub, frameProjection_idempotent B.2, sub_self]
    have h₀ := (frameProjection_eq_zero_iff B.2).1 h₁
    have h₂ : frameProjection (initVectors B) (x - frameProjection B.1 x) = 0 :=
      frameProjection_eq_zero_of_rows (funext fun i ↦ by
        rw [framingRows_initVectors]
        exact congrFun h₀ i.castSucc)
    refine dotProduct_self_eq_zero.1 ?_
    rw [sub_dotProduct, dotProduct_frameProjection, dotProduct_frameProjection, h₁, h₂,
      dotProduct_zero, dotProduct_zero, sub_zero]
  have hrows : framingRows B.1 u = framingRows B.1 (x + ((b ⬝ᵥ u) / (b ⬝ᵥ b)) • b) := by
    funext i
    simp only [framingRows_apply, dotProduct_add, dotProduct_smul, smul_eq_mul]
    induction i using Fin.lastCases with
    | last =>
      rw [← hb, show b ⬝ᵥ x = 0 by
        rw [← dotProduct_frameProjection, h.frameProjection_init_last, zero_dotProduct], zero_add,
        div_mul_cancel₀ _ (dotProduct_self_framing_pos B (Fin.last j)).ne']
    | cast i =>
      rw [h.orth_last i, mul_zero, add_zero, ← dotProduct_frameProjection,
        frameProjection_init_castSucc]
  have e : frameProjection B.1 (u - (x + ((b ⬝ᵥ u) / (b ⬝ᵥ b)) • b)) = 0 :=
    frameProjection_eq_zero_of_rows (by
      simp only [framingRows, mulVec_sub]
      exact sub_eq_zero.2 hrows)
  rw [map_sub, sub_eq_zero] at e
  rw [e, map_add, map_smul, hb, frameProjection_framing B.2, ← sub_eq_zero.1 hD]

/-- The value of the form is the sum of its values on the span of the others and orthogonally to
the framing. -/
theorem apply_self (u : Coord n) :
    H u u = H (frameProjection (initVectors B) u) (frameProjection (initVectors B) u) +
      H (u - frameProjection B.1 u) (u - frameProjection B.1 u) := by
  have hb' : ∀ w, H w (B.1 (Fin.last j)) = 0 := fun w ↦ (h.symm _ _).trans (h.ker w)
  have e := h.frameProjection_eq u
  set x := frameProjection (initVectors B) u with hx
  set r := u - frameProjection B.1 u with hr
  have hu : u = x + ((B.1 (Fin.last j) ⬝ᵥ u) / (B.1 (Fin.last j) ⬝ᵥ B.1 (Fin.last j))) •
      B.1 (Fin.last j) + r := by
    rw [← e, hr, add_sub_cancel]
  have hr0 : frameProjection (initVectors B) r = 0 := by
    rw [hr, e, map_sub, map_add, map_smul, h.frameProjection_init_last, smul_zero, add_zero,
      hx, frameProjection_idempotent (linearIndependent_initVectors B), sub_self]
  have h₁ : H x r = 0 := by simpa [hr0] using h.orth u r
  conv_lhs => rw [hu]
  simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, h.ker, hb', h₁,
    (h.symm r x).trans h₁, smul_zero, add_zero, zero_add]

/-- On the nonpositive cone the framing does not vanish. -/
theorem framingRows_ne_zero {u : Coord n} (hu : u ≠ 0) (hH : H u u ≤ 0) :
    framingRows B.1 u ≠ 0 :=
  fun e ↦ (h.pos u e hu).not_ge hH

/-- A row before the last has the products of its vector on what is orthogonal to the last. -/
theorem alignedRows_dotProduct {u : Coord n} (hu : B.1 (Fin.last j) ⬝ᵥ u = 0) (i : Fin j) :
    alignedRows B L i.castSucc ⬝ᵥ u = B.1 i.castSucc ⬝ᵥ u := by
  rw [alignedRows_castSucc, h.frameProjection_eq, h.label, add_dotProduct, smul_dotProduct, hu,
    smul_zero, add_zero]

/-- Where the rows vanish so does the framing. -/
theorem framingRows_eq_zero {u : Coord n} (hu : ∀ i, alignedRows B L i ⬝ᵥ u = 0) :
    framingRows B.1 u = 0 := by
  have hb := hu (Fin.last j)
  rw [alignedRows_last] at hb
  funext i
  induction i using Fin.lastCases with
  | last => exact hb
  | cast i => exact (h.alignedRows_dotProduct hb i).symm.trans (hu _)

/-- The rows are independent. -/
theorem linearIndependent_alignedRows : LinearIndependent ℝ (alignedRows B L) := by
  refine Fintype.linearIndependent_iff.2 fun g hg ↦ ?_
  have h0 : ∑ i : Fin j, g i.castSucc • B.1 i.castSucc = 0 := by
    have e := congrArg (frameProjection (initVectors B)) hg
    rw [map_sum, map_zero, Fin.sum_univ_castSucc, map_smul, alignedRows_last,
      h.frameProjection_init_last, smul_zero, add_zero] at e
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans e
    rw [map_smul, alignedRows_castSucc, h.frameProjection_eq, map_add, map_smul,
      h.frameProjection_init_last, smul_zero, add_zero,
      frameProjection_idempotent (linearIndependent_initVectors B), h.label]
  have hg' := Fintype.linearIndependent_iff.1 (linearIndependent_initVectors B)
    (fun i ↦ g i.castSucc) h0
  refine Fin.lastCases ?_ hg'
  rw [Fin.sum_univ_castSucc] at hg
  simp only [hg', zero_smul, Finset.sum_const_zero, zero_add, alignedRows_last] at hg
  exact (smul_eq_zero.1 hg).resolve_right (B.2.ne_zero _)

end IsBirthSplitting

variable {T : Coord (n + 1) →L[ℝ] Coord n} {d : ℝ}

/-- The time before the last of rows is the product with the last of them. -/
theorem timedRow_apply_last (R : Fin (j + 1) → Coord (n + 1)) (u : Coord (n + 1)) {r : Fin n}
    (hr : (r : ℕ) + 1 = n) : timedRow R u r = R (Fin.last j) ⬝ᵥ u :=
  timedRow_apply_row R u (by simp only [Fin.val_last]; omega)

/-- **Data following the framing have the shape**, for every positive cubic coefficient. -/
theorem IsBirthSplitting.isBirthShape {B : FramingSpace (j + 1) (n + 1)}
    {H : Coord (n + 1) →L[ℝ] Coord (n + 1) →L[ℝ] ℝ} {L : Fin (n + 1) → Coord (n + 1)}
    (h : IsBirthSplitting B H L) (hL : L (labelIndex B (Fin.last j)) = B.1 (Fin.last j))
    (hd : 0 < d) : IsBirthShape B (timedRow (alignedRows B L)) H L d where
  toIsBirthSplitting := h
  cubic_pos := hd
  orient := by
    obtain ⟨v, -, hv⟩ := exists_framingRows_eq h.linearIndependent_alignedRows
      (Pi.single (Fin.last j) 1)
    refine ⟨frameProjection B.1 v, frameProjection_idempotent B.2 v, fun i ↦ ?_, ?_, ?_⟩
    · rw [← dotProduct_frameProjection, ← alignedRows_castSucc B L i]
      exact (congrFun hv i.castSucc).trans (Pi.single_eq_of_ne i.castSucc_ne_last _)
    all_goals
      have e := congrFun hv (Fin.last j)
      rw [framingRows_apply, alignedRows_last, Pi.single_eq_same] at e
      rw [← dotProduct_frameProjection]
      simp only [hL, frameProjection_framing B.2, e, one_pos]
  row_last r hr := by rw [timedRow_apply_last _ _ hr, alignedRows_last]
  slope u hu hH ht := by
    have hsq : ∀ r, 0 ≤ timedRow (alignedRows B L) u r * timedRow (cubicRows B L d) u r ∧
        (timedRow (alignedRows B L) u r * timedRow (cubicRows B L d) u r = 0 →
          timedRow (alignedRows B L) u r = 0) := fun r ↦ by
      simp only [timedRow_apply]
      split_ifs with hr
      · obtain ⟨a, ha, he⟩ := exists_cubicRows_eq B L hd ⟨r + (j + 1) - n, by omega⟩
        rw [he, smul_dotProduct, smul_eq_mul, mul_left_comm]
        exact ⟨mul_nonneg ha.le (mul_self_nonneg _), fun e ↦
          mul_self_eq_zero.1 ((mul_eq_zero.1 e).resolve_left ha.ne')⟩
      · simp
    refine lt_of_le_of_ne (Finset.sum_nonneg fun r _ ↦ (hsq r).1) fun e ↦
      h.framingRows_ne_zero hu hH (h.framingRows_eq_zero fun i ↦ ?_)
    have h0 : timedRow (alignedRows B L) u = 0 := funext fun r ↦ (hsq r).2
      ((Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ (hsq r).1).1 e.symm r (Finset.mem_univ r))
    by_cases hi : n + i < j + 1
    · obtain ⟨a, ha, he⟩ := exists_cubicRows_eq B L hd i
      have e₀ := ht i hi
      rw [he, smul_dotProduct, smul_eq_mul] at e₀
      exact (mul_eq_zero.1 e₀).resolve_left ha.ne'
    · rw [← timedRow_apply_row (alignedRows B L) u (j := ⟨n + i - (j + 1), by omega⟩)
        (by simp only; omega)]
      exact congrFun h0 _

end CobordismGeneral.Generation

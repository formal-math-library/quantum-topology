import Canon.CobordismGeneral.Generation.Proofs.Data.BirthShape

/-!
# The straight lines of data of births with a slope

The data of a birth with a slope and framing `B` are joined to the standard data of `B` by two
straight lines along which the framing does not change: first the rows go to those following the
framing and the label `j` to the last vector, the form and the other labels being fixed, then
form, rows and labels go to the standard ones.  Each point of both lines has the shape of a birth
with slope.

## Main definitions

* `CobordismGeneral.Generation.alignLabel B L`: the labels with the label `j` moved to the last
  vector.
* `CobordismGeneral.Generation.frameLabel B`: the standard labels.

## Main results

* `IsBirthShape.segment_align`: the first line; `IsBirthShape.segment_standard`: the second.
* `IsBirthShape.smul_form`.
* `isBirthSplitting_standard`.
-/

open Set Matrix

noncomputable section

namespace CobordismGeneral.Generation

variable {n j : ℕ}

/-- The labels with the label `j` replaced by the last vector of the framing. -/
def alignLabel (B : FramingSpace (j + 1) n) (L : Fin n → Coord n) : Fin n → Coord n :=
  Function.update L (labelIndex B (Fin.last j)) (B.1 (Fin.last j))

/-- The moved label. -/
@[simp]
theorem alignLabel_last (B : FramingSpace (j + 1) n) (L : Fin n → Coord n) :
    alignLabel B L (labelIndex B (Fin.last j)) = B.1 (Fin.last j) :=
  Function.update_self ..

/-- The labels before it are kept. -/
@[simp]
theorem alignLabel_castSucc (B : FramingSpace (j + 1) n) (L : Fin n → Coord n) (i : Fin j) :
    alignLabel B L (labelIndex B i.castSucc) = L (labelIndex B i.castSucc) :=
  Function.update_of_ne (fun e ↦ i.castSucc_ne_last (Fin.castLE_injective B.le e)) ..

/-- The standard labels of a framing: its vectors, then zero. -/
def frameLabel (B : FramingSpace j n) : Fin n → Coord n :=
  fun l ↦ if h : (l : ℕ) < j then B.1 ⟨l, h⟩ else 0

/-- The standard label of a vector. -/
@[simp]
theorem frameLabel_labelIndex (B : FramingSpace j n) (i : Fin j) :
    frameLabel B (labelIndex B i) = B.1 i :=
  dif_pos (show ((labelIndex B i : Fin n) : ℕ) < j from i.isLt)

/-- Over a parameter they are the labels `framingLabel` of the model families. -/
theorem framingLabel_apply {d : ℕ} {P : Type} [TopologicalSpace P]
    (B : C(P, FramingSpace j (d + 1))) (q : Coord (d + 1) × P) :
    framingLabel B q = frameLabel (B q.2) :=
  rfl

/-- The rows are linear in the labels along a line. -/
theorem alignedRows_segment (B : FramingSpace (j + 1) n) (L L' : Fin n → Coord n) (t : ℝ) :
    alignedRows B ((1 - t) • L + t • L') =
      (1 - t) • alignedRows B L + t • alignedRows B L' := by
  funext i
  induction i using Fin.lastCases with
  | last => simp [← add_smul]
  | cast i => simp [map_add, map_smul]

/-- The timed rows are linear in the vectors. -/
theorem timedRow_segment {d k : ℕ} (R R' : Fin k → Coord (d + 1)) (a b : ℝ) :
    timedRow (a • R + b • R') = a • timedRow R + b • timedRow R' :=
  ContinuousLinearMap.ext fun u ↦ funext fun r ↦ by
    by_cases h : d ≤ r + k <;> simp [timedRow_apply, h]

/-- A birth splitting keeps to be one when form and labels move along a line to those of
another with the same framing. -/
theorem IsBirthSplitting.segment {B : FramingSpace (j + 1) n}
    {H H' : Coord n →L[ℝ] Coord n →L[ℝ] ℝ} {L L' : Fin n → Coord n}
    (h : IsBirthSplitting B H L) (h' : IsBirthSplitting B H' L') {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    IsBirthSplitting B ((1 - t) • H + t • H') ((1 - t) • L + t • L') where
  orth_last := h.orth_last
  symm u w := by simp [h.symm u w, h'.symm u w]
  ker w := by simp [h.ker, h'.ker]
  orth u w := by
    simp only [_root_.add_apply, _root_.smul_apply, h.orth, h'.orth, smul_zero, add_zero]
  neg u hu := by
    simpa using convex_Iio (0 : ℝ) (h.neg u hu) (h'.neg u hu) (sub_nonneg.2 ht.2) ht.1
      (sub_add_cancel 1 t)
  pos u hu h0 := by
    simpa using convex_Ioi (0 : ℝ) (h.pos u hu h0) (h'.pos u hu h0) (sub_nonneg.2 ht.2) ht.1
      (sub_add_cancel 1 t)
  label i := by
    simp only [Pi.add_apply, Pi.smul_apply, map_add, map_smul, h.label, h'.label, ← add_smul,
      sub_add_cancel, one_smul]

/-- A positive multiple of the form keeps the splitting. -/
theorem IsBirthSplitting.smul_form {B : FramingSpace (j + 1) n}
    {H : Coord n →L[ℝ] Coord n →L[ℝ] ℝ} {L : Fin n → Coord n}
    (h : IsBirthSplitting B H L) {r : ℝ} (hr : 0 < r) : IsBirthSplitting B (r • H) L where
  orth_last := h.orth_last
  symm u w := by simp [h.symm u w]
  ker w := by simp [h.ker]
  orth u w := by simp [h.orth]
  neg u hu := by simpa using mul_neg_of_pos_of_neg hr (h.neg u hu)
  pos u hu h0 := by simpa using mul_pos hr (h.pos u hu h0)
  label := h.label

variable {B : FramingSpace (j + 1) (n + 1)} {T T' : Coord (n + 1) →L[ℝ] Coord n}
  {H : Coord (n + 1) →L[ℝ] Coord (n + 1) →L[ℝ] ℝ} {L : Fin (n + 1) → Coord (n + 1)} {d d' : ℝ}

namespace IsBirthShape

/-- A positive multiple of the form keeps the shape. -/
theorem smul_form (h : IsBirthShape B T H L d) {r : ℝ} (hr : 0 < r) :
    IsBirthShape B T (r • H) L d where
  toIsBirthSplitting := h.toIsBirthSplitting.smul_form hr
  cubic_pos := h.cubic_pos
  orient := h.orient
  row_last := h.row_last
  slope u hu hH := h.slope u hu (by
    simp only [_root_.smul_apply, smul_eq_mul] at hH
    exact nonpos_of_mul_nonpos_right hH hr)

/-- **The first line**: the rows go to those following the framing and the label `j` to the last
vector, the form and the other labels being fixed. -/
theorem segment_align (h : IsBirthShape B T H L d) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IsBirthShape B ((1 - t) • T + t • timedRow (alignedRows B L)) H
      ((1 - t) • L + t • alignLabel B L) d := by
  have hL : ∀ i : Fin j, ((1 - t) • L + t • alignLabel B L) (labelIndex B i.castSucc) =
      L (labelIndex B i.castSucc) := fun i ↦ by
    rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, alignLabel_castSucc, ← add_smul, sub_add_cancel,
      one_smul]
  have hrows : cubicRows B ((1 - t) • L + t • alignLabel B L) d = cubicRows B L d :=
    cubicRows_congr B d hL
  have hsplit : IsBirthSplitting B H (alignLabel B L) :=
    { h.toIsBirthSplitting with label := fun i ↦ by rw [alignLabel_castSucc, h.label] }
  have h' := hsplit.isBirthShape (alignLabel_last B L) h.cubic_pos
  rw [alignedRows_congr B (alignLabel_castSucc B L)] at h'
  refine
    { h.toIsBirthSplitting with
      label := fun i ↦ by rw [hL, h.label]
      cubic_pos := h.cubic_pos
      orient := ?_
      row_last := fun r hr ↦ ?_
      slope := fun u hu hH hu₀ ↦ ?_ }
  · obtain ⟨z, hz, hzero, hpos, htop⟩ := h.orient
    refine ⟨z, hz, fun i ↦ by rw [hL, hzero], hpos, ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, alignLabel_last, add_dotProduct, smul_dotProduct]
    exact convex_Ioi (0 : ℝ) htop hpos (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
  · simp only [_root_.add_apply, _root_.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      h.row_last r hr, h'.row_last r hr, ← add_mul, sub_add_cancel, one_mul]
  · rw [hrows] at hu₀ ⊢
    have e := h'.slope u hu hH
    rw [cubicRows_congr B d (alignLabel_castSucc B L)] at e
    simp only [_root_.add_apply, _root_.smul_apply, add_dotProduct, smul_dotProduct,
      smul_eq_mul]
    exact convex_Ioi (0 : ℝ) (h.slope u hu hH hu₀) (e hu₀)
      (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)

end IsBirthShape

/-- **Lines between data following one framing** keep the shape, for every cubic coefficient. -/
theorem IsBirthSplitting.isBirthShape_segment
    {H' : Coord (n + 1) →L[ℝ] Coord (n + 1) →L[ℝ] ℝ} {L' : Fin (n + 1) → Coord (n + 1)}
    (h : IsBirthSplitting B H L) (h' : IsBirthSplitting B H' L')
    (hL : L (labelIndex B (Fin.last j)) = B.1 (Fin.last j))
    (hL' : L' (labelIndex B (Fin.last j)) = B.1 (Fin.last j)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hd : 0 < d) :
    IsBirthShape B ((1 - t) • timedRow (alignedRows B L) + t • timedRow (alignedRows B L'))
      ((1 - t) • H + t • H') ((1 - t) • L + t • L') d := by
  have e := (h.segment h' ht).isBirthShape (by simp [hL, hL', ← add_smul]) hd
  rwa [alignedRows_segment, timedRow_segment] at e

/-- The form of a model with all but the last vector negative and the standard labels split as a
birth. -/
theorem isBirthSplitting_standard (B : FramingSpace (j + 1) n)
    (hB : ∀ i : Fin j, B.1 i.castSucc ⬝ᵥ B.1 (Fin.last j) = 0) :
    IsBirthSplitting B (modelBilin j B.1) (frameLabel B) := by
  have hi := linearIndependent_initVectors B
  have hker : ∀ w, modelBilin j B.1 (B.1 (Fin.last j)) w = 0 := fun w ↦ by
    rw [modelBilin_apply, frameProjection_framing B.2, sub_self, zero_dotProduct, zero_sub,
      neg_eq_zero]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    split_ifs with h
    · rw [show i = Fin.castSucc ⟨i, h⟩ from rfl, hB, zero_mul]
    · rfl
  -- a vector of the span of the others is in that of the framing
  have hfix : ∀ u, frameProjection B.1 (frameProjection (initVectors B) u) =
      frameProjection (initVectors B) u := fun u ↦ by
    set x := frameProjection (initVectors B) u
    have h₁ : frameProjection B.1 (x - frameProjection B.1 x) = 0 := by
      rw [map_sub, frameProjection_idempotent B.2, sub_self]
    have h₂ : frameProjection (initVectors B) (x - frameProjection B.1 x) = 0 :=
      frameProjection_eq_zero_of_rows (funext fun i ↦ by
        rw [framingRows_initVectors]
        exact congrFun ((frameProjection_eq_zero_iff B.2).1 h₁) i.castSucc)
    refine (sub_eq_zero.1 (dotProduct_self_eq_zero.1 ?_)).symm
    rw [sub_dotProduct, dotProduct_frameProjection, dotProduct_frameProjection, h₁, h₂,
      dotProduct_zero, dotProduct_zero, sub_zero]
  have hinit : ∀ u (i : Fin j), B.1 i.castSucc ⬝ᵥ frameProjection (initVectors B) u =
      B.1 i.castSucc ⬝ᵥ u := fun u i ↦ congrFun (framingRows_frameProjection hi u) i
  refine ⟨hB, modelBilin_comm j B.1, hker, fun u w ↦ ?_, fun u hu ↦ ?_, fun u hu h0 ↦ ?_,
    fun i ↦ ?_⟩
  · rw [modelBilin_apply, hfix, sub_self, zero_dotProduct, zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    split_ifs with h
    · rw [show i = Fin.castSucc ⟨i, h⟩ from rfl, dotProduct_sub, hinit w, sub_self, mul_zero]
    · rfl
  · rw [modelBilin_apply, hfix, sub_self, zero_dotProduct, zero_sub, neg_lt_zero,
      Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.is_lt, if_true, Fin.val_last, lt_self_iff_false, if_false,
      add_zero, hinit]
    refine (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _).lt_of_ne' fun e ↦ hu ?_
    refine frameProjection_eq_zero_of_rows (funext fun i ↦ ?_)
    exact mul_self_eq_zero.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_self_nonneg _).1 e i (Finset.mem_univ i))
  · have hr : ∀ i, B.1 i ⬝ᵥ u = 0 := congrFun hu
    simpa [hr, frameProjection_eq_zero_of_rows hu] using CriticalData.dotProduct_self_pos h0
  · rw [frameLabel_labelIndex]
    exact frameProjection_init_castSucc B i

/-- The rows following a framing with the standard labels are its vectors. -/
theorem alignedRows_frameLabel (B : FramingSpace (j + 1) n) :
    alignedRows B (frameLabel B) = B.1 := by
  funext i
  induction i using Fin.lastCases with
  | last => rw [alignedRows_last]
  | cast i => rw [alignedRows_castSucc, frameLabel_labelIndex, frameProjection_framing B.2]

/-- **The second line**: from data following the framing to the standard ones, whose form is a
positive multiple of that of the model. -/
theorem IsBirthShape.segment_standard (h : IsBirthShape B T H L d) {r : ℝ} (hr : 0 < r) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) {d' : ℝ} (hd' : 0 < d') :
    IsBirthShape B ((1 - t) • timedRow (alignedRows B L) + t • timedRow B.1)
      ((1 - t) • H + t • r • modelBilin j B.1)
      ((1 - t) • alignLabel B L + t • frameLabel B) d' := by
  have hsplit : IsBirthSplitting B H (alignLabel B L) :=
    { h.toIsBirthSplitting with label := fun i ↦ by rw [alignLabel_castSucc, h.label] }
  have e := hsplit.isBirthShape_segment ((isBirthSplitting_standard B h.orth_last).smul_form hr)
    (alignLabel_last B L) (frameLabel_labelIndex B _) ht hd'
  rwa [alignedRows_congr B (alignLabel_castSucc B L), alignedRows_frameLabel] at e

/-- The standard data have the shape. -/
theorem isBirthShape_standard (B : FramingSpace (j + 1) (n + 1))
    (hB : ∀ i : Fin j, B.1 i.castSucc ⬝ᵥ B.1 (Fin.last j) = 0) {r : ℝ} (hr : 0 < r) (hd : 0 < d) :
    IsBirthShape B (timedRow B.1) (r • modelBilin j B.1) (frameLabel B) d := by
  have e := ((isBirthSplitting_standard B hB).smul_form hr).isBirthShape
    (frameLabel_labelIndex B _) hd
  rwa [alignedRows_frameLabel] at e

end CobordismGeneral.Generation

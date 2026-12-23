import Canon.CobordismGeneral.Generation.Proofs.Data.AxisShape
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The form on the duals of the rows of a birth

When data have the shape of an axis of a birth and the times without a row are zero, the timed rows
are onto,
and the form is negative on the nonzero vectors on which the time before the last vanishes and
which the form pairs to a combination of the rows.  On these vectors the square of a row is at most
a depth times minus the form.  The depth is read from the inverse of the form completed by the
square of the time before the last, so it is continuous in the data.

## Main definitions

* `CobordismGeneral.Generation.rowDual`, `rowDepth`: the dual of a row and its depth.

## Main results

* `IsAxisShape.exists_timed_eq`: the timed rows are onto.
* `IsAxisShape.neg_of_dual`: the form is negative on the duals of the rows.
* `IsAxisShape.sq_row_le`: the bound of a row.
* `continuous_rowDepth`: the depth is continuous in the data.
-/

open Set Matrix

noncomputable section

namespace CobordismGeneral.Generation

variable {j p : ℕ}

/-- The form completed by the square of the time before the last, as an endomorphism. -/
def completedForm (T : Coord (j + 2) →L[ℝ] Coord (j + 1))
    (H : Coord (j + 2) →L[ℝ] Coord (j + 2) →L[ℝ] ℝ) : Coord (j + 2) →L[ℝ] Coord (j + 2) :=
  ContinuousLinearMap.pi fun l ↦
    H.flip (Pi.single l 1) + T (Pi.single l 1) (Fin.last j) •
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (j + 1) ↦ ℝ) (Fin.last j)).comp T

/-- The products with the completed form. -/
theorem completedForm_dotProduct (T : Coord (j + 2) →L[ℝ] Coord (j + 1))
    (H : Coord (j + 2) →L[ℝ] Coord (j + 2) →L[ℝ] ℝ) (u v : Coord (j + 2)) :
    completedForm T H u ⬝ᵥ v = H u v + T u (Fin.last j) * T v (Fin.last j) := by
  have hv : v = ∑ l, v l • (Pi.single l 1 : Coord (j + 2)) := pi_eq_sum_univ' v
  conv_rhs => rw [hv]
  simp only [dotProduct, completedForm, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ContinuousLinearMap.pi_apply,
    _root_.add_apply, ContinuousLinearMap.flip_apply, _root_.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
  exact Finset.sum_congr rfl fun l _ ↦ by ring

/-- The slope of a row along the last vector of a framing, against that of the time before the
last. -/
def rowTilt (B : FramingSpace (p + 1) (j + 2)) (T : Coord (j + 2) →L[ℝ] Coord (j + 1))
    (r : Fin (j + 1)) : ℝ :=
  T (B.1 (Fin.last p)) r / (B.1 (Fin.last p) ⬝ᵥ B.1 (Fin.last p))

/-- A row less its part along the time before the last, as a vector of products. -/
def rowAcross (B : FramingSpace (p + 1) (j + 2)) (T : Coord (j + 2) →L[ℝ] Coord (j + 1))
    (r : Fin (j + 1)) : Coord (j + 2) :=
  fun l ↦ T (Pi.single l 1) r - rowTilt B T r * T (Pi.single l 1) (Fin.last j)

/-- The products with a row across the axis. -/
theorem rowAcross_dotProduct (B : FramingSpace (p + 1) (j + 2))
    (T : Coord (j + 2) →L[ℝ] Coord (j + 1)) (r : Fin (j + 1)) (v : Coord (j + 2)) :
    rowAcross B T r ⬝ᵥ v = T v r - rowTilt B T r * T v (Fin.last j) := by
  have hv : v = ∑ l, v l • (Pi.single l 1 : Coord (j + 2)) := pi_eq_sum_univ' v
  conv_rhs => rw [hv]
  simp only [dotProduct, rowAcross, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun l _ ↦ by ring

/-- The vector which the form pairs to a row across the axis. -/
def rowDual (B : FramingSpace (p + 1) (j + 2)) (T : Coord (j + 2) →L[ℝ] Coord (j + 1))
    (H : Coord (j + 2) →L[ℝ] Coord (j + 2) →L[ℝ] ℝ) (r : Fin (j + 1)) : Coord (j + 2) :=
  Ring.inverse (completedForm T H) (rowAcross B T r)

/-- The depth of a row: minus its value at its dual. -/
def rowDepth (B : FramingSpace (p + 1) (j + 2)) (T : Coord (j + 2) →L[ℝ] Coord (j + 1))
    (H : Coord (j + 2) →L[ℝ] Coord (j + 2) →L[ℝ] ℝ) (r : Fin (j + 1)) : ℝ :=
  -(rowAcross B T r ⬝ᵥ rowDual B T H r)

namespace IsAxisShape

variable {B : FramingSpace (p + 1) (j + 2)} {T : Coord (j + 2) →L[ℝ] Coord (j + 1)}
  {H : Coord (j + 2) →L[ℝ] Coord (j + 2) →L[ℝ] ℝ} {L : Fin (j + 2) → Coord (j + 2)}
  (h : IsAxisShape B T H L)
include h

/-- The time before the last at the last vector. -/
theorem rows_last_framing :
    T (B.1 (Fin.last p)) (Fin.last j) = B.1 (Fin.last p) ⬝ᵥ B.1 (Fin.last p) :=
  h.row_last _ (by simp)

/-- What the form pairs to zero and the time before the last kills is zero. -/
theorem eq_zero_of_kills {u : Coord (j + 2)} (hH : ∀ v, H u v = 0)
    (hu : T u (Fin.last j) = 0) : u = 0 := by
  set x := frameProjection (initVectors B) u with hx
  set y := u - frameProjection B.1 u with hy
  have hyx : frameProjection (initVectors B) y = 0 := by
    rw [hy, h.frameProjection_eq, map_sub, map_add, map_smul, h.frameProjection_init_last,
      smul_zero, add_zero, frameProjection_idempotent (linearIndependent_initVectors B), sub_self]
  have hxx : frameProjection (initVectors B) x = x :=
    frameProjection_idempotent (linearIndependent_initVectors B) u
  have h0 : H x x + H y y = 0 := (h.apply_self u).symm.trans (hH u)
  have hu' : u = x + ((B.1 (Fin.last p) ⬝ᵥ u) / (B.1 (Fin.last p) ⬝ᵥ B.1 (Fin.last p))) •
      B.1 (Fin.last p) + y := by
    rw [hy, hx, ← h.frameProjection_eq, add_sub_cancel]
  have hx0 : x = 0 := by
    by_contra hne
    have e := hH x
    rw [hu'] at e
    have h₁ : H y x = 0 := by
      have := h.orth u y
      rw [hyx, sub_zero, ← hx] at this
      exact (h.symm y x).trans this
    simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, h.ker, h₁, smul_zero,
      add_zero] at e
    exact (h.neg u hne).ne e
  have hy0 : y = 0 := by
    by_contra hne
    have hrows : framingRows B.1 y = 0 :=
      (frameProjection_eq_zero_iff B.2).1 (by
        rw [hy, map_sub, frameProjection_idempotent B.2, sub_self])
    have := h.pos y hrows hne
    rw [hx0] at h0
    simp only [map_zero, zero_add] at h0
    exact this.ne' h0
  rw [hx0, hy0, zero_add, add_zero] at hu'
  rw [hu', map_smul, Pi.smul_apply, h.rows_last_framing, smul_eq_mul, mul_eq_zero] at hu
  rw [hu', hu.resolve_right (dotProduct_self_framing_pos B (Fin.last p)).ne', zero_smul]

omit h in
/-- A row keeps its products under the projection to the framing. -/
theorem alignedRows_dotProduct_projection (i : Fin (p + 1)) (u : Coord (j + 2)) :
    alignedRows B L i ⬝ᵥ frameProjection B.1 u = alignedRows B L i ⬝ᵥ u := by
  rw [← dotProduct_frameProjection]
  induction i using Fin.lastCases with
  | last => rw [alignedRows_last, frameProjection_framing B.2]
  | cast i => rw [alignedRows_castSucc, frameProjection_idempotent B.2]

/-- On the span of the framing the form is not positive. -/
theorem nonpos_of_fixed {u : Coord (j + 2)} (hu : frameProjection B.1 u = u) : H u u ≤ 0 := by
  rw [h.apply_self, hu, sub_self, map_zero, add_zero]
  rcases eq_or_ne (frameProjection (initVectors B) u) 0 with e | e
  · simp [e]
  · exact (h.neg _ e).le

/-- Where the time before the last and the earlier rows vanish on the span of the framing there is
only zero. -/
theorem eq_zero_of_fixed {u : Coord (j + 2)} (hu : frameProjection B.1 u = u)
    (hX : T u (Fin.last j) = 0) (h0 : ∀ i : Fin p, alignedRows B L i.castSucc ⬝ᵥ u = 0) : u = 0 :=
  by_contra fun hne ↦ (h.last_pos (r := Fin.last j) (by simp) hne (h.nonpos_of_fixed hu) h0).ne'
    (by rw [hX, zero_mul])

/-- A vector of the span of the framing of value zero on which the time before the last vanishes
is zero. -/
theorem eq_zero_of_fixed_of_apply_self {u : Coord (j + 2)} (hu : frameProjection B.1 u = u)
    (hH : H u u = 0) (hX : T u (Fin.last j) = 0) : u = 0 := by
  have hx : frameProjection (initVectors B) u = 0 := by
    by_contra hx
    rw [h.apply_self, hu, sub_self, map_zero, add_zero] at hH
    exact (h.neg u hx).ne hH
  refine h.eq_zero_of_kills (fun v ↦ ?_) hX
  rw [show u = frameProjection B.1 u from hu.symm, h.frameProjection_eq, hx, zero_add,
    map_smul, _root_.smul_apply, h.ker, smul_zero]

/-- For each list of coefficients there is a vector of the span of the framing at which the time
before the last vanishes and the earlier rows take them where they have a time, and vanish where
not. -/
theorem exists_test_vector (c : Coord (j + 1)) :
    ∃ w, frameProjection B.1 w = w ∧ T w (Fin.last j) = 0 ∧
      (∀ i : Fin p, j + 1 + (i : ℕ) < p + 1 → alignedRows B L i.castSucc ⬝ᵥ w = 0) ∧
      ∀ r : Fin (j + 1), (r : ℕ) < j → j + 1 ≤ (r : ℕ) + (p + 1) →
        timedRow (alignedRows B L) w r = c r := by
  obtain ⟨z, hz, hz0, -, hzT⟩ := h.exists_rise (r := Fin.last j) (by simp)
  obtain ⟨v, -, hv⟩ := exists_framingRows_eq h.linearIndependent_alignedRows
    fun i : Fin (p + 1) ↦
      if hi : p + 1 ≤ j + 1 + (i : ℕ) then c ⟨j + 1 + i - (p + 1), by omega⟩ else 0
  have hw : ∀ i : Fin p, alignedRows B L i.castSucc ⬝ᵥ (frameProjection B.1 v -
      (T (frameProjection B.1 v) (Fin.last j) / T z (Fin.last j)) • z) =
      if hi : p + 1 ≤ j + 1 + (i : ℕ) then c ⟨j + 1 + i - (p + 1), by omega⟩ else 0 := fun i ↦ by
    rw [dotProduct_sub, dotProduct_smul, hz0, smul_zero, sub_zero,
      alignedRows_dotProduct_projection]
    exact congrFun hv i.castSucc
  refine ⟨_, ?_, ?_, fun i hi ↦ by rw [hw, dif_neg (by omega)], fun r hr hr' ↦ ?_⟩
  · rw [map_sub, map_smul, hz, frameProjection_idempotent B.2]
  · rw [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hzT.ne',
      sub_self]
  · rw [timedRow_apply_row (alignedRows B L) _
      (i := Fin.castSucc ⟨r + (p + 1) - (j + 1), by omega⟩)
      (by simp only [Fin.val_castSucc]; omega), hw, dif_pos (by simp only; omega)]
    exact congrArg c (Fin.ext (by simp only; omega))

variable (h0 : ∀ r : Fin (j + 1), (r : ℕ) + (p + 1) < j + 1 → ∀ v, T v r = 0)
include h0

omit h in
/-- Where the time before the last vanishes the pairing of the rows is the combination, for rows
taking its coefficients below that time. -/
theorem dotProduct_test {c : Coord (j + 1)} {w v : Coord (j + 2)}
    (hw : ∀ r : Fin (j + 1), (r : ℕ) < j → j + 1 ≤ (r : ℕ) + (p + 1) →
      timedRow (alignedRows B L) w r = c r) (hv : T v (Fin.last j) = 0) :
    T v ⬝ᵥ timedRow (alignedRows B L) w = T v ⬝ᵥ c :=
  Finset.sum_congr rfl fun r _ ↦ by
    rcases le_or_gt (j + 1) ((r : ℕ) + (p + 1)) with hr | hr
    · rcases (Nat.le_of_lt_succ r.isLt).lt_or_eq with hrj | hrj
      · rw [hw r hrj hr]
      · rw [show r = Fin.last j from Fin.ext hrj, hv, zero_mul, zero_mul]
    · rw [h0 r hr, zero_mul, zero_mul]

/-- A vector on which the time before the last vanishes, with the rows taking the coefficients of
a combination killing it, is zero or outside the cone. -/
theorem pairing_pos {c : Coord (j + 1)} {w : Coord (j + 2)} (hne : w ≠ 0) (hH : H w w ≤ 0)
    (hX : T w (Fin.last j) = 0)
    (hun : ∀ i : Fin p, j + 1 + (i : ℕ) < p + 1 → alignedRows B L i.castSucc ⬝ᵥ w = 0)
    (hw : ∀ r : Fin (j + 1), (r : ℕ) < j → j + 1 ≤ (r : ℕ) + (p + 1) →
      timedRow (alignedRows B L) w r = c r) : 0 < T w ⬝ᵥ c := by
  refine (h.slope w hne hH (fun i hi ↦ ?_) (Or.inl fun r hr ↦ ?_)).trans_eq
    (dotProduct_test h0 hw hX)
  · induction i using Fin.lastCases with
    | last => simp only [Fin.val_last] at hi; omega
    | cast i => exact hun i (by simpa using hi)
  · rw [show r = Fin.last j from Fin.ext (by simp only [Fin.val_last]; omega), hX]

/-- A combination with no coefficient at the timed rows before the last which pairs the last
vector to zero has none at the last row. -/
theorem coefficient_last_eq_zero {c : Coord (j + 1)}
    (hc : ∀ r : Fin (j + 1), (r : ℕ) < j → j + 1 ≤ (r : ℕ) + (p + 1) → c r = 0)
    (he : T (B.1 (Fin.last p)) ⬝ᵥ c = 0) : c (Fin.last j) = 0 := by
  rw [dotProduct, Finset.sum_eq_single (Fin.last j) (fun r _ hne ↦ ?_) (by simp),
    h.rows_last_framing, mul_eq_zero] at he
  · exact he.resolve_left (dotProduct_self_framing_pos B (Fin.last p)).ne'
  · rcases le_or_gt (j + 1) ((r : ℕ) + (p + 1)) with hr | hr
    · rw [hc r (Fin.val_lt_last hne) hr, mul_zero]
    · rw [h0 r hr, zero_mul]

/-- **The timed rows are onto.** -/
theorem exists_timed_eq (w : Coord (j + 1)) :
    ∃ v, ∀ r : Fin (j + 1), j + 1 ≤ (r : ℕ) + (p + 1) → T v r = w r := by
  let w' : Coord (j + 1) := fun r ↦ if j + 1 ≤ (r : ℕ) + (p + 1) then w r else 0
  suffices hmem : w' ∈ LinearMap.range (T : Coord (j + 2) →ₗ[ℝ] Coord (j + 1)) by
    obtain ⟨v, hv⟩ := hmem
    exact ⟨v, fun r hr ↦ (congrFun hv r).trans (if_pos hr)⟩
  by_contra hne
  obtain ⟨f, hf, hfT⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hne inferInstance
  set c : Coord (j + 1) := fun r ↦ f (Pi.single r 1)
  have hfc : ∀ z, f z = z ⬝ᵥ c := fun z ↦ by
    conv_lhs => rw [pi_eq_sum_univ' z]
    simp [dotProduct, c]
  have hTc : ∀ v, T v ⬝ᵥ c = 0 := fun v ↦ by
    have : f (T v) ∈ Submodule.map f (LinearMap.range (T : Coord (j + 2) →ₗ[ℝ] Coord (j + 1))) :=
      ⟨_, ⟨v, rfl⟩, rfl⟩
    rw [hfT, Submodule.mem_bot] at this
    rw [← hfc, this]
  obtain ⟨w₀, hwP, hwX, hun, hwc⟩ := h.exists_test_vector c
  by_cases hw0 : w₀ = 0
  · subst hw0
    have hc : ∀ r : Fin (j + 1), j + 1 ≤ (r : ℕ) + (p + 1) → (r : ℕ) < j → c r = 0 :=
      fun r hr hrj ↦ by rw [← hwc r hrj hr, map_zero, Pi.zero_apply]
    have hlast : c (Fin.last j) = 0 :=
      h.coefficient_last_eq_zero h0 (fun r hrj hr ↦ hc r hr hrj) (hTc _)
    refine hf ((hfc w').trans (Finset.sum_eq_zero fun r _ ↦ ?_))
    by_cases hr : j + 1 ≤ (r : ℕ) + (p + 1)
    · rcases (Nat.le_of_lt_succ r.isLt).lt_or_eq with hrj | hrj
      · rw [hc r hr hrj, mul_zero]
      · rw [show r = Fin.last j from Fin.ext hrj, hlast, mul_zero]
    · rw [show w' r = 0 from if_neg hr, zero_mul]
  · exact (h.pairing_pos h0 hw0 (h.nonpos_of_fixed hwP) hwX hun hwc).ne' (hTc w₀)

omit h0 in
/-- **Rows and form see every direction**: they vanish together only at zero. -/
theorem eq_zero_of_rows {u : Coord (j + 2)} (hT : T u = 0) (hH : H u u = 0) : u = 0 := by
  by_contra hu
  rcases (Nat.le_of_succ_le_succ B.le).lt_or_eq with hp | hp
  · refine (h.slope u hu hH.le (fun i hi ↦ absurd hi (by omega))
      (Or.inl fun r _ ↦ by rw [hT, Pi.zero_apply])).ne' ?_
    rw [hT, zero_dotProduct]
  · exact hu (h.eq_zero_of_fixed_of_apply_self (frameProjection_eq_self B.2 (by omega) u) hH
      (by rw [hT, Pi.zero_apply]))

omit h h0 in
/-- A vector which the form pairs to zero with the kernel of the times is paired to a combination
of them. -/
theorem exists_combination {u : Coord (j + 2)} (hker : ∀ v, T v = 0 → H u v = 0) :
    ∃ c : Coord (j + 1), ∀ v, H u v = T v ⬝ᵥ c := by
  have hle : ⨅ r, LinearMap.ker ((LinearMap.proj r).comp (T : Coord (j + 2) →ₗ[ℝ] Coord (j + 1)))
      ≤ LinearMap.ker ((H u : Coord (j + 2) →L[ℝ] ℝ) : Coord (j + 2) →ₗ[ℝ] ℝ) := fun v hv ↦
    hker v (funext fun r ↦ (Submodule.mem_iInf _).1 hv r)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1
    (mem_span_of_iInf_ker_le_ker hle)
  exact ⟨c, fun v ↦ (congrArg (fun f : Coord (j + 2) →ₗ[ℝ] ℝ ↦ f v) hc).symm.trans
    (by simp [dotProduct, mul_comm])⟩

/-- Where the test vector of a combination is zero, what the form pairs to the combination and
the time before the last kills is zero. -/
theorem eq_zero_of_combination {u : Coord (j + 2)} {c : Coord (j + 1)}
    (hc : ∀ v, H u v = T v ⬝ᵥ c) (hu : T u (Fin.last j) = 0)
    (hwc : ∀ r : Fin (j + 1), (r : ℕ) < j → j + 1 ≤ (r : ℕ) + (p + 1) → c r = 0) : u = 0 := by
  refine h.eq_zero_of_kills (fun v ↦ (hc v).trans ?_) hu
  have hlast : c (Fin.last j) = 0 :=
    h.coefficient_last_eq_zero h0 hwc ((hc _).symm.trans ((h.symm _ _).trans (h.ker u)))
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  rcases le_or_gt (j + 1) ((r : ℕ) + (p + 1)) with hr | hr
  · rcases (Nat.le_of_lt_succ r.isLt).lt_or_eq with hrj | hrj
    · rw [hwc r hrj hr, mul_zero]
    · rw [show r = Fin.last j from Fin.ext hrj, hlast, mul_zero]
  · rw [h0 r hr, zero_mul]

omit h0 in
/-- A line on which the form is not positive has the square of its pairing at most the product of
its values. -/
theorem sq_pairing_le {x y : Coord (j + 2)} (hnp : ∀ s : ℝ, H (s • x + y) (s • x + y) ≤ 0) :
    H x y * H x y ≤ H x x * H y y := by
  have hq : ∀ s : ℝ, 0 ≤ -H x x * (s * s) + -(2 * H x y) * s + -H y y := fun s ↦ by
    have e := hnp s
    simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
      h.symm y x] at e
    linarith
  have := discrim_le_zero hq
  simp only [discrim] at this
  nlinarith

omit h0 in
/-- Where the form is not positive at a vector plus a multiple of an orthogonal positive one it is
not positive at the vector. -/
theorem nonpos_of_add_smul {v z : Coord (j + 2)} {t : ℝ} (hz : 0 ≤ H z z) (hv : H v z = 0)
    (hle : H (v + t • z) (v + t • z) ≤ 0) : H v v ≤ 0 := by
  simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul, hv, h.symm z v,
    mul_zero, add_zero, zero_add] at hle
  nlinarith [mul_nonneg (sq_nonneg t) hz]

omit h h0 in
/-- If a line across a negative part pairs positively at both ends of its nonpositive segment,
the sum of the values is negative. -/
theorem add_sq_mul_neg_of_pairing {a X Y Z b : ℝ} (ha : 0 < a) (hY : Y ≤ 0)
    (hCS : Z * Z ≤ X * Y) (hpair : ∀ t : ℝ, Y + t ^ 2 * a ≤ 0 → 0 < Z + b * t * a) :
    X + b ^ 2 * a < 0 := by
  by_contra! hle
  have hsq : √(-Y / a) ^ 2 * a = -Y := by
    rw [Real.sq_sqrt (div_nonneg (neg_nonneg.2 hY) ha.le), div_mul_cancel₀ _ ha.ne']
  have h₁ := hpair (√(-Y / a)) (by rw [hsq, add_neg_cancel])
  have h₂ := hpair (-√(-Y / a)) (by rw [neg_sq, hsq, add_neg_cancel])
  have hpos : |b * √(-Y / a) * a| < Z := abs_lt.2 ⟨by linarith, by linarith⟩
  have hlt := mul_self_lt_mul_self (abs_nonneg _) hpos
  rw [abs_mul_abs_self, show b * √(-Y / a) * a * (b * √(-Y / a) * a) =
    b ^ 2 * a * (√(-Y / a) ^ 2 * a) by ring, hsq] at hlt
  nlinarith [mul_le_mul_of_nonneg_right (show -X ≤ b ^ 2 * a by linarith) (neg_nonneg.2 hY)]

/-- **The form is negative on the duals of the rows.** -/
theorem neg_of_dual {u : Coord (j + 2)} (hu : T u (Fin.last j) = 0)
    (hker : ∀ v, T v = 0 → H u v = 0) (hu0 : u ≠ 0) : H u u < 0 := by
  obtain ⟨c, hc⟩ := exists_combination hker
  obtain ⟨z, hz, hz0, -, hzT⟩ := h.exists_rise (r := Fin.last j) (by simp)
  obtain ⟨w, hwP, hwX, hun, hwc⟩ := h.exists_test_vector c
  by_contra hle
  rw [not_lt] at hle
  by_cases hw : w = 0
  · subst hw
    exact hu0 (h.eq_zero_of_combination h0 hc hu fun r hrj hr ↦ by
      rw [← hwc r hrj hr, map_zero, Pi.zero_apply])
  set uB := frameProjection B.1 u -
    (T (frameProjection B.1 u) (Fin.last j) / T z (Fin.last j)) • z with huB
  have hBP : frameProjection B.1 uB = uB := by
    rw [huB, map_sub, map_smul, hz, frameProjection_idempotent B.2]
  have hBX : T uB (Fin.last j) = 0 := by
    rw [huB, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      div_mul_cancel₀ _ hzT.ne', sub_self]
  set uK := u - uB with huK
  have hKX : T uK (Fin.last j) = 0 := by rw [huK, map_sub, Pi.sub_apply, hu, hBX, sub_self]
  have hKf : ∀ i : Fin p, alignedRows B L i.castSucc ⬝ᵥ uK = 0 := fun i ↦ by
    rw [huK, huB, dotProduct_sub, dotProduct_sub, dotProduct_smul, hz0, smul_zero, sub_zero,
      alignedRows_dotProduct_projection, sub_self]
  by_cases hK : uK = 0
  · have hu' : u = uB := sub_eq_zero.1 hK
    have hfix : frameProjection B.1 u = u := by rw [hu']; exact hBP
    exact hu0 (h.eq_zero_of_fixed_of_apply_self hfix
      (le_antisymm (h.nonpos_of_fixed hfix) hle) hu)
  set a := H uK uK
  have ha : 0 < a := by
    by_contra hle'
    refine (h.slope uK hK (not_lt.1 hle') (fun i hi ↦ ?_) (Or.inl fun r hr ↦ ?_)).ne' ?_
    · induction i using Fin.lastCases with
      | last => simp only [Fin.val_last] at hi; omega
      | cast i => exact hKf i
    · rw [show r = Fin.last j from Fin.ext (by simp only [Fin.val_last]; omega), hKX]
    · rw [dotProduct_timedRow_of_last _ _ hKf (r := Fin.last j) (by simp), hKX, zero_mul]
  -- the parts orthogonal to the vector across the span
  set α := H uB uK / a
  set β := H w uK / a
  set x := uB - α • uK with hx
  set y := w - β • uK with hy
  have hxK : H x uK = 0 := by
    simp only [hx, map_sub, map_smul, _root_.sub_apply, _root_.smul_apply, smul_eq_mul]
    rw [div_mul_cancel₀ _ ha.ne', sub_self]
  have hyK : H y uK = 0 := by
    simp only [hy, map_sub, map_smul, _root_.sub_apply, _root_.smul_apply, smul_eq_mul]
    rw [div_mul_cancel₀ _ ha.ne', sub_self]
  have hus : u = x + (1 + α) • uK := by
    rw [hx, add_smul, one_smul, huK]
    abel
  have hnp : ∀ s : ℝ, H (s • x + y) (s • x + y) ≤ 0 := fun s ↦ by
    have e₀ : H (s • x + y) uK = 0 := by
      simp [map_add, map_smul, hxK, hyK]
    have e : s • uB + w = (s • x + y) + (s * α + β) • uK := by
      simp only [hx, hy]
      module
    have hle₁ := h.nonpos_of_fixed (u := s • uB + w) (by rw [map_add, map_smul, hBP, hwP])
    exact h.nonpos_of_add_smul ha.le e₀ (e ▸ hle₁)
  have hyy : H y y ≤ 0 := by simpa using hnp 0
  have hval : H u u = H x x + (1 + α) ^ 2 * a := by
    conv_lhs => rw [hus]
    simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul, hxK,
      h.symm uK x]
    ring
  have hCS := h.sq_pairing_le hnp
  have hpair : ∀ t : ℝ, H (y + t • uK) (y + t • uK) ≤ 0 → 0 < H x y + (1 + α) * t * a :=
      fun t ht ↦ by
    have hrows : ∀ i : Fin p,
        alignedRows B L i.castSucc ⬝ᵥ (y + t • uK) = alignedRows B L i.castSucc ⬝ᵥ w := fun i ↦ by
      rw [hy, dotProduct_add, dotProduct_sub, dotProduct_smul, dotProduct_smul, hKf, smul_zero,
        smul_zero, sub_zero, add_zero]
    have hne : y + t • uK ≠ 0 := fun e ↦ hw (h.eq_zero_of_fixed hwP hwX fun i ↦ by
      rw [← hrows, e, dotProduct_zero])
    refine (h.pairing_pos h0 (c := c) hne ht ?_ (fun i hi ↦ (hrows i).trans (hun i hi))
      fun r hr hr' ↦ ?_).trans_eq ?_
    · rw [hy, map_add, map_sub, map_smul, map_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        Pi.smul_apply, hwX, hKX, smul_zero, smul_zero, sub_zero, add_zero]
    · have hi' : ∀ v, timedRow (alignedRows B L) v r =
          alignedRows B L (Fin.castSucc ⟨r + (p + 1) - (j + 1), by omega⟩) ⬝ᵥ v := fun v ↦
        timedRow_apply_row (alignedRows B L) v (by simp only [Fin.val_castSucc]; omega)
      rw [← hwc r hr hr', hi', hi', hrows]
    · rw [← hc, hus]
      simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul, hxK,
        h.symm uK y, hyK]
      ring
  have hself : ∀ t : ℝ, H (y + t • uK) (y + t • uK) = H y y + t ^ 2 * a := fun t ↦ by
    simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
      h.symm uK y, hyK]
    ring
  exact (add_sq_mul_neg_of_pairing ha hyy hCS fun t ht ↦
    hpair t ((hself t).trans_le ht)).not_ge (hval ▸ hle)

omit h0

/-- The completed form is invertible. -/
theorem isUnit_completedForm : IsUnit (completedForm T H) := by
  have hinj : Function.Injective (completedForm T H) :=
    (injective_iff_map_eq_zero _).2 fun u hu ↦ by
      have hv : ∀ v, H u v + T u (Fin.last j) * T v (Fin.last j) = 0 := fun v ↦ by
        rw [← completedForm_dotProduct, hu, zero_dotProduct]
      have hb := hv (B.1 (Fin.last p))
      rw [h.symm u, h.ker, h.rows_last_framing, zero_add, mul_eq_zero] at hb
      have hX := hb.resolve_right (dotProduct_self_framing_pos B (Fin.last p)).ne'
      exact h.eq_zero_of_kills (fun v ↦ by simpa [hX] using hv v) hX
  exact ContinuousLinearMap.isUnit_iff_bijective.2
    ⟨hinj, (LinearMap.injective_iff_surjective
      (f := (completedForm T H : Coord (j + 2) →ₗ[ℝ] Coord (j + 2)))).1 hinj⟩

/-- The dual of a row lies across the axis and pairs to the row. -/
theorem rowDual_spec (r : Fin (j + 1)) :
    T (rowDual B T H r) (Fin.last j) = 0 ∧
      ∀ v, H (rowDual B T H r) v = T v r - rowTilt B T r * T v (Fin.last j) := by
  have e : completedForm T H (rowDual B T H r) = rowAcross B T r :=
    DFunLike.congr_fun (Ring.mul_inverse_cancel _ h.isUnit_completedForm) (rowAcross B T r)
  have hv : ∀ v, H (rowDual B T H r) v + T (rowDual B T H r) (Fin.last j) * T v (Fin.last j) =
      T v r - rowTilt B T r * T v (Fin.last j) := fun v ↦ by
    rw [← completedForm_dotProduct, e, rowAcross_dotProduct]
  have hb := hv (B.1 (Fin.last p))
  rw [h.symm _ (B.1 (Fin.last p)), h.ker, h.rows_last_framing, rowTilt,
    div_mul_cancel₀ _ (dotProduct_self_framing_pos B (Fin.last p)).ne', sub_self, zero_add,
    mul_eq_zero] at hb
  have hX := hb.resolve_right (dotProduct_self_framing_pos B (Fin.last p)).ne'
  exact ⟨hX, fun v ↦ by simpa [hX] using hv v⟩

/-- The depth is minus the form at the dual. -/
theorem rowDepth_eq (r : Fin (j + 1)) :
    rowDepth B T H r = -H (rowDual B T H r) (rowDual B T H r) := by
  rw [rowDepth, rowAcross_dotProduct, (h.rowDual_spec r).2]

include h0

/-- **The square of a row is at most its depth times minus the form.** -/
theorem sq_row_le {u : Coord (j + 2)} (hu : T u (Fin.last j) = 0)
    (hker : ∀ v, T v = 0 → H u v = 0) (r : Fin (j + 1)) :
    T u r ^ 2 ≤ rowDepth B T H r * -H u u := by
  obtain ⟨hz, hzH⟩ := h.rowDual_spec r
  set z := rowDual B T H r
  have hzk : ∀ v, T v = 0 → H z v = 0 := fun v hv ↦ by simp [hzH, hv]
  have hq : ∀ s : ℝ, 0 ≤ -H z z * (s * s) + -(2 * H z u) * s + -H u u := fun s ↦ by
    have hle : H (u + s • z) (u + s • z) ≤ 0 := by
      rcases eq_or_ne (u + s • z) 0 with e | e
      · simp [e]
      · refine (h.neg_of_dual h0 ?_ (fun v hv ↦ ?_) e).le
        · simp [hu, hz]
        · simp [hker v hv, hzk v hv]
    simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
      h.symm u z] at hle
    linarith
  have hd := discrim_le_zero hq
  simp only [discrim] at hd
  rw [h.rowDepth_eq, show T u r = H z u by simp [hzH, hu]]
  nlinarith

/-- The depth is not negative. -/
theorem rowDepth_nonneg (r : Fin (j + 1)) : 0 ≤ rowDepth B T H r := by
  obtain ⟨hz, hzH⟩ := h.rowDual_spec r
  rw [h.rowDepth_eq]
  rcases eq_or_ne (rowDual B T H r) 0 with e | e
  · simp [e]
  · exact neg_nonneg.2 (h.neg_of_dual h0 hz (fun v hv ↦ by simp [hzH, hv]) e).le

end IsAxisShape

/-- The depth is continuous in the data. -/
theorem continuous_rowDepth {P : Type*} [TopologicalSpace P]
    {B : P → FramingSpace (p + 1) (j + 2)} {T : P → Coord (j + 2) →L[ℝ] Coord (j + 1)}
    {H : P → Coord (j + 2) →L[ℝ] Coord (j + 2) →L[ℝ] ℝ}
    (hB : Continuous B) (hT : Continuous T) (hH : Continuous H)
    (hu : ∀ s, IsUnit (completedForm (T s) (H s))) (r : Fin (j + 1)) :
    Continuous fun s ↦ rowDepth (B s) (T s) (H s) r := by
  have hne : ∀ s, (B s).1 (Fin.last p) ⬝ᵥ (B s).1 (Fin.last p) ≠ 0 := fun s ↦
    (dotProduct_self_framing_pos (B s) (Fin.last p)).ne'
  have hBp : Continuous fun s ↦ (B s).1 (Fin.last p) :=
    (continuous_apply _).comp (continuous_subtype_val.comp hB)
  have htilt : Continuous fun s ↦ rowTilt (B s) (T s) r := by
    refine Continuous.div ?_ (hBp.dotProduct hBp) hne
    exact (continuous_apply r).comp (hT.clm_apply hBp)
  have hac : Continuous fun s ↦ rowAcross (B s) (T s) r := by
    unfold rowAcross
    fun_prop
  have hM : Continuous fun s ↦ completedForm (T s) (H s) := by
    unfold completedForm
    refine (ContinuousLinearMap.piEquivL ℝ (Coord (j + 2))
      (fun _ : Fin (j + 2) ↦ ℝ)).continuous.comp' (continuous_pi fun l ↦ ?_)
    have hflip : Continuous fun s ↦ (H s).flip :=
      (ContinuousLinearMap.flipₗᵢ ℝ (Coord (j + 2)) (Coord (j + 2)) ℝ).continuous.comp hH
    fun_prop
  have hinv : Continuous fun s ↦ Ring.inverse (completedForm (T s) (H s)) := by
    refine continuous_iff_continuousAt.2 fun s ↦ ?_
    obtain ⟨w, hw⟩ := hu s
    exact ContinuousAt.comp (g := Ring.inverse) (hw ▸ NormedRing.inverse_continuousAt w)
      hM.continuousAt
  exact (hac.dotProduct (hinv.clm_apply hac)).neg

end CobordismGeneral.Generation

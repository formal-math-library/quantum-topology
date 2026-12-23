import Canon.CobordismGeneral.Generation.Proofs.Data.BirthJets
import Mathlib.Topology.Order.Compact

/-!
# The linear data along the axis of a birth

Where a family has no birth its data along the axis meet the slope condition of a birth only on the
vectors where the time before the last vanishes and on those of the framing where the earlier rows
vanish.  Linear data with this restricted pairing have the shape of an axis: it does not read the
cubic coefficient, the shape of a birth gives it, and it is convex in the earlier rows.

On the cone of such data where the earlier rows following the framing vanish, the time before the
last and the last vector have one sign.  So with these rows scaled by a large factor in place of
the earlier rows, and the time before the last kept, the data have the shape of a birth for a
given cubic coefficient.  The factor is read from a margin on the unit sphere, continuously.

## Main definitions

* `CobordismGeneral.Generation.IsAxisShape B T H L`.
* `CobordismGeneral.Generation.scaledRows B L T C`: the time before the last with scaled rows.
* `CobordismGeneral.Generation.axisMargin`, `scaleFactor`: the margin and the factor.

## Main results

* `IsBirthShape.isAxisShape`: the shape of a birth gives that of an axis.
* `IsAxisShape.last_pos`: the sign of the time before the last.
* `IsAxisShape.isBirthShape_scaled`: scaled rows have the shape of a birth.
* `continuous_scaleFactor`: the factor is continuous in the data.
-/

open Set Matrix

noncomputable section

namespace CobordismGeneral.Generation

variable {n j : ℕ}

/-- The linear data of an axis point of a birth: split along the framing, with the rows pairing
positively on the nonpositive cone where those without a time vanish and, moreover, either the time
before the last vanishes or the vector is in the span of the framing with the earlier rows zero. -/
structure IsAxisShape (B : FramingSpace (j + 1) (n + 1)) (T : Coord (n + 1) →L[ℝ] Coord n)
    (H : Coord (n + 1) →L[ℝ] Coord (n + 1) →L[ℝ] ℝ) (L : Fin (n + 1) → Coord (n + 1)) :
    Prop extends IsBirthSplitting B H L where
  /-- The first `j + 1` labels orient the kernel as the last vector. -/
  orient : ∃ z, frameProjection B.1 z = z ∧
    (∀ i : Fin j, L (labelIndex B i.castSucc) ⬝ᵥ z = 0) ∧
      0 < B.1 (Fin.last j) ⬝ᵥ z ∧ 0 < L (labelIndex B (Fin.last j)) ⬝ᵥ z
  /-- The time before the last takes the square of the length at the last vector. -/
  row_last : ∀ r : Fin n, (r : ℕ) + 1 = n →
    T (B.1 (Fin.last j)) r = B.1 (Fin.last j) ⬝ᵥ B.1 (Fin.last j)
  /-- The rows pair positively on the cone, where the rows without a time vanish and the last
  vanishes or only the last is left. -/
  slope : ∀ u, u ≠ 0 → H u u ≤ 0 →
    (∀ i : Fin (j + 1), n + i < j + 1 → alignedRows B L i ⬝ᵥ u = 0) →
      ((∀ r : Fin n, (r : ℕ) + 1 = n → T u r = 0) ∨
        frameProjection B.1 u = u ∧ ∀ i : Fin j, alignedRows B L i.castSucc ⬝ᵥ u = 0) →
        0 < T u ⬝ᵥ timedRow (alignedRows B L) u

variable {B : FramingSpace (j + 1) (n + 1)} {T T' : Coord (n + 1) →L[ℝ] Coord n}
  {H : Coord (n + 1) →L[ℝ] Coord (n + 1) →L[ℝ] ℝ} {L : Fin (n + 1) → Coord (n + 1)} {d : ℝ}

/-- Data split along the framing have the shape of an axis when the rows weighed by a positive
cubic coefficient pair positively on the vectors asked. -/
theorem IsBirthSplitting.isAxisShape (h : IsBirthSplitting B H L) (hd : 0 < d)
    (horient : ∃ z, frameProjection B.1 z = z ∧
      (∀ i : Fin j, L (labelIndex B i.castSucc) ⬝ᵥ z = 0) ∧
        0 < B.1 (Fin.last j) ⬝ᵥ z ∧ 0 < L (labelIndex B (Fin.last j)) ⬝ᵥ z)
    (hlast : ∀ r : Fin n, (r : ℕ) + 1 = n →
      T (B.1 (Fin.last j)) r = B.1 (Fin.last j) ⬝ᵥ B.1 (Fin.last j))
    (hslope : ∀ u, u ≠ 0 → H u u ≤ 0 →
      (∀ i : Fin (j + 1), n + i < j + 1 → cubicRows B L d i ⬝ᵥ u = 0) →
        ((∀ r : Fin n, (r : ℕ) + 1 = n → T u r = 0) ∨
          frameProjection B.1 u = u ∧ ∀ i : Fin j, alignedRows B L i.castSucc ⬝ᵥ u = 0) →
          0 < T u ⬝ᵥ timedRow (cubicRows B L d) u) : IsAxisShape B T H L where
  toIsBirthSplitting := h
  orient := horient
  row_last := hlast
  slope u hu hH ht hor := by
    have hc : ∀ i : Fin j, cubicRows B L d i.castSucc = alignedRows B L i.castSucc := fun i ↦ by
      simp [cubicRows]
    have hl : cubicRows B L d (Fin.last j) =
        (d * (B.1 (Fin.last j) ⬝ᵥ B.1 (Fin.last j))) • alignedRows B L (Fin.last j) := by
      simp [cubicRows]
    have hk : 0 < d * (B.1 (Fin.last j) ⬝ᵥ B.1 (Fin.last j)) :=
      mul_pos hd (dotProduct_self_framing_pos B (Fin.last j))
    have hs := hslope u hu hH (fun i hi ↦ by
      induction i using Fin.lastCases with
      | last => rw [hl, smul_dotProduct, ht _ hi, smul_zero]
      | cast i => rw [hc]; exact ht _ hi) hor
    rcases hor with h0 | ⟨-, h0⟩
    · refine hs.trans_eq (Finset.sum_congr rfl fun r _ ↦ ?_)
      simp only [timedRow_apply]
      split_ifs with hr
      · by_cases hrn : (r : ℕ) + 1 = n
        · rw [h0 r hrn, zero_mul, zero_mul]
        · rw [show (⟨r + (j + 1) - n, by omega⟩ : Fin (j + 1)) =
            Fin.castSucc ⟨r + (j + 1) - n, by omega⟩ from rfl, hc]
      · rfl
    · refine pos_of_mul_pos_right (hs.trans_eq ?_) hk.le
      set K := d * (B.1 (Fin.last j) ⬝ᵥ B.1 (Fin.last j))
      change (∑ r, T u r * timedRow (cubicRows B L d) u r) =
        K * ∑ r, T u r * timedRow (alignedRows B L) u r
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [timedRow_apply]
      split_ifs with hr
      · generalize (⟨r + (j + 1) - n, _⟩ : Fin (j + 1)) = i
        induction i using Fin.lastCases with
        | last => rw [hl, smul_dotProduct, smul_eq_mul]; ring
        | cast i => rw [hc, h0]; simp
      · simp

/-- **The shape of a birth gives that of an axis.** -/
theorem IsBirthShape.isAxisShape (h : IsBirthShape B T H L d) : IsAxisShape B T H L :=
  h.toIsBirthSplitting.isAxisShape h.cubic_pos h.orient h.row_last
    fun u hu hH ht _ ↦ h.slope u hu hH ht

/-- The pairing of rows is that of the time before the last when the earlier rows vanish. -/
theorem dotProduct_timedRow_of_last (R : Fin (j + 1) → Coord (n + 1)) (S : Coord n)
    {u : Coord (n + 1)} (h0 : ∀ i : Fin j, R i.castSucc ⬝ᵥ u = 0) {r : Fin n}
    (hr : (r : ℕ) + 1 = n) : S ⬝ᵥ timedRow R u = S r * (R (Fin.last j) ⬝ᵥ u) := by
  refine (Finset.sum_eq_single r (fun r' _ hne ↦ ?_) (by simp)).trans ?_
  · rw [timedRow_apply]
    split_ifs with h
    · have : ((r' : ℕ) : ℕ) ≠ (r : ℕ) := fun e ↦ hne (Fin.ext e)
      rw [show (⟨r' + (j + 1) - n, by omega⟩ : Fin (j + 1)) =
        Fin.castSucc ⟨r' + (j + 1) - n, by omega⟩ from rfl, h0, mul_zero]
    · rw [mul_zero]
  · rw [timedRow_apply_last R u hr]

namespace IsAxisShape

/-- The shape is convex in the rows. -/
theorem convex_rows (h : IsAxisShape B T H L) (h' : IsAxisShape B T' H L)
    (hlast : ∀ u, ∀ r : Fin n, (r : ℕ) + 1 = n → T' u r = T u r) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : IsAxisShape B ((1 - t) • T + t • T') H L where
  toIsBirthSplitting := h.toIsBirthSplitting
  orient := h.orient
  row_last r hr := by
    simp only [_root_.add_apply, _root_.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      h.row_last r hr, h'.row_last r hr, ← add_mul, sub_add_cancel, one_mul]
  slope u hu hH hu₀ hor := by
    have he : ∀ r : Fin n, (r : ℕ) + 1 = n → ((1 - t) • T + t • T') u r = T u r := fun r hr ↦ by
      simp only [_root_.add_apply, _root_.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        hlast u r hr, ← add_mul, sub_add_cancel, one_mul]
    have hor₁ := hor.imp_left fun h0 r hr ↦ (he r hr).symm.trans (h0 r hr)
    have hor₂ := hor₁.imp_left fun h0 r hr ↦ (hlast u r hr).trans (h0 r hr)
    simp only [_root_.add_apply, _root_.smul_apply, add_dotProduct, smul_dotProduct, smul_eq_mul]
    exact convex_Ioi (0 : ℝ) (h.slope u hu hH hu₀ hor₁) (h'.slope u hu hH hu₀ hor₂)
      (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)

/-- Along the kernel of the earlier labels the time before the last rises as the last vector. -/
theorem exists_rise (h : IsAxisShape B T H L) {r : Fin n} (hr : (r : ℕ) + 1 = n) :
    ∃ z, frameProjection B.1 z = z ∧ (∀ i : Fin j, alignedRows B L i.castSucc ⬝ᵥ z = 0) ∧
      0 < B.1 (Fin.last j) ⬝ᵥ z ∧ 0 < T z r := by
  obtain ⟨z, hz, hzero, hpos, -⟩ := h.orient
  have h0 : ∀ i : Fin j, alignedRows B L i.castSucc ⬝ᵥ z = 0 := fun i ↦ by
    rw [alignedRows_castSucc, dotProduct_frameProjection, hz, hzero]
  have hne : z ≠ 0 := fun e ↦ by simp [e] at hpos
  have hH : H z z ≤ 0 := by
    rw [h.apply_self, hz, sub_self, map_zero, add_zero]
    rcases eq_or_ne (frameProjection (initVectors B) z) 0 with e | e
    · simp [e]
    · exact (h.neg z e).le
  have hp := h.slope z hne hH (fun i hi ↦ by
    induction i using Fin.lastCases with
    | last => simp only [Fin.val_last] at hi; omega
    | cast i => exact h0 i) (Or.inr ⟨hz, h0⟩)
  rw [dotProduct_timedRow_of_last _ _ h0 hr, alignedRows_last] at hp
  exact ⟨z, hz, h0, hpos, pos_of_mul_pos_left hp hpos.le⟩

/-- A positive multiple of the form keeps the shape. -/
theorem smul_form (h : IsAxisShape B T H L) {r : ℝ} (hr : 0 < r) :
    IsAxisShape B T (r • H) L where
  toIsBirthSplitting := h.toIsBirthSplitting.smul_form hr
  orient := h.orient
  row_last := h.row_last
  slope u hu hH := h.slope u hu (by
    simp only [_root_.smul_apply, smul_eq_mul] at hH
    exact nonpos_of_mul_nonpos_right hH hr)

/-- **The sign of the time before the last**: on the cone, where the earlier rows following the
framing vanish, it is that of the product with the last vector. -/
theorem last_pos (h : IsAxisShape B T H L) {r : Fin n} (hr : (r : ℕ) + 1 = n) {u : Coord (n + 1)}
    (hu : u ≠ 0) (hH : H u u ≤ 0) (h0 : ∀ i : Fin j, alignedRows B L i.castSucc ⬝ᵥ u = 0) :
    0 < T u r * (B.1 (Fin.last j) ⬝ᵥ u) := by
  obtain ⟨z, hz, hz0, hzb, hzT⟩ := h.exists_rise hr
  set κ := (B.1 (Fin.last j) ⬝ᵥ u) / (B.1 (Fin.last j) ⬝ᵥ z)
  set y := u - frameProjection B.1 u with hy
  have hyP : frameProjection B.1 y = 0 := by
    rw [hy, map_sub, frameProjection_idempotent B.2, sub_self]
  have hf : ∀ i w, alignedRows B L i ⬝ᵥ frameProjection B.1 w = alignedRows B L i ⬝ᵥ w :=
      fun i w ↦ by
    rw [← dotProduct_frameProjection]
    induction i using Fin.lastCases with
    | last => rw [alignedRows_last, frameProjection_framing B.2]
    | cast i => rw [alignedRows_castSucc, frameProjection_idempotent B.2]
  have hya : ∀ i, alignedRows B L i ⬝ᵥ y = 0 := fun i ↦ by rw [← hf, hyP, dotProduct_zero]
  have hPu : frameProjection B.1 u = κ • z := by
    have hF : framingRows B.1 (frameProjection B.1 u - κ • z) = 0 :=
      h.framingRows_eq_zero fun i ↦ by
        rw [dotProduct_sub, hf, dotProduct_smul, smul_eq_mul]
        induction i using Fin.lastCases with
        | last => rw [alignedRows_last, div_mul_cancel₀ _ hzb.ne', sub_self]
        | cast i => rw [h0, hz0, mul_zero, sub_zero]
    have e := (frameProjection_eq_zero_iff B.2).2 hF
    rwa [map_sub, map_smul, hz, frameProjection_idempotent B.2, sub_eq_zero] at e
  have hue : u = κ • z + y := by rw [← hPu, hy, add_sub_cancel]
  set x := frameProjection (initVectors B) z
  have hxz : ∀ a : ℝ, H (a • z + y) (a • z + y) = a ^ 2 * H x x + H y y := fun a ↦ by
    have hyi : frameProjection (initVectors B) y = 0 := by
      rw [hy, h.frameProjection_eq, map_sub, map_add, map_smul, h.frameProjection_init_last,
        smul_zero, add_zero, frameProjection_idempotent (linearIndependent_initVectors B), sub_self]
    rw [h.apply_self]
    simp only [map_add, map_smul, hyi, hyP, hz, add_zero, add_sub_cancel_left, _root_.smul_apply,
      smul_eq_mul]
    ring
  have hx : H x x ≤ 0 := by
    rcases eq_or_ne x 0 with e | e
    · simp [e]
    · exact (h.neg z e).le
  rw [hue, hxz] at hH
  have hby : B.1 (Fin.last j) ⬝ᵥ y = 0 := by simpa using hya (Fin.last j)
  -- otherwise the cone has a vector where the earlier rows and the time before the last vanish
  by_contra hle
  set κ₁ := -(T y r) / T z r
  have hTy : T y r = -(κ₁ * T z r) := by rw [div_mul_cancel₀ _ hzT.ne', neg_neg]
  rw [hue] at hle
  simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, dotProduct_add, dotProduct_smul,
    smul_eq_mul, hby, add_zero, hTy, not_lt] at hle
  have hκ : κ ^ 2 ≤ κ * κ₁ := by nlinarith [mul_pos hzT hzb]
  have hne : κ₁ • z + y ≠ 0 := fun e ↦ by
    have hy0 : y = 0 := by
      have e' := congrArg (fun w ↦ w - frameProjection B.1 w) e
      simpa [hz, hyP] using e'
    have h₁ : κ₁ = 0 := by simp [κ₁, hy0]
    rw [h₁, mul_zero] at hκ
    exact hu (by
      rw [hue, hy0, sq_eq_zero_iff.1 (le_antisymm hκ (sq_nonneg κ)), zero_smul, add_zero])
  have hH₁ : H (κ₁ • z + y) (κ₁ • z + y) ≤ 0 := by
    rw [hxz]
    nlinarith [sq_nonneg (κ - κ₁)]
  have h₁ : ∀ i : Fin j, alignedRows B L i.castSucc ⬝ᵥ (κ₁ • z + y) = 0 := fun i ↦ by
    rw [dotProduct_add, dotProduct_smul, hz0, smul_zero, hya, add_zero]
  have hT₁ : T (κ₁ • z + y) r = 0 := by
    rw [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hTy, add_neg_cancel]
  refine (h.slope _ hne hH₁ (fun i hi ↦ ?_) (Or.inl fun r' hr' ↦ ?_)).ne' ?_
  · induction i using Fin.lastCases with
    | last => simp only [Fin.val_last] at hi; omega
    | cast i => exact h₁ i
  · rw [show r' = r from Fin.ext (by omega), hT₁]
  · rw [dotProduct_timedRow_of_last _ _ h₁ hr, hT₁, zero_mul]

end IsAxisShape

/-- The time before the last of given rows, with the earlier rows at a multiple of those following
the framing. -/
def scaledRows (B : FramingSpace (j + 1) (n + 1)) (L : Fin (n + 1) → Coord (n + 1))
    (T : Coord (n + 1) →L[ℝ] Coord n) (C : ℝ) : Coord (n + 1) →L[ℝ] Coord n :=
  ContinuousLinearMap.pi fun r ↦ (ContinuousLinearMap.proj r).comp
    (if (r : ℕ) + 1 = n then T else C • timedRow (alignedRows B L))

/-- A scaled row. -/
theorem scaledRows_apply (B : FramingSpace (j + 1) (n + 1)) (L : Fin (n + 1) → Coord (n + 1))
    (T : Coord (n + 1) →L[ℝ] Coord n) (C : ℝ) (u : Coord (n + 1)) (r : Fin n) :
    scaledRows B L T C u r =
      if (r : ℕ) + 1 = n then T u r else C * timedRow (alignedRows B L) u r := by
  simp only [scaledRows, ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply]
  split_ifs <;> simp

/-- The squares of the products with the earlier rows following the framing. -/
def earlierSquares (B : FramingSpace (j + 1) (n + 1)) (L : Fin (n + 1) → Coord (n + 1))
    (u : Coord (n + 1)) : ℝ :=
  ∑ i : Fin j, (alignedRows B L i.castSucc ⬝ᵥ u) ^ 2

/-- The time before the last times the product with the last vector. -/
def lastProduct (B : FramingSpace (j + 1) (n + 1)) (T : Coord (n + 1) →L[ℝ] Coord n)
    (u : Coord (n + 1)) : ℝ :=
  birthAxis T u * (B.1 (Fin.last j) ⬝ᵥ u)

/-- The margin: on the unit sphere the form, the squares of the earlier rows or the product of the
time before the last reaches it. -/
def axisMargin (B : FramingSpace (j + 1) (n + 1)) (T : Coord (n + 1) →L[ℝ] Coord n)
    (H : Coord (n + 1) →L[ℝ] Coord (n + 1) →L[ℝ] ℝ) (L : Fin (n + 1) → Coord (n + 1)) : ℝ :=
  sInf ((fun u ↦ max (H u u) (max (earlierSquares B L u) (lastProduct B T u))) ''
    Metric.sphere 0 1)

/-- The factor of the earlier rows for a cubic coefficient. -/
def scaleFactor (B : FramingSpace (j + 1) (n + 1)) (T : Coord (n + 1) →L[ℝ] Coord n)
    (H : Coord (n + 1) →L[ℝ] Coord (n + 1) →L[ℝ] ℝ) (L : Fin (n + 1) → Coord (n + 1)) (d : ℝ) :
    ℝ :=
  1 + |d * (B.1 (Fin.last j) ⬝ᵥ B.1 (Fin.last j))| *
    sSup ((fun u ↦ |lastProduct B T u|) '' Metric.sphere 0 1) / axisMargin B T H L

/-- The product of the time before the last is continuous. -/
theorem continuous_lastProduct (B : FramingSpace (j + 1) (n + 1))
    (T : Coord (n + 1) →L[ℝ] Coord n) : Continuous (lastProduct B T) := by
  unfold lastProduct
  fun_prop

namespace IsAxisShape

variable (h : IsAxisShape B T H L) (hn : 0 < n)
include h hn

/-- The margin is positive and bounds the three on each vector. -/
theorem axisMargin_pos_and_le : 0 < axisMargin B T H L ∧ ∀ u, axisMargin B T H L * ‖u‖ ^ 2 ≤
    max (H u u) (max (earlierSquares B L u) (lastProduct B T u)) := by
  set f := fun u ↦ max (H u u) (max (earlierSquares B L u) (lastProduct B T u)) with hf
  have hfc : Continuous f := by
    have := continuous_lastProduct B T
    simp only [hf, earlierSquares]
    fun_prop
  have hne : (Metric.sphere (0 : Coord (n + 1)) 1).Nonempty :=
    NormedSpace.sphere_nonempty.2 zero_le_one
  have hK := (isCompact_sphere (0 : Coord (n + 1)) 1).image hfc
  refine ⟨?_, fun u ↦ ?_⟩
  · obtain ⟨u, hu, he⟩ := hK.sInf_mem (hne.image _)
    refine lt_of_lt_of_eq ?_ he
    by_contra hle
    simp only [hf, not_lt, max_le_iff] at hle
    have h0 : ∀ i : Fin j, alignedRows B L i.castSucc ⬝ᵥ u = 0 := fun i ↦
      sq_eq_zero_iff.1 ((Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _).1
        (le_antisymm hle.2.1 (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)) i (Finset.mem_univ i))
    have hr : ((⟨n - 1, by omega⟩ : Fin n) : ℕ) + 1 = n := by simp only; omega
    have := h.last_pos hr (fun e ↦ by simp [e] at hu) hle.1 h0
    rw [← birthAxis_apply T u hr] at this
    exact this.not_ge hle.2.2
  · rcases eq_or_ne u 0 with rfl | hu
    · simp [earlierSquares, lastProduct]
    · have hu' : ‖u‖⁻¹ • u ∈ Metric.sphere (0 : Coord (n + 1)) 1 := by
        simp [norm_smul, norm_ne_zero_iff.2 hu]
      have hle : axisMargin B T H L ≤ f (‖u‖⁻¹ • u) := csInf_le hK.bddBelow ⟨_, hu', rfl⟩
      have e : f (‖u‖⁻¹ • u) = (‖u‖⁻¹) ^ 2 * f u := by
        simp only [hf, earlierSquares, lastProduct, map_smul, _root_.smul_apply, smul_eq_mul,
          dotProduct_smul, mul_max_of_nonneg _ _ (sq_nonneg (‖u‖⁻¹)), Finset.mul_sum, mul_pow]
        ring_nf
      rw [e] at hle
      calc axisMargin B T H L * ‖u‖ ^ 2 ≤ (‖u‖⁻¹) ^ 2 * f u * ‖u‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hle (sq_nonneg _)
        _ = f u := by field_simp

/-- The factor is at least one. -/
theorem one_le_scaleFactor (d : ℝ) : 1 ≤ scaleFactor B T H L d :=
  le_add_of_nonneg_right (div_nonneg (mul_nonneg (abs_nonneg _) (Real.sSup_nonneg (by
    rintro _ ⟨u, -, rfl⟩
    exact abs_nonneg _))) (h.axisMargin_pos_and_le hn).1.le)

/-- **Scaled rows have the shape of a birth.** -/
theorem isBirthShape_scaled (hd : 0 < d) :
    IsBirthShape B (scaledRows B L T (scaleFactor B T H L d)) H L d where
  toIsBirthSplitting := h.toIsBirthSplitting
  cubic_pos := hd
  orient := h.orient
  row_last r hr := by rw [scaledRows_apply, if_pos hr, h.row_last r hr]
  slope u hu hH ht := by
    set b := B.1 (Fin.last j) with hb
    set C := scaleFactor B T H L d with hC
    set m := axisMargin B T H L
    set N := sSup ((fun u ↦ |lastProduct B T u|) '' Metric.sphere 0 1) with hN
    obtain ⟨hm, hle⟩ := h.axisMargin_pos_and_le hn
    have hK : 0 < d * (b ⬝ᵥ b) := mul_pos hd (dotProduct_self_framing_pos B (Fin.last j))
    have hval : scaledRows B L T C u ⬝ᵥ timedRow (cubicRows B L d) u =
        C * earlierSquares B L u + d * (b ⬝ᵥ b) * lastProduct B T u := by
      rw [dotProduct_timedRow hn _ _ u ht, Fin.sum_univ_castSucc, earlierSquares, Finset.mul_sum,
        ← birthAxis_eq_rowDir]
      have hr : ((⟨n - 1, by omega⟩ : Fin n) : ℕ) + 1 = n := by simp only; omega
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_) ?_
      · have hc : cubicRows B L d i.castSucc = alignedRows B L i.castSucc := by simp [cubicRows]
        by_cases hi : j + 1 ≤ n + i
        · have e : (rowDir i.castSucc : Fin (n + 1)) =
              (⟨n + i - (j + 1), by omega⟩ : Fin n).castSucc :=
            Fin.ext (by simp [val_rowDir])
          rw [hc, e, CobordismGeneral.Shear.lowerTimes_castSucc, scaledRows_apply,
            if_neg (by simp only; omega), timedRow_apply_row _ u (i := i.castSucc)
              (by simp only [Fin.val_castSucc]; omega)]
          ring
        · have e := ht i.castSucc (by simpa using not_le.1 hi)
          rw [hc] at e ⊢
          rw [e]
          ring
      · rw [birthAxis_apply _ _ hr, scaledRows_apply, if_pos hr, ← birthAxis_apply T u hr,
          lastProduct, cubicRows, Fin.snoc_last, smul_dotProduct, smul_eq_mul, ← hb]
        ring
    rw [hval]
    have hsq : 0 ≤ earlierSquares B L u := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have hC1 : 1 ≤ C := h.one_le_scaleFactor hn d
    have hu2 : 0 < ‖u‖ ^ 2 := pow_pos (norm_pos_iff.2 hu) 2
    have hNu : |lastProduct B T u| ≤ N * ‖u‖ ^ 2 := by
      have hu' : ‖u‖⁻¹ • u ∈ Metric.sphere (0 : Coord (n + 1)) 1 := by
        simp [norm_smul, norm_ne_zero_iff.2 hu]
      have hle' : |lastProduct B T (‖u‖⁻¹ • u)| ≤ N := le_csSup
        ((isCompact_sphere _ _).image (continuous_lastProduct B T).abs).bddAbove ⟨_, hu', rfl⟩
      have e : lastProduct B T u = ‖u‖ ^ 2 * lastProduct B T (‖u‖⁻¹ • u) := by
        simp only [lastProduct, map_smul, smul_eq_mul, dotProduct_smul]
        field_simp
      rw [e, abs_mul, abs_of_pos hu2, mul_comm N]
      exact mul_le_mul_of_nonneg_left hle' hu2.le
    rcases le_max_iff.1 (hle u) with hl | hl
    · linarith [mul_pos hm hu2]
    rcases lt_or_ge 0 (lastProduct B T u) with hp | hp
    · nlinarith [mul_pos hK hp]
    have hge : m * ‖u‖ ^ 2 ≤ earlierSquares B L u :=
      (le_max_iff.1 hl).resolve_right fun e ↦ by linarith [mul_pos hm hu2]
    have hCm : C * m = m + d * (b ⬝ᵥ b) * N := by
      rw [hC, scaleFactor, abs_of_pos hK, ← hN, add_mul, one_mul, div_mul_cancel₀ _ hm.ne']
    nlinarith [mul_le_mul_of_nonneg_left hge (zero_le_one.trans hC1),
      mul_le_mul_of_nonneg_left (abs_le.1 hNu).1 hK.le, mul_pos hm hu2]

end IsAxisShape

/-- The factor is continuous in the data. -/
theorem continuous_scaleFactor {Z : Type*} [TopologicalSpace Z]
    {B : Z → FramingSpace (j + 1) (n + 1)} {T : Z → Coord (n + 1) →L[ℝ] Coord n}
    {H : Z → Coord (n + 1) →L[ℝ] Coord (n + 1) →L[ℝ] ℝ} {L : Z → Fin (n + 1) → Coord (n + 1)}
    {d : Z → ℝ} (hn : 0 < n) (hB : Continuous B) (hT : Continuous T) (hH : Continuous H)
    (hA : Continuous fun z ↦ alignedRows (B z) (L z)) (hd : Continuous d)
    (h : ∀ z, IsAxisShape (B z) (T z) (H z) (L z)) :
    Continuous fun z ↦ scaleFactor (B z) (T z) (H z) (L z) (d z) := by
  have hb : Continuous fun z ↦ (B z).1 (Fin.last j) :=
    (continuous_apply _).comp (continuous_subtype_val.comp hB)
  have hπ : Continuous fun q : Z × Coord (n + 1) ↦ birthAxis (T q.1) q.2 := by
    unfold birthAxis
    fun_prop
  have hp : Continuous fun q : Z × Coord (n + 1) ↦ lastProduct (B q.1) (T q.1) q.2 :=
    hπ.mul ((hb.comp continuous_fst).dotProduct continuous_snd)
  have hs : Continuous fun q : Z × Coord (n + 1) ↦ earlierSquares (B q.1) (L q.1) q.2 := by
    unfold earlierSquares
    exact continuous_finsetSum _ fun i _ ↦
      ((((continuous_apply _).comp hA).comp continuous_fst).dotProduct continuous_snd).pow 2
  refine continuous_const.add (Continuous.div ((hd.mul (hb.dotProduct hb)).abs.mul ?_) ?_
    fun z ↦ ((h z).axisMargin_pos_and_le hn).1.ne')
  · exact (isCompact_sphere _ _).continuous_sSup (f := fun z u ↦ |lastProduct (B z) (T z) u|) hp.abs
  · exact (isCompact_sphere _ _).continuous_sInf
      (f := fun z u ↦
        max (H z u u) (max (earlierSquares (B z) (L z) u) (lastProduct (B z) (T z) u)))
      ((((hH.comp continuous_fst).clm_apply continuous_snd).clm_apply continuous_snd).max
        (hs.max hp))

end CobordismGeneral.Generation

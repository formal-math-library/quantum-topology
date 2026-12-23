import Canon.CobordismGeneral.Generation.Proofs.Models.Framing
import Mathlib.Analysis.Convex.Basic

/-!
# The linear data of a Morse point with a slope

At a Morse point of index `k` with framing `B`, the Hessian `H` splits along the span of `B`, is
negative on it and positive orthogonally to it, and the rows `T` of the timed directions pair
positively with those of `B` on the nonpositive cone of `H`; the other rows are zero.  Then the
timed rows map the span onto their values, the form is definite on their kernel, and at a vector
which the form makes orthogonal to the kernel it is at most its value on the span with the same
rows.  The conditions are convex in the rows, and at the rows of `B` convex in the form.

## Main definitions

* `CobordismGeneral.Generation.morseStart n k`: the first timed direction; `morseRow`.
* `CobordismGeneral.Generation.IsMorseShape B T H`.

## Main results

* `IsMorseShape.kernel_definite`, `IsMorseShape.onto`, `IsMorseShape.le_span_value`.
* `IsMorseShape.convex_rows`, `IsMorseShape.convex_form`, `isMorseShape_standard`.
-/

open Set Matrix

noncomputable section

namespace CobordismGeneral.Generation

variable {n k : ℕ}

/-- The first direction with a row at a Morse step: none is timed at the top index. -/
def morseStart (n k : ℕ) : ℕ := if k ≤ n then n - k else n

/-- The standard rows at a Morse step. -/
def morseRow (B : FramingSpace k (n + 1)) : Coord (n + 1) →L[ℝ] Coord n :=
  if k ≤ n then timedRow B.1 else 0

/-- The sign of the form on the kernel of the timed rows. -/
def kernelSign (n k : ℕ) : ℝ := if k ≤ n then 1 else -1

/-- An independent list is at most as long as the dimension. -/
theorem FramingSpace.le (B : FramingSpace k n) : k ≤ n := by
  simpa using B.2.fintype_card_le_finrank

/-- The linear data of a Morse point of index `k` with rows in the slope condition. -/
structure IsMorseShape (B : FramingSpace k (n + 1)) (T : Coord (n + 1) →L[ℝ] Coord n)
    (H : Coord (n + 1) →L[ℝ] Coord (n + 1) →L[ℝ] ℝ) : Prop where
  /-- The form splits along the span. -/
  orth : ∀ u w, H (frameProjection B.1 u) (w - frameProjection B.1 w) = 0 ∧
    H (w - frameProjection B.1 w) (frameProjection B.1 u) = 0
  /-- It is negative on the span. -/
  neg : ∀ u, frameProjection B.1 u ≠ 0 → H (frameProjection B.1 u) (frameProjection B.1 u) < 0
  /-- It is positive orthogonally to the span. -/
  pos : ∀ u, frameProjection B.1 u = 0 → u ≠ 0 → 0 < H u u
  /-- The timed rows pair positively with those of the framing on the nonpositive cone. -/
  slope : k ≤ n → ∀ u, u ≠ 0 → H u u ≤ 0 → 0 < T u ⬝ᵥ timedRow B.1 u
  /-- The other rows are zero. -/
  untimed : ∀ u (j : Fin n), (j : ℕ) < morseStart n k → T u j = 0

namespace IsMorseShape

variable {B : FramingSpace k (n + 1)} {T T' : Coord (n + 1) →L[ℝ] Coord n}
  {H H' : Coord (n + 1) →L[ℝ] Coord (n + 1) →L[ℝ] ℝ}

/-- The form is negative on the span. -/
theorem neg_of_mem (h : IsMorseShape B T H) {a : Coord (n + 1)} (ha : frameProjection B.1 a = a)
    (h0 : a ≠ 0) : H a a < 0 := by
  simpa [ha] using h.neg a (by rwa [ha])

/-- A vector whose timed rows vanish pairs to zero with the rows of the framing. -/
theorem pairing_eq_zero (h : IsMorseShape B T H) {u : Coord (n + 1)}
    (hu : ∀ j : Fin n, morseStart n k ≤ j → T u j = 0) : T u ⬝ᵥ timedRow B.1 u = 0 :=
  Finset.sum_eq_zero fun j _ ↦ by
    rcases lt_or_ge (j : ℕ) (morseStart n k) with hj | hj
    · simp [h.untimed u j hj]
    · simp [hu j hj]

/-- The form is definite on the kernel of the timed rows. -/
theorem kernel_definite (h : IsMorseShape B T H) {u : Coord (n + 1)}
    (hu : ∀ j : Fin n, morseStart n k ≤ j → T u j = 0) (h0 : u ≠ 0) :
    0 < kernelSign n k * H u u := by
  by_cases hk : k ≤ n
  · rw [kernelSign, if_pos hk, one_mul]
    exact not_le.1 fun hH ↦ (h.slope hk u h0 hH).ne' (h.pairing_eq_zero hu)
  · have hP : frameProjection B.1 u = u := frameProjection_eq_self B.2 (by have := B.le; omega) u
    rw [kernelSign, if_neg hk, neg_one_mul, neg_pos]
    exact h.neg_of_mem hP h0

/-- The symmetric form has no kernel. -/
theorem nondegenerate (h : IsMorseShape B T H) {u : Coord (n + 1)}
    (hu : ∀ v, H u v + H v u = 0) : u = 0 := by
  have h₁ := hu (frameProjection B.1 u)
  have h₂ := hu (u - frameProjection B.1 u)
  set a := frameProjection B.1 u with ha
  set b := u - frameProjection B.1 u with hb
  have hab : u = a + b := (add_sub_cancel a u).symm
  have hor := h.orth u u
  rw [← ha, ← hb] at hor
  rw [hab] at h₁ h₂
  simp only [map_add, _root_.add_apply, hor.1, hor.2] at h₁ h₂
  have haa : a = 0 := by
    by_contra h0
    exact (h.neg u (ha ▸ h0)).ne (by linarith [show H a a = 0 by linarith])
  have hbb : b = 0 := by
    by_contra h0
    refine (h.pos b ?_ h0).ne' (by linarith [show H b b = 0 by linarith])
    rw [hb, map_sub, frameProjection_idempotent B.2, sub_self]
  rw [hab, haa, hbb, add_zero]

/-- The timed rows take all values on the span. -/
theorem onto (h : IsMorseShape B T H) (w : Fin n → ℝ) :
    ∃ a, frameProjection B.1 a = a ∧ ∀ j : Fin n, morseStart n k ≤ j → T a j = w j := by
  by_cases hk : k ≤ n
  · let idx : Fin k → Fin n := fun i ↦ ⟨n - k + i, by omega⟩
    let f : LinearMap.range (frameProjection B.1) →ₗ[ℝ] (Fin k → ℝ) :=
      LinearMap.pi fun i ↦
        ((LinearMap.proj (idx i)).comp T.toLinearMap).comp (Submodule.subtype _)
    have hinj : Function.Injective f := (injective_iff_map_eq_zero f).2 fun a ha ↦ by
      obtain ⟨u, hu⟩ := a.2
      by_contra h0
      have ha0 : (a : Coord (n + 1)) ≠ 0 := fun e ↦ h0 (Subtype.ext e)
      have hPa : frameProjection B.1 a.1 = a.1 := by
        rw [← hu]
        exact frameProjection_idempotent B.2 u
      refine (h.slope hk _ ha0 (h.neg_of_mem hPa ha0).le).ne' (h.pairing_eq_zero fun j hj ↦ ?_)
      rw [morseStart, if_pos hk] at hj
      have e : idx ⟨j - (n - k), by omega⟩ = j := Fin.ext (by simp only [idx]; omega)
      rw [← e]
      exact congrFun ha _
    obtain ⟨⟨a, ha⟩, hfa⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [finrank_range_frameProjection B.2, Module.finrank_fin_fun])).1 hinj fun i ↦ w (idx i)
    refine ⟨a, ?_, fun j hj ↦ ?_⟩
    · obtain ⟨u, rfl⟩ := ha
      exact frameProjection_idempotent B.2 u
    · rw [morseStart, if_pos hk] at hj
      have e : idx ⟨j - (n - k), by omega⟩ = j := Fin.ext (by simp only [idx]; omega)
      rw [← e]
      exact congrFun hfa _
  · refine ⟨0, map_zero _, fun j hj ↦ absurd j.isLt ?_⟩
    rw [morseStart, if_neg hk] at hj
    omega

/-- A vector orthogonal for the form to the kernel of the timed rows has at most the value of the
vector of the span with the same rows. -/
theorem le_span_value (h : IsMorseShape B T H) (hk : k ≤ n) {w : Coord (n + 1)}
    (hw : ∀ u, (∀ j : Fin n, morseStart n k ≤ j → T u j = 0) → H w u + H u w = 0) :
    ∃ a, frameProjection B.1 a = a ∧ T a = T w ∧ H w w ≤ H a a := by
  obtain ⟨a, ha, haw⟩ := h.onto (T w)
  have hT : T a = T w := funext fun j ↦ by
    rcases lt_or_ge (j : ℕ) (morseStart n k) with hj | hj
    · rw [h.untimed a j hj, h.untimed w j hj]
    · exact haw j hj
  refine ⟨a, ha, hT, ?_⟩
  rcases eq_or_ne (w - a) 0 with e | e
  · rw [sub_eq_zero.1 e]
  have hker : ∀ j : Fin n, morseStart n k ≤ j → T (w - a) j = 0 := fun j _ ↦ by simp [hT]
  have hp := h.kernel_definite hker e
  rw [kernelSign, if_pos hk, one_mul] at hp
  have hs := hw _ hker
  simp only [map_sub, _root_.sub_apply] at hs hp
  linarith

/-- The conditions are convex in the rows. -/
theorem convex_rows (h : IsMorseShape B T H) (h' : IsMorseShape B T' H) {c : ℝ}
    (hc : c ∈ Icc (0 : ℝ) 1) : IsMorseShape B ((1 - c) • T + c • T') H where
  orth := h.orth
  neg := h.neg
  pos := h.pos
  slope hk u hu hH := by
    have h₁ := h.slope hk u hu hH
    have h₂ := h'.slope hk u hu hH
    simp only [_root_.add_apply, _root_.smul_apply, add_dotProduct, smul_dotProduct,
      smul_eq_mul]
    exact convex_Ioi (0 : ℝ) h₁ h₂ (sub_nonneg.2 hc.2) hc.1 (sub_add_cancel 1 c)
  untimed u j hj := by simp [h.untimed u j hj, h'.untimed u j hj]

/-- At the rows of the framing the conditions are convex in the form. -/
theorem convex_form (h : IsMorseShape B (morseRow B) H) (h' : IsMorseShape B (morseRow B) H')
    {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    IsMorseShape B (morseRow B) ((1 - c) • H + c • H') where
  orth u w := by
    simp only [_root_.add_apply, _root_.smul_apply, (h.orth u w).1, (h.orth u w).2,
      (h'.orth u w).1, (h'.orth u w).2, smul_zero, add_zero, and_self]
  neg u hu := by
    simpa using convex_Iio (0 : ℝ) (h.neg u hu) (h'.neg u hu) (sub_nonneg.2 hc.2) hc.1
      (sub_add_cancel 1 c)
  pos u hu h0 := by
    simpa using convex_Ioi (0 : ℝ) (h.pos u hu h0) (h'.pos u hu h0) (sub_nonneg.2 hc.2) hc.1
      (sub_add_cancel 1 c)
  slope hk u hu hH := by
    by_cases h1 : H u u ≤ 0
    · exact h.slope hk u hu h1
    by_cases h2 : H' u u ≤ 0
    · exact h'.slope hk u hu h2
    simp only [_root_.add_apply, _root_.smul_apply] at hH
    exact absurd hH (not_le.2 (convex_Ioi (0 : ℝ) (not_le.1 h1) (not_le.1 h2)
      (sub_nonneg.2 hc.2) hc.1 (sub_add_cancel 1 c)))
  untimed := h.untimed

end IsMorseShape

/-- The standard rows of the untimed directions are zero. -/
theorem morseRow_untimed (B : FramingSpace k (n + 1)) (u : Coord (n + 1)) (j : Fin n)
    (hj : (j : ℕ) < morseStart n k) : morseRow B u j = 0 := by
  by_cases hk : k ≤ n
  · rw [morseStart, if_pos hk] at hj
    rw [morseRow, if_pos hk]
    exact timedRow_apply_untimed B.1 u (by omega)
  · simp [morseRow, hk]

/-- The rows of the framing see each of its vectors. -/
theorem dotProduct_eq_zero_of_timedRow (B : FramingSpace k (n + 1)) (hk : k ≤ n) {u : Coord (n + 1)}
    (h : timedRow B.1 u = 0) (i : Fin k) : B.1 i ⬝ᵥ u = 0 := by
  rw [← timedRow_apply_row B.1 u (j := ⟨n + i - k, by omega⟩) (by simp only; omega)]
  exact congrFun h _

/-- The standard form with the rows of the framing is a Morse shape. -/
theorem isMorseShape_standard (B : FramingSpace k (n + 1)) :
    IsMorseShape B (morseRow B) (framingForm B.1) where
  orth u w := by
    have h₁ : framingRows B.1 (w - frameProjection B.1 w) = 0 :=
      funext fun i ↦ dotProduct_sub_frameProjection B.2 i w
    have h₂ : framingForm B.1 (frameProjection B.1 u) (w - frameProjection B.1 w) = 0 := by
      simp [framingForm_apply, frameProjection_idempotent B.2, h₁]
    exact ⟨h₂, (framingForm_comm _ _ _).trans h₂⟩
  neg u hu := by
    rw [framingForm_self_of_mem (frameProjection_idempotent B.2 u), neg_neg_iff_pos,
      framingRows_frameProjection B.2]
    exact (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _).lt_of_ne' fun e ↦
      hu (frameProjection_eq_zero_of_rows (dotProduct_self_eq_zero.1 e))
  pos u hu h0 := by
    rw [framingForm_self_of_rows ((frameProjection_eq_zero_iff B.2).1 hu)]
    exact (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _).lt_of_ne'
      (mt dotProduct_self_eq_zero.1 h0)
  slope hk u hu hH := by
    rw [morseRow, if_pos hk]
    refine lt_of_le_of_ne (Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _) fun e ↦ ?_
    rw [framingForm_self_of_rows (funext fun i ↦
      dotProduct_eq_zero_of_timedRow B hk (dotProduct_self_eq_zero.1 e.symm) i)] at hH
    exact hu (dotProduct_self_eq_zero.1 (le_antisymm hH (Finset.sum_nonneg fun j _ ↦
      mul_self_nonneg _)))
  untimed := morseRow_untimed B

end CobordismGeneral.Generation

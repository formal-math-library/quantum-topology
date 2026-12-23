import Canon.CobordismProgram.Noncompact.Proofs.Oriented.FrameParams
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.UnitInterval

/-!
# Paths of the parameters of the corners of tilted discs

A corner is given by two independent vectors of `ℝ^∞` zero beyond some coordinate, a tilt `c` of
length at most one and an interval `[lo, hi]` inside `[-√2 |c|, √2 |c|]`.  The space of these
parameters is connected: the vectors pass through later coordinate vectors, the tilt avoids zero
along two segments, and the interval is moved in units of `√2 |c|`.

## Main results

* `CobordismProgram.Oriented.exists_cornerParamPath`
-/

open Set unitInterval

noncomputable section

namespace CobordismProgram.Oriented

/-- One segment from a point which is not a negative multiple of `d` to `d` avoids zero. -/
theorem add_smul_ne_zero {c d : Fin 2 → ℝ} (hc : c ≠ 0) (hd : d ≠ 0)
    (h : ∀ r : ℝ, 0 < r → c ≠ -r • d) {a e : ℝ} (ha : 0 ≤ a) (he : 0 ≤ e) (hae : a ≠ 0 ∨ e ≠ 0) :
    a • c + e • d ≠ 0 := fun h₀ ↦ by
  rcases ha.eq_or_lt with rfl | ha
  · simp_all
  rcases he.eq_or_lt with rfl | he
  · simp [ha.ne', hc] at h₀
  · refine h (e / a) (div_pos he ha) ?_
    ext i
    have hi := congrFun h₀ i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
    linarith

/-- Some unit vector is no negative multiple of either of two vectors. -/
theorem exists_unit_between (c₀ c₁ : Fin 2 → ℝ) :
    ∃ d : Fin 2 → ℝ, d 0 ^ 2 + d 1 ^ 2 = 1 ∧
      ∀ r : ℝ, 0 < r → c₀ ≠ -r • d ∧ c₁ ≠ -r • d := by
  let p : Fin 3 → Fin 2 → ℝ := ![![1, 0], ![0, 1], ![-1, 0]]
  by_contra! hall
  have hp : ∀ i, ∃ r : ℝ, 0 < r ∧ (c₀ = -r • p i ∨ c₁ = -r • p i) := fun i ↦ by
    have hi : p i 0 ^ 2 + p i 1 ^ 2 = 1 := by fin_cases i <;> simp [p]
    obtain ⟨r, hr, h⟩ := hall (p i) hi
    exact ⟨r, hr, Classical.or_iff_not_imp_left.2 h⟩
  obtain ⟨r₀, hr₀, e₀⟩ := hp 0
  obtain ⟨r₁, hr₁, e₁⟩ := hp 1
  obtain ⟨r₂, hr₂, e₂⟩ := hp 2
  rcases e₀ with e₀ | e₀ <;> rcases e₁ with e₁ | e₁ <;> rcases e₂ with e₂ | e₂ <;>
    simp only [funext_iff, Fin.forall_fin_two, p, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at e₀ e₁ e₂ <;> nlinarith

/-- The weight of the first end along a path through a middle. -/
def firstWeight (t : I) : ℝ := max (1 - 2 * (t : ℝ)) 0

/-- The weight of the second end. -/
def lastWeight (t : I) : ℝ := max (2 * (t : ℝ) - 1) 0

/-- The weight of the middle. -/
def middleWeight (t : I) : ℝ := 1 - firstWeight t - lastWeight t

/-- The weights are those of a point of two segments. -/
theorem weights (t : I) :
    0 ≤ middleWeight t ∧
      ((firstWeight t = 0 ∧ 0 ≤ lastWeight t) ∨ (lastWeight t = 0 ∧ 0 ≤ firstWeight t)) ∧
      (middleWeight t = 0 → firstWeight t = 1 ∧ lastWeight t = 0 ∨
        firstWeight t = 0 ∧ lastWeight t = 1) := by
  have h0 := t.2.1
  have h1 := t.2.2
  rcases le_total (2 * (t : ℝ)) 1 with h | h
  · have ef : firstWeight t = 1 - 2 * (t : ℝ) := max_eq_left (by linarith)
    have el : lastWeight t = 0 := max_eq_right (by linarith)
    refine ⟨?_, Or.inr ⟨el, by linarith⟩, fun hm ↦ Or.inl ⟨?_, el⟩⟩ <;>
      simp only [middleWeight, ef, el] at * <;> linarith
  · have ef : firstWeight t = 0 := max_eq_right (by linarith)
    have el : lastWeight t = 2 * (t : ℝ) - 1 := max_eq_left (by linarith)
    refine ⟨?_, Or.inl ⟨ef, by linarith⟩, fun hm ↦ Or.inr ⟨ef, ?_⟩⟩ <;>
      simp only [middleWeight, ef, el] at * <;> linarith

/-- **The parameters of corners are connected.** -/
theorem exists_cornerParamPath {N : ℕ} {u₀ u₁ : StableTuple 2}
    (hu₀ : LinearIndependent ℝ u₀) (hu₁ : LinearIndependent ℝ u₁)
    (hN₀ : ∀ j r, N ≤ r → u₀ j r = 0) (hN₁ : ∀ j r, N ≤ r → u₁ j r = 0)
    {c₀ c₁ : Fin 2 → ℝ} (hc₀ : c₀ 0 ^ 2 + c₀ 1 ^ 2 ≤ 1) (hc₁ : c₁ 0 ^ 2 + c₁ 1 ^ 2 ≤ 1)
    {a₀ b₀ a₁ b₁ : ℝ} (h₀ : a₀ < b₀) (ha₀ : a₀ ^ 2 ≤ 2 * (c₀ 0 ^ 2 + c₀ 1 ^ 2))
    (hb₀ : b₀ ^ 2 ≤ 2 * (c₀ 0 ^ 2 + c₀ 1 ^ 2))
    (h₁ : a₁ < b₁) (ha₁ : a₁ ^ 2 ≤ 2 * (c₁ 0 ^ 2 + c₁ 1 ^ 2))
    (hb₁ : b₁ ^ 2 ≤ 2 * (c₁ 0 ^ 2 + c₁ 1 ^ 2)) :
    ∃ (u : C(I, StableTuple 2)) (c : C(I, Fin 2 → ℝ)) (lo hi : C(I, ℝ)),
      (u 0 = u₀ ∧ c 0 = c₀ ∧ lo 0 = a₀ ∧ hi 0 = b₀) ∧
      (u 1 = u₁ ∧ c 1 = c₁ ∧ lo 1 = a₁ ∧ hi 1 = b₁) ∧
      ∀ t, LinearIndependent ℝ (u t) ∧ (∀ j r, N + 2 ≤ r → u t j r = 0) ∧
        c t 0 ^ 2 + c t 1 ^ 2 ≤ 1 ∧ lo t < hi t ∧
        lo t ^ 2 ≤ 2 * (c t 0 ^ 2 + c t 1 ^ 2) ∧ hi t ^ 2 ≤ 2 * (c t 0 ^ 2 + c t 1 ^ 2) := by
  have hne : ∀ (c : Fin 2 → ℝ) (a b : ℝ), a < b → a ^ 2 ≤ 2 * (c 0 ^ 2 + c 1 ^ 2) →
      b ^ 2 ≤ 2 * (c 0 ^ 2 + c 1 ^ 2) → c ≠ 0 := by
    rintro c a b hab ha hb rfl
    simp only [Pi.zero_apply] at ha hb
    have : a = 0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg a))
    have : b = 0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg b))
    linarith
  have hc₀' := hne _ _ _ h₀ ha₀ hb₀
  have hc₁' := hne _ _ _ h₁ ha₁ hb₁
  obtain ⟨d, hd, hdr⟩ := exists_unit_between c₀ c₁
  have hd' : d ≠ 0 := by rintro rfl; simp at hd
  have cf : Continuous firstWeight := by unfold firstWeight; fun_prop
  have cl : Continuous lastWeight := by unfold lastWeight; fun_prop
  have cm : Continuous middleWeight := by unfold middleWeight; fun_prop
  let c : C(I, Fin 2 → ℝ) :=
    ⟨fun t ↦ firstWeight t • c₀ + middleWeight t • d + lastWeight t • c₁, by fun_prop⟩
  have hct : ∀ t, c t ≠ 0 ∧ c t 0 ^ 2 + c t 1 ^ 2 ≤ 1 := fun t ↦ by
    obtain ⟨hm, hfl, hz⟩ := weights t
    rcases hfl with ⟨hf, hl⟩ | ⟨hl, hf⟩
    · have e : c t = lastWeight t • c₁ + middleWeight t • d := by
        ext i; simp [c, hf]; ring
      have hsum : lastWeight t + middleWeight t = 1 := by simp [middleWeight, hf]
      rw [e]
      refine ⟨add_smul_ne_zero hc₁' hd' (fun r hr ↦ (hdr r hr).2) hl hm ?_, ?_⟩
      · by_contra! h; linarith
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          show middleWeight t = 1 - lastWeight t by linarith] at hm ⊢
        nlinarith [mul_nonneg (mul_nonneg hl hm) (sq_nonneg (c₁ 0 - d 0)),
          mul_nonneg (mul_nonneg hl hm) (sq_nonneg (c₁ 1 - d 1)), mul_le_mul_of_nonneg_left hc₁ hl]
    · have e : c t = firstWeight t • c₀ + middleWeight t • d := by
        ext i; simp [c, hl]
      have hsum : firstWeight t + middleWeight t = 1 := by simp [middleWeight, hl]
      rw [e]
      refine ⟨add_smul_ne_zero hc₀' hd' (fun r hr ↦ (hdr r hr).1) hf hm ?_, ?_⟩
      · by_contra! h; linarith
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          show middleWeight t = 1 - firstWeight t by linarith] at hm ⊢
        nlinarith [mul_nonneg (mul_nonneg hf hm) (sq_nonneg (c₀ 0 - d 0)),
          mul_nonneg (mul_nonneg hf hm) (sq_nonneg (c₀ 1 - d 1)), mul_le_mul_of_nonneg_left hc₀ hf]
  -- the interval in units of `√2 |c|`
  let L : C(I, ℝ) := ⟨fun t ↦ Real.sqrt (2 * (c t 0 ^ 2 + c t 1 ^ 2)), by fun_prop⟩
  have hL : ∀ t, 0 < L t := fun t ↦ Real.sqrt_pos.2 (by
    have : c t 0 ≠ 0 ∨ c t 1 ≠ 0 := by
      by_contra! h; exact (hct t).1 (funext (Fin.forall_fin_two.2 h))
    rcases this with h | h <;> positivity)
  have hLsq : ∀ t, L t ^ 2 = 2 * (c t 0 ^ 2 + c t 1 ^ 2) := fun t ↦ Real.sq_sqrt (by positivity)
  have w0 : firstWeight 0 = 1 ∧ lastWeight 0 = 0 ∧ middleWeight 0 = 0 := by
    simp [firstWeight, lastWeight, middleWeight]
  have w1 : firstWeight 1 = 0 ∧ lastWeight 1 = 1 ∧ middleWeight 1 = 0 := by
    norm_num [firstWeight, lastWeight, middleWeight]
  have ec0 : c 0 = c₀ := by ext i; simp [c, w0]
  have ec1 : c 1 = c₁ := by ext i; simp [c, w1]
  let scale (x y : ℝ) : C(I, ℝ) :=
    ⟨fun t ↦ L t * ((1 - (t : ℝ)) * (x / L 0) + (t : ℝ) * (y / L 1)), by fun_prop⟩
  have hscale : ∀ x y t, x ^ 2 ≤ L 0 ^ 2 → y ^ 2 ≤ L 1 ^ 2 → scale x y t ^ 2 ≤ L t ^ 2 :=
    fun x y t hx hy ↦ by
    have hx' : |x / L 0| ≤ 1 := by
      rw [abs_div, abs_of_pos (hL 0), div_le_one (hL 0)]
      exact abs_le_of_sq_le_sq hx (hL 0).le
    have hy' : |y / L 1| ≤ 1 := by
      rw [abs_div, abs_of_pos (hL 1), div_le_one (hL 1)]
      exact abs_le_of_sq_le_sq hy (hL 1).le
    obtain ⟨hxl, hxu⟩ := abs_le.1 hx'
    obtain ⟨hyl, hyu⟩ := abs_le.1 hy'
    have h0 := t.2.1
    have h1 := t.2.2
    show (L t * _) ^ 2 ≤ _
    rw [mul_pow]
    refine mul_le_of_le_one_right (sq_nonneg _) ((sq_le_one_iff_abs_le_one _).2 (abs_le.2 ⟨?_, ?_⟩))
    · nlinarith
    · nlinarith
  -- the vectors, through later coordinate vectors
  let u : C(I, StableTuple 2) := ⟨fun t j ↦ (firstWeight t • u₀ j + lastWeight t • u₁ j) +
    middleWeight t • Pi.single (N + j.1) (1 : ℝ), by fun_prop⟩
  refine ⟨u, c, scale a₀ a₁, scale b₀ b₁, ⟨?_, ec0, ?_, ?_⟩, ⟨?_, ec1, ?_, ?_⟩, fun t ↦ ?_⟩
  · funext j; simp [u, w0]
  · simp [scale, mul_div_cancel₀ a₀ (hL 0).ne']
  · simp [scale, mul_div_cancel₀ b₀ (hL 0).ne']
  · funext j; simp [u, w1]
  · simp [scale, mul_div_cancel₀ a₁ (hL 1).ne']
  · simp [scale, mul_div_cancel₀ b₁ (hL 1).ne']
  refine ⟨?_, fun j r hr ↦ ?_, (hct t).2, ?_, ?_, ?_⟩
  · rcases eq_or_ne (middleWeight t) 0 with h | h
    · rcases (weights t).2.2 h with ⟨hf, hl⟩ | ⟨hf, hl⟩
      · rwa [show u t = u₀ from funext fun j ↦ by simp [u, h, hf, hl]]
      · rwa [show u t = u₁ from funext fun j ↦ by simp [u, h, hf, hl]]
    · exact linearIndependent_add_tail (fun j ↦ firstWeight t • u₀ j + lastWeight t • u₁ j)
        (fun j r hr ↦ by simp [hN₀ j r hr, hN₁ j r hr]) h
  · have hj := j.2
    simp [u, hN₀ j r (by omega), hN₁ j r (by omega), Pi.single_eq_of_ne (show r ≠ N + j.1 by omega)]
  · have h0 := t.2.1
    have h1 := t.2.2
    have d0 : a₀ / L 0 < b₀ / L 0 := div_lt_div_of_pos_right h₀ (hL 0)
    have d1 : a₁ / L 1 < b₁ / L 1 := div_lt_div_of_pos_right h₁ (hL 1)
    refine mul_lt_mul_of_pos_left ?_ (hL t)
    rcases h0.eq_or_lt with h | h
    · simpa [← h] using d0
    · linarith [mul_le_mul_of_nonneg_left d0.le (sub_nonneg.2 h1), mul_lt_mul_of_pos_left d1 h]
  · rw [← hLsq]
    exact hscale _ _ t (by rw [hLsq, ec0]; exact ha₀) (by rw [hLsq, ec1]; exact ha₁)
  · rw [← hLsq]
    exact hscale _ _ t (by rw [hLsq, ec0]; exact hb₀) (by rw [hLsq, ec1]; exact hb₁)

end CobordismProgram.Oriented

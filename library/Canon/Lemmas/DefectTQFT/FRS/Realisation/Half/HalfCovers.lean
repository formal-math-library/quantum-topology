/-
The points covered by a chart of a half disc.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Half.HalfChart

/-!
# The points covered by a chart of a half disc

The part of a set in the closed half disc which keeps away from the gap is covered left of the
line, and a band and a piece of the perpendicular below the line are covered right of it.

## Main results

* `DefectTQFT.FRS.HalfChart.exists_eq_upper`, `DefectTQFT.FRS.HalfChart.exists_eq_below`.
-/

open Set Filter Metric Function
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.FRS.HalfChart

open Net (Plane dir)

variable {c : Plane} {r₁ σ : ℝ} (H : HalfChart c r₁ σ)

/-- The part in the closed half disc of a set away from the gap is covered. -/
theorem exists_eq_upper {G : Set Plane} {L₀ : ℝ}
    (hbound : ∀ v t, v < 0 → t < 1 →
      discMap c r₁ (σ * (Real.pi / 2)) σ ((1 - t) ^ 2 * v, t) ∈ G →
        1 - t ≤ L₀ ∧ -v * (1 - t) ^ 2 ≤ L₀)
    (hslope : H.slope * (H.w - H.v₁) = L₀ + 1) (hlong : L₀ < H.left)
    (hleft : ∀ t, H.shear (-H.left) t = -H.left) {z : Plane} (hzG : z ∈ G)
    (hzd : z ∈ closedBall c r₁) (hz0 : 0 < z 0) :
    ∃ q ∈ Ioo 0 H.line ×ˢ Ioc (0 : ℝ) 1, H.toFun q = z ∧ (dist z c < r₁ → q.2 < 1) := by
  have hc := H.centre
  have hr := H.radius_pos
  have hσ := H.sign
  obtain ⟨⟨y, t⟩, hy, ht, ht0, hz⟩ :=
    exists_halfMap_eq_of_upper hc hr hσ (mem_closedBall.1 hzd) hz0
  have ht1 : 0 < (1 - t) ^ 2 := pow_pos (by linarith [show t ≤ 0 from ht]) 2
  set v := y / (1 - t) ^ 2 with hv
  have hyv : (1 - t) ^ 2 * v = y := mul_div_cancel₀ _ ht1.ne'
  have hv0 : v < 0 := div_neg_of_neg_of_pos hy ht1
  obtain ⟨h1, h2⟩ := hbound v t hv0 (by linarith [show t ≤ 0 from ht]) (by rwa [hyv, hz])
  have hvL : -L₀ ≤ v := by
    have h1t : 1 ≤ 1 - t := by linarith [show t ≤ 0 from ht]
    linarith [mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 2) h1t) (neg_nonneg.2 hv0.le)]
  obtain ⟨v₀, hv₀, hSv⟩ := intermediate_value_Ioo (show -H.left ≤ 0 by linarith [H.left_pos])
    (f := fun y => H.shear y t)
    (H.shear_contDiff.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
    (show v ∈ Ioo (H.shear (-H.left) t) (H.shear 0 t) by
      rw [hleft, H.shear_nonneg 0 t le_rfl]; exact ⟨by linarith, hv0⟩)
  have hbot : ∀ v', v' + H.shift * Real.smoothStep H.v₁ H.v₂ v' = v₀ →
      -(1 + H.slope * (H.w - v')) < t := fun v' hv' => by
    have : v' ≤ H.v₁ := by
      linarith [mul_nonneg H.bend.δ_pos.le (bendStep_mem H.v₁ H.v₂ v').1, hv₀.2, H.bend.v₁_pos]
    linarith [mul_le_mul_of_nonneg_left (show H.w - H.v₁ ≤ H.w - v' by linarith)
      H.bend.a_pos.le, h1]
  obtain ⟨⟨v', s⟩, hbend, hvI, hsI, hslt⟩ := H.bend.exists_eq ht hbot
  have hv' : v' = v₀ := by
    have := H.bend.fst_of_le (p := (v', s))
      (show v' ≤ H.v₁ by linarith [hvI.2, hv₀.2, H.bend.v₁_pos])
    rw [hbend] at this
    exact this.symm
  subst hv'
  set x := (H.left + v') / H.width with hx
  have hpx : H.place x = v' := H.place_div v'
  have hxℓ : x < H.line := (H.place_sign x).1.1 (by rw [hpx]; exact hv₀.2)
  have hx0 : 0 < x := div_pos (by linarith [hv₀.1]) H.width_pos
  have hU : (x, s) ∈ H.dom := H.columnRect_subset ⟨⟨hx0.le, (hxℓ.trans H.line_mem.2).le⟩,
    by linarith [hsI.1], by linarith [hsI.2]⟩
  have hM : H.coord (x, s) = (v', t) := by rw [HalfChart.coord, hpx]; exact hbend
  refine ⟨(x, s), ⟨⟨hx0, hxℓ⟩, hsI⟩, ?_, fun hd => hslt (lt_of_le_of_ne ht fun e => ?_)⟩
  · rw [(H.apply_left hU hxℓ.le).2.2, hM, hpx]
    show discMap c r₁ (σ * (Real.pi / 2)) σ ((1 - t) ^ 2 * H.shear v' t, t) = z
    rw [show H.shear v' t = v from hSv, hyv, hz]
  · exact hd.ne (ht0.1 e)

/-- The band and the piece of the perpendicular are covered. -/
theorem exists_eq_below {rb θ τ L₀ : ℝ} (hrb₁ : rb < r₁) (hθ : 0 < θ) (hτ : 0 < τ)
    (hv₁τ : θ * τ < 2 * r₁ * H.v₁) (hslope : H.slope * (H.w - H.v₁) = L₀ + 1)
    (hL₀B : 2 * r₁ / (r₁ - rb) ≤ L₀)
    (hup : (1 + rb / r₁) / 2 * (1 + (H.reach * (2 + 1 / ((1 - rb / r₁) / 2))) ^ 2) < 1)
    (hband : θ * τ / (2 * r₁) * (1 + (H.reach * (2 + 1 / ((1 - rb / r₁) / 2))) ^ 2) < H.v₁)
    {z : Plane} (hz : z 0 ≤ 0) (hzw : |z 1 - c 1| ≤ rb)
    (hcase : -(θ * τ) ≤ z 0 ∨ z 1 = c 1 ∧ -(2 * r₁ * (H.w + H.shift)) < z 0) :
    ∃ q, q ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ∧ H.toFun q = z ∧
      (z 0 = 0 → q.1 = H.line) ∧ (z 0 < 0 → H.line < q.1) := by
  have hr := H.radius_pos
  have hσ := H.sign
  have hrr : 0 < r₁ - rb := sub_pos.2 hrb₁
  set A := -z 0 / (2 * r₁) with hA
  set B := (1 - σ * (z 1 - c 1) / r₁) / 2 with hB
  set M := H.reach * (2 + 1 / ((1 - rb / r₁) / 2)) with hM
  have hq : rb / r₁ < 1 := (div_lt_one hr).2 hrb₁
  have hA0 : 0 ≤ A := div_nonneg (by linarith) (by linarith)
  have hzA : z 0 = -(2 * r₁ * A) := by simp only [hA]; field_simp
  have hzB : z 1 - c 1 = σ * r₁ * (1 - 2 * B) := by
    simp only [hB]
    field_simp
    linear_combination -(z 1 - c 1) * hσ
  obtain ⟨hw1, hw2⟩ := abs_le.1 (show |σ * (z 1 - c 1) / r₁| ≤ rb / r₁ by
    rw [abs_div, abs_mul, H.abs_sign, one_mul, abs_of_pos hr]
    gcongr)
  have hBm : (1 - rb / r₁) / 2 ≤ B := by simp only [hB]; linarith
  have hBM : B ≤ (1 + rb / r₁) / 2 := by simp only [hB]; linarith
  have hbm0 : 0 < (1 - rb / r₁) / 2 := by linarith
  have hB0 : 0 < B := hbm0.trans_le hBm
  have hk0 : 0 < H.reach := by
    linarith [H.lt_reach, H.w_pos, H.room_pos, H.bend.δ_pos]
  have hAcase : A ≤ θ * τ / (2 * r₁) ∨ B = 1 / 2 ∧ A < H.w + H.shift := by
    rcases hcase with h | ⟨h, h'⟩
    · exact .inl (by rw [hA]; gcongr; linarith)
    · refine .inr ⟨by simp [hB, h], ?_⟩
      rw [hA, div_lt_iff₀ (by linarith)]
      linarith
  have hwk : H.w + H.shift < H.reach := by linarith [H.lt_reach, H.room_pos, H.bend.δ_pos]
  have hAk : A < H.reach := by
    rcases hAcase with h | ⟨-, h⟩
    · refine h.trans_lt ((div_lt_iff₀ (by linarith)).2 ?_)
      linarith [mul_le_mul_of_nonneg_left (show H.v₁ ≤ H.reach by
        linarith [H.bend.v₁_lt, H.bend.v₂_lt, H.bend.δ_pos]) (mul_pos two_pos hr).le]
    · linarith
  have hratio : A / B ≤ M := by
    calc A / B ≤ H.reach / ((1 - rb / r₁) / 2) := div_le_div₀ hk0.le hAk.le hbm0 hBm
      _ ≤ M := by rw [hM, mul_add, mul_one_div]; linarith
  have hsq : 1 + (A / B) ^ 2 ≤ 1 + M ^ 2 := by
    linarith [pow_le_pow_left₀ (div_nonneg hA0 hB0.le) hratio 2]
  have hup' : B * (1 + (A / B) ^ 2) < 1 :=
    (mul_le_mul hBM hsq (by positivity) (by linarith)).trans_lt hup
  have hcase' : (A * (1 + (A / B) ^ 2) < H.v₁ ∧ B⁻¹ < 2 + H.slope * (H.w - H.v₁)) ∨
      (B = 1 / 2 ∧ A < H.w + H.shift) := by
    refine hAcase.imp (fun h => ⟨(mul_le_mul h hsq (by positivity) ?_).trans_lt hband, ?_⟩) id
    · positivity
    · rw [hslope]
      have h3 : ((1 - rb / r₁) / 2)⁻¹ = 2 * r₁ / (r₁ - rb) := by field_simp
      linarith [inv_anti₀ hbm0 hBm]
  obtain ⟨q, hq, hqz, h1, h2⟩ := H.exists_eq hA0 hB0 hzA hzB hup' hcase'
  exact ⟨q, hq, hqz, fun e => h1 (by simp [hA, e]),
    fun e => h2 (div_pos (by linarith) (by linarith))⟩

end DefectTQFT.FRS.HalfChart

end

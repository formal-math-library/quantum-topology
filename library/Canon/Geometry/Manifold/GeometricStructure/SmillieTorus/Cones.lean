import Canon.Geometry.Manifold.GeometricStructure.SmillieTorus.Prelude

namespace SmillieAffine

open Real

/-- One step of an offset: two residues in `[0, 2π)` that differ by `θ ∈ (0, 2π)` modulo `2π`
differ by `θ` or by `θ - 2π`. -/
theorem step_cases {t t' θ : ℝ} (ht : 0 ≤ t) (ht2 : t < 2 * π) (ht' : 0 ≤ t')
    (ht2' : t' < 2 * π) (hθ : 0 < θ) (hθ2 : θ < 2 * π) {k : ℤ}
    (h : t' - (t - θ) = 2 * π * k) : t' = t - θ ∨ t' = t - θ + 2 * π := by
  have hπ := pi_pos
  have h1 : (-1 : ℝ) < k := by
    by_contra hk
    have hk' := not_lt.1 hk
    nlinarith
  have h2 : (k : ℝ) < 2 := by
    by_contra hk
    have hk' := not_lt.1 hk
    nlinarith
  have h1' : -1 < k := by exact_mod_cast h1
  have h2' : k < 2 := by exact_mod_cast h2
  have hk : k = 0 ∨ k = 1 := by omega
  rcases hk with rfl | rfl
  · left
    push_cast at h
    linarith
  · right
    push_cast at h
    linarith

/-- Four steps round the circle: for residues in `[0, 2π)` and positive angles summing to `2π`,
each residue the last one lowered by its angle or wrapped once, not every residue exceeds its
angle, two adjacent residues within their angles force the second to be `0`, and two opposite
residues are never both within their angles. -/
theorem cyc {t₀ t₁ t₂ t₃ θ₀ θ₁ θ₂ θ₃ : ℝ}
    (h₀ : 0 ≤ t₀) (h₁ : 0 ≤ t₁) (h₂ : 0 ≤ t₂)
    (g₀ : t₀ < 2 * π) (g₁ : t₁ < 2 * π) (g₂ : t₂ < 2 * π) (g₃ : t₃ < 2 * π)
    (p₀ : 0 < θ₀) (p₁ : 0 < θ₁) (p₂ : 0 < θ₂) (p₃ : 0 < θ₃)
    (hs : θ₀ + θ₁ + θ₂ + θ₃ = 2 * π)
    (d₀ : t₁ = t₀ - θ₀ ∨ t₁ = t₀ - θ₀ + 2 * π) (d₁ : t₂ = t₁ - θ₁ ∨ t₂ = t₁ - θ₁ + 2 * π)
    (d₂ : t₃ = t₂ - θ₂ ∨ t₃ = t₂ - θ₂ + 2 * π) (d₃ : t₀ = t₃ - θ₃ ∨ t₀ = t₃ - θ₃ + 2 * π) :
    ¬(θ₀ < t₀ ∧ θ₁ < t₁ ∧ θ₂ < t₂ ∧ θ₃ < t₃) ∧ (t₀ ≤ θ₀ → t₁ ≤ θ₁ → t₁ = 0) ∧
      (t₀ ≤ θ₀ → t₂ ≤ θ₂ → False) := by
  have hπ := pi_pos
  refine ⟨fun ⟨q₀, q₁, q₂, q₃⟩ => ?_, fun q₀ q₁ => ?_, fun q₀ q₂ => ?_⟩ <;>
  rcases d₀ with d₀ | d₀ <;> rcases d₁ with d₁ | d₁ <;> rcases d₂ with d₂ | d₂ <;>
    rcases d₃ with d₃ | d₃ <;> linarith

/-- The four indices after `j`, read in order. -/
theorem fin_four_succ (j : Fin 4) : j + 1 + 1 = j + 2 ∧ j + 2 + 1 = j + 3 ∧ j + 3 + 1 = j := by
  revert j
  decide

/-- A sum over `Fin 4` read from any index. -/
theorem sum_from (θ : Fin 4 → ℝ) (j : Fin 4) :
    ∑ i, θ i = θ j + θ (j + 1) + θ (j + 2) + θ (j + 3) := by
  rw [← Equiv.sum_comp (Equiv.addLeft j) θ, Fin.sum_univ_four]
  simp

/-- The offset of `w` from the direction `a`: the angle from `a` counterclockwise to `w`, in
`[0, 2π)`. -/
noncomputable def offset (a w : ℂ) : ℝ := toIcoMod two_pi_pos 0 (Complex.arg (w / a))

/-- The offset lies in `[0, 2π)`. -/
theorem offset_mem (a w : ℂ) : 0 ≤ offset a w ∧ offset a w < 2 * π := by
  have h := toIcoMod_mem_Ico two_pi_pos 0 (Complex.arg (w / a))
  rw [zero_add] at h
  exact ⟨h.1, h.2⟩

/-- Membership in a sector, read by the offset. -/
theorem mem_sector_iff {c a u : ℂ} {θ : ℝ} :
    u ∈ sector c a θ ↔ u = c ∨ offset a (u - c) ≤ θ :=
  Iff.rfl

/-- Passing from the direction `a` to the direction `b` lowers the offset of `w` by the angle
from `a` to `b`, modulo `2π`. -/
theorem offset_step {a b w : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hw : w ≠ 0) :
    ∃ k : ℤ, offset b w - (offset a w - toIocMod two_pi_pos 0 (Complex.arg (b / a))) =
      2 * π * k := by
  unfold offset
  refine Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 ?_
  rw [Real.Angle.coe_sub, Real.Angle.coe_toIcoMod, Real.Angle.coe_toIcoMod,
    Real.Angle.coe_toIocMod, Complex.arg_div_coe_angle hw hb, Complex.arg_div_coe_angle hw ha,
    Complex.arg_div_coe_angle hb ha]
  abel

/-- A zero offset puts `w` on the closed ray of `a`. -/
theorem eq_mul_of_offset_eq_zero {a w : ℂ} (ha : a ≠ 0) (h : offset a w = 0) :
    ∃ t : ℝ, 0 ≤ t ∧ w = t * a := by
  have hπ := pi_pos
  have harg : Complex.arg (w / a) = 0 := by
    have h1 := Complex.neg_pi_lt_arg (w / a)
    have h2 := Complex.arg_le_pi (w / a)
    rcases le_or_gt 0 (Complex.arg (w / a)) with h0 | h0
    · rw [offset, (toIcoMod_eq_self two_pi_pos).2 ⟨h0, by linarith⟩] at h
      exact h
    · have e : toIcoMod two_pi_pos 0 (Complex.arg (w / a) + 2 * π) =
          Complex.arg (w / a) + 2 * π :=
        (toIcoMod_eq_self two_pi_pos).2 ⟨by linarith, by linarith⟩
      rw [offset, ← toIcoMod_add_right, e] at h
      linarith
  obtain ⟨hre, him⟩ := Complex.arg_eq_zero_iff.1 harg
  refine ⟨(w / a).re, hre, ?_⟩
  have e : ((w / a).re : ℂ) = w / a := Complex.ext (by simp) (by simp [him])
  rw [e, div_mul_cancel₀ w ha]

/-- The offset from `a` of a positive multiple of `b` is at most the angle from `a` to `b`
measured in `(0, 2π]`. -/
theorem offset_mul_le {a b : ℂ} {t : ℝ} (ht : 0 < t) :
    offset a (t * b) ≤ toIocMod two_pi_pos 0 (Complex.arg (b / a)) := by
  rw [offset, mul_div_assoc, Complex.arg_real_mul _ ht]
  exact toIcoMod_le_toIocMod two_pi_pos 0 _

/-- The offset from `a` of a non-negative multiple of `a` is `0`. -/
theorem offset_mul_self {a : ℂ} (ha : a ≠ 0) {t : ℝ} (ht : 0 ≤ t) : offset a (t * a) = 0 := by
  rw [offset, mul_div_cancel_right₀ _ ha, Complex.arg_ofReal_of_nonneg ht]
  exact (toIcoMod_eq_self two_pi_pos).2 ⟨le_rfl, by linarith [pi_pos]⟩

/-- (G5c) Four sectors at one point, each starting where the last ends, with positive angles
summing to `2π`, tile the plane: adjacent ones meet in their common ray, opposite ones in the
point. -/
theorem conesTile : ConesTile := by
  intro c a θ ha hθ hs harg
  have hlt : ∀ i, θ i < 2 * π := by
    intro i
    have := sum_from θ i
    linarith [hθ (i + 1), hθ (i + 2), hθ (i + 3)]
  have key : ∀ u, u ≠ c → ∀ j : Fin 4,
      ¬(θ j < offset (a j) (u - c) ∧ θ (j + 1) < offset (a (j + 1)) (u - c) ∧
        θ (j + 2) < offset (a (j + 2)) (u - c) ∧ θ (j + 3) < offset (a (j + 3)) (u - c)) ∧
      (offset (a j) (u - c) ≤ θ j → offset (a (j + 1)) (u - c) ≤ θ (j + 1) →
        offset (a (j + 1)) (u - c) = 0) ∧
      (offset (a j) (u - c) ≤ θ j → offset (a (j + 2)) (u - c) ≤ θ (j + 2) → False) := by
    intro u hu j
    have hw : u - c ≠ 0 := sub_ne_zero.2 hu
    have step : ∀ i, offset (a (i + 1)) (u - c) = offset (a i) (u - c) - θ i ∨
        offset (a (i + 1)) (u - c) = offset (a i) (u - c) - θ i + 2 * π := by
      intro i
      obtain ⟨k, hk⟩ := offset_step (ha i) (ha (i + 1)) hw
      rw [harg i] at hk
      exact step_cases (offset_mem _ _).1 (offset_mem _ _).2 (offset_mem _ _).1
        (offset_mem _ _).2 (hθ i) (hlt i) hk
    obtain ⟨e₂, e₃, e₄⟩ := fin_four_succ j
    have d₁ := step (j + 1)
    have d₂ := step (j + 2)
    have d₃ := step (j + 3)
    rw [e₂] at d₁
    rw [e₃] at d₂
    rw [e₄] at d₃
    have hs' := sum_from θ j
    exact cyc (offset_mem _ _).1 (offset_mem _ _).1 (offset_mem _ _).1
      (offset_mem _ _).2 (offset_mem _ _).2 (offset_mem _ _).2 (offset_mem _ _).2
      (hθ _) (hθ _) (hθ _) (hθ _) (hs'.symm.trans hs) (step j) d₁ d₂ d₃
  refine ⟨fun u => ?_, fun j => ?_, fun j => ?_⟩
  · by_cases hu : u = c
    · exact ⟨0, mem_sector_iff.2 (Or.inl hu)⟩
    · by_contra hno
      have hn : ∀ j, θ j < offset (a j) (u - c) := fun j =>
        lt_of_not_ge fun h => hno ⟨j, mem_sector_iff.2 (Or.inr h)⟩
      exact (key u hu 0).1 ⟨hn _, hn _, hn _, hn _⟩
  · ext u
    constructor
    · rintro ⟨h₁, h₂⟩
      by_cases hu : u = c
      · exact ⟨0, le_rfl, by simp [hu]⟩
      · rcases mem_sector_iff.1 h₁ with h₁ | h₁
        · exact absurd h₁ hu
        rcases mem_sector_iff.1 h₂ with h₂ | h₂
        · exact absurd h₂ hu
        obtain ⟨t, ht, e⟩ := eq_mul_of_offset_eq_zero (ha _) ((key u hu j).2.1 h₁ h₂)
        exact ⟨t, ht, by linear_combination e⟩
    · rintro ⟨t, ht, rfl⟩
      rcases ht.eq_or_lt with rfl | ht
      · exact ⟨mem_sector_iff.2 (Or.inl (by simp)), mem_sector_iff.2 (Or.inl (by simp))⟩
      · refine ⟨mem_sector_iff.2 (Or.inr ?_), mem_sector_iff.2 (Or.inr ?_)⟩
        · rw [add_sub_cancel_left, ← harg j]
          exact offset_mul_le ht
        · rw [add_sub_cancel_left, offset_mul_self (ha _) ht.le]
          exact (hθ _).le
  · ext u
    rw [Set.mem_singleton_iff]
    constructor
    · rintro ⟨h₁, h₂⟩
      by_contra hu
      rcases mem_sector_iff.1 h₁ with h₁ | h₁
      · exact hu h₁
      rcases mem_sector_iff.1 h₂ with h₂ | h₂
      · exact hu h₂
      exact (key u hu j).2.2 h₁ h₂
    · rintro rfl
      exact ⟨mem_sector_iff.2 (Or.inl rfl), mem_sector_iff.2 (Or.inl rfl)⟩

end SmillieAffine

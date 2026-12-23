import Canon.AlgebraicTopology.TQFT.Defect.GrayCategory

namespace GrayCategoryStarRayPointSheet

open Set

/-- For `α < p` and `J` one of `[0, 1]`, `[0, 1)`, `(0, 1]`, `(0, 1)`, the point
`starRayPoint p α` (angle `θ = 2πα/p`) lies in the carrier of `D²_{p,ε} × J`, on a `2`-stratum,
and its orientation is `ε_{α+1} ((cos θ / 2, sin θ / 2, 0) ∧ e_z)` (the Lean entry
`ε α.castSucc.castSucc`; CMS's ray `α + 1`). Module:
`Canon.AlgebraicTopology.TQFT.Defect.GrayCategory`.
Catalogue: qt-con-the-folding-map-m1-on-1-strata. -/
theorem starRayPoint_mem_sheet (p : ℕ) (ε : Fin (p + 2) → ℤˣ) (J : Set ℝ)
    (hJ : J ∈ unitIntervals) (α : Fin p) :
    StratifiedModel.starRayPoint p α ∈ (starCylinder p ε J).carrier ∧
      ((starCylinder p ε J).strat.label (StratifiedModel.starRayPoint p α)).1 = 2 ∧
      (starCylinder p ε J).strat.orient (StratifiedModel.starRayPoint p α) =
        (((ε α.castSucc.castSucc : ℤˣ) : ℤ) : ℝ) •
          (ExteriorAlgebra.ι ℝ ![Real.cos (2 * Real.pi * ((α : ℕ) : ℝ) / p) / 2,
              Real.sin (2 * Real.pi * ((α : ℕ) : ℝ) / p) / 2, 0] *
            ExteriorAlgebra.ι ℝ (Pi.single 2 1 : Fin 3 → ℝ)) := by
  have hp : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le _) α.isLt
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne'
  set θ : ℝ := 2 * Real.pi * ((α : ℕ) : ℝ) / p with hθ
  have hinit : Fin.init (StratifiedModel.starRayPoint p α) =
      ![Real.cos θ / 2, Real.sin θ / 2] := by
    ext i; fin_cases i <;> rfl
  have hv0 : (![Real.cos θ / 2, Real.sin θ / 2] : Fin 2 → ℝ) ≠ 0 := by
    intro h
    have h0 : Real.cos θ / 2 = 0 := by simpa using congrFun h 0
    have h1 : Real.sin θ / 2 = 0 := by simpa using congrFun h 1
    have e := Real.sin_sq_add_cos_sq θ
    nlinarith
  have hray : ∀ β : Fin p, ∀ r : ℝ, 0 < r →
      (![Real.cos θ / 2, Real.sin θ / 2] : Fin 2 → ℝ) =
        r • ![Real.cos (2 * Real.pi * ((β : ℕ) : ℝ) / p),
          Real.sin (2 * Real.pi * ((β : ℕ) : ℝ) / p)] → β = α := by
    intro β r hr h
    set θ' : ℝ := 2 * Real.pi * ((β : ℕ) : ℝ) / p with hθ'
    have h0 : Real.cos θ / 2 = r * Real.cos θ' := by simpa using congrFun h 0
    have h1 : Real.sin θ / 2 = r * Real.sin θ' := by simpa using congrFun h 1
    have e1 := Real.sin_sq_add_cos_sq θ
    have e2 := Real.sin_sq_add_cos_sq θ'
    have hsq : (r * Real.sin θ') ^ 2 + (r * Real.cos θ') ^ 2 = r ^ 2 := by
      rw [mul_pow, mul_pow, ← mul_add, e2, mul_one]
    rw [← h0, ← h1] at hsq
    have hr2 : r ^ 2 = 1 / 4 := by linear_combination e1 / 4 - hsq
    have hr' : r = 1 / 2 := by nlinarith
    have hc : Real.cos θ = Real.cos θ' := by rw [hr'] at h0; linarith
    have hs : Real.sin θ = Real.sin θ' := by rw [hr'] at h1; linarith
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc hs)
    have h2π : (2 * Real.pi) ≠ 0 := by positivity
    have e : ((α : ℕ) : ℝ) - ((β : ℕ) : ℝ) = p * k := by
      calc ((α : ℕ) : ℝ) - ((β : ℕ) : ℝ) = (p / (2 * Real.pi)) * (θ - θ') := by
            rw [hθ, hθ']; field_simp
        _ = p * k := by rw [hk]; field_simp
    have eZ : ((α : ℕ) : ℤ) - ((β : ℕ) : ℤ) = p * k := by exact_mod_cast e
    have ha : ((α : ℕ) : ℤ) < p := by exact_mod_cast α.isLt
    have hb : ((β : ℕ) : ℤ) < p := by exact_mod_cast β.isLt
    have ha0 : (0 : ℤ) ≤ ((α : ℕ) : ℤ) := Int.natCast_nonneg _
    have hb0 : (0 : ℤ) ≤ ((β : ℕ) : ℤ) := Int.natCast_nonneg _
    have hk0 : k = 0 := by
      rcases lt_trichotomy k 0 with hk | hk | hk
      · have : k ≤ -1 := by omega
        nlinarith
      · exact hk
      · have : 1 ≤ k := by omega
        nlinarith
    rw [hk0, mul_zero] at eZ
    exact Fin.ext (by omega)
  have hex : ∃ β : Fin p, (![Real.cos θ / 2, Real.sin θ / 2] : Fin 2 → ℝ) ∈
      {y : Fin 2 → ℝ | ∃ r : ℝ, 0 < r ∧ y = r • ![Real.cos (2 * Real.pi * ((β : ℕ) : ℝ) / p),
        Real.sin (2 * Real.pi * ((β : ℕ) : ℝ) / p)]} :=
    ⟨α, 1 / 2, by norm_num, by ext i; fin_cases i <;> simp [hθ] <;> ring⟩
  have hsv : StratifiedModel.snocZero 2 ![Real.cos θ / 2, Real.sin θ / 2] =
      ![Real.cos θ / 2, Real.sin θ / 2, 0] := by
    ext i; fin_cases i <;> simp [StratifiedModel.snocZero]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · show Fin.init (StratifiedModel.starRayPoint p α) ∈ {y : Fin 2 → ℝ | y 0 ^ 2 + y 1 ^ 2 < 1}
    rw [hinit]
    show (Real.cos θ / 2) ^ 2 + (Real.sin θ / 2) ^ 2 < 1
    nlinarith [Real.sin_sq_add_cos_sq θ]
  · show (1 / 2 : ℝ) ∈ J
    rcases hJ with rfl | rfl | rfl | rfl <;> norm_num
  · show ((starDisc p ε).strat.label (Fin.init (StratifiedModel.starRayPoint p α))).1 + 1 = 2
    rw [hinit]
    dsimp only [starDisc]
    rw [if_neg hv0, if_pos hex]
  · show ExteriorAlgebra.map (StratifiedModel.snocZero 2) ((starDisc p ε).strat.orient
        (Fin.init (StratifiedModel.starRayPoint p α))) *
          ExteriorAlgebra.ι ℝ (Pi.single (Fin.last 2) 1) = _
    rw [hinit]
    dsimp only [starDisc]
    rw [if_neg hv0, dif_pos hex]
    have hch : hex.choose = α := by
      obtain ⟨r, hr, hv⟩ := hex.choose_spec
      exact hray _ r hr hv
    have hl2 : (Fin.last 2 : Fin 3) = 2 := rfl
    rw [hch, map_smul, ExteriorAlgebra.map_apply_ι, hsv, hl2, smul_mul_assoc]

end GrayCategoryStarRayPointSheet

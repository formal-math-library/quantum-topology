/-
Horocycles under isometries of the hyperbolic plane.
-/
import Canon.Lemmas.ComplementaryLemmas.ArcLift.Sheet
import Canon.Skein.Teichmuller.Penner

/-!
# Horocycles under isometries of the hyperbolic plane

The signed distance of two horocycles does not change under an isometry and does not depend on their
order. The pieces of a horocycle between two points of one orbit of a group become shorter by the
factor `c` when the vector of the horocycle is multiplied by `c`.
-/

noncomputable section

open Set Hyperboloid Matrix

namespace ComplementaryLemmas

theorem minkowskiForm_three (x y : Fin 3 → ℝ) :
    minkowskiForm x y = -(x 0 * y 0) + x 1 * y 1 + x 2 * y 2 := by
  rw [minkowskiForm, Fin.sum_univ_two, ← add_assoc]
  rfl

theorem minkowskiForm_eq (x y : Fin 3 → ℝ) : minkowskiForm x y = -mostlyMinusPairing x y := by
  rw [minkowskiForm_three, mostlyMinusPairing_apply]
  ring

theorem pairing_comm (x y : Fin 3 → ℝ) : mostlyMinusPairing x y = mostlyMinusPairing y x := by
  rw [mostlyMinusPairing_apply, mostlyMinusPairing_apply]
  ring

theorem pairing_smul_smul (c d : ℝ) (x y : Fin 3 → ℝ) :
    mostlyMinusPairing (c • x) (d • y) = c * d * mostlyMinusPairing x y := by
  rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm, mul_assoc]

/-- The hyperbolic plane, for the form with one plus sign. -/
theorem mem_quadricSheet_iff (ξ : Fin 3 → ℝ) :
    ξ ∈ SpaceForm.quadricSheet (-1 : SignType) 2 ↔ mostlyMinusPairing ξ ξ = 1 ∧ 0 < ξ 0 := by
  show ξ 0 ^ 2 + ((-1 : SignType) : ℝ) * ∑ i : Fin 2, ξ i.succ ^ 2 = 1 ∧ (_ → 0 < ξ 0) ↔ _
  rw [SignType.coe_neg_one, Fin.sum_univ_two, mostlyMinusPairing_apply]
  refine and_congr ?_ ⟨fun h => h (by decide), fun h _ => h⟩
  rw [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  constructor <;> intro h <;> linarith

/-- The two models of the hyperbolic plane agree. -/
theorem mem_upperSheet_iff (x : Fin 3 → ℝ) :
    x ∈ upperSheet 2 ↔ x ∈ SpaceForm.quadricSheet (-1 : SignType) 2 := by
  rw [mem_quadricSheet_iff, ← neg_inj, ← minkowskiForm_eq]
  rfl

/-- An isometry of the hyperbolic plane preserves the Minkowski form. -/
theorem minkowskiForm_mulVec {g : GL (Fin 3) ℝ} (hg : g ∈ isometryGroup 2) (v w : Fin 3 → ℝ) :
    minkowskiForm ((g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v) ((g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ w) =
      minkowskiForm v w :=
  minkowskiForm_mulVec_eq hg v w

theorem mem_futureNullCone_iff {x : Fin 3 → ℝ} :
    x ∈ futureNullCone ↔ minkowskiForm x x = 0 ∧ 0 < x 0 := by
  rw [minkowskiForm_eq, neg_eq_zero]
  rfl

theorem smul_mem_futureNullCone {x : Fin 3 → ℝ} (hx : x ∈ futureNullCone) {c : ℝ} (hc : 0 < c) :
    c • x ∈ futureNullCone :=
  ⟨by rw [pairing_smul_smul, hx.1, mul_zero], mul_pos hc hx.2⟩

/-- A vector in the cone is future if its form with a future vector in the cone is positive. -/
theorem pos_of_pairing_pos {x y : Fin 3 → ℝ} (hx : 0 ≤ mostlyMinusPairing x x) (hx0 : 0 < x 0)
    (hy : 0 ≤ mostlyMinusPairing y y) (h : 0 < mostlyMinusPairing x y) : 0 < y 0 := by
  rw [mostlyMinusPairing_apply] at hx hy h
  by_contra h0
  have h1 : (x 1 * y 1 + x 2 * y 2) ^ 2 ≤ (x 0 * y 0) ^ 2 := by
    have e1 : x 1 ^ 2 + x 2 ^ 2 ≤ x 0 ^ 2 := by linarith
    have e2 : y 1 ^ 2 + y 2 ^ 2 ≤ y 0 ^ 2 := by linarith
    calc (x 1 * y 1 + x 2 * y 2) ^ 2 ≤ (x 1 ^ 2 + x 2 ^ 2) * (y 1 ^ 2 + y 2 ^ 2) := by
          linarith [sq_nonneg (x 1 * y 2 - x 2 * y 1)]
      _ ≤ x 0 ^ 2 * y 0 ^ 2 := mul_le_mul e1 e2 (by positivity) (by positivity)
      _ = (x 0 * y 0) ^ 2 := by ring
  have h2 := sq_le_sq.1 h1
  rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hx0.le (not_lt.1 h0))] at h2
  linarith [neg_abs_le (x 1 * y 1 + x 2 * y 2)]

theorem mulVec_mem_futureNullCone {g : GL (Fin 3) ℝ} (hg : g ∈ isometryGroup 2) {x : Fin 3 → ℝ}
    (hx : x ∈ futureNullCone) : (g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x ∈ futureNullCone := by
  have he : ![1, 0, 0] ∈ upperSheet 2 := ⟨by rw [minkowskiForm_three]; simp, by simp⟩
  have h1 := (hg.1 _).2 he
  have h2 := minkowskiForm_mulVec hg ![1, 0, 0] x
  have h3 := minkowskiForm_mulVec hg x x
  rw [minkowskiForm_eq, minkowskiForm_eq, neg_inj] at h2 h3
  refine ⟨h3.trans hx.1, pos_of_pairing_pos ?_ h1.2 (h3.trans hx.1).ge (h2 ▸ ?_)⟩
  · have := h1.1
    rw [minkowskiForm_eq] at this
    linarith
  · simpa using hx.2

/-- The geodesic between the centres of two horocycles meets the first one in one point. -/
theorem horocycle_inter_idealGeodesic {x y : Fin 3 → ℝ} (hx : x ∈ futureNullCone)
    (hy : y ∈ futureNullCone) (h : 0 < mostlyMinusPairing x y) :
    horocycle x ∩ idealGeodesic x y =
      {(2⁻¹ : ℝ) • x + (mostlyMinusPairing x y)⁻¹ • y} := by
  have e : ∀ a b c d : ℝ, mostlyMinusPairing (a • x + b • y) (c • x + d • y) =
      (a * d + b * c) * mostlyMinusPairing x y := fun a b c d => by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hx.1,
      hy.1, pairing_comm y x]
    ring
  have e1 : ∀ a b : ℝ, mostlyMinusPairing (a • x + b • y) x = b * mostlyMinusPairing x y :=
    fun a b => by simpa using e a b 1 0
  refine Subset.antisymm ?_ (singleton_subset_iff.2 ?_)
  · rintro _ ⟨⟨h1, h2⟩, -, h3⟩
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 h3
    rw [e1] at h2
    have h4 := ((mem_quadricSheet_iff _).1 h1).1
    rw [e] at h4
    rw [mem_singleton_iff, eq_inv_of_mul_eq_one_left h2, (by linear_combination h4 / 2 - a * h2 :
      a = 2⁻¹)]
  · have h1 : (2⁻¹ : ℝ) • x + (mostlyMinusPairing x y)⁻¹ • y ∈
        SpaceForm.quadricSheet (-1 : SignType) 2 := by
      refine (mem_quadricSheet_iff _).2 ⟨?_, ?_⟩
      · rw [e]
        field_simp
        norm_num
      · exact add_pos (mul_pos (by norm_num) hx.2) (mul_pos (inv_pos.2 h) hy.2)
    exact ⟨⟨h1, by rw [e1, inv_mul_cancel₀ h.ne']⟩, h1, Submodule.mem_span_pair.2 ⟨_, _, rfl⟩⟩

/-- The formula for the signed distance of two horocycles. -/
theorem horocycleSignedDist_eq {x y : Fin 3 → ℝ} (hx : x ∈ futureNullCone)
    (hy : y ∈ futureNullCone) :
    horocycleSignedDist x y = Real.log (mostlyMinusPairing x y / 2) := by
  have h0 : 0 ≤ mostlyMinusPairing x y := by
    have h1 := hx.1
    have h2 := hy.1
    rw [mostlyMinusPairing_apply] at h1 h2 ⊢
    have h3 : (x 1 * y 1 + x 2 * y 2) ^ 2 ≤ (x 0 * y 0) ^ 2 := by
      nlinarith [sq_nonneg (x 1 * y 2 - x 2 * y 1)]
    have h4 := abs_le_of_sq_le_sq h3 (mul_pos hx.2 hy.2).le
    linarith [le_abs_self (x 1 * y 1 + x 2 * y 2)]
  rcases h0.lt_or_eq with h | h
  · have e : idealGeodesic x y = idealGeodesic y x := by
      rw [idealGeodesic, idealGeodesic, pair_comm]
    have key : ∀ r, IsHorocycleSignedDist x y r ↔ r = Real.log (mostlyMinusPairing x y / 2) := by
      intro r
      have h1 : 0 < mostlyMinusPairing y x := by rwa [pairing_comm]
      have hp := horocycle_inter_idealGeodesic hx hy h
      have hq := horocycle_inter_idealGeodesic hy hx h1
      rw [← e] at hq
      have hq1 := (hq.symm.subset (mem_singleton _)).1.1
      rw [IsHorocycleSignedDist, hp, hq]
      simp only [mem_singleton_iff, exists_eq_left]
      rw [horoball, mem_ofPred_eq, and_iff_right hq1, not_lt]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hx.1,
        hy.1, pairing_comm y x]
      set a := mostlyMinusPairing x y
      have h2 : Real.cosh (Real.log (a / 2)) = a / 4 + a⁻¹ := by
        rw [Real.cosh_log (by positivity)]
        field_simp
        ring
      have h3 : 2⁻¹ * (2⁻¹ * a + a⁻¹ * 0) + a⁻¹ * (2⁻¹ * 0 + a⁻¹ * a) =
          Real.cosh (Real.log (a / 2)) := by
        rw [h2]
        field_simp
        ring
      have h4 : 1 ≤ 2⁻¹ * a + a⁻¹ * 0 ↔ 0 ≤ Real.log (a / 2) := by
        rw [Real.log_nonneg_iff (by positivity), mul_zero, add_zero, div_eq_inv_mul]
      rw [h3, h4]
      refine ⟨fun ⟨h5, h6⟩ => ?_, fun h5 => h5 ▸ ⟨rfl, Iff.rfl⟩⟩
      have h7 : |r| = |Real.log (a / 2)| :=
        le_antisymm (Real.cosh_le_cosh.1 h5.le) (Real.cosh_le_cosh.1 h5.ge)
      rcases le_or_gt 0 r with h8 | h8
      · rwa [abs_of_nonneg h8, abs_of_nonneg (h6.1 h8)] at h7
      · rwa [abs_of_neg h8, abs_of_neg (not_le.1 (mt h6.2 h8.not_ge)), neg_inj] at h7
    have hu : ∃! r, IsHorocycleSignedDist x y r := ⟨_, (key _).2 rfl, fun r => (key r).1⟩
    rw [horocycleSignedDist, dif_pos hu]
    exact (key _).1 hu.exists.choose_spec
  · rw [← h, zero_div, Real.log_zero, horocycleSignedDist, dif_neg]
    rintro ⟨r, ⟨p, hp, -⟩, -⟩
    obtain ⟨h1, h2⟩ := hp.2
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 h2
    have h3 := ((mem_quadricSheet_iff _).1 h1).1
    have h4 := hx.1
    have h5 := hy.1
    simp only [mostlyMinusPairing_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h h3 h4 h5
    have h6 : a ^ 2 * (x 0 * x 0 - x 1 * x 1 - x 2 * x 2) +
        2 * a * b * (x 0 * y 0 - x 1 * y 1 - x 2 * y 2) +
        b ^ 2 * (y 0 * y 0 - y 1 * y 1 - y 2 * y 2) = 1 := by linear_combination h3
    rw [h4, h5, ← h] at h6
    norm_num at h6

theorem horocycleSignedDist_comm {x y : Fin 3 → ℝ} (hx : x ∈ futureNullCone)
    (hy : y ∈ futureNullCone) : horocycleSignedDist x y = horocycleSignedDist y x := by
  rw [horocycleSignedDist_eq hx hy, horocycleSignedDist_eq hy hx, pairing_comm]

theorem horocycleSignedDist_mulVec {g : GL (Fin 3) ℝ} (hg : g ∈ isometryGroup 2)
    {x y : Fin 3 → ℝ} (hx : x ∈ futureNullCone) (hy : y ∈ futureNullCone) :
    horocycleSignedDist ((g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x)
      ((g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ y) = horocycleSignedDist x y := by
  rw [horocycleSignedDist_eq hx hy, horocycleSignedDist_eq (mulVec_mem_futureNullCone hg hx)
    (mulVec_mem_futureNullCone hg hy), ← neg_neg (mostlyMinusPairing (_ *ᵥ x) _),
    ← minkowskiForm_eq, minkowskiForm_mulVec hg, minkowskiForm_eq, neg_neg]

/-- The lengths of the pieces of the horocycle of `x` between two points of one orbit. -/
def horocycleSteps (Γ : Subgroup (isometryGroup 2)) (x : Fin 3 → ℝ) : Set ℝ :=
  {s | ∃ g : Γ, g ≠ 1 ∧ (g.1.1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x = x ∧
    ∃ ξ ∈ horocycle x, s = √(minkowskiForm ((g.1.1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ξ - ξ)
      ((g.1.1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ξ - ξ))}

/-- Moving the horocycle towards its centre makes it shorter. -/
theorem horocycleSteps_smul (Γ : Subgroup (isometryGroup 2)) {x : Fin 3 → ℝ}
    (hx : x ∈ futureNullCone) {c : ℝ} (hc : 0 < c) :
    horocycleSteps Γ (c • x) = (c⁻¹ * ·) '' horocycleSteps Γ x := by
  have key : ∀ (c : ℝ), 0 < c → ∀ x ∈ futureNullCone, (c⁻¹ * ·) '' horocycleSteps Γ x ⊆
      horocycleSteps Γ (c • x) := by
    rintro c hc x hx _ ⟨_, ⟨g, hg, hgx, ξ, hξ, rfl⟩, rfl⟩
    refine ⟨g, hg, by rw [mulVec_smul, hgx], c⁻¹ • ξ + ((1 - c⁻¹ ^ 2) / (2 * c⁻¹)) • x, ?_, ?_⟩
    · have h1 := ((mem_quadricSheet_iff _).1 hξ.1).1
      have h2 := hξ.2
      have h3 := hx.1
      have ha := inv_pos.2 hc
      have h4 : mostlyMinusPairing (c⁻¹ • ξ + ((1 - c⁻¹ ^ 2) / (2 * c⁻¹)) • x) x = c⁻¹ := by
        rw [map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
          LinearMap.smul_apply, h2, h3, smul_zero, add_zero, smul_eq_mul, mul_one]
      have h5 : mostlyMinusPairing (c⁻¹ • ξ + ((1 - c⁻¹ ^ 2) / (2 * c⁻¹)) • x)
          (c⁻¹ • ξ + ((1 - c⁻¹ ^ 2) / (2 * c⁻¹)) • x) = 1 := by
        rw [map_add, map_smul, map_smul, h4, map_add, LinearMap.add_apply, map_smul, map_smul,
          LinearMap.smul_apply, LinearMap.smul_apply, h1, pairing_comm x ξ, h2]
        simp only [smul_eq_mul]
        field_simp
        ring
      refine ⟨(mem_quadricSheet_iff _).2 ⟨h5, pos_of_pairing_pos hx.1.ge hx.2
        (by rw [h5]; exact zero_le_one) (by rw [pairing_comm, h4]; exact ha)⟩, ?_⟩
      rw [map_smul, h4, smul_eq_mul, mul_inv_cancel₀ hc.ne']
    · have h1 : (g.1.1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
          (c⁻¹ • ξ + ((1 - c⁻¹ ^ 2) / (2 * c⁻¹)) • x) -
          (c⁻¹ • ξ + ((1 - c⁻¹ ^ 2) / (2 * c⁻¹)) • x) =
          c⁻¹ • ((g.1.1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ξ - ξ) := by
        rw [mulVec_add, mulVec_smul, mulVec_smul, hgx, smul_sub]
        abel
      rw [h1, minkowskiForm_eq (c⁻¹ • _), pairing_smul_smul, ← mul_neg, ← minkowskiForm_eq,
        Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self (inv_pos.2 hc).le]
  refine Subset.antisymm (fun s hs => ?_) (key c hc x hx)
  have h := key c⁻¹ (inv_pos.2 hc) (c • x) (smul_mem_futureNullCone hx hc)
    (mem_image_of_mem _ hs)
  rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul, inv_inv] at h
  exact ⟨c * s, h, inv_mul_cancel_left₀ hc.ne' s⟩

/-- Points of one orbit are equally far apart along the two horocycles of equivalent vectors. -/
theorem horocycleSteps_mulVec {Γ : Subgroup (isometryGroup 2)} (h : Γ) (x : Fin 3 → ℝ) :
    horocycleSteps Γ ((h.1.1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x) = horocycleSteps Γ x := by
  have key : ∀ (h : Γ) (x : Fin 3 → ℝ), horocycleSteps Γ x ⊆
      horocycleSteps Γ ((h.1.1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x) := by
    rintro h x _ ⟨g, hg, hgx, ξ, hξ, rfl⟩
    have e : ∀ v, (((h * g * h⁻¹ : Γ).1.1 : GL (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
        ((h.1.1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v) = (h.1.1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
          ((g.1.1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v) := fun v => by
      rw [mulVec_mulVec, mulVec_mulVec, ← Units.val_mul, ← Units.val_mul]
      congr 2
      show (h.1.1 * g.1.1 * h.1.1⁻¹) * h.1.1 = h.1.1 * g.1.1
      rw [inv_mul_cancel_right]
    refine ⟨h * g * h⁻¹, fun H => hg ?_, by rw [e, hgx], (h.1.1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ξ,
      ⟨?_, ?_⟩, ?_⟩
    · rwa [mul_inv_eq_one, mul_eq_left] at H
    · exact (mem_upperSheet_iff _).1
        ((h.1.2.1 _).2 ((mem_upperSheet_iff _).2 hξ.1))
    · rw [← neg_inj, ← minkowskiForm_eq, minkowskiForm_mulVec h.1.2, minkowskiForm_eq, hξ.2]
    · rw [e, ← mulVec_sub, minkowskiForm_mulVec h.1.2]
  refine Subset.antisymm (fun s hs => ?_) (key h x)
  have := key h⁻¹ _ hs
  rwa [mulVec_mulVec, ← Units.val_mul, ← Subgroup.coe_mul, ← Subgroup.coe_mul, inv_mul_cancel,
    Subgroup.coe_one, Subgroup.coe_one, Units.val_one, one_mulVec] at this

end ComplementaryLemmas

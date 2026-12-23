import Canon.Other.Proofs.Lemmas.Knot.CableSurface.Slide

/-!
# Vertical product neighbourhoods of level sets in a cable space

The rotation is slowed so that near the outer torus it only turns the meridian, while the level
function `u ^ k` times the `m`-th power of the gap angle keeps its rate. On the two values `1` and
`-1` of that function it runs in opposite directions: the union of the two level sets then has a
product neighbourhood that is vertical on the outer torus, with alternating directions.

## Main results

* `Canon.CableSurface.levelMap_verticalSlide`
* `Canon.CableSurface.isOpenEmbedding_verticalWidth`
* `Canon.CableSurface.verticalWidth_outer`
-/

noncomputable section

open Set Topology
open scoped Real

namespace Canon.CableSurface

variable (p : ℤ) (q : ℕ) (k : ℤ) (m : ℕ)

/-- The speed along the core: that of the rotation, stopped near the outer torus. -/
def verticalCoreSpeed (x : Circle × ℂ) : ℝ := q * (1 - slideWeight q x)

/-- The speed around the core. -/
def verticalDiscSpeed (x : Circle × ℂ) : ℝ :=
  p * (1 - slideWeight q x) + (k : ℝ) / m * slideWeight q x

/-- The flow that is the rotation near the pattern and turns the meridian near the outer torus. -/
def verticalSlide : Flow ℝ (Circle × ℂ) where
  toFun t x := (Circle.exp (verticalCoreSpeed q x * t) * x.1,
    (Circle.exp (verticalDiscSpeed p q k m x * t) : ℂ) * x.2)
  cont' := by
    unfold Function.uncurry verticalCoreSpeed verticalDiscSpeed slideWeight rise
    fun_prop
  map_add' s t x := by
    simp only [verticalCoreSpeed, verticalDiscSpeed, slideWeight, norm_mul, Circle.norm_coe,
      one_mul, mul_add, Circle.exp_add, Circle.coe_mul, mul_assoc]
  map_zero' x := by simp

theorem norm_verticalSlide (t : ℝ) (x : Circle × ℂ) :
    ‖(verticalSlide p q k m t x).2‖ = ‖x.2‖ := by
  simp [verticalSlide, -Circle.coe_exp, Circle.norm_coe]

/-- Where the weight is zero the flow is the rotation. -/
theorem verticalSlide_of_weight_eq_zero (t : ℝ) {x : Circle × ℂ} (h : slideWeight q x = 0) :
    verticalSlide p q k m t x = rotation p q t x := by
  simp [verticalSlide, rotation, verticalCoreSpeed, verticalDiscSpeed, h, -Circle.coe_exp]

/-- Where the weight is one the flow turns the meridian. -/
theorem verticalSlide_of_weight_eq_one (t : ℝ) {x : Circle × ℂ} (h : slideWeight q x = 1) :
    verticalSlide p q k m t x = (x.1, (Circle.exp ((k : ℝ) / m * t) : ℂ) * x.2) := by
  simp [verticalSlide, verticalCoreSpeed, verticalDiscSpeed, h]

theorem orbitCoord_verticalSlide (t : ℝ) (x : Circle × ℂ) :
    orbitCoord p q (verticalSlide p q k m t x) =
      (Circle.exp ((q * verticalDiscSpeed p q k m x - p * verticalCoreSpeed q x) * t) : ℂ) *
        orbitCoord p q x := by
  show (2 * ((Circle.exp (verticalDiscSpeed p q k m x * t) : ℂ) * x.2)) ^ q *
    (((Circle.exp (verticalCoreSpeed q x * t) * x.1) ^ (-p) : Circle) : ℂ) = _
  have h : Circle.exp (verticalDiscSpeed p q k m x * t) ^ q *
      Circle.exp (verticalCoreSpeed q x * t) ^ (-p) =
      Circle.exp ((q * verticalDiscSpeed p q k m x - p * verticalCoreSpeed q x) * t) := by
    rw [← Circle.exp_natCast_mul, ← Circle.exp_intCast_mul, ← Circle.exp_add]
    push_cast
    ring_nf
  rw [← h, mul_zpow, orbitCoord, Circle.coe_mul, Circle.coe_mul, Circle.coe_pow, mul_pow, mul_pow,
    mul_pow]
  ring

theorem isInvariant_space_verticalSlide :
    IsInvariant (verticalSlide p q k m) (space p q) := by
  intro t x hx
  refine ⟨(norm_verticalSlide p q k m t x).trans_le hx.1, ?_⟩
  by_cases h : slideWeight q x = 0
  · rw [verticalSlide_of_weight_eq_zero p q k m t h, orbitCoord_rotation]
    exact hx.2
  · have h2 := two_lt_of_slideWeight_ne_zero p q h
    have h3 := norm_sub_norm_le (orbitCoord p q (verticalSlide p q k m t x)) 1
    rw [norm_one, orbitCoord_verticalSlide, norm_mul, Circle.norm_coe, one_mul] at h3
    rw [orbitCoord_verticalSlide]
    linarith

variable {p q k m}

/-- The level function turns at the rate `q k` along the flow. -/
theorem levelMap_verticalSlide (hm : 0 < m) (t : ℝ) (x : space p q) :
    levelMap p q k m ((verticalSlide p q k m).restrict
      (isInvariant_space_verticalSlide p q k m) t x) =
      Circle.exp ((q * k : ℤ) * t) * levelMap p q k m x := by
  by_cases h : slideWeight q x.1 = 0
  · rw [← levelMap_rotation p q k m t x]
    exact congrArg _ (Subtype.ext (verticalSlide_of_weight_eq_zero p q k m t h))
  have h2 := two_lt_of_slideWeight_ne_zero p q h
  set s := (q * verticalDiscSpeed p q k m x.1 - p * verticalCoreSpeed q x.1) * t
  have hg : gapAngle p q ((verticalSlide p q k m).restrict
      (isInvariant_space_verticalSlide p q k m) t x) = Circle.exp s * gapAngle p q x := by
    refine Circle.ext ?_
    show gap (orbitCoord p q (verticalSlide p q k m t x.1)) /
        (‖gap (orbitCoord p q (verticalSlide p q k m t x.1))‖ : ℂ) =
      (Circle.exp s : ℂ) * (gap (orbitCoord p q x.1) / (‖gap (orbitCoord p q x.1)‖ : ℂ))
    rw [orbitCoord_verticalSlide, gap_of_large h2.le,
      gap_of_large (by rw [norm_mul, Circle.norm_coe, one_mul]; exact h2.le), norm_mul,
      Circle.norm_coe, one_mul, mul_div_assoc]
  show (Circle.exp (verticalCoreSpeed q x.1 * t) * x.1.1) ^ k * gapAngle p q _ ^ (m : ℤ) = _
  rw [hg, mul_zpow, mul_zpow, ← Circle.exp_intCast_mul, ← Circle.exp_intCast_mul,
    mul_mul_mul_comm, ← Circle.exp_add]
  show _ = Circle.exp _ * (x.1.1 ^ k * gapAngle p q x ^ (m : ℤ))
  congr 2
  have hm' : (m : ℝ) ≠ 0 := by positivity
  simp only [s, verticalCoreSpeed, verticalDiscSpeed]
  push_cast
  field_simp
  ring

/-- The doubled level function is a square. -/
theorem levelMap_two_mul (x : space p q) :
    levelMap p q (2 * k) (2 * m : ℕ) x = levelMap p q k m x ^ 2 := by
  show x.1.1 ^ (2 * k) * gapAngle p q x ^ ((2 * m : ℕ) : ℤ) =
    (x.1.1 ^ k * gapAngle p q x ^ (m : ℤ)) ^ 2
  rw [mul_pow, ← zpow_natCast (x.1.1 ^ k), ← zpow_natCast (gapAngle p q x ^ (m : ℤ)), ← zpow_mul,
    ← zpow_mul]
  congr 2 <;> push_cast <;> ring

/-- On the union of the levels `1` and `-1` the level function is real. -/
theorem levelMap_eq_re {x : space p q} (hx : levelMap p q (2 * k) (2 * m : ℕ) x = 1) :
    ((levelMap p q k m x : Circle) : ℂ) = ((levelMap p q k m x : Circle) : ℂ).re ∧
      |((levelMap p q k m x : Circle) : ℂ).re| = 1 := by
  have h : ((levelMap p q k m x : Circle) : ℂ) ^ 2 = 1 := by
    rw [← Circle.coe_pow, ← levelMap_two_mul, hx, Circle.coe_one]
  rcases sq_eq_one_iff.1 h with h | h <;> rw [h] <;> simp

variable (p q k m) in
/-- The product neighbourhood of the levels `1` and `-1`: the flow, run forwards on the level `1`
and backwards on the level `-1`. -/
def verticalWidth (κ : ℝ)
    (y : (levelMap p q (2 * k) (2 * m : ℕ) ⁻¹' {1}) × Ioo (-1 : ℝ) 1) : space p q :=
  (verticalSlide p q k m).restrict (isInvariant_space_verticalSlide p q k m)
    (((levelMap p q k m y.1.1 : Circle) : ℂ).re * (κ * m / k) * y.2) y.1.1

variable {κ : ℝ}

theorem verticalWidth_zero (y : levelMap p q (2 * k) (2 * m : ℕ) ⁻¹' {1}) :
    verticalWidth p q k m κ (y, ⟨0, by simp⟩) = y := by
  rw [verticalWidth, mul_zero]
  exact Flow.map_zero_apply _ _

theorem norm_verticalWidth
    (y : (levelMap p q (2 * k) (2 * m : ℕ) ⁻¹' {1}) × Ioo (-1 : ℝ) 1) :
    ‖(verticalWidth p q k m κ y).1.2‖ = ‖y.1.1.1.2‖ :=
  norm_verticalSlide _ _ _ _ _ _

variable (hq : 1 ≤ q) (hk : k ≠ 0) (hm : 0 < m)

include hk hm in
/-- Near the outer torus the product neighbourhood turns the meridian at the speeds `κ` and
`-κ`. -/
theorem verticalWidth_outer (hq2 : 2 ≤ q)
    (y : (levelMap p q (2 * k) (2 * m : ℕ) ⁻¹' {1}) × Ioo (-1 : ℝ) 1)
    (hy : ‖y.1.1.1.2‖ = 1) :
    (verticalWidth p q k m κ y).1 = (y.1.1.1.1, (Circle.exp
      (((levelMap p q k m y.1.1 : Circle) : ℂ).re * κ * y.2) : ℂ) * y.1.1.1.2) := by
  show verticalSlide p q k m _ y.1.1.1 = _
  rw [verticalSlide_of_weight_eq_one p q k m _ (slideWeight_of_norm_eq_one q hq2 hy)]
  have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.2 hk
  have hm' : (m : ℝ) ≠ 0 := by positivity
  congr 4
  field_simp

include hk hm in
/-- The level function on the product neighbourhood. -/
theorem levelMap_verticalWidth
    (y : (levelMap p q (2 * k) (2 * m : ℕ) ⁻¹' {1}) × Ioo (-1 : ℝ) 1) :
    levelMap p q k m (verticalWidth p q k m κ y) =
      Circle.exp (q * m * κ * (((levelMap p q k m y.1.1 : Circle) : ℂ).re * y.2)) *
        levelMap p q k m y.1.1 := by
  rw [verticalWidth, levelMap_verticalSlide hm]
  congr 2
  have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.2 hk
  push_cast
  field_simp

include hq hk hm in
theorem injective_verticalWidth (hκ : 0 < κ) (hκ' : q * m * κ ≤ π / 2) :
    Function.Injective (verticalWidth p q k m κ) := by
  rintro ⟨y, t⟩ ⟨y', t'⟩ h
  obtain ⟨hy, hy1⟩ := levelMap_eq_re y.2
  obtain ⟨hy', hy1'⟩ := levelMap_eq_re y'.2
  set σ := ((levelMap p q k m y.1 : Circle) : ℂ).re
  set σ' := ((levelMap p q k m y'.1 : Circle) : ℂ).re
  have hc : 0 < (q : ℝ) * m * κ := by positivity
  have hb : ∀ (s : ℝ) (t : Ioo (-1 : ℝ) 1), |s| = 1 →
      |q * m * κ * (s * (t : ℝ))| < π / 2 := fun s t hs => by
    rw [abs_mul, abs_mul s, hs, one_mul, abs_of_pos hc]
    exact (mul_lt_of_lt_one_right hc (abs_lt.2 t.2)).trans_le hκ'
  have e := congrArg (levelMap p q k m) h
  rw [levelMap_verticalWidth hk hm, levelMap_verticalWidth hk hm] at e
  have hcos : ∀ (s : ℝ) (t : Ioo (-1 : ℝ) 1), |s| = 1 →
      0 < Real.cos (q * m * κ * (s * (t : ℝ))) := fun s t hs =>
    Real.cos_pos_of_mem_Ioo (abs_lt.1 (hb s t hs))
  have hre : Real.cos (q * m * κ * (σ * (t : ℝ))) * σ =
      Real.cos (q * m * κ * (σ' * (t' : ℝ))) * σ' := by
    have := congrArg (fun z : Circle => (z : ℂ).re) e
    simp only [Circle.coe_mul] at this
    rw [hy, hy'] at this
    simpa [Circle.coe_exp, Complex.exp_re] using this
  have hσ : σ = σ' := by
    have A := hcos σ t hy1
    have B := hcos σ' t' hy1'
    rcases (abs_eq zero_le_one).1 hy1 with h1 | h1 <;>
      rcases (abs_eq zero_le_one).1 hy1' with h2 | h2 <;>
      rw [h1] at hre A ⊢ <;> rw [h2] at hre B ⊢
    all_goals linarith
  have hg : levelMap p q k m y.1 = levelMap p q k m y'.1 :=
    Circle.ext (by rw [hy, hy', hσ])
  change Circle.exp (q * m * κ * (σ * (t : ℝ))) * _ =
    Circle.exp (q * m * κ * (σ' * (t' : ℝ))) * _ at e
  rw [hg, mul_left_inj, ← div_eq_one, ← Circle.exp_sub] at e
  have h0 := eq_zero_of_exp_eq_one e (by
    have := hb σ t hy1
    have := hb σ' t' hy1'
    exact (abs_sub _ _).trans_lt (by linarith [Real.pi_pos]))
  rw [← hσ, sub_eq_zero] at h0
  have hσ0 : σ ≠ 0 := fun h => by simp [h] at hy1
  obtain rfl : t = t' := Subtype.ext (mul_left_cancel₀ hσ0 (mul_left_cancel₀ hc.ne' h0))
  simp only [verticalWidth, hg] at h
  exact Prod.ext (Subtype.ext ((((verticalSlide p q k m).restrict
    (isInvariant_space_verticalSlide p q k m)).toHomeomorph _).injective h)) rfl

include hq hk hm in
/-- The product neighbourhood is open. -/
theorem isOpenEmbedding_verticalWidth (hκ : 0 < κ) (hκ' : q * m * κ ≤ π / 2) :
    IsOpenEmbedding (verticalWidth p q k m κ) := by
  set φ := (verticalSlide p q k m).restrict (isInvariant_space_verticalSlide p q k m)
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  have hk0 : (k : ℝ) ≠ 0 := Int.cast_ne_zero.2 hk
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have cov := FlowLevel.isCoveringMap_flow (φ := φ) (h := levelMap p q (2 * k) (2 * m : ℕ))
    (v := 1) (c := 2 * ((q * k : ℤ) : ℝ)) (by push_cast; simp [hq0, hk0]) (fun t x => by
      rw [levelMap_two_mul, levelMap_two_mul, levelMap_verticalSlide hm, mul_pow,
        ← Circle.exp_natCast_mul]
      push_cast
      ring_nf)
  set σ : (levelMap p q (2 * k) (2 * m : ℕ) ⁻¹' {1}) → ℝ := fun y =>
    ((levelMap p q k m y.1 : Circle) : ℂ).re * (κ * m / k)
  have hσc : Continuous σ := ((Complex.continuous_re.comp (continuous_subtype_val.comp
    ((levelMap p q k m).continuous.comp continuous_subtype_val))).mul continuous_const)
  have hσ : ∀ y, σ y ≠ 0 := fun y => by
    refine mul_ne_zero (fun h => ?_) (div_ne_zero (mul_ne_zero hκ.ne' hm0) hk0)
    have := (levelMap_eq_re y.2).2
    rw [h, abs_zero] at this
    exact zero_ne_one this
  let e : (levelMap p q (2 * k) (2 * m : ℕ) ⁻¹' {1}) × ℝ ≃ₜ
      (levelMap p q (2 * k) (2 * m : ℕ) ⁻¹' {1}) × ℝ :=
    { toFun := fun y => (y.1, σ y.1 * y.2)
      invFun := fun y => (y.1, y.2 / σ y.1)
      left_inv := fun y => by simp [mul_div_cancel_left₀ _ (hσ y.1)]
      right_inv := fun y => by simp [mul_div_cancel₀ _ (hσ y.1)]
      continuous_toFun := continuous_fst.prodMk ((hσc.comp continuous_fst).mul continuous_snd)
      continuous_invFun := continuous_fst.prodMk
        (continuous_snd.div (hσc.comp continuous_fst) fun y => hσ y.1) }
  exact ((cov.isLocalHomeomorph.comp e.isLocalHomeomorph).comp
    (IsOpenEmbedding.id.prodMap isOpen_Ioo.isOpenEmbedding_subtypeVal).isLocalHomeomorph)
      |>.isOpenEmbedding_of_injective (injective_verticalWidth hq hk hm hκ hκ')

end Canon.CableSurface

end

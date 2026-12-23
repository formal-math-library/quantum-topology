/-
The horoballs at the cusps of a discrete group.
-/
import Canon.Lemmas.ComplementaryLemmas.CuspEnds.Parabolic

/-!
# The horoballs at the cusps of a discrete group

A cusp of a discrete group of isometries of the hyperbolic plane is a null vector of the future
which a non-trivial element fixes. The points `ξ` of the plane whose product with a null vector `x`
lies between `-ε` and `0` form a horoball at `x`.

## Main results

For a discrete group without torsion:

* `ComplementaryLemmas.CuspEnds.IsCusp.exists_form_eq_zero`: small horoballs at the translates of a cusp
  and at another cusp are disjoint, or the cusps have the same direction.
* `ComplementaryLemmas.CuspEnds.IsCusp.exists_height_le`: the part of a horoball between two horocycles is
  compact up to the stabiliser of the cusp.
-/

noncomputable section

open Hyperboloid Matrix Set Topology Filter

namespace ComplementaryLemmas.CuspEnds

attribute [local instance] sheetAction

/-- The origin of the upper sheet. -/
abbrev origin : upperSheet 2 := ⟨![1, 0, 0], by constructor <;> simp [form_apply]⟩

/-- The height of a point of the upper sheet is continuous. -/
theorem continuous_height : Continuous fun ξ : upperSheet 2 => ξ.1 0 :=
  (continuous_apply 0).comp continuous_subtype_val

/-- The part of the upper sheet below a given height is compact. -/
theorem isCompact_setOf_le (c : ℝ) : IsCompact {ξ : upperSheet 2 | ξ.1 0 ≤ c} := by
  have h := isClosed_upperSheet.isClosedEmbedding_subtypeVal.isCompact_preimage
    (isCompact_univ_pi fun _ : Fin 3 => isCompact_Icc (a := -c) (b := c))
  refine h.of_isClosed_subset (isClosed_le continuous_height continuous_const) fun ξ hξ i _ => ?_
  exact abs_le.1 ((abs_apply_le ξ.2 i).trans hξ)

/-- The origin is the only point of height one, and the other points are higher. -/
theorem one_lt_height {ξ : upperSheet 2} (h : ξ ≠ origin) : 1 < ξ.1 0 := by
  have h1 := ξ.2.1
  have h2 := ξ.2.2
  simp only [form_apply] at h1
  by_contra! h3
  have h4 : ξ.1 1 = 0 ∧ ξ.1 2 = 0 := by
    constructor <;> nlinarith [sq_nonneg (ξ.1 1), sq_nonneg (ξ.1 2)]
  refine h (Subtype.ext (funext fun i => ?_))
  rw [h4.1, h4.2] at h1
  fin_cases i
  · show ξ.1 0 = 1
    nlinarith
  · exact h4.1
  · exact h4.2

/-- Two null vectors of the future whose product is zero are multiples of each other. -/
theorem exists_smul_eq_of_form_eq_zero {x y : Fin 3 → ℝ} (hx : minkowskiForm (n := 2) x x = 0)
    (hx0 : 0 < x 0) (hy : minkowskiForm (n := 2) y y = 0) (hy0 : 0 < y 0)
    (h : minkowskiForm (n := 2) x y = 0) : ∃ s : ℝ, 0 < s ∧ x = s • y := by
  have h1 := two_mul_apply_zero hy x
  rw [h, hx] at h1
  have h2 : area y x = 0 := by nlinarith
  refine ⟨x 0 / y 0, by positivity, funext fun i => ?_⟩
  simp only [form_apply, area, Pi.smul_apply, smul_eq_mul] at h h2 hy ⊢
  have h3 : y 0 * (y 0 * x 1) = y 0 * (x 0 * y 1) := by
    linear_combination -x 1 * hy + y 1 * h - y 2 * h2
  have h4 : y 0 * (y 0 * x 2) = y 0 * (x 0 * y 2) := by
    linear_combination -x 2 * hy + y 2 * h + y 1 * h2
  fin_cases i
  · exact (div_mul_cancel₀ (x 0) hy0.ne').symm
  · rw [div_mul_eq_mul_div, eq_div_iff hy0.ne', mul_comm]
    exact mul_left_cancel₀ hy0.ne' h3
  · rw [div_mul_eq_mul_div, eq_div_iff hy0.ne', mul_comm]
    exact mul_left_cancel₀ hy0.ne' h4

/-- The product of a point of the upper sheet and a null vector of the future is negative. -/
theorem form_neg {ξ x : Fin 3 → ℝ} (hξ : ξ ∈ upperSheet 2) (hx : minkowskiForm (n := 2) x x = 0)
    (hx0 : 0 < x 0) : minkowskiForm (n := 2) ξ x < 0 :=
  neg_pos.1 (pos_of_mul_pos_right (hx0.trans_le (apply_zero_le hξ hx.le hx0))
    (by linarith [hξ.2]))

/-- A vector at right angles to a point of the upper sheet has no negative square. -/
theorem form_self_nonneg {ξ w : Fin 3 → ℝ} (hξ : ξ ∈ upperSheet 2)
    (h : minkowskiForm (n := 2) w ξ = 0) : 0 ≤ minkowskiForm (n := 2) w w := by
  have h1 := hξ.1
  simp only [form_apply] at h h1 ⊢
  have h2 : ξ 0 ^ 2 * (-(w 0 * w 0) + (w 1 * w 1 + w 2 * w 2)) =
      w 1 ^ 2 + w 2 ^ 2 + (w 1 * ξ 2 - w 2 * ξ 1) ^ 2 := by
    linear_combination (w 0 * ξ 0 + w 1 * ξ 1 + w 2 * ξ 2) * h - (w 1 ^ 2 + w 2 ^ 2) * h1
  exact nonneg_of_mul_nonneg_right (h2.ge.trans' (by positivity)) (pow_pos hξ.2 2)

/-- The product of two null vectors is bounded by their products with a point of the upper sheet. -/
theorem neg_form_le {ξ x y : Fin 3 → ℝ} (hξ : ξ ∈ upperSheet 2)
    (hx : minkowskiForm (n := 2) x x = 0) (hx0 : 0 < x 0) (hy : minkowskiForm (n := 2) y y = 0)
    (hy0 : 0 < y 0) : -minkowskiForm (n := 2) x y ≤
      2 * minkowskiForm (n := 2) ξ x * minkowskiForm (n := 2) ξ y := by
  have ha := form_neg hξ hx hx0
  have hb := form_neg hξ hy hy0
  obtain ⟨a, ha'⟩ : ∃ a, minkowskiForm (n := 2) ξ x = a := ⟨_, rfl⟩
  obtain ⟨b, hb'⟩ : ∃ b, minkowskiForm (n := 2) ξ y = b := ⟨_, rfl⟩
  rw [ha'] at ha ⊢
  rw [hb'] at hb ⊢
  have h1 := hξ.1
  have h := form_self_nonneg (w := b • x + a • y + (2 * a * b) • ξ) hξ (by
    simp only [form_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha' hb' h1 ⊢
    linear_combination b * ha' + a * hb' + 2 * a * b * h1)
  have h2 : minkowskiForm (n := 2) (b • x + a • y + (2 * a * b) • ξ)
      (b • x + a • y + (2 * a * b) • ξ) =
        2 * (a * b) * (minkowskiForm (n := 2) x y + 2 * a * b) := by
    simp only [form_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha' hb' h1 hx hy ⊢
    linear_combination b ^ 2 * hx + a ^ 2 * hy + 4 * a ^ 2 * b ^ 2 * h1 +
      4 * a * b ^ 2 * ha' + 4 * a ^ 2 * b * hb'
  rw [h2] at h
  linarith [nonneg_of_mul_nonneg_right h (by nlinarith)]

/-- A vector of the future light cone that is fixed by a non-trivial element of the group. -/
structure IsCusp (Γ : Subgroup (isometryGroup 2)) (x : Fin 3 → ℝ) : Prop where
  /-- The vector is null. -/
  null : minkowskiForm (n := 2) x x = 0
  /-- The vector lies in the future. -/
  pos : 0 < x 0
  /-- The vector is fixed by a non-trivial element. -/
  exists_fix : ∃ g : Γ, g ≠ 1 ∧ g.1.1.1 *ᵥ x = x

/-- The powers of a shear. -/
theorem area_zpow {Γ : Subgroup (isometryGroup 2)} {x : Fin 3 → ℝ} {g : Γ} {β : ℝ}
    (hgx : g.1.1.1 *ᵥ x = x)
    (hβ : ∀ v, area x (g.1.1.1 *ᵥ v) = area x v + β * minkowskiForm (n := 2) v x) (k : ℤ)
    (v : Fin 3 → ℝ) :
    area x ((g ^ k).1.1.1 *ᵥ v) = area x v + k * β * minkowskiForm (n := 2) v x := by
  have hform : ∀ v, minkowskiForm (n := 2) (g.1.1.1 *ᵥ v) x = minkowskiForm (n := 2) v x :=
    fun v => by
      have := minkowskiForm_mulVec_eq g.1.2 v x
      rwa [hgx] at this
  induction k generalizing v with
  | zero =>
    rw [zpow_zero, Int.cast_zero, zero_mul, zero_mul, add_zero]
    exact congrArg _ (one_mulVec v)
  | succ k ih =>
    rw [zpow_add_one]
    have h : (g ^ (k : ℤ) * g).1.1.1 *ᵥ v = (g ^ (k : ℤ)).1.1.1 *ᵥ (g.1.1.1 *ᵥ v) :=
      (mulVec_mulVec ..).symm
    rw [h, ih, hβ, hform]
    push_cast
    ring
  | pred k ih =>
    rw [zpow_sub_one]
    have h : (g ^ (-(k : ℤ)) * g⁻¹).1.1.1 *ᵥ v = (g ^ (-(k : ℤ))).1.1.1 *ᵥ (g⁻¹.1.1.1 *ᵥ v) :=
      (mulVec_mulVec ..).symm
    have h1 : g.1.1.1 *ᵥ (g⁻¹.1.1.1 *ᵥ v) = v := by
      rw [mulVec_mulVec]
      exact (congrArg (fun A : GL (Fin 3) ℝ => A.1 *ᵥ v) (mul_inv_cancel g.1.1)).trans
        (one_mulVec v)
    have h2 := hβ (g⁻¹.1.1.1 *ᵥ v)
    have h3 := hform (g⁻¹.1.1.1 *ᵥ v)
    rw [h1] at h2 h3
    rw [h, ih, h2, h3]
    push_cast
    ring

/-- A power of a shear moves a vector along its horocycle to a bounded place. -/
theorem exists_abs_area_le {Γ : Subgroup (isometryGroup 2)} {x : Fin 3 → ℝ} {g : Γ} {β : ℝ}
    (hgx : g.1.1.1 *ᵥ x = x)
    (hβ : ∀ v, area x (g.1.1.1 *ᵥ v) = area x v + β * minkowskiForm (n := 2) v x) (hβ0 : β ≠ 0)
    {v : Fin 3 → ℝ} (hv : minkowskiForm (n := 2) v x ≠ 0) :
    ∃ k : ℤ, |area x ((g ^ k).1.1.1 *ᵥ v)| ≤ |β * minkowskiForm (n := 2) v x| := by
  have hq : β * minkowskiForm (n := 2) v x ≠ 0 := mul_ne_zero hβ0 hv
  refine ⟨-round (area x v / (β * minkowskiForm (n := 2) v x)), ?_⟩
  have h1 := abs_sub_round (area x v / (β * minkowskiForm (n := 2) v x))
  have h2 : area x ((g ^ (-round (area x v / (β * minkowskiForm (n := 2) v x)))).1.1.1 *ᵥ v) =
      (area x v / (β * minkowskiForm (n := 2) v x) -
        round (area x v / (β * minkowskiForm (n := 2) v x))) *
          (β * minkowskiForm (n := 2) v x) := by
    rw [area_zpow hgx hβ]
    push_cast
    field_simp
    ring
  rw [h2, abs_mul]
  nlinarith [abs_nonneg (β * minkowskiForm (n := 2) v x)]

/-- The powers of an element with a fixed vector fix it. -/
theorem zpow_mulVec_eq {Γ : Subgroup (isometryGroup 2)} {x : Fin 3 → ℝ} {g : Γ}
    (hgx : g.1.1.1 *ᵥ x = x) (k : ℤ) : (g ^ k).1.1.1 *ᵥ x = x := by
  let S : Subgroup Γ :=
    { carrier := {g | g.1.1.1 *ᵥ x = x}
      one_mem' := one_mulVec x
      mul_mem' := fun {a b} ha hb => by
        have h : (a * b).1.1.1 *ᵥ x = a.1.1.1 *ᵥ (b.1.1.1 *ᵥ x) := (mulVec_mulVec ..).symm
        rw [mem_ofPred_eq, h, hb, ha]
      inv_mem' := fun {a} ha => by
        have h : (a⁻¹ * a).1.1.1 *ᵥ x = a⁻¹.1.1.1 *ᵥ (a.1.1.1 *ᵥ x) := (mulVec_mulVec ..).symm
        rw [ha, inv_mul_cancel] at h
        exact h.symm.trans (one_mulVec x) }
  exact S.zpow_mem hgx k

variable {Γ : Subgroup (isometryGroup 2)} [DiscreteTopology Γ]
  (hΓ : ∀ g : Γ, IsOfFinOrder g → g = 1) {x y : Fin 3 → ℝ}

include hΓ

/-- The elements of a discrete group without torsion move the origin by a distance that is bounded
from below. -/
theorem exists_one_add_le : ∃ δ : ℝ, 0 < δ ∧ ∀ g : Γ, g ≠ 1 → 1 + δ ≤ (g • origin).1 0 := by
  have := properlyDiscontinuousSMul_sheet Γ
  have := (isQuotientCoveringMap_sheet Γ hΓ).isCancelSMul
  have hfin := ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := Γ)
    (isCompact_singleton (x := origin)) (isCompact_setOf_le 2)
  have hT : IsClosed ((fun g : Γ => (g • origin).1 0) ''
      ({g | ((g • ·) '' {origin} ∩ {ξ | ξ.1 0 ≤ 2}).Nonempty} \ {1})) :=
    (hfin.sdiff.image _).isClosed
  have h1 : (1 : ℝ) ∉ (fun g : Γ => (g • origin).1 0) ''
      ({g | ((g • ·) '' {origin} ∩ {ξ | ξ.1 0 ≤ 2}).Nonempty} \ {1}) := by
    rintro ⟨g, ⟨-, hg⟩, h⟩
    refine (one_lt_height fun h2 => hg ?_).ne' h
    exact isCancelSMul_iff_eq_one_of_smul_eq.1 ‹_› g origin h2
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hT.isOpen_compl.mem_nhds h1)
  refine ⟨min ε 1, lt_min hε one_pos, fun g hg => ?_⟩
  by_contra! h
  have h2 : 1 < (g • origin).1 0 :=
    one_lt_height fun h2 => hg (isCancelSMul_iff_eq_one_of_smul_eq.1 ‹_› g origin h2)
  have h3 : (g • origin).1 0 ∈ Metric.ball 1 ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
    linarith [min_le_left ε 1]
  have h4 : (g • origin).1 0 ≤ 2 := by linarith [min_le_right ε 1]
  exact hball h3 ⟨g, ⟨⟨g • origin, ⟨origin, rfl, rfl⟩, h4⟩, hg⟩, rfl⟩

/-- The group contains a non-trivial shear along the horocycles at a cusp. -/
theorem IsCusp.exists_shear (hx : IsCusp Γ x) : ∃ (g : Γ) (β : ℝ), β ≠ 0 ∧ g ≠ 1 ∧
    g.1.1.1 *ᵥ x = x ∧
      ∀ v, area x (g.1.1.1 *ᵥ v) = area x v + β * minkowskiForm (n := 2) v x := by
  obtain ⟨g, hg, hgx⟩ := hx.exists_fix
  obtain ⟨β, hβ⟩ := exists_area_mulVec g.1.2 hx.null hx.pos.ne' hgx
  refine ⟨g, β, fun h0 => ?_, hg, hgx, hβ⟩
  obtain ⟨δ, hδ, h⟩ := exists_one_add_le hΓ
  have h1 := sq_mul_form_sub g.1.2 hx.null hgx hβ origin.1
  have h2 : 1 + δ ≤ (g.1.1.1 *ᵥ origin.1) 0 := h g hg
  rw [h0] at h1
  simp only [form_apply, cons_val] at h1
  have h3 : 0 < x 0 ^ 2 := pow_pos hx.pos 2
  nlinarith

/-- The translates of a cusp vector stay away from zero. -/
theorem IsCusp.exists_le_apply_zero (hx : IsCusp Γ x) :
    ∃ c : ℝ, 0 < c ∧ ∀ γ : Γ, c ≤ (γ.1.1.1 *ᵥ x) 0 := by
  obtain ⟨δ, hδ, h⟩ := exists_one_add_le hΓ
  obtain ⟨g, β, hβ0, hg, hgx, hβ⟩ := hx.exists_shear hΓ
  have hx0 := hx.pos
  refine ⟨√(2 * x 0 ^ 2 * δ) / |β|, by positivity, fun γ => ?_⟩
  have hpos := mulVec_zero_pos γ.1.2 hx.null.le hx.pos
  have h1 := h (γ * g * γ⁻¹) (by simpa using hg)
  have h2 := sq_mul_form_sub g.1.2 hx.null hgx hβ (γ⁻¹ • origin).1
  have h3 := minkowskiForm_mulVec_eq γ.1.2 (γ⁻¹ • origin).1 x
  have h4 := minkowskiForm_mulVec_eq γ.1.2 (γ⁻¹ • origin).1 (g • γ⁻¹ • origin).1
  have e1 : γ.1.1.1 *ᵥ (γ⁻¹ • origin).1 = origin.1 := congrArg Subtype.val (smul_inv_smul γ origin)
  have e2 : γ.1.1.1 *ᵥ (g • γ⁻¹ • origin).1 = ((γ * g * γ⁻¹) • origin).1 :=
    congrArg Subtype.val (show γ • g • γ⁻¹ • origin = _ by rw [mul_smul, mul_smul])
  rw [e1] at h3 h4
  rw [e2] at h4
  have h5 : minkowskiForm (n := 2) (γ⁻¹ • origin).1 (g.1.1.1 *ᵥ (γ⁻¹ • origin).1) =
    -((γ * g * γ⁻¹) • origin).1 0 := h4.symm.trans (by simp [form_apply])
  have h6 : minkowskiForm (n := 2) (γ⁻¹ • origin).1 x = -(γ.1.1.1 *ᵥ x) 0 :=
    h3.symm.trans (by simp [form_apply])
  rw [h5, h6, (γ⁻¹ • origin).2.1] at h2
  rw [div_le_iff₀ (abs_pos.2 hβ0)]
  refine (Real.sqrt_le_sqrt (y := ((γ.1.1.1 *ᵥ x) 0 * |β|) ^ 2) ?_).trans_eq
    (Real.sqrt_sq (by positivity))
  rw [mul_pow, sq_abs]
  nlinarith [pow_pos hx0 2]

/-- **The horoballs at the cusps are disjoint** when they are small: the translates of a cusp vector
`x` that are not multiples of a cusp vector `y` have a product with `y` that is bounded from
below. -/
theorem IsCusp.exists_form_eq_zero (hx : IsCusp Γ x) (hy : IsCusp Γ y) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ γ : Γ, -minkowskiForm (n := 2) (γ.1.1.1 *ᵥ x) y < ε →
      minkowskiForm (n := 2) (γ.1.1.1 *ᵥ x) y = 0 := by
  obtain ⟨c, hc, hc'⟩ := hx.exists_le_apply_zero hΓ
  obtain ⟨g, β, hβ0, hg, hgy, hβ⟩ := hy.exists_shear hΓ
  have hy0 := hy.pos
  refine ⟨2 * y 0 * c / (1 + β ^ 2), by positivity, fun γ h => ?_⟩
  by_contra hne
  have hz : minkowskiForm (n := 2) (γ.1.1.1 *ᵥ x) (γ.1.1.1 *ᵥ x) = 0 :=
    (minkowskiForm_mulVec_eq γ.1.2 x x).trans hx.null
  have hz0 := hc.trans_le (hc' γ)
  have h1 := two_mul_apply_zero hy.null (γ.1.1.1 *ᵥ x)
  set z := γ.1.1.1 *ᵥ x with hzdef
  obtain ⟨k, hk⟩ := exists_abs_area_le hgy hβ hβ0 hne
  have h2 : c ≤ ((g ^ k).1.1.1 *ᵥ z) 0 := by
    have h := hc' (g ^ k * γ)
    rwa [show (g ^ k * γ).1.1.1 *ᵥ x = (g ^ k).1.1.1 *ᵥ z from (mulVec_mulVec ..).symm] at h
  have h3 := minkowskiForm_mulVec_eq (g ^ k).1.2 z y
  have h4 := minkowskiForm_mulVec_eq (g ^ k).1.2 z z
  have h5 := two_mul_apply_zero hy.null ((g ^ k).1.1.1 *ᵥ z)
  rw [zpow_mulVec_eq hgy] at h3
  rw [h3, h4, hz] at h5
  rw [hz] at h1
  have hb : 0 < -minkowskiForm (n := 2) z y := by
    have : 0 < minkowskiForm (n := 2) z y ^ 2 := by positivity
    have h6 : 0 < 2 * y 0 * -minkowskiForm (n := 2) z y * z 0 := by
      rw [h1]
      nlinarith [sq_nonneg (area y z)]
    exact pos_of_mul_pos_right (pos_of_mul_pos_left h6 hz0.le) (by positivity)
  have h6 := sq_le_sq.2 hk
  rw [lt_div_iff₀ (by positivity)] at h
  have h7 : 2 * y 0 * -minkowskiForm (n := 2) z y * c ≤
      2 * y 0 * -minkowskiForm (n := 2) z y * ((g ^ k).1.1.1 *ᵥ z) 0 :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  nlinarith

/-- The part of a horoball between two horocycles is compact up to the stabiliser of the cusp. -/
theorem IsCusp.exists_height_le (hx : IsCusp Γ x) {ε M : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, ∀ ξ : upperSheet 2, ε ≤ -minkowskiForm (n := 2) ξ.1 x →
      -minkowskiForm (n := 2) ξ.1 x ≤ M → ∃ γ : Γ, γ.1.1.1 *ᵥ x = x ∧ (γ • ξ).1 0 ≤ R := by
  obtain ⟨g, β, hβ0, hg, hgx, hβ⟩ := hx.exists_shear hΓ
  have hx0 := hx.pos
  refine ⟨((1 + β ^ 2) * M ^ 2 + x 0 ^ 2) / (2 * x 0 * ε), fun ξ h1 h2 => ?_⟩
  obtain ⟨k, hk⟩ := exists_abs_area_le hgx hβ hβ0 (form_neg ξ.2 hx.null hx0).ne
  refine ⟨g ^ k, zpow_mulVec_eq hgx k, ?_⟩
  have h3 := minkowskiForm_mulVec_eq (g ^ k).1.2 ξ.1 x
  have h4 := two_mul_apply_zero hx.null ((g ^ k).1.1.1 *ᵥ ξ.1)
  rw [zpow_mulVec_eq hgx] at h3
  rw [h3, show minkowskiForm (n := 2) ((g ^ k).1.1.1 *ᵥ ξ.1) ((g ^ k).1.1.1 *ᵥ ξ.1) = -1 from
    (g ^ k • ξ).2.1] at h4
  have h5 := sq_le_sq.2 hk
  have h6 : 0 < ((g ^ k).1.1.1 *ᵥ ξ.1) 0 := (g ^ k • ξ).2.2
  rw [le_div_iff₀ (by positivity)]
  show ((g ^ k).1.1.1 *ᵥ ξ.1) 0 * (2 * x 0 * ε) ≤ _
  have h7 : minkowskiForm (n := 2) ξ.1 x ^ 2 ≤ M ^ 2 := by nlinarith
  have h8 : 2 * x 0 * ε * ((g ^ k).1.1.1 *ᵥ ξ.1) 0 ≤
      2 * x 0 * -minkowskiForm (n := 2) ξ.1 x * ((g ^ k).1.1.1 *ᵥ ξ.1) 0 := by gcongr
  nlinarith [mul_le_mul_of_nonneg_left h7 (sq_nonneg β)]

end ComplementaryLemmas.CuspEnds

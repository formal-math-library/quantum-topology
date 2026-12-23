import Mathlib.Topology.Compactification.OnePoint.Sphere
import Canon.Geometry.Hyperbolic.Kleinian.Basic

noncomputable section

open scoped MatrixGroups OnePoint
open Matrix Filter Topology

namespace Hyperboloid

theorem mem_isometryGroup {n : ℕ} {g : GL (Fin (n + 1)) ℝ} : g ∈ isometryGroup n ↔
    (∀ x, (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ x ∈ upperSheet n ↔ x ∈ upperSheet n) ∧
      0 < (GeneralLinearGroup.det g : ℝ) :=
  Iff.rfl

theorem origin_mem_upperSheet (n : ℕ) : (Pi.single 0 1 : Fin (n + 1) → ℝ) ∈ upperSheet n :=
  ⟨by simp [minkowskiForm, Fin.succ_ne_zero], by simp⟩

theorem kleinProjection_notMem_sphere {n : ℕ} {x : Fin (n + 1) → ℝ} (hx : x ∈ upperSheet n) :
    kleinProjection x ∉ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
  intro h
  obtain ⟨hform, hpos⟩ := hx
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h
  simp only [kleinProjection, PiLp.toLp_apply, Real.norm_eq_abs, sq_abs, div_pow,
    ← Finset.sum_div] at h
  rw [div_eq_one_iff_eq (pow_ne_zero 2 hpos.ne')] at h
  unfold minkowskiForm at hform
  simp only [← sq] at hform
  linarith

/-- A finite group has empty limit set (its orbits are finite). -/
theorem limitSet_eq_empty_of_finite {n : ℕ} (Γ : Subgroup (isometryGroup n)) [Finite Γ] :
    limitSet Γ = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun ξ ⟨hξ, hcl⟩ => ?_
  rw [(Set.finite_range _).isClosed.closure_eq] at hcl
  obtain ⟨γ, rfl⟩ := hcl
  exact kleinProjection_notMem_sphere
    (((mem_isometryGroup.1 (γ : isometryGroup n).2).1 _).2 (origin_mem_upperSheet n)) hξ

/-- Degenerate case: `H⁰` is a point, its sphere at infinity is empty, so is every limit set. -/
theorem limitSet_of_dim_zero (Γ : Subgroup (isometryGroup 0)) : limitSet Γ = ∅ :=
  Set.eq_empty_of_forall_notMem fun ξ ⟨h, _⟩ => by simp [EuclideanSpace.norm_eq] at h

/-- A finite group has the whole sphere at infinity as domain of discontinuity. -/
theorem domainOfDiscontinuity_eq_sphere_of_finite {n : ℕ} (Γ : Subgroup (isometryGroup n))
    [Finite Γ] : domainOfDiscontinuity Γ = Metric.sphere 0 1 := by
  simp [domainOfDiscontinuity, limitSet_eq_empty_of_finite]

/-- A finite group is elementary (its limit set has `0` points). -/
theorem isElementary_of_finite {n : ℕ} (Γ : Subgroup (isometryGroup n)) [Finite Γ] :
    IsElementary Γ :=
  ⟨inferInstance, by simp [limitSet_eq_empty_of_finite]⟩

/-- In `H¹` the sphere at infinity has two points, so every discrete group is elementary. -/
theorem isElementary_of_dim_one (Γ : Subgroup (isometryGroup 1)) [DiscreteTopology Γ] :
    IsElementary Γ := by
  refine ⟨inferInstance, ?_⟩
  have hsub : limitSet Γ ⊆ {WithLp.toLp 2 ![1], WithLp.toLp 2 ![-1]} := by
    rintro ξ ⟨hξ, -⟩
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs,
      sq_abs, Real.sqrt_sq_eq_abs] at hξ
    rcases (abs_eq zero_le_one).1 hξ with h | h
    · left; ext i; fin_cases i; simp [h]
    · right; ext i; fin_cases i; simp [h]
  exact (Set.encard_le_encard hsub).trans
    ((Set.encard_insert_le _ _).trans (by rw [Set.encard_singleton, one_add_one_eq_two]))

/-- The boost of `H¹` by hyperbolic distance `2 log 2` towards the end `-1`. -/
def boostGL : GL (Fin 2) ℝ :=
  ⟨!![17/8, -15/8; -15/8, 17/8], !![17/8, 15/8; 15/8, 17/8],
    by rw [mul_fin_two, one_fin_two]; norm_num, by rw [mul_fin_two, one_fin_two]; norm_num⟩

theorem lightcone_pos {a b : ℝ} (h : -(a * a) + b * b = -1) (ha : 0 < a) :
    0 < a + b ∧ 0 < a - b := by
  constructor <;> nlinarith

theorem boostGL_mem : boostGL ∈ isometryGroup 1 := by
  refine ⟨fun x => ?_, ?_⟩
  · simp only [upperSheet, minkowskiForm, Set.mem_ofPred_eq, Fin.sum_univ_one, boostGL,
      mulVec, dotProduct]
    simp
    constructor
    · rintro ⟨h1, h2⟩
      have := lightcone_pos h1 h2
      exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨h1, h2⟩
      have := lightcone_pos h1 h2
      exact ⟨by nlinarith, by nlinarith⟩
  · simp [GeneralLinearGroup.val_det_apply, boostGL, det_fin_two_of]; norm_num

/-- The boost as an orientation-preserving isometry of `H¹`. -/
def boost : isometryGroup 1 := ⟨boostGL, boostGL_mem⟩

/-- The reflection `(x₀, x₁) ↦ (x₀, -x₁)` of `H¹`. -/
def reflectionGL : GL (Fin 2) ℝ :=
  ⟨!![1, 0; 0, -1], !![1, 0; 0, -1], by rw [mul_fin_two, one_fin_two]; norm_num,
    by rw [mul_fin_two, one_fin_two]; norm_num⟩

/-- Non-instance: the reflection of `H¹`, an orientation-reversing isometry, is not in
`SO⁺(1, 1)`. -/
theorem reflectionGL_notMem_isometryGroup : reflectionGL ∉ isometryGroup 1 := by
  intro h
  have := (show _ ∧ _ from h).2
  simp [GeneralLinearGroup.val_det_apply, reflectionGL, det_fin_two_of] at this
  linarith

/-- The Klein images of `{x₁ ≥ 3/5 x₀}` and `{x₁ ≤ -3/5 x₀}` in `H¹` have disjoint closures
`[3/5, 1]` and `[-1, -3/5]`. -/
theorem disjoint_closure_kleinProjection_halfSpace_boost :
    Disjoint (closure (kleinProjection '' halfSpace (n := 1) ![3/5, 1]))
      (closure (kleinProjection '' halfSpace ![3/5, -1])) := by
  have hA : closure (kleinProjection '' halfSpace (n := 1) ![3/5, 1]) ⊆ {ξ | 3/5 ≤ ξ 0} :=
    closure_minimal (by
      rintro _ ⟨x, ⟨⟨-, hx0⟩, h⟩, rfl⟩
      simp [minkowskiForm, kleinProjection] at h ⊢
      rw [le_div_iff₀ hx0]
      linarith)
      (isClosed_le continuous_const (PiLp.continuous_apply 2 _ 0))
  have hB : closure (kleinProjection '' halfSpace (n := 1) ![3/5, -1]) ⊆ {ξ | ξ 0 ≤ -3/5} :=
    closure_minimal (by
      rintro _ ⟨x, ⟨⟨-, hx0⟩, h⟩, rfl⟩
      simp [minkowskiForm, kleinProjection] at h ⊢
      rw [div_le_iff₀ hx0]
      linarith)
      (isClosed_le (PiLp.continuous_apply 2 _ 0) continuous_const)
  exact Set.disjoint_of_subset hA hB
    (Set.disjoint_left.2 fun ξ (h1 : 3/5 ≤ ξ 0) (h2 : ξ 0 ≤ -3/5) => by linarith)

/-- Example: Schottky data exist in `H¹` with one pair of half-spaces, `A = {x₁ ≥ 3/5 x₀}` and
`B = {x₁ ≤ -3/5 x₀}` (Klein intervals `[3/5, 1]` and `[-1, -3/5]`), paired by the boost. -/
theorem exists_schottkyData_boost : ∃ S : SchottkyData 1 1, ∀ i, S.pairing i = boost :=
  ⟨{normal := Sum.elim (fun _ => ![3/5, 1]) (fun _ => ![3/5, -1])
    spacelike := by rintro (i | i) <;> simp [minkowskiForm] <;> norm_num
    disjoint_closure := by
      rintro (i | i) (j | j) hij
      · exact (hij (by rw [Subsingleton.elim i j])).elim
      · exact disjoint_closure_kleinProjection_halfSpace_boost
      · exact disjoint_closure_kleinProjection_halfSpace_boost.symm
      · exact (hij (by rw [Subsingleton.elim i j])).elim
    pairing := fun _ => boost
    pairing_spec := by
      intro i x _
      simp [minkowskiForm, boost, boostGL, mulVec, dotProduct, Fin.sum_univ_two]
      constructor <;> intro h <;> linarith}, fun _ => rfl⟩

/-- Schottky data in `H¹` exist whose pairing isometry has the matrix
`!![17/8, -15/8; -15/8, 17/8]` (the boost towards the end `-1`): it carries the complement of the
interior of `A = {x₁ ≥ 3/5 x₀}` onto `B = {x₁ ≤ -3/5 x₀}`, the two half-spaces lying at the two
ends.
Catalogue: qt-con-schottky-group. -/
theorem exists_schottkyData_pairing_coe_eq : ∃ S : SchottkyData 1 1, ∀ i,
    (((S.pairing i : isometryGroup 1) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![17/8, -15/8; -15/8, 17/8] := by
  obtain ⟨S, hS⟩ := exists_schottkyData_boost
  exact ⟨S, fun i => by rw [hS]; rfl⟩

/-- The ideal point `(1, 0)` of the Klein disc lies in the closure of the Klein image of the
half-space `{⟪x, (1, 1, ±1)⟫ ≥ 0}` of `H²`: it is the limit of the points
`(a + 1/(2a), a, ±1/(2a))` of `H²` on the bounding line as `a → ∞`. -/
theorem mem_closure_kleinProjection_halfSpace_tangent {s : ℝ} (hs : s * s = 1) :
    (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)) ∈
      closure (kleinProjection '' halfSpace ![1, 1, s]) := by
  have ht : Tendsto (fun a : ℝ => (2 * a ^ 2 + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1
      ((tendsto_pow_atTop two_ne_zero).const_mul_atTop two_pos))
  have hmem : ∀ᶠ a : ℝ in atTop,
      kleinProjection ![a + 1 / (2 * a), a, s / (2 * a)] ∈
        kleinProjection '' halfSpace ![1, 1, s] :=
    (eventually_gt_atTop 0).mono fun a ha => ⟨_, ⟨⟨by
      simp [minkowskiForm, Fin.sum_univ_two]
      field_simp
      linear_combination hs, by
      simp only [Matrix.cons_val_zero]
      exact add_pos ha (div_pos one_pos (by linarith))⟩, by
      simp [minkowskiForm, Fin.sum_univ_two]
      field_simp
      have h2 : a * s ^ 2 = a := by rw [sq, hs, mul_one]
      nlinarith [hs]⟩, rfl⟩
  refine mem_closure_of_tendsto ?_ hmem
  refine (PiLp.continuous_toLp 2 _).tendsto _ |>.comp (tendsto_pi_nhds.2 fun i => ?_)
  fin_cases i
  · have := (tendsto_const_nhds (x := (1 : ℝ))).sub ht
    rw [sub_zero] at this
    refine this.congr' ((eventually_gt_atTop 0).mono fun a ha => ?_)
    simp
    field_simp
    ring
  · have := ht.const_mul s
    rw [mul_zero] at this
    refine this.congr' ((eventually_gt_atTop 0).mono fun a ha => ?_)
    simp
    field_simp

/-- Non-instance: the half-spaces `{⟪x, (1, 1, 1)⟫ ≥ 0}` and `{⟪x, (1, 1, -1)⟫ ≥ 0}` of `H²`
(Klein half-discs `ξ₁ + ξ₂ ≥ 1`, `ξ₁ - ξ₂ ≥ 1`) are disjoint in `H²` but tangent at the ideal
point `(1, 0)`, so they are never two of the half-spaces of Schottky data. -/
theorem disjoint_halfSpace_tangent_and_not_schottky :
    Disjoint (halfSpace (n := 2) ![1, 1, 1]) (halfSpace ![1, 1, -1]) ∧
      ∀ (k : ℕ) (S : SchottkyData 2 k) (j j' : Fin k ⊕ Fin k),
        ¬ (S.normal j = ![1, 1, 1] ∧ S.normal j' = ![1, 1, -1]) := by
  refine ⟨?_, fun k S j j' ⟨hj, hj'⟩ => ?_⟩
  · rw [Set.disjoint_left]
    rintro x ⟨⟨hx, hx0⟩, h1⟩ ⟨-, h2⟩
    simp [minkowskiForm, Fin.sum_univ_two] at h1 h2 hx
    nlinarith [sq_nonneg (x 2), sq_nonneg (x 0 - x 1)]
  · have hne : j ≠ j' := by
      rintro rfl
      have := congrFun (hj.symm.trans hj') 2
      simp only [Matrix.cons_val, Fin.isValue] at this
      norm_num at this
    have hd := S.disjoint_closure hne
    dsimp only at hd
    rw [hj, hj'] at hd
    exact Set.disjoint_left.1 hd (mem_closure_kleinProjection_halfSpace_tangent (by norm_num))
      (mem_closure_kleinProjection_halfSpace_tangent (by norm_num))

/-- Degenerate case: with no half-spaces the Schottky group is trivial (`π₁ Hⁿ = F₀`). -/
theorem SchottkyData.group_of_zero {n : ℕ} (S : SchottkyData n 0) : S.group = ⊥ := by
  rw [SchottkyData.group, Set.range_eq_empty, Subgroup.closure_empty]

theorem boost_pow_mulVec (k : ℕ) :
    ((((boost ^ k : isometryGroup 1) : GL (Fin 2) ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
      Pi.single 0 1 = ![((1/4 : ℝ) ^ k + 4 ^ k) / 2, ((1/4 : ℝ) ^ k - 4 ^ k) / 2] := by
  induction k with
  | zero => ext i; fin_cases i <;> simp
  | succ k ih =>
    rw [pow_succ', Subgroup.coe_mul, Units.val_mul, ← mulVec_mulVec, ih]
    ext i; fin_cases i <;> simp [boost, boostGL, mulVec, dotProduct, Fin.sum_univ_two, pow_succ] <;>
      ring

/-- A Schottky group in `H¹` paired by the boost has the end `-1` in its limit set (the orbit of
`e₀` under the powers of the boost accumulates there). -/
theorem neg_one_mem_limitSet_of_pairing_eq_boost (S : SchottkyData 1 1)
    (hS : ∀ i, S.pairing i = boost) : WithLp.toLp 2 ![-1] ∈ limitSet S.group := by
  refine ⟨by simp [EuclideanSpace.norm_eq], ?_⟩
  have hb : boost ∈ S.group := Subgroup.subset_closure ⟨0, hS 0⟩
  have hmem : ∀ k : ℕ, boost ^ k ∈ S.group := fun k => pow_mem hb k
  have hf : ∀ k : ℕ, kleinProjection ((((boost ^ k : isometryGroup 1) : GL (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ) *ᵥ Pi.single 0 1) =
      WithLp.toLp 2 ![((1/16 : ℝ) ^ k - 1) / ((1/16) ^ k + 1)] := fun k => by
    rw [boost_pow_mulVec]
    ext i; fin_cases i
    simp only [kleinProjection, PiLp.toLp_apply]
    simp
    have h16 : (16 : ℝ) ^ k = 4 ^ k * 4 ^ k := by rw [← mul_pow]; norm_num
    rw [h16]
    field_simp
  have hlim : Tendsto (fun k : ℕ => ((1/16 : ℝ) ^ k - 1) / ((1/16) ^ k + 1)) atTop (𝓝 (-1)) := by
    have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/16 : ℝ)) (by norm_num) (by norm_num)
    have := (h0.sub_const 1).div (h0.add_const 1) (by norm_num)
    rwa [zero_sub, zero_add, div_one] at this
  refine mem_closure_of_tendsto (b := atTop) ?_
    (Eventually.of_forall fun k => ⟨⟨boost ^ k, hmem k⟩, hf k⟩)
  refine (PiLp.continuous_toLp 2 _).tendsto _ |>.comp (tendsto_pi_nhds.2 fun i => ?_)
  fin_cases i
  simpa using hlim

/-- The cyclic group generated by the isometry of `H¹` with matrix `!![17/8, -15/8; -15/8, 17/8]`
(the boost by `2 log 2` towards `-1`) has the end `-1` in its limit set: the orbit of `e₀`
accumulates there, though no orbit point lies on the sphere at infinity.
Catalogue: qt-def-limit-set-2. -/
theorem neg_one_mem_limitSet_zpowers_of_coe_eq (g : isometryGroup 1)
    (hg : ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = !![17/8, -15/8; -15/8, 17/8]) :
    WithLp.toLp 2 ![-1] ∈ limitSet (Subgroup.zpowers g) := by
  obtain rfl : g = boost := Subtype.ext (Units.ext (hg.trans rfl))
  obtain ⟨S, hS⟩ := exists_schottkyData_boost
  have hgrp : S.group = Subgroup.zpowers boost := by
    rw [SchottkyData.group, Subgroup.zpowers_eq_closure,
      show S.pairing = fun _ => boost from funext hS, Set.range_const]
  rw [← hgrp]
  exact neg_one_mem_limitSet_of_pairing_eq_boost S hS

theorem minkowskiForm_fin_three (v w : Fin 3 → ℝ) :
    minkowskiForm (n := 2) v w = -(v 0 * w 0) + (v 1 * w 1 + v 2 * w 2) := by
  simp [minkowskiForm, Fin.sum_univ_two]

theorem mem_upperSheet_two {x : Fin 3 → ℝ} :
    x ∈ upperSheet 2 ↔ -(x 0 * x 0) + (x 1 * x 1 + x 2 * x 2) = -1 ∧ 0 < x 0 := by
  rw [← minkowskiForm_fin_three]; exact Iff.rfl

/-- On the upper sheet of `H²`, `|x₁| < x₀` and `|x₂| < x₀`. -/
theorem lightcone_pos' {a b c : ℝ} (h : -(a * a) + (b * b + c * c) = -1) (ha : 0 < a) :
    0 < a + b ∧ 0 < a - b ∧ 0 < a + c ∧ 0 < a - c := by
  obtain ⟨hb1, hb2⟩ := abs_lt_of_sq_lt_sq' (by nlinarith [sq_nonneg c] : b ^ 2 < a ^ 2) ha.le
  obtain ⟨hc1, hc2⟩ := abs_lt_of_sq_lt_sq' (by nlinarith [sq_nonneg b] : c ^ 2 < a ^ 2) ha.le
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The boost of `H²` along the `x₁`-axis towards `-x₁`, `cosh = 41/9`, `sinh = 40/9`; it carries
the line `x₁ = 4/5 x₀` onto `x₁ = -4/5 x₀`. -/
def boostOneMat : Matrix (Fin 3) (Fin 3) ℝ := !![41/9, -40/9, 0; -40/9, 41/9, 0; 0, 0, 1]

/-- The inverse of `boostOneMat`. -/
def boostOneInvMat : Matrix (Fin 3) (Fin 3) ℝ := !![41/9, 40/9, 0; 40/9, 41/9, 0; 0, 0, 1]

/-- The boost of `H²` along the `x₂`-axis towards `-x₂`, `cosh = 41/9`, `sinh = 40/9`. -/
def boostTwoMat : Matrix (Fin 3) (Fin 3) ℝ := !![41/9, 0, -40/9; 0, 1, 0; -40/9, 0, 41/9]

/-- The inverse of `boostTwoMat`. -/
def boostTwoInvMat : Matrix (Fin 3) (Fin 3) ℝ := !![41/9, 0, 40/9; 0, 1, 0; 40/9, 0, 41/9]

theorem boostOneMat_mul_inv : boostOneMat * boostOneInvMat = 1 := by
  rw [boostOneMat, boostOneInvMat, mul_fin_three, one_fin_three]; norm_num

theorem boostOneInvMat_mul : boostOneInvMat * boostOneMat = 1 := by
  rw [boostOneMat, boostOneInvMat, mul_fin_three, one_fin_three]; norm_num

theorem boostTwoMat_mul_inv : boostTwoMat * boostTwoInvMat = 1 := by
  rw [boostTwoMat, boostTwoInvMat, mul_fin_three, one_fin_three]; norm_num

theorem boostTwoInvMat_mul : boostTwoInvMat * boostTwoMat = 1 := by
  rw [boostTwoMat, boostTwoInvMat, mul_fin_three, one_fin_three]; norm_num

/-- The boost along the `x₁`-axis as an element of `GL(3, ℝ)`. -/
def boostOneGL : GL (Fin 3) ℝ :=
  ⟨boostOneMat, boostOneInvMat, boostOneMat_mul_inv, boostOneInvMat_mul⟩

/-- The boost along the `x₂`-axis as an element of `GL(3, ℝ)`. -/
def boostTwoGL : GL (Fin 3) ℝ :=
  ⟨boostTwoMat, boostTwoInvMat, boostTwoMat_mul_inv, boostTwoInvMat_mul⟩

theorem boostOneMat_mulVec (x : Fin 3 → ℝ) :
    (boostOneMat *ᵥ x) 0 = 41/9 * x 0 - 40/9 * x 1 ∧
      (boostOneMat *ᵥ x) 1 = -(40/9) * x 0 + 41/9 * x 1 ∧ (boostOneMat *ᵥ x) 2 = x 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [boostOneMat, mulVec, dotProduct, Fin.sum_univ_three] <;> ring

theorem boostTwoMat_mulVec (x : Fin 3 → ℝ) :
    (boostTwoMat *ᵥ x) 0 = 41/9 * x 0 - 40/9 * x 2 ∧
      (boostTwoMat *ᵥ x) 1 = x 1 ∧ (boostTwoMat *ᵥ x) 2 = -(40/9) * x 0 + 41/9 * x 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [boostTwoMat, mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- The boost along the `x₁`-axis preserves the upper sheet and has determinant `1`. -/
theorem boostOneGL_mem : boostOneGL ∈ isometryGroup 2 := by
  refine ⟨fun x => ?_, ?_⟩
  · change boostOneMat *ᵥ x ∈ upperSheet 2 ↔ x ∈ upperSheet 2
    obtain ⟨e0, e1, e2⟩ := boostOneMat_mulVec x
    rw [mem_upperSheet_two, mem_upperSheet_two, e0, e1, e2]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨h3, h4, -, -⟩ := lightcone_pos' h1 h2
      exact ⟨by linear_combination h1, by linarith⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨h3, h4, -, -⟩ := lightcone_pos' h1 h2
      exact ⟨by linear_combination h1, by linarith⟩
  · simp [GeneralLinearGroup.val_det_apply, boostOneGL, boostOneMat, det_fin_three]; norm_num

/-- The boost along the `x₂`-axis preserves the upper sheet and has determinant `1`. -/
theorem boostTwoGL_mem : boostTwoGL ∈ isometryGroup 2 := by
  refine ⟨fun x => ?_, ?_⟩
  · change boostTwoMat *ᵥ x ∈ upperSheet 2 ↔ x ∈ upperSheet 2
    obtain ⟨e0, e1, e2⟩ := boostTwoMat_mulVec x
    rw [mem_upperSheet_two, mem_upperSheet_two, e0, e1, e2]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨-, -, h3, h4⟩ := lightcone_pos' h1 h2
      exact ⟨by linear_combination h1, by linarith⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨-, -, h3, h4⟩ := lightcone_pos' h1 h2
      exact ⟨by linear_combination h1, by linarith⟩
  · simp [GeneralLinearGroup.val_det_apply, boostTwoGL, boostTwoMat, det_fin_three]; norm_num

/-- The boost along the `x₁`-axis as an orientation-preserving isometry of `H²`. -/
def boostOne : isometryGroup 2 := ⟨boostOneGL, boostOneGL_mem⟩

/-- The boost along the `x₂`-axis as an orientation-preserving isometry of `H²`. -/
def boostTwo : isometryGroup 2 := ⟨boostTwoGL, boostTwoGL_mem⟩

/-- The normals of the four half-planes: `inl 0 ↦ A₁ = {x₁ ≥ 4/5 x₀}`, `inl 1 ↦ A₂ = {x₂ ≥ 4/5 x₀}`,
`inr 0 ↦ B₁ = {x₁ ≤ -4/5 x₀}`, `inr 1 ↦ B₂ = {x₂ ≤ -4/5 x₀}`. -/
def schottkyNormal : Fin 2 ⊕ Fin 2 → Fin 3 → ℝ :=
  Sum.elim ![![4/5, 1, 0], ![4/5, 0, 1]] ![![4/5, -1, 0], ![4/5, 0, -1]]

theorem kleinProjection_apply_zero (x : Fin 3 → ℝ) : kleinProjection x 0 = x 1 / x 0 := rfl

theorem kleinProjection_apply_one (x : Fin 3 → ℝ) : kleinProjection x 1 = x 2 / x 0 := rfl

/-- The closure of the Klein image of the half-plane `{⟪x, v⟫ ≥ 0}` of `H²` lies in the closed cap
`{v₀ ≤ v₁ ξ₁ + v₂ ξ₂}` of the closed unit disc. -/
theorem closure_kleinProjection_halfSpace_subset (v : Fin 3 → ℝ) :
    closure (kleinProjection '' halfSpace (n := 2) v) ⊆
      {ξ : EuclideanSpace ℝ (Fin 2) | v 0 ≤ v 1 * ξ 0 + v 2 * ξ 1} ∩
        {ξ | ξ 0 ^ 2 + ξ 1 ^ 2 ≤ 1} := by
  refine closure_minimal ?_ (IsClosed.inter (isClosed_le continuous_const
    ((continuous_const.mul (PiLp.continuous_apply 2 _ 0)).add
      (continuous_const.mul (PiLp.continuous_apply 2 _ 1))))
    (isClosed_le (((PiLp.continuous_apply 2 _ 0).pow 2).add ((PiLp.continuous_apply 2 _ 1).pow 2))
      continuous_const))
  rintro _ ⟨x, ⟨⟨hx, hx0⟩, h⟩, rfl⟩
  rw [minkowskiForm_fin_three] at hx h
  have hx0' : x 0 ≠ 0 := hx0.ne'
  refine ⟨?_, ?_⟩
  · show v 0 ≤ v 1 * kleinProjection x 0 + v 2 * kleinProjection x 1
    rw [kleinProjection_apply_zero, kleinProjection_apply_one, ← sub_nonneg]
    have hq : v 1 * (x 1 / x 0) + v 2 * (x 2 / x 0) - v 0 =
        (-(x 0 * v 0) + (x 1 * v 1 + x 2 * v 2)) / x 0 := by
      field_simp; ring
    rw [hq]; exact div_nonneg h hx0.le
  · show kleinProjection x 0 ^ 2 + kleinProjection x 1 ^ 2 ≤ 1
    rw [kleinProjection_apply_zero, kleinProjection_apply_one, div_pow, div_pow, ← add_div,
      div_le_one (pow_pos hx0 2)]
    nlinarith [hx]

/-- The four Klein caps have pairwise disjoint closures: opposite caps are separated by the
coordinate, adjacent caps by `(4/5)² + (4/5)² > 1`. -/
theorem schottkyNormal_disjoint_closure : Pairwise fun j j' =>
    Disjoint (closure (kleinProjection '' halfSpace (schottkyNormal j)))
      (closure (kleinProjection '' halfSpace (schottkyNormal j'))) := by
  intro j j' hjj'
  refine Set.disjoint_of_subset (closure_kleinProjection_halfSpace_subset _)
    (closure_kleinProjection_halfSpace_subset _) (Set.disjoint_left.2 ?_)
  rintro ξ ⟨h1, h2⟩ ⟨h3, -⟩
  rcases j with i | i <;> rcases j' with i' | i' <;> fin_cases i <;> fin_cases i' <;>
    simp [schottkyNormal] at h1 h2 h3 hjj' <;> nlinarith [h1, h2, h3]

/-- Thurston's Schottky data in `H²` with two pairs of half-planes (`k = 2`): `A₁`, `B₁` paired by
the boost along the `x₁`-axis and `A₂`, `B₂` by the boost along the `x₂`-axis; the Schottky group
`schottkyTwo.group` is the free group on the two boosts, with a Cantor limit set.
See more: thurston-gt3m-notes, p. 173, unnumbered. Catalogue: qt-con-schottky-group -/
def schottkyTwo : SchottkyData 2 2 where
  normal := schottkyNormal
  spacelike := by
    rintro (i | i) <;> fin_cases i <;> simp [schottkyNormal, minkowskiForm, Fin.sum_univ_two] <;>
      norm_num
  disjoint_closure := schottkyNormal_disjoint_closure
  pairing := ![boostOne, boostTwo]
  pairing_spec := by
    intro i x _
    fin_cases i <;>
      simp [schottkyNormal, boostOne, boostOneGL, boostOneMat, boostTwo, boostTwoGL, boostTwoMat,
        minkowskiForm, mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three] <;>
      constructor <;> intro h <;> linarith

/-- The first pairing isometry is not the identity (its `(0, 1)` entry is `-40/9`), so the
Schottky group of `schottkyTwo` is non-trivial. -/
theorem boostOne_ne_one : boostOne ≠ 1 := by
  intro h
  have h01 := congrArg (fun g : isometryGroup 2 =>
    ((g : GL (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) 0 1) h
  norm_num [boostOne, boostOneGL, boostOneMat] at h01

/-- The end `-1` of `H¹` lies on the sphere at infinity but not in the domain of discontinuity of
the cyclic group generated by the isometry with matrix `!![17/8, -15/8; -15/8, 17/8]` (the boost
by `2 log 2` towards `-1`): the orbit of `e₀` accumulates there, so the domain of discontinuity
of this group is a proper part of the sphere at infinity.
Catalogue: qt-def-domain-of-discontinuity. -/
theorem neg_one_notMem_domainOfDiscontinuity_zpowers_of_coe_eq (g : isometryGroup 1)
    (hg : ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = !![17/8, -15/8; -15/8, 17/8]) :
    (WithLp.toLp 2 ![-1] : EuclideanSpace ℝ (Fin 1)) ∈ Metric.sphere 0 1 ∧
      WithLp.toLp 2 ![-1] ∉ domainOfDiscontinuity (Subgroup.zpowers g) :=
  ⟨(neg_one_mem_limitSet_zpowers_of_coe_eq g hg).1,
    fun h => h.2 (neg_one_mem_limitSet_zpowers_of_coe_eq g hg)⟩

end Hyperboloid

namespace UpperHalfSpace

/-- A finite subgroup of `SL(2, ℂ)` has empty limit set. -/
theorem limitSet_eq_empty_of_finite (Γ : Subgroup SL(2, ℂ)) [Finite Γ] : limitSet Γ = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun ξ hξ => ?_
  simp only [limitSet, Set.mem_preimage] at hξ
  rw [(Set.finite_range _).isClosed.closure_eq] at hξ
  obtain ⟨γ, hγ⟩ := hξ
  induction ξ using OnePoint.rec with
  | infty => exact OnePoint.coe_ne_infty _ hγ
  | coe z =>
    have h2 := congrArg (· 2) (OnePoint.coe_injective hγ.symm)
    have := ((γ : SL(2, ℂ)) • basepoint).height_pos
    simp at h2
    linarith

/-- A finite group has all of `ℂ̂` (including `∞`) as domain of discontinuity. -/
theorem domainOfDiscontinuity_eq_univ_of_finite (Γ : Subgroup SL(2, ℂ)) [Finite Γ] :
    domainOfDiscontinuity Γ = Set.univ := by
  simp [domainOfDiscontinuity, limitSet_eq_empty_of_finite]

theorem smul_basepoint_one {g : SL(2, ℂ)} (hg : ∀ i j, (g i j).im = 0) :
    (g • basepoint).1 1 = 0 := by
  change (g.moebiusQuaternion basepoint.toQuaternion).imI = 0
  rw [Matrix.SpecialLinearGroup.moebiusQuaternion, Quaternion.inv_def, mul_smul_comm,
    Quaternion.imI_smul, smul_eq_mul]
  refine mul_eq_zero_of_right _ ?_
  have b0 : basepoint.1 0 = 0 := by simp [basepoint]
  have b1 : basepoint.1 1 = 0 := by simp [basepoint]
  simp only [toQuaternion_re, toQuaternion_imI, toQuaternion_imJ, toQuaternion_imK,
    Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add,
    Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Quaternion.re_coeComplex, Quaternion.imI_coeComplex, Quaternion.imJ_coeComplex,
    Quaternion.imK_coeComplex, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
    Quaternion.imK_star, hg, b0, b1]
  ring

/-- The limit set of a subgroup of `SL(2, ℝ)` lies in `ℝ̂` (its orbits stay in the vertical
half-plane over `ℝ`). -/
theorem limitSet_subset_extendedRealLine {Γ : Subgroup SL(2, ℂ)}
    (hΓ : ∀ γ ∈ Γ, ∀ i j, ((γ : SL(2, ℂ)) i j).im = 0) : limitSet Γ ⊆ extendedRealLine := by
  set U : Set (EuclideanSpace ℝ (Fin 3)) := {v | v 1 ≠ 0}
  have hT : IsClosed
      ((((↑) : EuclideanSpace ℝ (Fin 3) → OnePoint (EuclideanSpace ℝ (Fin 3))) '' U)ᶜ) :=
    (OnePoint.isOpen_image_coe.2 (isOpen_ne_fun (PiLp.continuous_apply 2 _ 1)
      continuous_const)).isClosed_compl
  have hsub : closure (Set.range fun γ : Γ => ((((γ : SL(2, ℂ)) • basepoint).1 :
      EuclideanSpace ℝ (Fin 3)) : OnePoint (EuclideanSpace ℝ (Fin 3)))) ⊆ _ :=
    closure_minimal (by
      rintro _ ⟨γ, rfl⟩ ⟨v, hv, hveq⟩
      exact hv (OnePoint.coe_injective hveq ▸ smul_basepoint_one (hΓ _ γ.2))) hT
  intro ξ hξ
  have hξ' := hsub hξ
  induction ξ using OnePoint.rec with
  | infty => exact ⟨∞, rfl⟩
  | coe z =>
    have hz : z.im = 0 := by
      by_contra hne
      exact hξ' ⟨!₂[z.re, z.im, 0], by simpa [U] using hne, rfl⟩
    exact ⟨(z.re : OnePoint ℝ), by simp [Complex.ext_iff, hz]⟩

theorem I_notMem_extendedRealLine : ((Complex.I : ℂ) : OnePoint ℂ) ∉ extendedRealLine := by
  rintro ⟨x, hx⟩
  induction x using OnePoint.rec <;> simp [Complex.ext_iff] at hx

/-- A discrete subgroup of `SL(2, ℝ)` (e.g. a cocompact Fuchsian group, limit set a
circle) is Kleinian: `i` lies in its domain of discontinuity. -/
theorem isKleinian_of_real (Γ : Subgroup SL(2, ℂ)) [DiscreteTopology Γ]
    (hΓ : ∀ γ ∈ Γ, ∀ i j, ((γ : SL(2, ℂ)) i j).im = 0) : IsKleinian Γ :=
  ⟨inferInstance, _, fun h => I_notMem_extendedRealLine (limitSet_subset_extendedRealLine hΓ h)⟩

/-- Degenerate case: the trivial group is Kleinian (`D = ℂ̂`). -/
theorem isKleinian_bot : IsKleinian (⊥ : Subgroup SL(2, ℂ)) :=
  ⟨inferInstance, by simp [domainOfDiscontinuity_eq_univ_of_finite]⟩

/-- Non-instance: the trivial group is not of type I (its limit set is empty). -/
theorem not_isOfTypeOne_bot : ¬ IsOfTypeOne (⊥ : Subgroup SL(2, ℂ)) := fun h =>
  Set.empty_ne_univ ((limitSet_eq_empty_of_finite _).symm.trans h.2)

/-- Non-instance: a discrete subgroup of `SL(2, ℝ)` is not of type I (`i ∉ L_Γ`). -/
theorem not_isOfTypeOne_of_real (Γ : Subgroup SL(2, ℂ)) [DiscreteTopology Γ]
    (hΓ : ∀ γ ∈ Γ, ∀ i j, ((γ : SL(2, ℂ)) i j).im = 0) : ¬ IsOfTypeOne Γ := fun h =>
  I_notMem_extendedRealLine (limitSet_subset_extendedRealLine hΓ (h.2 ▸ Set.mem_univ _))

/-- The terminology clash: a Fuchsian group of type I is a Kleinian group (of type II). -/
theorem isKleinian_of_isFuchsianOfFirstKind {Γ : Subgroup SL(2, ℂ)}
    (h : IsFuchsianOfFirstKind Γ) : IsKleinian Γ :=
  ⟨h.1, _, fun hI => I_notMem_extendedRealLine (h.2.2 ▸ hI)⟩

/-- Non-instance: the trivial group is not a Fuchsian group of the first kind. -/
theorem not_isFuchsianOfFirstKind_bot : ¬ IsFuchsianOfFirstKind (⊥ : Subgroup SL(2, ℂ)) :=
  fun h => by
    have hinf : (∞ : OnePoint ℂ) ∈ extendedRealLine := ⟨∞, rfl⟩
    rw [← h.2.2, limitSet_eq_empty_of_finite] at hinf
    simp at hinf

/-- Every Fuchsian group (of the first kind) is quasi-Fuchsian, `ℝ̂` being a circle. -/
theorem isQuasiFuchsian_of_isFuchsianOfFirstKind {Γ : Subgroup SL(2, ℂ)}
    (h : IsFuchsianOfFirstKind Γ) : IsQuasiFuchsian Γ := by
  refine ⟨isKleinian_of_isFuchsianOfFirstKind h, ⟨(Homeomorph.setCongr h.2.2).trans ?_⟩⟩
  have hc : Continuous (OnePoint.map ((↑) : ℝ → ℂ)) :=
    OnePoint.continuous_map Complex.continuous_ofReal (by
      simpa only [Filter.coclosedCompact_eq_cocompact] using
        Complex.isometry_ofReal.isClosedEmbedding.tendsto_cocompact)
  have hi : Function.Injective (OnePoint.map ((↑) : ℝ → ℂ)) := by
    intro a b hab
    induction a using OnePoint.rec <;> induction b using OnePoint.rec <;> simp_all
  exact ((hc.isClosedEmbedding hi).isEmbedding.toHomeomorph).symm.trans
    (onePointEquivSphereOfFinrankEq (by simp))

/-- Non-instance: the trivial group is not quasi-Fuchsian (its limit set is empty). -/
theorem not_isQuasiFuchsian_bot : ¬ IsQuasiFuchsian (⊥ : Subgroup SL(2, ℂ)) := by
  rintro ⟨-, ⟨e⟩⟩
  have hp : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ Metric.sphere 0 1 := by simp
  have := (e.symm ⟨_, hp⟩).2
  simp [limitSet_eq_empty_of_finite] at this

/-- The base point is `j = (0, 0, 1)`: its coordinates are pinned (height `1`), so it is
no arbitrary point of `H³`.
Catalogue: qt-def-limit-set-2. -/
theorem basepoint_coe_apply :
    basepoint.1 0 = 0 ∧ basepoint.1 1 = 0 ∧ basepoint.1 2 = 1 := by
  simp [basepoint]

/-- Catalogue: qt-def-limit-set-2. -/
theorem boundaryPoint_I_and_infty :
    boundaryPoint ((Complex.I : ℂ) : OnePoint ℂ) =
        ((!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3)) : OnePoint (EuclideanSpace ℝ (Fin 3))) ∧
      boundaryPoint ∞ = ∞ :=
  ⟨by simp [boundaryPoint], rfl⟩

/-- `ℝ̂` contains `∞` and `1` but not `i`, so it is neither `∅` nor all of `ℂ̂`.
Catalogue: qt-not-terminology-clash-fuchsian-type-versus-kleinian-type. -/
theorem infty_mem_one_mem_I_notMem_extendedRealLine :
    (∞ : OnePoint ℂ) ∈ extendedRealLine ∧ ((1 : ℂ) : OnePoint ℂ) ∈ extendedRealLine ∧
      ((Complex.I : ℂ) : OnePoint ℂ) ∉ extendedRealLine :=
  ⟨⟨∞, rfl⟩, ⟨((1 : ℝ) : OnePoint ℝ), by simp⟩, I_notMem_extendedRealLine⟩

/-- The real special linear group `SL(2, ℝ)`, embedded in `SL(2, ℂ)`, has `i` in its domain of
discontinuity (its limit set lies in `ℝ̂`), yet it is not Kleinian: it is not discrete, since the
unipotent matrices `(1 t; 0 1)`, `t ∈ ℝ`, form a connected path in it from `1` to `(1 1; 0 1)`.
Catalogue: qt-def-kleinian-group-2. -/
theorem I_mem_domainOfDiscontinuity_and_not_isKleinian_real :
    ((Complex.I : ℂ) : OnePoint ℂ) ∈
        domainOfDiscontinuity (SpecialLinearGroup.map (n := Fin 2) Complex.ofRealHom).range ∧
      ¬ IsKleinian (SpecialLinearGroup.map (n := Fin 2) Complex.ofRealHom).range := by
  have hreal : ∀ γ ∈ (SpecialLinearGroup.map (n := Fin 2) Complex.ofRealHom).range,
      ∀ i j, ((γ : SL(2, ℂ)) i j).im = 0 := by
    rintro _ ⟨g, rfl⟩ i j
    simp
  refine ⟨fun h => I_notMem_extendedRealLine (limitSet_subset_extendedRealLine hreal h),
    fun hK => ?_⟩
  have := hK.1
  have hm : Continuous fun t : ℝ => (!![1, t; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) :=
    continuous_pi fun i => continuous_pi fun j => by
      fin_cases i <;> fin_cases j <;> simp <;> fun_prop
  let u : ℝ → SL(2, ℝ) := fun t => ⟨!![1, t; 0, 1], by simp [det_fin_two_of]⟩
  have hu : Continuous u := hm.subtype_mk _
  have hc : Continuous (SpecialLinearGroup.map (n := Fin 2) Complex.ofRealHom) :=
    (show Continuous (Complex.ofRealHom : ℝ → ℂ) from
      Complex.continuous_ofReal).specialLinearGroup_map
  let f : ℝ → (SpecialLinearGroup.map (n := Fin 2) Complex.ofRealHom).range :=
    fun t => ⟨SpecialLinearGroup.map Complex.ofRealHom (u t), ⟨u t, rfl⟩⟩
  have hf : Continuous f := (hc.comp hu).subtype_mk _
  have h01 : f 0 = f 1 := PreconnectedSpace.constant inferInstance hf
  have h := congrArg (fun γ : (SpecialLinearGroup.map (n := Fin 2) Complex.ofRealHom).range =>
    ((γ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 0 1) h01
  change ((0 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) at h
  norm_num at h

/-- The modular group `SL(2, ℤ)`, embedded in `SL(2, ℂ)`, is Kleinian: it is discrete (its
entries are integers, and `ℤ` is closed and discrete in `ℂ`), and `i` lies in its domain of
discontinuity (its limit set lies in `ℝ̂`).
Catalogue: qt-def-kleinian-group-2. -/
theorem isKleinian_modularGroup :
    IsKleinian (SpecialLinearGroup.map (n := Fin 2) (Int.castRingHom ℂ)).range := by
  have hreal : ∀ γ ∈ (SpecialLinearGroup.map (n := Fin 2) (Int.castRingHom ℂ)).range,
      ∀ i j, ((γ : SL(2, ℂ)) i j).im = 0 := by
    rintro _ ⟨g, rfl⟩ i j
    simp
  have hemb : Topology.IsEmbedding (SpecialLinearGroup.map (n := Fin 2) (Int.castRingHom ℂ)) :=
    (show Topology.IsEmbedding (Int.castRingHom ℂ : ℤ → ℂ) from
      Complex.isometry_intCast.isEmbedding).specialLinearGroup_map
  have hdisc : DiscreteTopology (SpecialLinearGroup.map (n := Fin 2) (Int.castRingHom ℂ)).range :=
    (hemb.toHomeomorph.trans (Homeomorph.setCongr (MonoidHom.coe_range _).symm)).discreteTopology
  exact ⟨hdisc, _, fun h => I_notMem_extendedRealLine (limitSet_subset_extendedRealLine hreal h)⟩

/-- The cyclic group generated by the parabolic translation `(1 1; 0 1)` of `SL(2, ℂ)` has `i` in
its domain of discontinuity but not `∞`: the group has real entries, so its limit set lies in
`ℝ̂`, while the orbit `(k, 0, 1)` of `j` under the `k`-th powers tends to `∞`.
Catalogue: qt-def-domain-of-discontinuity. -/
theorem I_mem_infty_notMem_domainOfDiscontinuity_zpowers_parabolicTranslation :
    ((Complex.I : ℂ) : OnePoint ℂ) ∈
        domainOfDiscontinuity (Subgroup.zpowers (SpecialLinearGroup.parabolicTranslation 1)) ∧
      (∞ : OnePoint ℂ) ∉
        domainOfDiscontinuity (Subgroup.zpowers (SpecialLinearGroup.parabolicTranslation 1)) := by
  have hle : Subgroup.zpowers (SpecialLinearGroup.parabolicTranslation 1) ≤
      (SpecialLinearGroup.map (n := Fin 2) Complex.ofRealHom).range := by
    rw [Subgroup.zpowers_le]
    refine ⟨⟨!![1, 1; 0, 1], by simp [det_fin_two_of]⟩, SpecialLinearGroup.ext _ _ fun i j => ?_⟩
    change Complex.ofReal ((!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) i j) =
      (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) i j
    fin_cases i <;> fin_cases j <;> simp
  have hreal : ∀ γ ∈ Subgroup.zpowers (SpecialLinearGroup.parabolicTranslation 1),
      ∀ i j, ((γ : SL(2, ℂ)) i j).im = 0 := by
    intro γ hγ i j
    obtain ⟨g, rfl⟩ := hle hγ
    simp
  refine ⟨fun h => I_notMem_extendedRealLine (limitSet_subset_extendedRealLine hreal h),
    fun h => h ?_⟩
  have hpow : ∀ k : ℕ, ((SpecialLinearGroup.parabolicTranslation 1 ^ k : SL(2, ℂ)) :
      Matrix (Fin 2) (Fin 2) ℂ) = !![1, (k : ℂ); 0, 1] := by
    intro k
    induction k with
    | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
    | succ k ih =>
      rw [pow_succ, SpecialLinearGroup.coe_mul, ih]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [SpecialLinearGroup.parabolicTranslation, add_comm]
  have hzero : ∀ k : ℕ, ((SpecialLinearGroup.parabolicTranslation 1 ^ k • basepoint :
      UpperHalfSpace) : EuclideanSpace ℝ (Fin 3)) 0 = k := by
    intro k
    change ((SpecialLinearGroup.parabolicTranslation 1 ^ k).moebiusQuaternion
      basepoint.toQuaternion).re = k
    rw [SpecialLinearGroup.moebiusQuaternion, hpow]
    simp [Quaternion.coeComplex_one, Quaternion.coeComplex_zero, basepoint]
  set u : ℕ → EuclideanSpace ℝ (Fin 3) := fun k =>
    ((SpecialLinearGroup.parabolicTranslation 1 ^ k • basepoint : UpperHalfSpace) :
      EuclideanSpace ℝ (Fin 3)) with hu
  have hnorm : ∀ k : ℕ, (k : ℝ) ≤ dist (u k) 0 := by
    intro k
    rw [dist_zero_right]
    have h := PiLp.norm_apply_le (u k) 0
    rw [hu] at h
    simp only at h
    rw [hzero, Real.norm_eq_abs] at h
    exact (le_abs_self _).trans h
  have hcc : Tendsto u atTop (cocompact (EuclideanSpace ℝ (Fin 3))) :=
    tendsto_cocompact_of_tendsto_dist_comp_atTop 0
      (tendsto_atTop_mono hnorm tendsto_natCast_atTop_atTop)
  have hinf : Tendsto (fun k => (u k : OnePoint (EuclideanSpace ℝ (Fin 3)))) atTop
      (𝓝 (∞ : OnePoint (EuclideanSpace ℝ (Fin 3)))) := by
    refine (OnePoint.tendsto_coe_infty (X := EuclideanSpace ℝ (Fin 3))).comp ?_
    rw [coclosedCompact_eq_cocompact]
    exact hcc
  simp only [limitSet, Set.mem_preimage]
  show (∞ : OnePoint (EuclideanSpace ℝ (Fin 3))) ∈ _
  refine mem_closure_of_tendsto hinf (Eventually.of_forall fun k => ?_)
  exact ⟨⟨SpecialLinearGroup.parabolicTranslation 1 ^ k, Subgroup.npow_mem_zpowers _ k⟩, rfl⟩

end UpperHalfSpace

import Canon.Geometry.Hyperbolic.Kleinian.Basic

noncomputable section

open scoped MatrixGroups

namespace Hyperboloid

open Matrix

variable {n : ℕ}

/-- On the upper sheet, the squared Euclidean norm of the Klein image is `1 - 1 / x₀²`. -/
theorem norm_kleinProjection_sq {x : Fin (n + 1) → ℝ} (hx : x ∈ upperSheet n) :
    ‖kleinProjection x‖ ^ 2 = 1 - 1 / x 0 ^ 2 := by
  obtain ⟨hform, hpos⟩ := hx
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp only [kleinProjection, PiLp.toLp_apply, Real.norm_eq_abs, sq_abs, div_pow,
    ← Finset.sum_div]
  unfold minkowskiForm at hform
  simp only [← sq] at hform
  field_simp
  linarith

/-- The Klein projection maps `Hⁿ` into the open unit ball. -/
theorem kleinProjection_mapsTo :
    Set.MapsTo kleinProjection (upperSheet n) (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  intro x hx
  rw [mem_ball_zero_iff]
  have h := norm_kleinProjection_sq hx
  have hp : 0 < 1 / x 0 ^ 2 := by have := hx.2; positivity
  by_contra hc
  push Not at hc
  nlinarith [norm_nonneg (kleinProjection x)]

/-- The Klein projection is injective on `Hⁿ`. -/
theorem kleinProjection_injOn : Set.InjOn kleinProjection (upperSheet n) := by
  intro x hx y hy hxy
  have h0 : x 0 = y 0 := by
    have h := norm_kleinProjection_sq hx
    rw [hxy, norm_kleinProjection_sq hy] at h
    have hx0 := hx.2
    have hy0 := hy.2
    have hsq : x 0 ^ 2 = y 0 ^ 2 := by
      field_simp at h
      linarith
    exact (pow_left_inj₀ hx0.le hy0.le two_ne_zero).1 hsq
  funext i
  refine Fin.cases h0 (fun i => ?_) i
  have hi := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v i) hxy
  simp only [kleinProjection, PiLp.toLp_apply] at hi
  rw [h0] at hi
  exact (div_left_inj' hy.2.ne').1 hi

/-- Every point of the open unit ball is the Klein image of a point of `Hⁿ`: `ξ` is the image of
`(t, t ξ)` with `t = (1 - ‖ξ‖²)^(-1/2)`. -/
theorem kleinProjection_surjOn :
    Set.SurjOn kleinProjection (upperSheet n) (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  intro ξ hξ
  rw [mem_ball_zero_iff] at hξ
  have hr : ∑ i, ξ i ^ 2 = ‖ξ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  have h1 : 0 < 1 - ‖ξ‖ ^ 2 := by nlinarith [norm_nonneg ξ]
  have htpos : 0 < (Real.sqrt (1 - ‖ξ‖ ^ 2))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 h1)
  have ht2 : (Real.sqrt (1 - ‖ξ‖ ^ 2))⁻¹ ^ 2 * (1 - ‖ξ‖ ^ 2) = 1 := by
    rw [inv_pow, Real.sq_sqrt h1.le, inv_mul_cancel₀ h1.ne']
  refine ⟨Fin.cons (Real.sqrt (1 - ‖ξ‖ ^ 2))⁻¹ fun i => (Real.sqrt (1 - ‖ξ‖ ^ 2))⁻¹ * ξ i,
    ⟨?_, by simpa using htpos⟩, ?_⟩
  · simp only [minkowskiForm, Fin.cons_zero, Fin.cons_succ]
    have hs : ∑ i : Fin n, (Real.sqrt (1 - ‖ξ‖ ^ 2))⁻¹ * ξ i *
        ((Real.sqrt (1 - ‖ξ‖ ^ 2))⁻¹ * ξ i) =
        (Real.sqrt (1 - ‖ξ‖ ^ 2))⁻¹ ^ 2 * ∑ i, ξ i ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hs, hr]
    linear_combination (-1 : ℝ) * ht2
  · ext i
    simp only [kleinProjection, PiLp.toLp_apply, Fin.cons_zero, Fin.cons_succ]
    field_simp

/-- The Klein projection maps the upper sheet `Hⁿ` bijectively onto the open unit ball of `ℝⁿ`.
Catalogue: qt-def-limit-set-2. -/
theorem kleinProjection_bijOn :
    Set.BijOn kleinProjection (upperSheet n) (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  ⟨kleinProjection_mapsTo, kleinProjection_injOn, kleinProjection_surjOn⟩

/-- Expansion of the Minkowski square of `a + s b`. -/
theorem minkowskiForm_add_smul_self_kleinian (a b : Fin (n + 1) → ℝ) (s : ℝ) :
    minkowskiForm (a + s • b) (a + s • b) =
      minkowskiForm a a + 2 * s * minkowskiForm a b + s ^ 2 * minkowskiForm b b := by
  have hs : ∑ i : Fin n, (a + s • b) i.succ * (a + s • b) i.succ =
      ∑ i : Fin n, a i.succ * a i.succ + 2 * s * ∑ i : Fin n, a i.succ * b i.succ +
        s ^ 2 * ∑ i : Fin n, b i.succ * b i.succ := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  simp only [minkowskiForm]
  rw [hs]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The Minkowski form is symmetric. -/
theorem minkowskiForm_comm (a b : Fin (n + 1) → ℝ) : minkowskiForm a b = minkowskiForm b a := by
  simp only [minkowskiForm, mul_comm]

/-- An element of the carrier of `isometryGroup n` preserves the Minkowski square of future
timelike vectors: scale to the sheet. -/
theorem minkowskiForm_mulVec_self_of_timelike {g : GL (Fin (n + 1)) ℝ} (hg : g ∈ isometryGroup n)
    {x : Fin (n + 1) → ℝ} (hx : minkowskiForm x x < 0) (hx0 : 0 < x 0) :
    minkowskiForm ((g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ x)
      ((g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ x) = minkowskiForm x x := by
  have hsh := (show _ ∧ _ from hg).1
  have hsm : ∀ (c : ℝ) (v : Fin (n + 1) → ℝ),
      minkowskiForm (c • v) (c • v) = c ^ 2 * minkowskiForm v v := by
    intro c v
    have := minkowskiForm_add_smul_self_kleinian 0 v c
    simpa [minkowskiForm] using this
  set t := Real.sqrt (-minkowskiForm x x) with ht
  have htpos : 0 < t := Real.sqrt_pos.2 (by linarith)
  have ht2 : t ^ 2 = -minkowskiForm x x := Real.sq_sqrt (by linarith)
  have hy : t⁻¹ • x ∈ upperSheet n := by
    refine ⟨?_, ?_⟩
    · rw [hsm, inv_pow, ht2, inv_neg, neg_mul, inv_mul_cancel₀ hx.ne]
    · simp only [Pi.smul_apply, smul_eq_mul]
      positivity
  have hgy := ((hsh _).2 hy).1
  have hx' : x = t • (t⁻¹ • x) := by rw [smul_smul, mul_inv_cancel₀ htpos.ne', one_smul]
  rw [hx', mulVec_smul, hsm, hgy, hsm, hy.1]

/-- Every element of the carrier of `isometryGroup n` (a linear map carrying the upper sheet onto
itself) preserves the Minkowski square `⟪v, v⟫`.
Catalogue: qt-def-limit-set-2. -/
theorem minkowskiForm_mulVec_self {g : GL (Fin (n + 1)) ℝ} (hg : g ∈ isometryGroup n)
    (v : Fin (n + 1) → ℝ) :
    minkowskiForm ((g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ v)
      ((g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ v) = minkowskiForm v v := by
  set e : Fin (n + 1) → ℝ := Pi.single 0 1 with he
  set W := ∑ i : Fin n, v i.succ ^ 2 with hW
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun i _ => sq_nonneg _
  set N := v 0 ^ 2 + W with hN
  have hN0 : 0 ≤ N := by positivity
  set ε : ℝ := 1 / (4 * (N + 1)) with hε
  have hεpos : 0 < ε := by positivity
  have hε2 : ε ^ 2 * (N + 1) ≤ 1 / 16 := by
    have h : ε ^ 2 * (N + 1) = 1 / (16 * (N + 1)) := by
      rw [hε]
      field_simp
      ring
    rw [h]
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have hee : minkowskiForm e e = -1 := by simp [he, minkowskiForm, Fin.succ_ne_zero]
  have hev : minkowskiForm e v = -v 0 := by simp [he, minkowskiForm, Fin.succ_ne_zero]
  have hvv : minkowskiForm v v = -(v 0 ^ 2) + W := by
    simp only [minkowskiForm, hW, sq]
  have htl : ∀ s : ℝ, s ^ 2 = ε ^ 2 →
      minkowskiForm (e + s • v) (e + s • v) < 0 ∧ 0 < (e + s • v) 0 := by
    intro s hs
    have h1 : (s * v 0) ^ 2 ≤ 1 / 16 := by
      rw [mul_pow, hs]
      have : v 0 ^ 2 ≤ N + 1 := by linarith
      nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg ε)]
    have h2 : s ^ 2 * W ≤ 1 / 16 := by
      rw [hs]
      have : W ≤ N + 1 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg ε)]
    have h3 : -(1 / 4) ≤ s * v 0 := by nlinarith
    have h0 : (e + s • v) 0 = 1 + s * v 0 := by simp [he]
    refine ⟨?_, by rw [h0]; linarith⟩
    rw [minkowskiForm_add_smul_self_kleinian, hee, hev, hvv]
    nlinarith
  have hgv : ∀ s : ℝ, s ^ 2 = ε ^ 2 →
      minkowskiForm ((g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ e)
          ((g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ e) +
        2 * s * minkowskiForm ((g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ e)
          ((g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ v) +
        s ^ 2 * minkowskiForm ((g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ v)
          ((g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ v) =
      -1 + 2 * s * (-v 0) + s ^ 2 * minkowskiForm v v := by
    intro s hs
    obtain ⟨hq, hp⟩ := htl s hs
    have := minkowskiForm_mulVec_self_of_timelike hg hq hp
    rw [mulVec_add, mulVec_smul, minkowskiForm_add_smul_self_kleinian,
      minkowskiForm_add_smul_self_kleinian, hee,
      hev] at this
    exact this
  have hge : minkowskiForm ((g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ e)
      ((g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ e) = -1 := by
    rw [minkowskiForm_mulVec_self_of_timelike hg (by rw [hee]; norm_num) (by simp [he]), hee]
  have hp := hgv ε rfl
  have hm := hgv (-ε) (by ring)
  have hsum : 2 * ε ^ 2 * (minkowskiForm ((g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ v)
      ((g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ v) - minkowskiForm v v) = 0 := by
    linear_combination hp + hm - 2 * hge
  have hε0 : 2 * ε ^ 2 ≠ 0 := by positivity
  exact sub_eq_zero.1 ((mul_eq_zero.1 hsum).resolve_left hε0)

/-- Every element of the carrier of `isometryGroup n` preserves the Minkowski form: polarization
of `minkowskiForm_mulVec_self`.
Catalogue: qt-def-limit-set-2. -/
theorem minkowskiForm_mulVec {g : GL (Fin (n + 1)) ℝ} (hg : g ∈ isometryGroup n)
    (v w : Fin (n + 1) → ℝ) :
    minkowskiForm ((g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ v)
      ((g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ w) = minkowskiForm v w := by
  have h := minkowskiForm_mulVec_self hg (v + (1 : ℝ) • w)
  rw [mulVec_add, mulVec_smul, minkowskiForm_add_smul_self_kleinian,
    minkowskiForm_add_smul_self_kleinian,
    minkowskiForm_mulVec_self hg, minkowskiForm_mulVec_self hg] at h
  linarith

/-- `g ∈ isometryGroup n` iff `g` preserves the Minkowski form, maps the upper sheet into itself
and has positive determinant.
Catalogue: qt-def-limit-set-2. -/
theorem mem_isometryGroup_iff_minkowskiForm {g : GL (Fin (n + 1)) ℝ} :
    g ∈ isometryGroup n ↔
      (∀ v w, minkowskiForm ((g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ v)
        ((g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ w) = minkowskiForm v w) ∧
      Set.MapsTo ((g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ ·) (upperSheet n) (upperSheet n) ∧
      0 < (GeneralLinearGroup.det g : ℝ) := by
  constructor
  · intro hg
    exact ⟨minkowskiForm_mulVec hg, fun x hx => ((show _ ∧ _ from hg).1 x).2 hx,
      (show _ ∧ _ from hg).2⟩
  · rintro ⟨hform, hmaps, hdet⟩
    refine ⟨fun x => ⟨fun hgx => ?_, fun hx => hmaps hx⟩, hdet⟩
    have hq : minkowskiForm x x = -1 := by rw [← hform]; exact hgx.1
    refine ⟨hq, ?_⟩
    have hs : 0 ≤ ∑ i : Fin n, x i.succ * x i.succ := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have hx0 : 1 ≤ x 0 * x 0 := by simp only [minkowskiForm] at hq; linarith
    rcases lt_or_gt_of_ne (show x 0 ≠ 0 by rintro h; rw [h] at hx0; norm_num at hx0) with h | h
    · have hneg : -x ∈ upperSheet n := by
        refine ⟨?_, by simpa using h⟩
        simpa [minkowskiForm] using hq
      have : 0 < ((g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ -x) 0 := (hmaps hneg).2
      rw [mulVec_neg, Pi.neg_apply] at this
      linarith [hgx.2]
    · exact h

end Hyperboloid

namespace UpperHalfSpace

/-- `-1 ∈ SL(2, ℂ)` acts trivially on `H³`: `(-q)(-1)⁻¹ = q`.
Catalogue: qt-def-kleinian-group-2. -/
theorem neg_one_smul (p : UpperHalfSpace) : (-1 : SL(2, ℂ)) • p = p := by
  have hc : ((-1 : ℂ) : Quaternion ℝ) = -1 := by
    ext <;> simp [Quaternion.re_coeComplex, Quaternion.imI_coeComplex, Quaternion.imJ_coeComplex,
      Quaternion.imK_coeComplex, Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one,
      Quaternion.imK_one]
  have hq : (-1 : SL(2, ℂ)).moebiusQuaternion p.toQuaternion = p.toQuaternion := by
    simp [Matrix.SpecialLinearGroup.moebiusQuaternion, hc]
  ext i
  fin_cases i
  · exact congrArg (·.re) hq
  · exact congrArg (·.imI) hq
  · exact congrArg (·.imJ) hq

/-- Every element of `Γ ⊔ ⟨-1⟩` acts on `H³` as an element of `Γ`. -/
theorem exists_smul_eq_of_mem_sup_closure_neg_one {Γ : Subgroup SL(2, ℂ)} {x : SL(2, ℂ)}
    (hx : x ∈ Γ ⊔ Subgroup.closure {(-1 : SL(2, ℂ))}) :
    ∃ γ ∈ Γ, ∀ p : UpperHalfSpace, x • p = γ • p := by
  rw [← Subgroup.closure_eq Γ, ← Subgroup.closure_union] at hx
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
    rcases hy with hy | hy
    · exact ⟨y, Subgroup.closure_eq Γ ▸ hy, fun _ => rfl⟩
    · rw [Set.mem_singleton_iff] at hy
      subst hy
      exact ⟨1, Γ.one_mem, fun p => by rw [neg_one_smul, one_smul]⟩
  | one => exact ⟨1, Γ.one_mem, fun _ => rfl⟩
  | mul y z _ _ hy hz =>
    obtain ⟨γ, hγ, h1⟩ := hy
    obtain ⟨δ, hδ, h2⟩ := hz
    exact ⟨γ * δ, Γ.mul_mem hγ hδ, fun p => by rw [mul_smul, mul_smul, h2, h1]⟩
  | inv y _ hy =>
    obtain ⟨γ, hγ, h1⟩ := hy
    exact ⟨γ⁻¹, Γ.inv_mem hγ, fun p => by rw [inv_smul_eq_iff, h1, smul_inv_smul]⟩

/-- Adjoining `±1` does not change the limit set: it only sees the image in `PSL(2, ℂ)`.
Catalogue: qt-def-kleinian-group-2. -/
theorem limitSet_sup_closure_neg_one (Γ : Subgroup SL(2, ℂ)) :
    limitSet (Γ ⊔ Subgroup.closure {(-1 : SL(2, ℂ))}) = limitSet Γ := by
  have hr : (Set.range fun γ : ↥(Γ ⊔ Subgroup.closure {(-1 : SL(2, ℂ))}) =>
      ((((γ : SL(2, ℂ)) • basepoint).1 : EuclideanSpace ℝ (Fin 3)) :
        OnePoint (EuclideanSpace ℝ (Fin 3)))) =
      Set.range fun γ : Γ => ((((γ : SL(2, ℂ)) • basepoint).1 : EuclideanSpace ℝ (Fin 3)) :
        OnePoint (EuclideanSpace ℝ (Fin 3))) := by
    ext ξ
    constructor
    · rintro ⟨⟨x, hx⟩, rfl⟩
      obtain ⟨γ, hγ, h⟩ := exists_smul_eq_of_mem_sup_closure_neg_one hx
      exact ⟨⟨γ, hγ⟩, by simp only [h]⟩
    · rintro ⟨⟨γ, hγ⟩, rfl⟩
      exact ⟨⟨γ, Subgroup.mem_sup_left hγ⟩, rfl⟩
  simp only [limitSet]
  rw [hr]

/-- Adjoining `±1` does not change the domain of discontinuity.
Catalogue: qt-def-domain-of-discontinuity. -/
theorem domainOfDiscontinuity_sup_closure_neg_one (Γ : Subgroup SL(2, ℂ)) :
    domainOfDiscontinuity (Γ ⊔ Subgroup.closure {(-1 : SL(2, ℂ))}) = domainOfDiscontinuity Γ := by
  rw [domainOfDiscontinuity, domainOfDiscontinuity, limitSet_sup_closure_neg_one]

end UpperHalfSpace

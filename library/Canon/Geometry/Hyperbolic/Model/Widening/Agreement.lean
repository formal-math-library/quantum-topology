import Canon.Geometry.Hyperbolic.Model


noncomputable section

namespace HyperbolicModelAgreement

open scoped RealInnerProductSpace
open PoincareBall SpaceForm

variable {n : ℕ}


theorem inner_self_sub_eq_zero_iff {p c : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hp : ‖p‖ = 1)
    (hpc : ‖p - c‖ = r) : ⟪p, p - c⟫ = 0 ↔ ‖c‖ ^ 2 = 1 + r ^ 2 := by
  have h1 : ⟪p, p - c⟫ = ‖p‖ ^ 2 - ⟪p, c⟫ := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq]
  have h2 : ‖p - c‖ ^ 2 = ‖p‖ ^ 2 - 2 * ⟪p, c⟫ + ‖c‖ ^ 2 := norm_sub_sq_real p c
  rw [hpc, hp] at h2
  rw [h1, hp]
  constructor <;> intro h <;> nlinarith

theorem mem_direction_iff_zero_mem {A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))}
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ A) :
    p ∈ A.direction ↔ (0 : EuclideanSpace ℝ (Fin n)) ∈ A := by
  rw [← AffineSubspace.vsub_right_mem_direction_iff_mem hp, vsub_eq_sub, zero_sub,
    Submodule.neg_mem_iff]

theorem mem_iff_mem_direction {A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))}
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ A) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ A ↔ x ∈ A.direction := by
  rw [← AffineSubspace.vsub_right_mem_direction_iff_mem h0, vsub_eq_sub, sub_zero]

theorem orthogonal_at_iff {A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))}
    {p c : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hpA : p ∈ A) (hp : ‖p‖ = 1) (hpc : ‖p - c‖ = r) :
    (p ∈ A.direction ∧ ⟪p, p - c⟫ = 0) ↔
      ((0 : EuclideanSpace ℝ (Fin n)) ∈ A ∧ ‖c‖ ^ 2 = 1 + r ^ 2) := by
  rw [mem_direction_iff_zero_mem hpA, inner_self_sub_eq_zero_iff hp hpc]

theorem orthogonal_iff {A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))}
    {c : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hmeet : ((A : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.sphere c r ∩
      PoincareBall.sphereAtInfinity n).Nonempty) :
    (∀ p ∈ (A : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.sphere c r ∩
        PoincareBall.sphereAtInfinity n, p ∈ A.direction ∧ ⟪p, p - c⟫ = 0) ↔
      ((0 : EuclideanSpace ℝ (Fin n)) ∈ A ∧ ‖c‖ ^ 2 = 1 + r ^ 2) := by
  obtain ⟨q, ⟨hqA, hqc⟩, hq1⟩ := hmeet
  refine ⟨fun h => (orthogonal_at_iff hqA (mem_sphere_zero_iff_norm.1 hq1)
    (mem_sphere_iff_norm.1 hqc)).1 (h q ⟨⟨hqA, hqc⟩, hq1⟩), fun h p ⟨⟨hpA, hpc⟩, hp1⟩ => ?_⟩
  exact (orthogonal_at_iff hpA (mem_sphere_zero_iff_norm.1 hp1) (mem_sphere_iff_norm.1 hpc)).2 h

theorem flat_orthogonal_iff {A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))}
    (hmeet : ((A : Set (EuclideanSpace ℝ (Fin n))) ∩ PoincareBall.sphereAtInfinity n).Nonempty) :
    (∀ p ∈ (A : Set (EuclideanSpace ℝ (Fin n))) ∩ PoincareBall.sphereAtInfinity n,
        p ∈ A.direction) ↔ (0 : EuclideanSpace ℝ (Fin n)) ∈ A := by
  obtain ⟨q, hqA, hq1⟩ := hmeet
  exact ⟨fun h => (mem_direction_iff_zero_mem hqA).1 (h q ⟨hqA, hq1⟩),
    fun h p ⟨hpA, _⟩ => (mem_direction_iff_zero_mem hpA).2 h⟩

theorem isHyperbolicSubspace_of_orthogonal_at {k : ℕ}
    {A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))} (hk : Module.finrank ℝ A.direction = k + 1)
    {c p : EuclideanSpace ℝ (Fin n)} (hc : c ∈ A) {r : ℝ} (hr : 0 < r) (hpA : p ∈ A)
    (hp : ‖p‖ = 1) (hpc : ‖p - c‖ = r) (horth : p ∈ A.direction ∧ ⟪p, p - c⟫ = 0) :
    c ∈ A.direction ∧ (A : Set (EuclideanSpace ℝ (Fin n))) = A.direction ∧
      PoincareBall.IsHyperbolicSubspace n k
        (poincareBall n ∩ (A : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.sphere c r) := by
  obtain ⟨h0, hcr⟩ := (orthogonal_at_iff hpA hp hpc).1 horth
  have hA : (A : Set (EuclideanSpace ℝ (Fin n))) = A.direction :=
    Set.ext (mem_iff_mem_direction h0)
  have hcV : c ∈ A.direction := (mem_iff_mem_direction h0 c).1 hc
  refine ⟨hcV, hA, Or.inr ⟨A.direction, c, hcV, r, hr, hk, hcr, ?_⟩⟩
  rw [hA]

theorem orthogonal_of_encoding {V : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    {c p : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hcr : ‖c‖ ^ 2 = 1 + r ^ 2)
    (hp : p ∈ (V : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.sphere c r ∩
      PoincareBall.sphereAtInfinity n) :
    p ∈ V ∧ ⟪p, p - c⟫ = 0 :=
  ⟨hp.1.1, (inner_self_sub_eq_zero_iff (mem_sphere_zero_iff_norm.1 hp.2)
    (mem_sphere_iff_norm.1 hp.1.2)).2 hcr⟩

theorem circle_orthogonal_iff {A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))}
    (h2 : Module.finrank ℝ A.direction = 2) {c : EuclideanSpace ℝ (Fin n)} (hc : c ∈ A) {r : ℝ}
    (hr : 0 < r) (hmeet : ((A : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.sphere c r ∩
      PoincareBall.sphereAtInfinity n).Nonempty) :
    ((∀ p ∈ (A : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.sphere c r ∩
        PoincareBall.sphereAtInfinity n, p ∈ A.direction ∧ ⟪p, p - c⟫ = 0) ↔
      ((0 : EuclideanSpace ℝ (Fin n)) ∈ A ∧ ‖c‖ ^ 2 = 1 + r ^ 2)) ∧
    (((0 : EuclideanSpace ℝ (Fin n)) ∈ A ∧ ‖c‖ ^ 2 = 1 + r ^ 2) →
      PoincareBall.IsHyperbolicLine n
        (poincareBall n ∩ (A : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.sphere c r)) := by
  refine ⟨orthogonal_iff hmeet, fun h => ?_⟩
  obtain ⟨p, ⟨hpA, hpc⟩, hp1⟩ := hmeet
  have hp : ‖p‖ = 1 := mem_sphere_zero_iff_norm.1 hp1
  have hpc' : ‖p - c‖ = r := mem_sphere_iff_norm.1 hpc
  exact (isHyperbolicSubspace_of_orthogonal_at (k := 1) h2 hc hr hpA hp hpc'
    ((orthogonal_at_iff hpA hp hpc').2 h)).2.2

theorem line_orthogonal_iff {A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))}
    (hmeet : ((A : Set (EuclideanSpace ℝ (Fin n))) ∩ PoincareBall.sphereAtInfinity n).Nonempty) :
    (∀ p ∈ (A : Set (EuclideanSpace ℝ (Fin n))) ∩ PoincareBall.sphereAtInfinity n,
        p ∈ A.direction) ↔ (0 : EuclideanSpace ℝ (Fin n)) ∈ A :=
  flat_orthogonal_iff hmeet

theorem circle_single_sqrt_two_orthogonal :
    ((⊤ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) ∩
        Metric.sphere (EuclideanSpace.single 0 √2) 1 ∩
          PoincareBall.sphereAtInfinity 2 : Set (EuclideanSpace ℝ (Fin 2))).Nonempty ∧
      (∀ p ∈ ((⊤ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) ∩
          Metric.sphere (EuclideanSpace.single 0 √2) 1 ∩
            PoincareBall.sphereAtInfinity 2 : Set (EuclideanSpace ℝ (Fin 2))),
          p ∈ (⊤ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))).direction ∧
            ⟪p, p - EuclideanSpace.single 0 √2⟫ = 0) ∧
      PoincareBall.IsHyperbolicLine 2 (poincareBall 2 ∩
        ((⊤ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) ∩
          Metric.sphere (EuclideanSpace.single 0 √2) 1) := by
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hn (x : EuclideanSpace ℝ (Fin 2)) (hx : x 0 ^ 2 + x 1 ^ 2 = 1) : ‖x‖ = 1 := by
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two, hx]
  have hmeet : ((⊤ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) ∩
      Metric.sphere (EuclideanSpace.single 0 √2) 1 ∩
        PoincareBall.sphereAtInfinity 2 : Set (EuclideanSpace ℝ (Fin 2))).Nonempty := by
    refine ⟨EuclideanSpace.single 0 (√2 / 2) + EuclideanSpace.single 1 (√2 / 2),
      ⟨AffineSubspace.mem_top ℝ _ _, ?_⟩, ?_⟩
    · rw [mem_sphere_iff_norm]
      refine hn _ ?_
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.single_apply]
      norm_num
      linear_combination (1 / 2 : ℝ) * h2
    · rw [PoincareBall.sphereAtInfinity, mem_sphere_zero_iff_norm]
      refine hn _ ?_
      simp only [PiLp.add_apply, PiLp.single_apply]
      norm_num
      linear_combination (1 / 2 : ℝ) * h2
  have hdir : Module.finrank ℝ (⊤ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))).direction = 2 := by
    rw [AffineSubspace.direction_top, finrank_top, finrank_euclideanSpace_fin]
  have hc : (0 : EuclideanSpace ℝ (Fin 2)) ∈ (⊤ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) ∧
      ‖(EuclideanSpace.single 0 √2 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 + 1 ^ 2 := by
    refine ⟨AffineSubspace.mem_top ℝ _ _, ?_⟩
    rw [PiLp.norm_single, Real.norm_eq_abs, sq_abs, h2]
    norm_num
  obtain ⟨hiff, hline⟩ := circle_orthogonal_iff hdir (AffineSubspace.mem_top ℝ _ _) one_pos hmeet
  exact ⟨hmeet, hiff.2 hc, hline hc⟩


theorem orthogonal_vacuous_counterexample :
    (∀ p ∈ ((⊤ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) ∩
        Metric.sphere 0 (1 / 2) ∩ PoincareBall.sphereAtInfinity 2,
        p ∈ (⊤ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))).direction ∧ ⟪p, p - 0⟫ = 0) ∧
      ¬ ‖(0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 + (1 / 2 : ℝ) ^ 2 := by
  refine ⟨fun p ⟨⟨_, h1⟩, h2⟩ => ?_, by norm_num⟩
  rw [mem_sphere_zero_iff_norm] at h1
  rw [PoincareBall.sphereAtInfinity, mem_sphere_zero_iff_norm, h1] at h2
  norm_num at h2

theorem flat_orthogonal_vacuous_counterexample :
    let A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
      AffineSubspace.mk' (EuclideanSpace.single 0 2)
        (Submodule.span ℝ {EuclideanSpace.single 1 1})
    (∀ p ∈ (A : Set (EuclideanSpace ℝ (Fin 2))) ∩ PoincareBall.sphereAtInfinity 2,
        p ∈ A.direction) ∧ (0 : EuclideanSpace ℝ (Fin 2)) ∉ A := by
  intro A
  have hA : ∀ q ∈ A, q 0 = 2 := fun q hq => by
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (AffineSubspace.mem_mk'.1 hq)
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) ha
    simp at this
    linarith
  refine ⟨fun p ⟨hpA, hp1⟩ => absurd (hA p hpA) ?_, fun h0 => by simpa using hA 0 h0⟩
  intro h
  have hle := PiLp.norm_apply_le p 0
  rw [mem_sphere_zero_iff_norm.1 hp1, h, Real.norm_eq_abs] at hle
  norm_num at hle


theorem metricForm_pos_on_tangent (κ : SignType) (n : ℕ) {x : Fin (n + 1) → ℝ}
    (hx : x ∈ SpaceForm.quadricSheet κ n) (v : Fin (n + 1) → ℝ)
    (hv : x 0 * v 0 + (κ : ℝ) * ∑ i : Fin n, x i.succ * v i.succ = 0) (hv0 : v ≠ 0) :
    0 < SpaceForm.metricForm κ n v := by
  have hQ : SpaceForm.metricForm κ n v = (κ : ℝ) * v 0 ^ 2 + ∑ i : Fin n, v i.succ ^ 2 := by
    simp only [SpaceForm.metricForm, QuadraticMap.weightedSumSquares_apply, smul_eq_mul,
      Fin.sum_univ_succ, ↓reduceIte, Fin.succ_ne_zero, sq, one_mul]
  have hC : 0 ≤ ∑ i : Fin n, v i.succ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hvs (h : ∑ i : Fin n, v i.succ ^ 2 = 0) (i : Fin n) : v i.succ = 0 :=
    (pow_eq_zero_iff two_ne_zero).1
      ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (v i.succ)).1 h i
        (Finset.mem_univ i))
  have hv00 (h : ∑ i : Fin n, v i.succ ^ 2 = 0) : v 0 ≠ 0 := fun h0 =>
    hv0 (funext fun i => Fin.cases h0 (hvs h) i)
  rw [hQ]
  obtain rfl | rfl | rfl : κ = 0 ∨ κ = -1 ∨ κ = 1 := by cases κ <;> decide
  ·
    have hx0 : 0 < x 0 := hx.2 (by decide)
    simp only [SignType.coe_zero, zero_mul, add_zero, zero_add] at hv ⊢
    rcases hC.lt_or_eq with hC | hC
    · exact hC
    · exact absurd ((mul_eq_zero.1 hv).resolve_left hx0.ne') (hv00 hC.symm)
  ·
    have hx0 : 0 < x 0 := hx.2 (by decide)
    have h1 : x 0 ^ 2 = 1 + ∑ i : Fin n, x i.succ ^ 2 := by
      have h := hx.1
      rw [SignType.coe_neg_one] at h
      linarith
    simp only [SignType.coe_neg_one, neg_one_mul] at hv ⊢
    have hxv : ∑ i : Fin n, x i.succ * v i.succ = x 0 * v 0 := by linarith
    rcases hC.lt_or_eq with hC | hC
    · have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Fin n => x i.succ)
        (fun i : Fin n => v i.succ)
      rw [hxv] at hcs
      have hA : 0 ≤ ∑ i : Fin n, x i.succ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
      nlinarith [sq_nonneg (v 0), sq_nonneg (x 0)]
    · exfalso
      have hsum : ∑ i : Fin n, x i.succ * v i.succ = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [hvs hC.symm i, mul_zero]
      rw [hsum] at hxv
      exact hv00 hC.symm ((mul_eq_zero.1 hxv.symm).resolve_left hx0.ne')
  ·
    simp only [SignType.coe_one, one_mul]
    rcases hC.lt_or_eq with hC | hC
    · nlinarith [sq_nonneg (v 0)]
    · have := pow_pos (abs_pos.2 (hv00 hC.symm)) 2
      rw [sq_abs] at this
      linarith

theorem quadricSheet_eq_metricForm {κ : SignType} (hκ : κ ≠ 0) (n : ℕ) :
    SpaceForm.quadricSheet κ n =
      {x | (κ : ℝ) * SpaceForm.metricForm κ n x = 1 ∧ (κ ≠ 1 → 0 < x 0)} := by
  have hκ2 : (κ : ℝ) * κ = 1 := by
    obtain rfl | rfl : κ = -1 ∨ κ = 1 := by cases κ <;> simp_all
    · norm_num
    · norm_num
  ext x
  have hQ : SpaceForm.metricForm κ n x = (κ : ℝ) * x 0 ^ 2 + ∑ i : Fin n, x i.succ ^ 2 := by
    simp only [SpaceForm.metricForm, QuadraticMap.weightedSumSquares_apply, smul_eq_mul,
      Fin.sum_univ_succ, ↓reduceIte, Fin.succ_ne_zero, sq, one_mul]
  have e : (κ : ℝ) * SpaceForm.metricForm κ n x =
      x 0 ^ 2 + (κ : ℝ) * ∑ i : Fin n, x i.succ ^ 2 := by
    rw [hQ, mul_add, ← mul_assoc, hκ2, one_mul]
  simp only [SpaceForm.quadricSheet, Set.mem_ofPred_eq, e]

theorem neg_single_zero_not_mem_quadricSheet_neg_one (n : ℕ) :
    (-1 : ℝ) * SpaceForm.metricForm (-1) n (-Pi.single 0 1) = 1 ∧
      (-Pi.single 0 1 : Fin (n + 1) → ℝ) ∉ SpaceForm.quadricSheet (-1) n := by
  refine ⟨?_, fun h => ?_⟩
  · simp [SpaceForm.metricForm, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_succ,
      Fin.succ_ne_zero]
  · have := h.2 (by decide)
    simp at this
    linarith

end HyperbolicModelAgreement

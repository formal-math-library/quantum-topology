/-
Distances and thick parts of the triangle and of the quadrilateral.
-/
import Canon.Lemmas.ComplementaryLemmas.Pinching.Estimate
import Canon.Lemmas.ComplementaryLemmas.Pinching.Pinched

/-!
# Comparison of the triangle with the quadrilateral

A marking compares one half of the quadrilateral with the triangle. It maps the points that are
close to at most one side to points that are close to at most one side, and between such points it
hardly changes the distance when the arc of the quadrilateral is short.

## Main results

* `Pinching.IsMarking.thick_iff`
* `Pinching.exists_dist_le`
-/

open Set UpperHalfPlane
open scoped MatrixGroups

noncomputable section

namespace ComplementaryLemmas.Pinching

/-- A factor in front of the hyperbolic sine. -/
theorem mul_sinh_le {c x : ℝ} (hc : 1 ≤ c) (hx : 0 ≤ x) : c * Real.sinh x ≤ Real.sinh (c * x) := by
  have hconv : ConvexOn ℝ (Ici 0) Real.sinh :=
    MonotoneOn.convexOn_of_deriv (convex_Ici 0) Real.continuous_sinh.continuousOn
      Real.differentiable_sinh.differentiableOn (by
        rw [Real.deriv_sinh, interior_Ici]
        exact (Real.cosh_strictMonoOn.monotoneOn).mono Ioi_subset_Ici_self)
  have hc0 : 0 < c := by linarith
  have h := hconv.2 (mem_Ici.2 (mul_nonneg hc0.le hx)) (mem_Ici.2 le_rfl) (inv_nonneg.2 hc0.le)
    (sub_nonneg.2 (inv_le_one_of_one_le₀ hc)) (add_sub_cancel _ _)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.sinh_zero, inv_mul_cancel_left₀ hc0.ne'] at h
  have h1 := mul_le_mul_of_nonneg_left h hc0.le
  rwa [mul_inv_cancel_left₀ hc0.ne'] at h1

/-- Distances are compared by their hyperbolic sines. -/
theorem le_mul_of_sinh_sq_le {c x y : ℝ} (hc : 1 ≤ c) (hy : 0 ≤ y)
    (h : 4 * Real.sinh (x / 2) ^ 2 ≤ c ^ 2 * (4 * Real.sinh (y / 2) ^ 2)) : x ≤ c * y := by
  have h1 : Real.sinh (x / 2) ≤ c * Real.sinh (y / 2) := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (by linarith) (Real.sinh_nonneg_iff.2 (by linarith)))
    rw [mul_pow]
    linarith
  have h2 := Real.sinh_le_sinh.1 (h1.trans (mul_sinh_le hc (by linarith)))
  linarith

/-- The side of the quadrilateral that bounds the lower or the upper half. -/
def nearSide (k : ℝ) (s : Bool) : Geodesic := if s then bottomSide else topSide k

/-- The distance in terms of the heights, on either half. -/
theorem dist_formula_near {k : ℝ} (hk : 0 < k) (s : Bool) (z w : ℍ) :
    (1 + k) * (4 * Real.sinh (dist z w / 2) ^ 2) =
      k * ((nearSide k s).height z - (nearSide k s).height w) ^ 2 -
        pairSum (leftSide.height z - leftSide.height w)
          ((nearSide k s).height z - (nearSide k s).height w)
          ((rightSide k).height z - (rightSide k).height w) := by
  cases s
  · exact dist_formula_top hk z w
  · exact dist_formula k z w

/-- A point of the triangle that is close to at most one side. -/
theorem thick_triangle_iff {σ : ℝ} {z : ℍ} :
    (∀ i j, i ≠ j → σ ≤ triangle.height i z ∨ σ ≤ triangle.height j z) ↔
      (σ ≤ leftSide.height z ∨ σ ≤ bottomSide.height z) ∧
      (σ ≤ bottomSide.height z ∨ σ ≤ (rightSide 0).height z) ∧
      (σ ≤ leftSide.height z ∨ σ ≤ (rightSide 0).height z) := by
  refine ⟨fun h => ⟨h 0 1 (by decide), h 1 2 (by decide), h 0 2 (by decide)⟩,
    fun ⟨h1, h2, h3⟩ i j hij => ?_⟩
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl hij
    | exact h1
    | exact h2
    | exact h3
    | exact h1.symm
    | exact h2.symm
    | exact h3.symm

variable {σ k : ℝ} {e : Quad k ≃ₜ Region}

/-- A point of the quadrilateral that is close to at most one side, by the near side of a half and
the other one. -/
theorem thick_quadrilateral_iff (hk : 0 < k) (s : Bool) {z : ℍ} :
    (∀ i j, i ≠ j → σ ≤ (quadrilateral k hk).height i z ∨ σ ≤ (quadrilateral k hk).height j z) ↔
      ((σ ≤ leftSide.height z ∨ σ ≤ (nearSide k s).height z) ∧
      (σ ≤ (nearSide k s).height z ∨ σ ≤ (rightSide k).height z) ∧
      (σ ≤ leftSide.height z ∨ σ ≤ (rightSide k).height z)) ∧
      (σ ≤ leftSide.height z ∨ σ ≤ (nearSide k !s).height z) ∧
      (σ ≤ (nearSide k !s).height z ∨ σ ≤ (rightSide k).height z) ∧
      (σ ≤ (nearSide k s).height z ∨ σ ≤ (nearSide k !s).height z) := by
  cases s
  · refine ⟨fun h => ⟨⟨h 0 3 (by decide), h 3 2 (by decide), h 0 2 (by decide)⟩, h 0 1 (by decide),
      h 1 2 (by decide), h 3 1 (by decide)⟩, fun ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ i j hij => ?_⟩
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | exact h1
      | exact h2
      | exact h3
      | exact h4
      | exact h5
      | exact h6
      | exact h1.symm
      | exact h2.symm
      | exact h3.symm
      | exact h4.symm
      | exact h5.symm
      | exact h6.symm
  · refine ⟨fun h => ⟨⟨h 0 1 (by decide), h 1 2 (by decide), h 0 2 (by decide)⟩, h 0 3 (by decide),
      h 3 2 (by decide), h 1 3 (by decide)⟩, fun ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ i j hij => ?_⟩
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | exact h1
      | exact h2
      | exact h3
      | exact h4
      | exact h5
      | exact h6
      | exact h1.symm
      | exact h2.symm
      | exact h3.symm
      | exact h4.symm
      | exact h5.symm
      | exact h6.symm

/-- **The heights of corresponding points** of the triangle and of the quadrilateral. -/
theorem IsMarking.exists_stretch (he : IsMarking σ k e) (hk : 0 < k) {s : Bool}
    {p : triangle.chamber} {q : (quadrilateral k hk).chamber}
    (h : e (chamberHomeoQuad k hk q) = toRegion s p)
    (hq : σ ≤ leftSide.height q ∨ σ ≤ (rightSide k).height q) : ∃ t ∈ Icc (1 / 2 : ℝ) 1,
      (leftSide.height q, (nearSide k s).height q, (rightSide k).height q) ∈ farPart σ k ∧
      stretchAll σ t (leftSide.height q, (nearSide k s).height q, (rightSide k).height q) ∈
        triangleFarPart σ ∧
      (leftSide.height p, bottomSide.height p, (rightSide 0).height p) = stretchAll σ t
        (leftSide.height q, (nearSide k s).height q, (rightSide k).height q) ∧
      (nearSide k s).height q ≤ (nearSide k !s).height q := by
  obtain ⟨t, ht, h1, h0, h2, h3⟩ := he.far (chamberHomeoQuad k hk q) (le_max_iff.2 hq)
  have e1 := height_add_height hk q
  have e2 : farPoint k (chamberHomeoQuad k hk q).1 =
      (leftSide.height q, (leftSide.height q + (rightSide k).height q) / (2 * k) -
        |((topSide k).height q - bottomSide.height q) / 2|, (rightSide k).height q) := rfl
  have h3' : 0 < (toRegion s p).1.2 * (((topSide k).height q - bottomSide.height q) / 2) := by
    rw [← h]
    exact h3
  have e3 : (leftSide.height q + (rightSide k).height q) / (2 * k) -
      |((topSide k).height q - bottomSide.height q) / 2| = (nearSide k s).height q ∧
        (nearSide k s).height q ≤ (nearSide k !s).height q := by
    have hp := (p : ℍ).im_pos
    have e4 : (leftSide.height q + (rightSide k).height q) / (2 * k) =
        (bottomSide.height q + (topSide k).height q) / 2 := by
      rw [e1]
      field_simp
    rw [e4]
    cases s
    · have h4 : (topSide k).height q - bottomSide.height q < 0 := by
        by_contra! h4
        refine absurd h3' (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg
          (div_nonpos_of_nonpos_of_nonneg ?_ hp.le) (div_nonneg h4 zero_le_two)))
        simp [Square.sign]
      rw [abs_of_neg (div_neg_of_neg_of_pos h4 two_pos)]
      refine ⟨?_, (sub_neg.1 h4).le⟩
      show _ = (topSide k).height q
      ring
    · have h4 : 0 < (topSide k).height q - bottomSide.height q := by
        by_contra! h4
        refine absurd h3' (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos
          (div_nonneg ?_ hp.le) (div_nonpos_of_nonpos_of_nonneg h4 zero_le_two)))
        simp [Square.sign]
      rw [abs_of_pos (div_pos h4 two_pos)]
      refine ⟨?_, (sub_pos.1 h4).le⟩
      show _ = bottomSide.height q
      ring
  rw [e2, e3.1] at h0 h1 h2
  rw [h, triPoint_toRegion] at h2
  exact ⟨t, ht, h1, h0, h2, e3.2⟩

/-- **Corresponding points** are close to at most one side of the triangle or of the quadrilateral
at the same time. -/
theorem IsMarking.thick_iff (he : IsMarking σ k e) (hσ : 0 < σ) (hk : 0 < k) (hk' : k ≤ 1 / 2)
    {s : Bool} {p : triangle.chamber} {q : (quadrilateral k hk).chamber}
    (h : e (chamberHomeoQuad k hk q) = toRegion s p) :
    (∀ i j, i ≠ j → σ ≤ triangle.height i p ∨ σ ≤ triangle.height j p) ↔
      ∀ i j, i ≠ j → σ ≤ (quadrilateral k hk).height i q ∨ σ ≤ (quadrilateral k hk).height j q := by
  rw [thick_triangle_iff, thick_quadrilateral_iff hk s]
  by_cases hq : σ ≤ leftSide.height q ∨ σ ≤ (rightSide k).height q
  · obtain ⟨t, ht, h1, -, h2, h3⟩ := he.exists_stretch hk h hq
    have ht0 : 0 < t := by linarith [ht.1]
    have h4 : ∀ x, σ ≤ stretch σ t x ↔ σ ≤ x := fun x => by
      refine ⟨fun h4 => not_lt.1 fun h5 => ?_, le_stretch ht0.le⟩
      rw [stretch_of_le h5.le] at h4
      exact absurd h5 (not_lt.2 h4)
    have h5 : σ ≤ (nearSide k !s).height q := by
      have e1 := height_add_height hk q
      have e2 : bottomSide.height q + (topSide k).height q =
          (nearSide k s).height q + (nearSide k !s).height q := by
        cases s
        · exact add_comm _ _
        · rfl
      have h6 : 2 * k * σ ≤ 2 * k * (nearSide k !s).height q := by
        obtain ⟨ha, -, hc, -⟩ := h1
        have h7 := mul_le_mul_of_nonneg_left h3 hk.le
        have h8 : k * σ ≤ 1 / 2 * σ := mul_le_mul_of_nonneg_right hk' hσ.le
        rw [e2] at e1
        dsimp only at ha hc
        rcases hq with h | h <;> linarith
      exact le_of_mul_le_mul_left h6 (by positivity)
    have e1 : leftSide.height p = stretch σ t (leftSide.height q) := congrArg Prod.fst h2
    have e2 : bottomSide.height p = stretch σ t ((nearSide k s).height q) :=
      congrArg (fun x => x.2.1) h2
    have e3 : (rightSide 0).height p = stretch σ t ((rightSide k).height q) :=
      congrArg (fun x => x.2.2) h2
    rw [e1, e2, e3, h4, h4, h4]
    simp only [h5, or_true, true_or, and_true]
  · refine iff_of_false (fun h1 => ?_) fun h1 => hq h1.1.2.2
    rw [not_or, not_le, not_le] at hq
    have h2 := (he.band (chamberHomeoQuad k hk q) (max_lt hq.1 hq.2)).1
    have h3 := triPoint_toRegion s p
    rw [h] at h2
    have h4 := mul_le_mul_of_nonneg_left (le_abs_self (toRegion s p).1.1)
      (abs_nonneg (toRegion s p).1.2)
    have h5 := mul_le_mul_of_nonneg_left (neg_le_abs (toRegion s p).1.1)
      (abs_nonneg (toRegion s p).1.2)
    have e1 : |(toRegion s p).1.2| * (1 + (toRegion s p).1.1) = leftSide.height p :=
      congrArg Prod.fst h3
    have e2 : |(toRegion s p).1.2| * (1 - (toRegion s p).1.1) = (rightSide 0).height p :=
      congrArg (fun x => x.2.2) h3
    rcases h1.2.2 with h1 | h1 <;> linarith

/-- The heights of a point that is close to at most one side are bounded. -/
theorem height_le_of_thick (hσ : 0 < σ) (hk : k ≤ 1) {p : ℝ × ℝ × ℝ} (hp : p ∈ farPart σ k)
    (h : (σ ≤ p.1 ∨ σ ≤ p.2.1) ∧ (σ ≤ p.2.1 ∨ σ ≤ p.2.2) ∧ (σ ≤ p.1 ∨ σ ≤ p.2.2)) :
    p.1 ≤ 4 / σ ∧ p.2.1 ≤ 4 / σ ∧ p.2.2 ≤ 4 / σ := by
  obtain ⟨h1, h2⟩ := mul_le_of_mem_farPart hp
  obtain ⟨ha, hb, hc, -, -, -⟩ := hp
  rw [pairSum] at h1
  have n1 := mul_nonneg ha hb
  have n2 := mul_nonneg hb hc
  have n3 := mul_nonneg hc ha
  rw [le_div_iff₀ hσ, le_div_iff₀ hσ, le_div_iff₀ hσ]
  refine ⟨?_, by linarith, ?_⟩
  · rcases h.2.1 with h3 | h3
    · linarith [mul_le_mul_of_nonneg_left h3 ha]
    · linarith [mul_le_mul_of_nonneg_left h3 ha]
  · rcases h.1 with h3 | h3
    · linarith [mul_le_mul_of_nonneg_left h3 hc]
    · linarith [mul_le_mul_of_nonneg_left h3 hc]

/-- **The distances between corresponding points** differ little when the arc is short. -/
theorem exists_abs_sinh_sub_le (hσ : 0 < σ) (hσ' : σ ≤ 1 / 4) : ∃ M : ℝ, 0 ≤ M ∧
    ∀ (k : ℝ) (hk : 0 < k), k ≤ 1 / 2 → ∀ e : Quad k ≃ₜ Region, IsMarking σ k e →
      ∀ (s : Bool) (p p' : triangle.chamber) (q q' : (quadrilateral k hk).chamber),
      e (chamberHomeoQuad k hk q) = toRegion s p → e (chamberHomeoQuad k hk q') = toRegion s p' →
      (∀ i j, i ≠ j → σ ≤ (quadrilateral k hk).height i q ∨ σ ≤ (quadrilateral k hk).height j q) →
      (∀ i j, i ≠ j → σ ≤ (quadrilateral k hk).height i q' ∨ σ ≤ (quadrilateral k hk).height j q') →
      |4 * Real.sinh (dist (q : ℍ) q' / 2) ^ 2 - 4 * Real.sinh (dist (p : ℍ) p' / 2) ^ 2| ≤
        M * k * (4 * Real.sinh (dist (q : ℍ) q' / 2) ^ 2) := by
  obtain ⟨R, hR⟩ : ∃ R, R = 4 / σ := ⟨_, rfl⟩
  have hR0 : 0 ≤ R := by rw [hR]; positivity
  obtain ⟨C, hC, hCk⟩ := exists_abs_pairSum_sub_le hσ hσ' hR0
  refine ⟨1 + (1 + C) * (1 + R ^ 2), by positivity, ?_⟩
  intro k hk hk' e he s p p' q q' hq hq' hthick hthick'
  rw [thick_quadrilateral_iff hk s] at hthick hthick'
  obtain ⟨t, ht, h1, h2, h3, -⟩ := he.exists_stretch hk hq hthick.1.2.2
  obtain ⟨t', ht', h1', h2', h3', -⟩ := he.exists_stretch hk hq' hthick'.1.2.2
  have b := height_le_of_thick hσ (by linarith) h1 hthick.1
  have b' := height_le_of_thick hσ (by linarith) h1' hthick'.1
  rw [← hR] at b b'
  obtain ⟨S, hS⟩ : ∃ S, S = 4 * Real.sinh (dist (q : ℍ) q' / 2) ^ 2 := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by rw [hS]; positivity
  have d1 := (quadrilateral k hk).height_sub_sq_le 0 (q.2 0) (q'.2 0) b.1 b'.1
  have d3 := (quadrilateral k hk).height_sub_sq_le 2 (q.2 2) (q'.2 2) b.2.2 b'.2.2
  have d2 : ((nearSide k s).height q - (nearSide k s).height q') ^ 2 ≤ (1 + R ^ 2) * S := by
    rw [hS]
    cases s
    · exact (quadrilateral k hk).height_sub_sq_le 3 (q.2 3) (q'.2 3) b.2.1 b'.2.1
    · exact (quadrilateral k hk).height_sub_sq_le 1 (q.2 1) (q'.2 1) b.2.1 b'.2.1
  rw [← hS] at d1 d3
  have key := hCk k hk.le (by linarith) _ h1 _ h1' b b' (√((1 + R ^ 2) * S)) (Real.abs_le_sqrt d1)
    (Real.abs_le_sqrt d2) (Real.abs_le_sqrt d3) t ht t' ht' h2.2.2.2.2 h2'.2.2.2.2
  rw [Real.sq_sqrt (by positivity)] at key
  have f1 := dist_formula_near hk s q q'
  have f2 := dist_formula 0 p p'
  have e1 : leftSide.height p = stretch σ t (leftSide.height q) := congrArg Prod.fst h3
  have e2 : bottomSide.height p = stretch σ t ((nearSide k s).height q) :=
    congrArg (fun x => x.2.1) h3
  have e3 : (rightSide 0).height p = stretch σ t ((rightSide k).height q) :=
    congrArg (fun x => x.2.2) h3
  have e1' : leftSide.height p' = stretch σ t' (leftSide.height q') := congrArg Prod.fst h3'
  have e2' : bottomSide.height p' = stretch σ t' ((nearSide k s).height q') :=
    congrArg (fun x => x.2.1) h3'
  have e3' : (rightSide 0).height p' = stretch σ t' ((rightSide k).height q') :=
    congrArg (fun x => x.2.2) h3'
  rw [add_zero, one_mul, zero_mul, zero_sub, e1, e2, e3, e1', e2', e3'] at f2
  rw [← hS] at f1 ⊢
  rw [f2]
  dsimp only at key
  rw [abs_le] at key ⊢
  have k2 := mul_le_mul_of_nonneg_left d2 hk.le
  have k3 := mul_nonneg hk.le (sq_nonneg ((nearSide k s).height q - (nearSide k s).height q'))
  have k4 := mul_nonneg hk.le hS0
  constructor <;> linarith

/-- **A marking hardly changes distances** between points that are close to at most one side, when
the arc is short. -/
theorem exists_dist_le (hσ : 0 < σ) (hσ' : σ ≤ 1 / 4) {ε : ℝ} (hε : 0 < ε) : ∃ k₀ > 0,
    ∀ (k : ℝ) (hk : 0 < k), k ≤ k₀ → k ≤ 1 / 2 → ∀ e : Quad k ≃ₜ Region, IsMarking σ k e →
      ∀ (s : Bool) (p p' : triangle.chamber) (q q' : (quadrilateral k hk).chamber),
      e (chamberHomeoQuad k hk q) = toRegion s p → e (chamberHomeoQuad k hk q') = toRegion s p' →
      (∀ i j, i ≠ j → σ ≤ (quadrilateral k hk).height i q ∨ σ ≤ (quadrilateral k hk).height j q) →
      (∀ i j, i ≠ j → σ ≤ (quadrilateral k hk).height i q' ∨ σ ≤ (quadrilateral k hk).height j q') →
      dist (q : ℍ) q' ≤ Real.exp ε * dist (p : ℍ) p' ∧
        dist (p : ℍ) p' ≤ Real.exp ε * dist (q : ℍ) q' := by
  obtain ⟨M, hM, h⟩ := exists_abs_sinh_sub_le hσ hσ'
  have hc : 1 < Real.exp ε := Real.one_lt_exp_iff.2 hε
  obtain ⟨c, hcε⟩ : ∃ c, c = Real.exp ε := ⟨_, rfl⟩
  rw [← hcε] at hc ⊢
  have hc2 : 1 < c ^ 2 := one_lt_pow₀ hc two_ne_zero
  have hη : 0 < 1 - (c ^ 2)⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hc2)
  refine ⟨(1 - (c ^ 2)⁻¹) / (M + 1), by positivity, ?_⟩
  intro k hk hk0 hk' e he s p p' q q' hq hq' ht ht'
  have h1 := abs_le.1 (h k hk hk' e he s p p' q q' hq hq' ht ht')
  have h2 : M * k ≤ 1 - (c ^ 2)⁻¹ := by
    rw [le_div_iff₀ (by positivity)] at hk0
    linarith
  have h3 : 0 ≤ 4 * Real.sinh (dist (q : ℍ) q' / 2) ^ 2 := by positivity
  have h4 := mul_le_mul_of_nonneg_right h2 h3
  have h5 : c ^ 2 * (c ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  refine ⟨le_mul_of_sinh_sq_le hc.le dist_nonneg ?_, le_mul_of_sinh_sq_le hc.le dist_nonneg ?_⟩
  · have h6 : (c ^ 2)⁻¹ * (4 * Real.sinh (dist (q : ℍ) q' / 2) ^ 2) ≤
        4 * Real.sinh (dist (p : ℍ) p' / 2) ^ 2 := by linarith
    have h7 := mul_le_mul_of_nonneg_left h6 (sq_nonneg c)
    rwa [← mul_assoc, h5, one_mul] at h7
  · have h6 : 2 - (c ^ 2)⁻¹ ≤ c ^ 2 := by
      have h7 : 0 < (c ^ 2)⁻¹ := by positivity
      nlinarith [sq_nonneg (c ^ 2 - 1)]
    have h7 := mul_le_mul_of_nonneg_right h6 h3
    linarith

end ComplementaryLemmas.Pinching

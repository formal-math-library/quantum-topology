/-
The annulus near its marked points.
-/
import Canon.Lemmas.Planar.RoundNetwork
import Canon.Skein.Planar.AnnularNetwork
import Mathlib.Analysis.Complex.Basic

/-!
# The annulus near its marked points

The marked points of the annulus `A_{j,k}` lie inside horizontal edges of its two rectangles, so
near a marked point the annulus is a half plane above or below that edge.

## Main results

* `ComparisonTheorems.AnnularIsotopy.mem_annulusMarks`: the coordinates of the marked points.
* `ComparisonTheorems.AnnularIsotopy.eventually_mem_annulus_iff`: the annulus near a marked point.
-/

open Set Filter Topology Complex PlanarAlgebra

namespace ComparisonTheorems.AnnularIsotopy

/-- The marked points of the standard box. -/
theorem mem_range_standardBoxMark {k : ℕ} {z : ℂ} :
    z ∈ range (standardBoxMark k) ↔
      (∃ i : ℕ, 1 ≤ i ∧ i ≤ k ∧ z.re = i) ∧ (z.im = 0 ∨ z.im = 1) := by
  constructor
  · rintro ⟨i, rfl⟩
    unfold standardBoxMark
    split_ifs with h
    · exact ⟨⟨i + 1, by omega, by omega, by simp⟩, Or.inr rfl⟩
    · exact ⟨⟨2 * k - i, by omega, by omega, rfl⟩, Or.inl rfl⟩
  · rintro ⟨⟨i, h1, h2, h3⟩, h | h⟩
    · refine ⟨⟨2 * k - i, by omega⟩, ?_⟩
      unfold standardBoxMark
      rw [if_neg (by simp only; omega)]
      refine Complex.ext ?_ h.symm
      rw [h3]
      simp only [Nat.cast_inj]
      omega
    · refine ⟨⟨i - 1, by omega⟩, ?_⟩
      unfold standardBoxMark
      rw [if_pos (by simp only; omega)]
      refine Complex.ext ?_ h.symm
      rw [h3]
      simp only
      rw [← Nat.cast_add_one, Nat.sub_add_cancel h1]

/-- The marked points of the annulus `A_{j,k}`: the points `(i, 0)` and `(i, 1)` of the inner
rectangle and the corresponding points of the outer one. -/
theorem mem_annulusMarks {j k : ℕ} {z : ℂ} :
    z ∈ annulusMarks j k ↔
      ((∃ i : ℕ, 1 ≤ i ∧ i ≤ j ∧ z.re = i) ∧ (z.im = 0 ∨ z.im = 1)) ∨
      ((∃ i : ℕ, 1 ≤ i ∧ i ≤ k ∧ z.re = ((j : ℝ) + 2) * i - 1 / 2) ∧
        (z.im = -(1 / 2) ∨ z.im = (j : ℝ) + 3 / 2)) := by
  have hj : (j : ℝ) + 2 ≠ 0 := by positivity
  rw [annulusMarks, mem_union, mem_range_standardBoxMark]
  refine or_congr Iff.rfl ?_
  have h1 : z ∈ range (annulusOuterMark j k) ↔
      ((j : ℝ) + 2)⁻¹ • (z + ⟨1 / 2, 1 / 2⟩) ∈ range (standardBoxMark k) := by
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨i, ?_⟩
      rw [annulusOuterMark, sub_add_cancel, smul_smul, inv_mul_cancel₀ hj, one_smul]
    · rintro ⟨i, h⟩
      refine ⟨i, ?_⟩
      rw [annulusOuterMark, h, smul_smul, mul_inv_cancel₀ hj, one_smul, add_sub_cancel_right]
  rw [h1, mem_range_standardBoxMark]
  simp only [smul_re, smul_im, add_re, add_im, smul_eq_mul]
  refine and_congr (exists_congr fun i => and_congr Iff.rfl (and_congr Iff.rfl ?_)) (or_congr ?_ ?_)
  · rw [inv_mul_eq_iff_eq_mul₀ hj]
    constructor <;> intro h <;> linarith
  · rw [mul_eq_zero, or_iff_right (inv_ne_zero hj)]
    constructor <;> intro h <;> linarith
  · rw [inv_mul_eq_iff_eq_mul₀ hj]
    constructor <;> intro h <;> linarith

/-- Near a marked point the annulus is the half plane above or below an edge. -/
theorem eventually_mem_annulus_iff {j k : ℕ} {p : ℂ} (hp : p ∈ annulusMarks j k) :
    ∃ L : ℂ →L[ℝ] ℝ, (L = imCLM ∨ L = -imCLM) ∧
      ∀ᶠ q in 𝓝 p, q ∈ annulus j k ↔ L p ≤ L q := by
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hre : ∀ {a b : ℝ}, p.re ∈ Ioo a b → ∀ᶠ q : ℂ in 𝓝 p, q.re ∈ Ioo a b := fun h =>
    continuous_re.continuousAt.eventually (Ioo_mem_nhds h.1 h.2)
  have him : ∀ {a b : ℝ}, p.im ∈ Ioo a b → ∀ᶠ q : ℂ in 𝓝 p, q.im ∈ Ioo a b := fun h =>
    continuous_im.continuousAt.eventually (Ioo_mem_nhds h.1 h.2)
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hw : (j : ℝ) + 1 < ((j : ℝ) + 2) * ((k : ℝ) + 1) - 1 / 2 := by nlinarith
  rcases mem_annulusMarks.1 hp with ⟨⟨i, h1, h2, h3⟩, h | h⟩ | ⟨⟨i, h1, h2, h3⟩, h | h⟩
  · have h1' : (1 : ℝ) ≤ i := by exact_mod_cast h1
    have h2' : (i : ℝ) ≤ j := by exact_mod_cast h2
    refine ⟨-imCLM, Or.inr rfl, ?_⟩
    filter_upwards [hre (a := 0) (b := j + 1) ⟨by linarith, by linarith⟩,
      him (a := -(1 / 2)) (b := 1) ⟨by linarith, by linarith⟩] with q hq hq'
    rw [mem_annulus' rfl rfl rfl]
    simp only [neg_apply, imCLM_apply, h]
    constructor
    · rintro ⟨-, hn⟩
      by_contra h'
      exact hn ⟨hq, by linarith, hq'.2⟩
    · intro h'
      exact ⟨⟨⟨by linarith [hq.1], by linarith [hq.2]⟩, hq'.1.le, by linarith⟩, fun hn => by
        linarith [hn.2.1]⟩
  · have h1' : (1 : ℝ) ≤ i := by exact_mod_cast h1
    have h2' : (i : ℝ) ≤ j := by exact_mod_cast h2
    refine ⟨imCLM, Or.inl rfl, ?_⟩
    filter_upwards [hre (a := 0) (b := j + 1) ⟨by linarith, by linarith⟩,
      him (a := 0) (b := j + 3 / 2) ⟨by linarith, by linarith⟩] with q hq hq'
    rw [mem_annulus' rfl rfl rfl]
    simp only [imCLM_apply, h]
    constructor
    · rintro ⟨-, hn⟩
      by_contra h'
      exact hn ⟨hq, hq'.1, by linarith⟩
    · intro h'
      exact ⟨⟨⟨by linarith [hq.1], by linarith [hq.2]⟩, by linarith, hq'.2.le⟩, fun hn => by
        linarith [hn.2.2]⟩
  · have h1' : (1 : ℝ) ≤ i := by exact_mod_cast h1
    have h2' : (i : ℝ) ≤ k := by exact_mod_cast h2
    refine ⟨imCLM, Or.inl rfl, ?_⟩
    filter_upwards [hre (a := -(1 / 2)) (b := ((j : ℝ) + 2) * ((k : ℝ) + 1) - 1 / 2)
      ⟨by nlinarith, by nlinarith⟩, him (a := -1) (b := 0) ⟨by linarith, by linarith⟩] with q hq hq'
    rw [mem_annulus' rfl rfl rfl]
    simp only [imCLM_apply, h]
    constructor
    · rintro ⟨h', -⟩
      exact h'.2.1
    · intro h'
      exact ⟨⟨⟨hq.1.le, hq.2.le⟩, h', by linarith [hq'.2]⟩, fun hn => by linarith [hn.2.1, hq'.2]⟩
  · have h1' : (1 : ℝ) ≤ i := by exact_mod_cast h1
    have h2' : (i : ℝ) ≤ k := by exact_mod_cast h2
    refine ⟨-imCLM, Or.inr rfl, ?_⟩
    filter_upwards [hre (a := -(1 / 2)) (b := ((j : ℝ) + 2) * ((k : ℝ) + 1) - 1 / 2)
      ⟨by nlinarith, by nlinarith⟩, him (a := 1) (b := j + 2) ⟨by linarith, by linarith⟩]
      with q hq hq'
    rw [mem_annulus' rfl rfl rfl]
    simp only [neg_apply, imCLM_apply, h, neg_le_neg_iff]
    constructor
    · rintro ⟨h', -⟩
      exact h'.2.2
    · intro h'
      exact ⟨⟨⟨hq.1.le, hq.2.le⟩, by linarith [hq'.1], h'⟩, fun hn => by linarith [hn.2.2, hq'.1]⟩

end ComparisonTheorems.AnnularIsotopy

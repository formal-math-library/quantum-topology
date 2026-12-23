/-
The wedge of an upright strand.
-/
import Canon.Lemmas.FloerAnalysis.HS.Proofs.WedgeRegion

/-!
# The wedge of an upright strand

The coordinates of the standard triangle take every value on it.  So for an upright strand the
wedge is all that lies between the axis and the graph over the angles from the zero of the graph
to the strand.

## Main results

* `FloerAnalysis.HS.exists_triangleCoord_eq`: every point of the triangle has coordinates.
* `FloerAnalysis.HS.IsShapeData.wedge_eq_of_upright`: the wedge of an upright strand.
-/

noncomputable section

open Set Metric Function Complex
open scoped Real

namespace FloerAnalysis.HS

/-- **Every point of the triangle is the coordinate of a point of the disc.** -/
theorem exists_triangleCoord_eq {x : ℝ × ℝ} (hx : x ∈ shapeDomain) :
    ∃ z ∈ closedBall (0 : ℂ) 1, triangleCoord z = x := by
  obtain ⟨h0, h1, h2⟩ := hx
  set b := 2 * x.2 - x.1 with hb
  have hb1 : |b| ≤ x.1 := abs_le.2 ⟨by linarith, by linarith⟩
  set v := 1 - |b| - 2 * (1 - x.1) with hv
  have hv1 : |v| ≤ 1 - |b| := abs_le.2 ⟨by linarith, by linarith⟩
  set k := √((1 - |b|) / (1 + |b|)) with hk
  have hpos : (0 : ℝ) < 1 + |b| := by linarith [abs_nonneg b]
  have hkk : k ^ 2 * (1 + |b|) = 1 - |b| := by
    rw [hk, Real.sq_sqrt (div_nonneg (by linarith) hpos.le), div_mul_cancel₀ _ hpos.ne']
  have hre : v / k * k = v := by
    rcases eq_or_ne k 0 with h | h
    · rw [h] at hkk
      have : |v| = 0 := le_antisymm (by nlinarith) (abs_nonneg v)
      rw [h, mul_zero, abs_eq_zero.1 this]
    · exact div_mul_cancel₀ _ h
  refine ⟨⟨v / k, b⟩, mem_closedBall_zero_iff.2 ?_, Prod.ext ?_ ?_⟩
  · rw [Complex.norm_def, Real.sqrt_le_one, Complex.normSq_apply]
    rcases eq_or_ne k 0 with h | h
    · simp only [h, div_zero, mul_zero, zero_add]
      nlinarith [abs_le.1 (hb1.trans h2)]
    · have hk2 : 0 < k ^ 2 := by positivity
      have hsq : v ^ 2 ≤ (1 - |b|) ^ 2 := by
        nlinarith [abs_nonneg v, sq_abs v, mul_self_le_mul_self (abs_nonneg v) hv1]
      have hq : (v / k) * (v / k) * k ^ 2 = v ^ 2 := by field_simp
      have hle : (v / k) * (v / k) ≤ (1 - |b|) * (1 + |b|) := by
        refine le_of_mul_le_mul_right ?_ hk2
        rw [hq, mul_assoc, mul_comm (1 + |b|) (k ^ 2), hkk]
        linarith [sq (1 - |b|)]
      nlinarith [abs_mul_abs_self b]
  · simp only [triangleCoord, discDepth]
    rw [hre, hv]
    ring
  · simp only [triangleCoord, discDepth]
    rw [hre, hv, hb]
    ring

/-- **The wedge of an upright strand** is all between the axis and the graph. -/
theorem IsShapeData.wedge_eq_of_upright {θ s₁ : ℝ} {h : ℝ → ℝ} {J : Set ℝ}
    (hD : IsShapeData θ s₁ (fun _ => s₁) h J) :
    wedge θ s₁ (fun _ => s₁) h = {p | p.1 ∈ uIcc θ s₁ ∧ p.2 ∈ uIcc 0 (h p.1)} := by
  have hseg : ∀ {P : ℝ}, P ∈ Icc (0 : ℝ) 1 → θ + P * (s₁ - θ) ∈ uIcc θ s₁ := fun {P} hP =>
    (convex_uIcc θ s₁).add_smul_sub_mem left_mem_uIcc right_mem_uIcc hP
  have hgr : ∀ {w y : ℝ}, w ∈ Icc (0 : ℝ) 1 → w * y ∈ uIcc 0 y := fun {w y} hw => by
    simpa using (convex_uIcc (0 : ℝ) y).add_smul_sub_mem left_mem_uIcc right_mem_uIcc hw
  have hne : s₁ - θ ≠ 0 := hD.sub_ne hD.zero_mem
  have htop : h s₁ ≠ 0 := fun e => by simpa [e] using hD.top_pos.ne'
  have hcoord : ∀ P Q : ℝ, shapeCoord θ s₁ (fun _ => s₁) h (P, Q) =
      (θ + P * (s₁ - θ), Q / P * h (θ + P * (s₁ - θ))) := fun P Q => by
    simp only [shapeCoord, shapeAngle, heightShare, strandHeight, mul_div_assoc, div_self htop,
      mul_one]
  refine Subset.antisymm ?_ fun p hp => ?_
  · rintro _ ⟨z, hz, rfl⟩
    have hx : triangleCoord z ∈ shapeDomain := triangleCoord_mem (mem_closedBall_zero_iff.1 hz)
    obtain ⟨hw, -, hP, -, -⟩ := hD.shapeCoord_mem hx
    simp only
    rw [show triangleCoord z = ((triangleCoord z).1, (triangleCoord z).2) from rfl, hcoord]
    exact ⟨hseg hP, hgr hw⟩
  obtain ⟨hp1, hp2⟩ := hp
  obtain ⟨P, hP, hPe⟩ : ∃ P ∈ Icc (0 : ℝ) 1, p.1 = θ + P * (s₁ - θ) := by
    refine ⟨(p.1 - θ) / (s₁ - θ), ?_, by rw [div_mul_cancel₀ _ hne]; ring⟩
    rcases mem_uIcc.1 hp1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have : 0 < s₁ - θ := lt_of_le_of_ne (by linarith) hne.symm
      exact ⟨div_nonneg (by linarith) this.le, (div_le_one this).2 (by linarith)⟩
    · have : s₁ - θ < 0 := lt_of_le_of_ne (by linarith) hne
      exact ⟨div_nonneg_of_nonpos (by linarith) this.le, (div_le_one_of_neg this).2 (by linarith)⟩
  rcases hP.1.eq_or_lt with h0 | h0
  · rw [← h0, zero_mul, add_zero] at hPe
    rw [hPe, hD.zero, uIcc_self, mem_singleton_iff] at hp2
    obtain ⟨z, hz, hzx⟩ := exists_triangleCoord_eq (x := (0, 0)) ⟨le_rfl, le_rfl, zero_le_one⟩
    exact ⟨z, hz, by simp only [hzx, hcoord]; exact Prod.ext (by simp [hPe]) (by simp [hp2])⟩
  have hh : h p.1 ≠ 0 := fun e => by
    have := hD.pos 0 hD.zero_mem P ⟨h0, hP.2⟩
    rw [← hPe, e, mul_zero] at this
    exact lt_irrefl _ this
  set w := p.2 / h p.1
  have hw : w ∈ Icc (0 : ℝ) 1 := by
    rcases mem_uIcc.1 hp2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have : 0 < h p.1 := lt_of_le_of_ne (h1.trans h2) hh.symm
      exact ⟨div_nonneg h1 this.le, (div_le_one this).2 h2⟩
    · have : h p.1 < 0 := lt_of_le_of_ne (h1.trans h2) hh
      exact ⟨div_nonneg_of_nonpos h2 this.le, (div_le_one_of_neg this).2 h1⟩
  obtain ⟨z, hz, hzx⟩ := exists_triangleCoord_eq (x := (P, w * P))
    ⟨mul_nonneg hw.1 hP.1, mul_le_of_le_one_left hP.1 hw.2, hP.2⟩
  refine ⟨z, hz, ?_⟩
  simp only [hzx, hcoord, mul_div_assoc, div_self h0.ne', mul_one, ← hPe, w, div_mul_cancel₀ _ hh]

end FloerAnalysis.HS

end

/-
An arc from a marked point of the plane back to it, round a second marked point.
-/
import Canon.Lemmas.CurveDiagram.DiscChart
import Canon.Lemmas.CurveDiagram.MonogonArc

/-!
# A lasso in the plane with two marks

* `CurveDiagram.lassoArc` : the unit circle `s ↦ exp (2πis)` run once from the marked point `1`
  of the plane with the marks `0` and `1` back to it. An arc with both ends at one mark; the
  disc which it bounds holds the other mark, so it is not a monogon.
* `CurveDiagram.mem_support_lassoArc`, `CurveDiagram.cross_lassoArc` : it covers the unit circle
  and has no crossing.
* `CurveDiagram.marks_discChart_lasso` : the disc with centre `-1` and radius `2` holds both
  marks, the mark `1` at the point `1` of its rim and the mark `0` inside.
* `CurveDiagram.support_lassoArc_inter_discChart`, `CurveDiagram.support_lassoArc_subset` : this
  disc shows the lasso as a circle through the point `1` of its rim, and the lasso lies in the
  open disc away from the mark `1`.
-/

open Set Topology
open scoped Manifold ContDiff

namespace CurveDiagram

/-- The lasso: the unit circle `s ↦ exp (2πis)` run once, from the marked point `1` of the plane
with the marks `0` and `1` back to it. A curve diagram with one arc, which bounds a disc that
holds the mark `0`. -/
noncomputable def lassoArc : CurveDiagram 𝓘(ℝ, ℂ) ℂ ({0, 1} : Finset ℂ) :=
  (circleLoop ∅ 0 1 one_ne_zero fun _ ↦ Finset.notMem_empty _).toArcDiagram {0, 1}
    (by
      change (0 : ℂ) + 1 * Complex.exp (2 * Real.pi * Complex.I * (0 : ℝ)) ∈ ({0, 1} : Finset ℂ)
      rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, zero_add, one_mul]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self 1))
    fun s hs h ↦ by
      have h2 : (0 : ℂ) + 1 * Complex.exp (2 * Real.pi * Complex.I * s) ∈ ({0, 1} : Finset ℂ) := h
      rw [zero_add, one_mul, Finset.mem_insert, Finset.mem_singleton] at h2
      rcases h2 with h2 | h2
      · exact Complex.exp_ne_zero _ h2
      · have h3 := exp_two_pi_I_mul_injOn_Ico (s := s) (t := 0) ⟨hs.1.le, hs.2⟩
          ⟨le_rfl, zero_lt_one⟩ (by simpa using h2)
        exact hs.1.ne' h3

/-- The lasso is the curve `s ↦ exp (2πis)`. -/
theorem path_lassoArc (c : Fin lassoArc.nA ⊕ Fin lassoArc.nL) (s : ℝ) :
    lassoArc.path c s = Complex.exp (2 * Real.pi * Complex.I * s) :=
  (zero_add _).trans (one_mul _)

/-- The lasso covers the unit circle. -/
theorem mem_support_lassoArc (x : ℂ) : x ∈ lassoArc.support ↔ ‖x‖ = 1 := by
  rw [lassoArc, PlaneLoop.support_toArcDiagram]
  constructor
  · rintro ⟨s, rfl⟩
    change ‖(0 : ℂ) + 1 * Complex.exp (2 * Real.pi * Complex.I * s)‖ = 1
    rw [zero_add, one_mul, norm_exp_two_pi_I_mul]
  · intro hx
    obtain ⟨s, hs⟩ := exists_exp_two_pi_I_mul_eq hx
    refine ⟨s, ?_⟩
    change (0 : ℂ) + 1 * Complex.exp (2 * Real.pi * Complex.I * s) = x
    rw [hs]
    ring

/-- The lasso has no crossing. -/
theorem cross_lassoArc : lassoArc.cross = ∅ :=
  PlaneLoop.cross_toArcDiagram_eq_empty _ _ _ _ fun _ hs _ ht hst ↦
    exp_two_pi_I_mul_injOn_Ico hs ht (mul_left_cancel₀ one_ne_zero (add_left_cancel hst))

/-- The lasso has one component. -/
theorem connected_lassoArc : lassoArc.Connected := rfl

/-- The disc with centre `-1` and radius `2` holds both marked points of the plane with the
marks `0` and `1`: the mark `1` at the point `1` of its rim, and the mark `0` at the point
`1 / 2`. -/
theorem marks_discChart_lasso :
    ↑({0, 1} : Finset ℂ) ∩ range (discChart (-1) 1) =
      discChart (-1) 1 '' {z | ↑z ∈ ({1, 2⁻¹} : Set ℂ)} := by
  rw [range_discChart (-1) one_ne_zero]
  ext x
  simp only [Finset.coe_insert, Finset.coe_singleton, mem_inter_iff, mem_insert_iff,
    mem_singleton_iff, mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨rfl | rfl, -⟩
    · exact ⟨⟨2⁻¹, mem_closedBall_zero_iff.2 (by norm_num)⟩, Or.inr rfl, by
        simp only [discChart]
        norm_num⟩
    · exact ⟨⟨1, mem_closedBall_zero_iff.2 (by simp)⟩, Or.inl rfl, by
        simp only [discChart]
        norm_num⟩
  · rintro ⟨z, hz | hz, rfl⟩
    · rw [discChart, hz, mem_closedBall_iff_norm]
      norm_num
    · rw [discChart, hz, mem_closedBall_iff_norm]
      norm_num

/-- A point of the unit circle other than `1` lies in the open disc with centre `-1` and
radius `2`. -/
theorem norm_add_one_lt_two {x : ℂ} (hx : ‖x‖ = 1) (h1 : x ≠ 1) : ‖x + 1‖ < 2 := by
  have h2 : x.re ^ 2 + x.im ^ 2 = 1 := by
    have := Complex.sq_norm x
    rw [hx, Complex.normSq_apply] at this
    nlinarith
  have hre : x.re < 1 := by
    rcases lt_or_ge x.re 1 with h | h
    · exact h
    · exfalso
      have him : x.im = 0 := by nlinarith
      have hre' : x.re = 1 := by nlinarith
      exact h1 (Complex.ext (by simp [hre']) (by simp [him]))
  have h3 : ‖x + 1‖ ^ 2 < 2 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero]
    nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) h3

/-- Inside the disc with centre `-1` and radius `2`, the lasso is the image of the circle of
radius `1 / 2` about `1 / 2`, which passes through the point `1` of the rim of the unit disc. -/
theorem support_lassoArc_inter_discChart :
    lassoArc.support ∩ discChart (-1) 1 '' {z | ‖(z : ℂ)‖ < 1} =
      discChart (-1) 1 '' {z | ‖(z : ℂ)‖ < 1 ∧ ‖(z : ℂ) - 2⁻¹‖ = 2⁻¹} := by
  have key : ∀ z : Metric.closedBall (0 : ℂ) 1,
      ‖discChart (-1) 1 z‖ = 2 * ‖(z : ℂ) - 2⁻¹‖ := fun z ↦ by
    rw [discChart, show (-1 : ℂ) + 2 * 1 * (z : ℂ) = 2 * ((z : ℂ) - 2⁻¹) by ring, norm_mul,
      Complex.norm_two]
  ext x
  simp only [mem_inter_iff, mem_image, mem_ofPred_eq, mem_support_lassoArc]
  constructor
  · rintro ⟨hx, z, hz, rfl⟩
    refine ⟨z, ⟨hz, ?_⟩, rfl⟩
    rw [key] at hx
    linarith
  · rintro ⟨z, ⟨hz, hc⟩, rfl⟩
    refine ⟨?_, z, hz, rfl⟩
    rw [key, hc]
    norm_num

/-- Away from the mark `1`, the lasso lies in the open disc with centre `-1` and radius `2`. -/
theorem support_lassoArc_subset :
    lassoArc.support ⊆ discChart (-1) 1 '' {z | ‖(z : ℂ)‖ < 1} ∪ ↑({0, 1} : Finset ℂ) := by
  intro x hx
  rw [mem_support_lassoArc] at hx
  by_cases h1 : x = 1
  · exact Or.inr (by simp [h1])
  · have h3 := norm_add_one_lt_two hx h1
    have h4 : ‖(x + 1) / 2‖ < 1 := by
      rw [norm_div, Complex.norm_two]
      linarith
    refine Or.inl ⟨⟨(x + 1) / 2, mem_closedBall_zero_iff.2 h4.le⟩, h4, ?_⟩
    change (-1 : ℂ) + 2 * 1 * ((x + 1) / 2) = x
    ring

end CurveDiagram

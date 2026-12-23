/-
Round discs in the plane as images of the closed unit disc.
-/
import Canon.Lemmas.CurveDiagram.PuncturedPlane

/-!
# Round discs in the plane

A reduction disc on a surface is given by an embedding of the closed unit disc of `ℂ`. In the
plane, the closed disc with centre `c` and radius `2 ‖r‖` is the image of the embedding
`z ↦ c + 2 r z`.

* `CurveDiagram.discChart` : the map `z ↦ c + 2 r z` on the closed unit disc.
* `CurveDiagram.isEmbedding_discChart`, `CurveDiagram.range_discChart` : it is an embedding,
  onto the closed disc with centre `c` and radius `2 ‖r‖`.
* `CurveDiagram.mem_support_circleLoop` : the one-loop diagram of a circle covers the circle.
* `CurveDiagram.marks_discChart_one`, `CurveDiagram.marks_discChart_neg_one`,
  `CurveDiagram.marks_discChart_zero` : the marked points in three discs.
-/

open Set Topology
open scoped Manifold ContDiff

namespace CurveDiagram

/-- The chart `z ↦ c + 2 r z` of the closed disc with centre `c` and radius `2 ‖r‖`. -/
noncomputable def discChart (c r : ℂ) : Metric.closedBall (0 : ℂ) 1 → ℂ := fun z ↦ c + 2 * r * z

/-- The chart `z ↦ c + 2 r z` is an embedding, for `r ≠ 0`. -/
theorem isEmbedding_discChart (c : ℂ) {r : ℂ} (hr : r ≠ 0) : IsEmbedding (discChart c r) :=
  ((Homeomorph.addLeft c).isEmbedding.comp
    (Homeomorph.mulLeft₀ (2 * r) (mul_ne_zero two_ne_zero hr)).isEmbedding).comp
    IsEmbedding.subtypeVal

/-- The distance from the centre of the image of a point under the chart `z ↦ c + 2 r z`. -/
theorem norm_discChart_sub (c r : ℂ) (z : Metric.closedBall (0 : ℂ) 1) :
    ‖discChart c r z - c‖ = 2 * ‖r‖ * ‖(z : ℂ)‖ := by
  rw [discChart, add_sub_cancel_left, norm_mul, norm_mul, Complex.norm_two]

/-- The chart `z ↦ c + 2 r z` maps the closed unit disc onto the closed disc with centre `c` and
radius `2 ‖r‖`. -/
theorem range_discChart (c : ℂ) {r : ℂ} (hr : r ≠ 0) :
    range (discChart c r) = Metric.closedBall c (2 * ‖r‖) := by
  have hr' : 0 < ‖r‖ := norm_pos_iff.2 hr
  ext x
  rw [mem_closedBall_iff_norm]
  constructor
  · rintro ⟨z, rfl⟩
    rw [norm_discChart_sub]
    have hz : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
    nlinarith
  · intro hx
    have h2 : ‖(x - c) / (2 * r)‖ ≤ 1 := by
      rw [norm_div, norm_mul, Complex.norm_two, div_le_one (by positivity)]
      exact hx
    refine ⟨⟨(x - c) / (2 * r), mem_closedBall_zero_iff.2 h2⟩, ?_⟩
    change c + 2 * r * ((x - c) / (2 * r)) = x
    field_simp
    ring

/-- The one-loop diagram of a circle covers the circle. -/
theorem mem_support_circleLoop (P : Finset ℂ) (c r : ℂ) (hr : r ≠ 0)
    (hP : ∀ s : ℝ, c + r * Complex.exp (2 * Real.pi * Complex.I * s) ∉ P) (x : ℂ) :
    x ∈ (circleLoop P c r hr hP).toCurveDiagram.support ↔ ‖x - c‖ = ‖r‖ := by
  simp only [support, mem_iUnion, mem_image]
  constructor
  · rintro ⟨i | j, s, -, rfl⟩
    · exact i.elim0
    · change ‖c + r * Complex.exp (2 * Real.pi * Complex.I * s) - c‖ = ‖r‖
      rw [add_sub_cancel_left, norm_mul, norm_exp_two_pi_I_mul, mul_one]
  · intro hx
    have hw : ‖(x - c) / r‖ = 1 := by
      rw [norm_div, hx, div_self (norm_ne_zero_iff.2 hr)]
    obtain ⟨s, hs⟩ := exists_exp_two_pi_I_mul_eq hw
    refine ⟨.inr (0 : Fin 1), s, mem_univ _, ?_⟩
    change c + r * Complex.exp (2 * Real.pi * Complex.I * s) = x
    rw [hs]
    field_simp
    ring

/-- The disc with centre `1` and radius `2` holds the one marked point `1` of the once-punctured
plane, at its centre. -/
theorem marks_discChart_one :
    ↑({1} : Finset ℂ) ∩ range (discChart 1 1) = discChart 1 1 '' {z | ↑z ∈ ({0} : Set ℂ)} := by
  rw [range_discChart 1 one_ne_zero]
  ext x
  simp only [Finset.coe_singleton, mem_inter_iff, mem_singleton_iff, mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨rfl, -⟩
    exact ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩, rfl, by simp [discChart]⟩
  · rintro ⟨z, hz, rfl⟩
    rw [discChart, hz]
    simp

/-- The disc with centre `-1` and radius `1` holds no marked point of the once-punctured
plane. -/
theorem marks_discChart_neg_one :
    ↑({1} : Finset ℂ) ∩ range (discChart (-1) (1 / 2)) =
      discChart (-1) (1 / 2) '' {z | ↑z ∈ (∅ : Set ℂ)} := by
  rw [range_discChart (-1) (by norm_num)]
  ext x
  simp only [Finset.coe_singleton, mem_inter_iff, mem_singleton_iff, mem_image, mem_ofPred_eq,
    mem_empty_iff_false, false_and, exists_false, iff_false, not_and]
  rintro rfl h
  rw [mem_closedBall_iff_norm] at h
  norm_num at h

/-- The disc with centre `0` and radius `2` holds the one marked point `2` of the plane, at the
point `1` of its rim. -/
theorem marks_discChart_zero :
    ↑({2} : Finset ℂ) ∩ range (discChart 0 1) = discChart 0 1 '' {z | ↑z ∈ ({1} : Set ℂ)} := by
  rw [range_discChart 0 one_ne_zero]
  ext x
  simp only [Finset.coe_singleton, mem_inter_iff, mem_singleton_iff, mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨rfl, -⟩
    exact ⟨⟨1, mem_closedBall_zero_iff.2 (by simp)⟩, rfl, by simp [discChart]⟩
  · rintro ⟨z, hz, rfl⟩
    rw [discChart, hz]
    simp

end CurveDiagram

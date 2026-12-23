/-
A circle in the plane as the small loop of a reduction disc.
-/
import Canon.Lemmas.CurveDiagram.Complexity
import Canon.Lemmas.CurveDiagram.DiscChart

/-!
# Circles in the plane and reduction discs

Let `D` be the one-loop diagram of the circle with centre `c` and radius `‖r‖` in the plane with
marked points `P` (`CurveDiagram.circleLoop`). The disc with centre `c` and radius `2 ‖r‖`,
through the chart `z ↦ c + 2 r z`, shows the circle as the small loop of the unit disc.

* `CurveDiagram.isPictureIn_circleLoop`, `CurveDiagram.replaces_circleLoop_empty` : the picture
  in this disc, and the removal of the circle, which leaves the empty diagram.
* `CurveDiagram.isReducibleComponent_circleLoop`, `CurveDiagram.reducibleCount_circleLoop`,
  `CurveDiagram.complexity_circleLoop` : if the disc holds no mark, or the one mark `c`, the
  loop is reducible and the diagram has complexity `(0, 1)`.
* `CurveDiagram.complexity_coreLoop`, `CurveDiagram.complexity_farLoop` : the core loop and the
  far loop of the once-punctured plane have complexity `(0, 1)`.
-/

open Set Topology
open scoped Manifold ContDiff

namespace CurveDiagram

/-- In the disc with the same centre and twice the radius, a circle is the small loop of the
unit disc, whatever marks `Q` the disc holds. -/
theorem isPictureIn_circleLoop (P : Finset ℂ) (c r : ℂ) (hr : r ≠ 0)
    (hP : ∀ s : ℝ, c + r * Complex.exp (2 * Real.pi * Complex.I * s) ∉ P) {Q : Set ℂ}
    (hQ : ↑P ∩ range (discChart c r) = discChart c r '' {z | ↑z ∈ Q}) :
    (circleLoop P c r hr hP).toCurveDiagram.IsPictureIn (discChart c r) Q circlePicture := by
  have hr' : 0 < ‖r‖ := norm_pos_iff.2 hr
  refine ⟨isEmbedding_discChart c hr, hQ, ?_⟩
  ext x
  simp only [mem_inter_iff, mem_image, mem_ofPred_eq, mem_support_circleLoop, circlePicture]
  constructor
  · rintro ⟨hx, z, hz, rfl⟩
    refine ⟨z, ⟨hz, ?_⟩, rfl⟩
    rw [norm_discChart_sub] at hx
    have h2 : ‖r‖ * (2 * ‖(z : ℂ)‖ - 1) = 0 := by linarith
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact absurd h3 hr'.ne'
    · linarith
  · rintro ⟨z, ⟨hz, hc⟩, rfl⟩
    refine ⟨?_, z, hz, rfl⟩
    rw [norm_discChart_sub, hc]
    ring

/-- Removing a circle, in the disc with the same centre and twice the radius, leaves the empty
diagram. -/
theorem replaces_circleLoop_empty (P : Finset ℂ) (c r : ℂ) (hr : r ≠ 0)
    (hP : ∀ s : ℝ, c + r * Complex.exp (2 * Real.pi * Complex.I * s) ∉ P) {Q : Set ℂ}
    (hQ : ↑P ∩ range (discChart c r) = discChart c r '' {z | ↑z ∈ Q}) :
    (circleLoop P c r hr hP).toCurveDiagram.Replaces (discChart c r) Q circlePicture ∅
      (empty 𝓘(ℝ, ℂ) ℂ P) := by
  have hr' : 0 < ‖r‖ := norm_pos_iff.2 hr
  refine ⟨isPictureIn_circleLoop P c r hr hP hQ, ⟨isEmbedding_discChart c hr, hQ, ?_⟩, ?_⟩
  · rw [support_empty_eq, empty_inter]
    simp
  · rw [support_empty_eq, empty_sdiff, sdiff_eq_empty]
    intro x hx
    rw [mem_support_circleLoop] at hx
    have h2 : ‖(x - c) / (2 * r)‖ < 1 := by
      rw [norm_div, norm_mul, Complex.norm_two, div_lt_one (by positivity), hx]
      linarith
    refine Or.inl ⟨⟨(x - c) / (2 * r), mem_closedBall_zero_iff.2 h2.le⟩, h2, ?_⟩
    change c + 2 * r * ((x - c) / (2 * r)) = x
    field_simp
    ring

/-- A circle whose disc with the same centre and twice the radius holds no mark, or the one mark
at the centre, is a reducible component of its diagram. -/
theorem isReducibleComponent_circleLoop (P : Finset ℂ) (c r : ℂ) (hr : r ≠ 0)
    (hP : ∀ s : ℝ, c + r * Complex.exp (2 * Real.pi * Complex.I * s) ∉ P)
    (hQ : ↑P ∩ range (discChart c r) = discChart c r '' {z | ↑z ∈ (∅ : Set ℂ)} ∨
      ↑P ∩ range (discChart c r) = discChart c r '' {z | ↑z ∈ ({0} : Set ℂ)})
    (j : Fin (circleLoop P c r hr hP).toCurveDiagram.nA ⊕
      Fin (circleLoop P c r hr hP).toCurveDiagram.nL) :
    (circleLoop P c r hr hP).toCurveDiagram.IsReducibleComponent j := by
  have hr' : 0 < ‖r‖ := norm_pos_iff.2 hr
  refine isReducibleComponent_of_support_eq (D := (circleLoop P c r hr hP).toCurveDiagram) rfl
    (cross_circleLoop P c r hr hP) (isEmbedding_discChart c hr) (hQ.elim
      (fun hQ ↦ (isPictureIn_circleLoop P c r hr hP hQ).subsingleton_marks subsingleton_empty)
      fun hQ ↦ (isPictureIn_circleLoop P c r hr hP hQ).subsingleton_marks subsingleton_singleton)
    (c₀ := 0) (by simp) ?_ j
  ext x
  rw [mem_support_circleLoop]
  constructor
  · intro hx
    have hxr : x ∈ range (discChart c r) := by
      rw [range_discChart c hr, mem_closedBall_iff_norm, hx]
      linarith
    obtain ⟨z, rfl⟩ := hxr
    rw [norm_discChart_sub] at hx
    refine ⟨z, ?_, rfl⟩
    have h2 : ‖r‖ * (2 * ‖(z : ℂ)‖ - 1) = 0 := by linarith
    have h3 := (mul_eq_zero.1 h2).resolve_left hr'.ne'
    rw [mem_ofPred_eq, sub_zero]
    linarith
  · rintro ⟨z, hz, rfl⟩
    rw [mem_ofPred_eq, sub_zero] at hz
    rw [norm_discChart_sub, hz]
    ring

/-- A circle whose disc with the same centre and twice the radius holds no mark, or the one mark
at the centre, gives a diagram with one reducible component. -/
theorem reducibleCount_circleLoop (P : Finset ℂ) (c r : ℂ) (hr : r ≠ 0)
    (hP : ∀ s : ℝ, c + r * Complex.exp (2 * Real.pi * Complex.I * s) ∉ P)
    (hQ : ↑P ∩ range (discChart c r) = discChart c r '' {z | ↑z ∈ (∅ : Set ℂ)} ∨
      ↑P ∩ range (discChart c r) = discChart c r '' {z | ↑z ∈ ({0} : Set ℂ)}) :
    (circleLoop P c r hr hP).toCurveDiagram.reducibleCount = 1 := by
  rw [reducibleCount, Nat.card_congr (Equiv.subtypeUnivEquiv
    (isReducibleComponent_circleLoop P c r hr hP hQ)), Nat.card_eq_fintype_card]
  rfl

/-- A circle whose disc with the same centre and twice the radius holds no mark, or the one mark
at the centre, gives a diagram of complexity `(0, 1)`. -/
theorem complexity_circleLoop (P : Finset ℂ) (c r : ℂ) (hr : r ≠ 0)
    (hP : ∀ s : ℝ, c + r * Complex.exp (2 * Real.pi * Complex.I * s) ∉ P)
    (hQ : ↑P ∩ range (discChart c r) = discChart c r '' {z | ↑z ∈ (∅ : Set ℂ)} ∨
      ↑P ∩ range (discChart c r) = discChart c r '' {z | ↑z ∈ ({0} : Set ℂ)}) :
    (circleLoop P c r hr hP).toCurveDiagram.complexity = toLex (0, 1) := by
  rw [complexity, cross_circleLoop, ncard_empty, reducibleCount_circleLoop P c r hr hP hQ]

/-- The core loop of the once-punctured plane has complexity `(0, 1)`: it has no crossing, and
it is a loop round a puncture, which the move (P) removes. -/
theorem complexity_coreLoop : coreLoop.complexity = toLex (0, 1) :=
  complexity_circleLoop _ _ _ _ _ (Or.inr marks_discChart_one)

/-- The far loop of the once-punctured plane has complexity `(0, 1)`: it has no crossing, and
it bounds a disc without marks, which the move (U) removes. -/
theorem complexity_farLoop : farLoop.complexity = toLex (0, 1) :=
  complexity_circleLoop _ _ _ _ _ (Or.inl marks_discChart_neg_one)

/-- Removing the core loop in the disc with centre `1` and radius `2`, which holds the marked
point at its centre, leaves the empty diagram. -/
theorem replaces_coreLoop_empty :
    coreLoop.Replaces (discChart 1 1) {0} circlePicture ∅ (empty 𝓘(ℝ, ℂ) ℂ {1}) :=
  replaces_circleLoop_empty _ _ _ _ _ marks_discChart_one

/-- Removing the far loop in the disc with centre `-1` and radius `1`, which holds no marked
point, leaves the empty diagram. -/
theorem replaces_farLoop_empty :
    farLoop.Replaces (discChart (-1) (1 / 2)) ∅ circlePicture ∅ (empty 𝓘(ℝ, ℂ) ℂ {1}) :=
  replaces_circleLoop_empty _ _ _ _ _ marks_discChart_neg_one

end CurveDiagram

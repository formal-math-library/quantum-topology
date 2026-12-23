/-
Weak segments of four curve diagrams in the plane, for the examples of chains.
-/
import Canon.Skein.Diagram.Taut
import Canon.Lemmas.CurveDiagram.CrossedArcs
import Canon.Lemmas.CurveDiagram.DiscChart
import Canon.Lemmas.CurveDiagram.MonogonArc
import Canon.Lemmas.CurveDiagram.Winding
import Mathlib.Analysis.Convex.Basic

/-!
# Weak segments of some curve diagrams in the plane

The material for the examples of turns, chains and their loops, on four diagrams.

* General tools: a closed round disc of the plane is a closed disc
  (`CurveDiagram.isClosedDisc_closedBall`); two paths with the same ends in a convex set are
  homotopic inside it (`CurveDiagram.exists_homotopy_of_convex`).
* The monogon `CurveDiagram.monogonArc`, the circle of centre `1` and radius `1` run once from
  the marked point `2` back to it: its one arc as a weak segment `CurveDiagram.monogonSeg` and
  the same arc run backwards, `CurveDiagram.monogonSegRev`; the circle
  `CurveDiagram.roundPath` round the marked point, which winds once round it.
* The kinked loop `CurveDiagram.kinkedLoop`: the kink `CurveDiagram.kinkSeg`, the kink run
  backwards `CurveDiagram.kinkSegRev`, and the weak segment `CurveDiagram.roundSeg` that runs
  once round the whole loop from the crossing to itself.
* The crossed arcs `CurveDiagram.crossedArcs`: the half `CurveDiagram.halfSeg` of the horizontal
  arc from the crossing to the marked point `1`, the same half run backwards
  `CurveDiagram.halfSegRev`, and the other half `CurveDiagram.firstHalfSeg`.
* The core loop has no weak segment (`CurveDiagram.isEmpty_weakSegment_coreLoop`).
-/

open Set Topology
open scoped Manifold

namespace CurveDiagram

/-! ### General tools -/

/-- A closed round disc of positive radius in the plane is a closed disc. -/
theorem isClosedDisc_closedBall (c : ℂ) {r : ℝ} (hr : 0 < r) :
    IsClosedDisc ℂ (Metric.closedBall c r) := by
  have hr' : ((r / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  refine ⟨discChart c ((r / 2 : ℝ) : ℂ), isEmbedding_discChart c hr', ?_⟩
  rw [range_discChart c hr', Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  congr 1
  ring

/-- Two paths with the same ends inside a convex set of a real topological vector space are
homotopic, with fixed ends, inside this set. -/
theorem exists_homotopy_of_convex {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [ContinuousAdd V] [ContinuousSMul ℝ V] {s : Set V} (hs : Convex ℝ s) {x y : V}
    (γ γ' : Path x y) (h : ∀ t, γ t ∈ s) (h' : ∀ t, γ' t ∈ s) :
    ∃ F : Path.Homotopy γ γ', ∀ q, F q ∈ s := by
  refine ⟨{ toFun := fun q ↦ ((1 : ℝ) - (q.1 : ℝ)) • γ q.2 + (q.1 : ℝ) • γ' q.2
            continuous_toFun := by fun_prop
            map_zero_left := fun t ↦ by simp
            map_one_left := fun t ↦ by simp
            prop' := fun t u hu ↦ ?_ }, fun q ↦ ?_⟩
  · rcases hu with rfl | rfl
    · simp only [ContinuousMap.coe_mk, Path.source, Path.coe_toContinuousMap]
      rw [← add_smul, sub_add_cancel, one_smul]
    · simp only [ContinuousMap.coe_mk, Path.target, Path.coe_toContinuousMap]
      rw [← add_smul, sub_add_cancel, one_smul]
  · exact hs (h q.2) (h' q.2) (sub_nonneg.2 q.1.2.2) q.1.2.1 (sub_add_cancel _ _)

/-! ### The monogon -/

/-- The one arc of the monogon, run forwards from its start to its end, as a weak segment. -/
noncomputable def monogonSeg : monogonArc.WeakSegment :=
  ⟨.inl (0 : Fin 1), 0, 1, left_mem_Icc.2 zero_le_one, right_mem_Icc.2 zero_le_one, zero_ne_one,
    .inr ⟨rfl, .inl rfl⟩, .inr ⟨rfl, .inr rfl⟩⟩

/-- The one arc of the monogon, run backwards from its end to its start, as a weak segment. -/
noncomputable def monogonSegRev : monogonArc.WeakSegment :=
  ⟨.inl (0 : Fin 1), 1, 0, right_mem_Icc.2 zero_le_one, left_mem_Icc.2 zero_le_one, one_ne_zero,
    .inr ⟨rfl, .inr rfl⟩, .inr ⟨rfl, .inl rfl⟩⟩

/-- On `[0, 1]` the arc of the monogon, as a continuous map of the line, is the circle
`s ↦ 1 + exp (2πis)`. -/
theorem curve_monogonArc (c : Fin monogonArc.nA ⊕ Fin monogonArc.nL) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    monogonArc.curve c s = 1 + Complex.exp (2 * Real.pi * Complex.I * s) := by
  rcases c with i | j
  · change monogonArc.path (.inl i) (projIcc 0 1 zero_le_one s) = _
    rw [projIcc_of_mem _ hs, path_monogonArc]
  · exact j.elim0

/-- Every point of the arc of the monogon, as a continuous map of the line, is a point of the
circle at a parameter of `[0, 1]`. -/
theorem exists_curve_monogonArc (c : Fin monogonArc.nA ⊕ Fin monogonArc.nL) (s : ℝ) :
    ∃ u ∈ Icc (0 : ℝ) 1,
      monogonArc.curve c s = 1 + Complex.exp (2 * Real.pi * Complex.I * u) := by
  rcases c with i | j
  · exact ⟨projIcc 0 1 zero_le_one s, (projIcc 0 1 zero_le_one s).2,
      path_monogonArc (.inl i) _⟩
  · exact j.elim0

/-- The arc of the monogon starts at the marked point `2`. -/
theorem curve_monogonArc_zero (c : Fin monogonArc.nA ⊕ Fin monogonArc.nL) :
    monogonArc.curve c 0 = 2 := by
  rw [curve_monogonArc c (left_mem_Icc.2 zero_le_one), Complex.ofReal_zero, mul_zero,
    Complex.exp_zero]
  norm_num

/-- The arc of the monogon ends at the marked point `2`. -/
theorem curve_monogonArc_one (c : Fin monogonArc.nA ⊕ Fin monogonArc.nL) :
    monogonArc.curve c 1 = 2 := by
  rw [curve_monogonArc c (right_mem_Icc.2 zero_le_one), Complex.ofReal_one, mul_one,
    Complex.exp_two_pi_mul_I]
  norm_num

/-- Half way the arc of the monogon passes through `0`. -/
theorem curve_monogonArc_half (c : Fin monogonArc.nA ⊕ Fin monogonArc.nL) :
    monogonArc.curve c (1 / 2) = 0 := by
  rw [curve_monogonArc c ⟨by norm_num, by norm_num⟩,
    show 2 * (Real.pi : ℂ) * Complex.I * ((1 / 2 : ℝ) : ℂ) = Real.pi * Complex.I by
      push_cast; ring, Complex.exp_pi_mul_I]
  norm_num

/-- The arc of the monogon lies in the closed disc of centre `2` and radius `2`. -/
theorem curve_monogonArc_mem_closedBall (c : Fin monogonArc.nA ⊕ Fin monogonArc.nL) (s : ℝ) :
    monogonArc.curve c s ∈ Metric.closedBall (2 : ℂ) 2 := by
  obtain ⟨u, -, hu⟩ := exists_curve_monogonArc c s
  rw [hu, mem_closedBall_iff_norm]
  calc ‖(1 : ℂ) + Complex.exp (2 * Real.pi * Complex.I * u) - 2‖
      = ‖Complex.exp (2 * Real.pi * Complex.I * u) - 1‖ := by congr 1; ring
    _ ≤ ‖Complex.exp (2 * Real.pi * Complex.I * u)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_exp_two_pi_I_mul, norm_one]; norm_num

/-- Strictly between its two ends the arc of the monogon lies to the left of the marked point
`2`. -/
theorem re_curve_monogonArc_lt (c : Fin monogonArc.nA ⊕ Fin monogonArc.nL) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) : (monogonArc.curve c s).re < 2 := by
  rw [curve_monogonArc c (Ioo_subset_Icc_self hs), exp_two_pi_I_mul_eq]
  simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
  have h1 : Real.cos (2 * Real.pi * s) < 1 := by
    rcases le_or_gt s (1 / 2) with h | h
    · have := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl (0 : ℝ))
        (by nlinarith [Real.pi_pos] : 2 * Real.pi * s ≤ Real.pi)
        (by nlinarith [Real.pi_pos, hs.1] : (0 : ℝ) < 2 * Real.pi * s)
      rwa [Real.cos_zero] at this
    · have := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl (0 : ℝ))
        (by nlinarith [Real.pi_pos] : 2 * Real.pi * (1 - s) ≤ Real.pi)
        (by nlinarith [Real.pi_pos, hs.2] : (0 : ℝ) < 2 * Real.pi * (1 - s))
      rw [Real.cos_zero, show 2 * Real.pi * (1 - s) = 2 * Real.pi - 2 * Real.pi * s by ring,
        Real.cos_two_pi_sub] at this
      exact this
  linarith

/-- The circle of centre `2` and radius `2`, run once from `0` back to `0`. -/
noncomputable def roundPath : Path (0 : ℂ) 0 where
  toFun t := 2 - 2 * Complex.exp (2 * Real.pi * Complex.I * (t : ℝ))
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by
    rw [Icc.coe_one, Complex.ofReal_one, mul_one, Complex.exp_two_pi_mul_I]
    norm_num

/-- The circle `CurveDiagram.roundPath` stays at distance `2` from its centre `2`. -/
theorem norm_roundPath_sub (t : unitInterval) : ‖roundPath t - 2‖ = 2 := by
  change ‖(2 : ℂ) - 2 * Complex.exp (2 * Real.pi * Complex.I * (t : ℝ)) - 2‖ = 2
  rw [sub_sub_cancel_left, norm_neg, norm_mul, norm_exp_two_pi_I_mul, Complex.norm_two, mul_one]

/-- The circle `CurveDiagram.roundPath` avoids its centre `2`. -/
theorem roundPath_ne (t : unitInterval) : roundPath t ≠ 2 := fun h ↦ by
  have h1 := norm_roundPath_sub t
  rw [h, sub_self, norm_zero] at h1
  norm_num at h1

/-- The circle `CurveDiagram.roundPath` winds once round its centre `2`. -/
theorem windAt_roundPath :
    Winding.windAt 2 roundPath roundPath_ne = 2 * Real.pi * Complex.I := by
  have hlog : Winding.logAt 2 0 = Real.log 2 + Real.pi * Complex.I := by
    rw [Winding.logAt, sub_zero, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_log (by norm_num)]
  rw [Winding.windAt_eq_of_lift 2 roundPath roundPath_ne
    (fun t ↦ Real.log 2 + Real.pi * Complex.I + 2 * Real.pi * Complex.I * (t : ℝ))
    (by fun_prop) (fun t ↦ ?_) (by rw [hlog]; simp), hlog]
  · simp
  · change _ = (2 : ℂ) - 2 * Complex.exp (2 * Real.pi * Complex.I * (t : ℝ)) - 2
    rw [Complex.exp_add, Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.ofReal_exp,
      Real.exp_log (by norm_num)]
    push_cast
    ring

/-! ### The kinked loop -/

/-- The kinked loop, as a continuous map of the line, is the limaçon
`s ↦ exp (2πis) + exp (2πis) ^ 2`. -/
theorem curve_kinkedLoop (c : Fin kinkedLoop.nA ⊕ Fin kinkedLoop.nL) (s : ℝ) :
    kinkedLoop.curve c s = Complex.exp (2 * Real.pi * Complex.I * s) +
      Complex.exp (2 * Real.pi * Complex.I * s) ^ 2 := by
  rcases c with i | j
  · exact i.elim0
  · exact path_kinkedLoop (.inr j) s

/-- The kinked loop passes through its crossing `-1` at the parameter `1 / 3`. -/
theorem curve_kinkedLoop_one_third (c : Fin kinkedLoop.nA ⊕ Fin kinkedLoop.nL) :
    kinkedLoop.curve c (1 / 3) = -1 :=
  (curve_kinkedLoop c _).trans exp_add_exp_sq_one_third

/-- The kinked loop passes through its crossing `-1` at the parameter `2 / 3`. -/
theorem curve_kinkedLoop_two_thirds (c : Fin kinkedLoop.nA ⊕ Fin kinkedLoop.nL) :
    kinkedLoop.curve c (2 / 3) = -1 :=
  (curve_kinkedLoop c _).trans exp_add_exp_sq_two_thirds

/-- The kinked loop passes through its crossing `-1` at the parameter `4 / 3`. -/
theorem curve_kinkedLoop_four_thirds (c : Fin kinkedLoop.nA ⊕ Fin kinkedLoop.nL) :
    kinkedLoop.curve c (4 / 3) = -1 := by
  rw [curve_kinkedLoop, show (4 / 3 : ℝ) = 1 / 3 + 1 by norm_num, exp_two_pi_I_mul_add_one]
  exact exp_add_exp_sq_one_third

/-- The crossing `-1` of the kinked loop is not its marked point `1`. -/
theorem neg_one_notMem_marks : (-1 : ℂ) ∉ ({1} : Finset ℂ) := by
  rw [Finset.mem_singleton]
  norm_num

/-- The kinked loop lies over its crossing at the parameter `1 / 3`. -/
theorem isSegmentEnd_kinkedLoop_one_third (c : Fin kinkedLoop.nA ⊕ Fin kinkedLoop.nL) :
    kinkedLoop.IsSegmentEnd c (1 / 3) := by
  refine Or.inl ?_
  rw [cross_kinkedLoop, path_kinkedLoop]
  exact exp_add_exp_sq_one_third

/-- The kinked loop lies over its crossing at the parameter `2 / 3`. -/
theorem isSegmentEnd_kinkedLoop_two_thirds (c : Fin kinkedLoop.nA ⊕ Fin kinkedLoop.nL) :
    kinkedLoop.IsSegmentEnd c (2 / 3) := by
  refine Or.inl ?_
  rw [cross_kinkedLoop, path_kinkedLoop]
  exact exp_add_exp_sq_two_thirds

/-- The kinked loop lies over its crossing at the parameter `4 / 3`. -/
theorem isSegmentEnd_kinkedLoop_four_thirds (c : Fin kinkedLoop.nA ⊕ Fin kinkedLoop.nL) :
    kinkedLoop.IsSegmentEnd c (4 / 3) := by
  refine Or.inl ?_
  rw [cross_kinkedLoop, path_kinkedLoop, show (4 / 3 : ℝ) = 1 / 3 + 1 by norm_num,
    exp_two_pi_I_mul_add_one]
  exact exp_add_exp_sq_one_third

/-- The kink of the kinked loop: the weak segment from the parameter `1 / 3` to the parameter
`2 / 3`, which leaves the crossing and comes back to it. -/
noncomputable def kinkSeg : kinkedLoop.WeakSegment :=
  ⟨.inr (0 : Fin 1), 1 / 3, 2 / 3, mem_univ _, mem_univ _, by norm_num,
    isSegmentEnd_kinkedLoop_one_third _, isSegmentEnd_kinkedLoop_two_thirds _⟩

/-- The kink of the kinked loop run backwards, from the parameter `2 / 3` to the parameter
`1 / 3`. -/
noncomputable def kinkSegRev : kinkedLoop.WeakSegment :=
  ⟨.inr (0 : Fin 1), 2 / 3, 1 / 3, mem_univ _, mem_univ _, by norm_num,
    isSegmentEnd_kinkedLoop_two_thirds _, isSegmentEnd_kinkedLoop_one_third _⟩

/-- The weak segment of the kinked loop that runs once round the whole loop, from the crossing
at the parameter `1 / 3` to the same point of the circle, at the parameter `4 / 3`. -/
noncomputable def roundSeg : kinkedLoop.WeakSegment :=
  ⟨.inr (0 : Fin 1), 1 / 3, 4 / 3, mem_univ _, mem_univ _, by norm_num,
    isSegmentEnd_kinkedLoop_one_third _, isSegmentEnd_kinkedLoop_four_thirds _⟩

/-! ### The crossed arcs -/

/-- On `[0, 1]` the arc `j` of the crossed arcs, as a continuous map of the line, is
`s ↦ (2s - 1) • crossedDir j`. -/
theorem curve_crossedArcs (j : Fin 2) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    crossedArcs.curve (.inl j) s = (2 * s - 1) • crossedDir j := by
  change crossedArcs.path (.inl j) (projIcc 0 1 zero_le_one s) = _
  rw [projIcc_of_mem _ hs]
  rfl

/-- The horizontal arc of the crossed arcs lies over the crossing at the parameter `1 / 2`. -/
theorem isSegmentEnd_crossedArcs_half : crossedArcs.IsSegmentEnd (.inl (0 : Fin 2)) (1 / 2) := by
  refine Or.inl ?_
  rw [cross_crossedArcs, mem_singleton_iff]
  change (2 * (1 / 2 : ℝ) - 1) • crossedDir 0 = 0
  norm_num

/-- The half of the horizontal arc of the crossed arcs from the crossing `0` to the marked point
`1`, as a weak segment. -/
noncomputable def halfSeg : crossedArcs.WeakSegment :=
  ⟨.inl (0 : Fin 2), 1 / 2, 1, ⟨by norm_num, by norm_num⟩, right_mem_Icc.2 zero_le_one,
    by norm_num, isSegmentEnd_crossedArcs_half, .inr ⟨rfl, .inr rfl⟩⟩

/-- The half of the horizontal arc of the crossed arcs from the marked point `1` back to the
crossing `0`, as a weak segment. -/
noncomputable def halfSegRev : crossedArcs.WeakSegment :=
  ⟨.inl (0 : Fin 2), 1, 1 / 2, right_mem_Icc.2 zero_le_one, ⟨by norm_num, by norm_num⟩,
    by norm_num, .inr ⟨rfl, .inr rfl⟩, isSegmentEnd_crossedArcs_half⟩

/-- The half of the horizontal arc of the crossed arcs from the marked point `-1` to the
crossing `0`, as a weak segment. -/
noncomputable def firstHalfSeg : crossedArcs.WeakSegment :=
  ⟨.inl (0 : Fin 2), 0, 1 / 2, left_mem_Icc.2 zero_le_one, ⟨by norm_num, by norm_num⟩,
    by norm_num, .inr ⟨rfl, .inl rfl⟩, isSegmentEnd_crossedArcs_half⟩

/-- On `[0, 1]` the horizontal arc of the crossed arcs is `s ↦ 2s - 1`. -/
theorem curve_crossedArcs_zero {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    crossedArcs.curve (.inl (0 : Fin 2)) s = ((2 * s - 1 : ℝ) : ℂ) := by
  rw [curve_crossedArcs 0 hs]
  simp [crossedDir]

/-! ### The core loop -/

/-- A diagram without crossing and without arc has no weak segment: the core loop has none. -/
theorem isEmpty_weakSegment_coreLoop : IsEmpty coreLoop.WeakSegment := by
  refine ⟨fun σ ↦ ?_⟩
  rcases σ.isSegmentEnd_src with h | ⟨h, -⟩
  · rw [cross_coreLoop] at h
    exact h
  · rcases hc : σ.comp with i | j
    · exact i.elim0
    · rw [hc] at h
      exact Bool.noConfusion h

end CurveDiagram

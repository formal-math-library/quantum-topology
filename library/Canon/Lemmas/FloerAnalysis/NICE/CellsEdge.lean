/-
The closed edges of two crossing curve families.
-/
import Canon.Lemmas.FloerAnalysis.NICE.CellsNoJump

/-!
# Edges

The edge of a dart runs along its curve from the crossing of the dart to the next crossing.
Run backwards it is the edge of the other dart on it, and two edges that meet away from the
crossings are one edge, run the same way or backwards.

## Main results

* `FloerAnalysis.Cells.CurvePair.edgePath`: the edge of a dart on the unit interval.
* `FloerAnalysis.Cells.CurvePair.eq_or_eq_flipDart_of_edgePath_eq`: edges are disjoint.
-/

noncomputable section

open Set Filter Metric Topology HeegaardFloer HeegaardFloer.CurveFamily
open scoped Real

namespace FloerAnalysis.Cells

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}

namespace CurvePair

variable (P : CurvePair S d)

/-- The edge of a dart, from its crossing at the time `0` to the other end at the time `1`. -/
def edgePath (e : P.Dart) (t : ℝ) : S :=
  P.path (P.family e) (P.curveIndex e) (P.angleOf e + sgn (P.forward e) * (P.len e * t))

/-- An edge is continuous. -/
theorem continuous_edgePath (e : P.Dart) : Continuous (P.edgePath e) :=
  (P.continuous_path _ _).comp (by fun_prop)

/-- An edge starts at the crossing of its dart. -/
@[simp] theorem edgePath_zero (e : P.Dart) : P.edgePath e 0 = (e.1 : S) := by
  simp [edgePath, P.path_angleOf]

/-- The other dart on an edge runs it backwards. -/
theorem edgePath_flipDart (e : P.Dart) (t : ℝ) :
    P.edgePath (P.flipDart e) t = P.edgePath e (1 - t) := by
  obtain ⟨hc, hv, hi, he⟩ := P.flipDart_spec e
  rw [edgePath, edgePath, hc, hi, hv, P.len_flipDart]
  refine P.path_congr ?_
  rw [Circle.exp_add, he, ← Circle.exp_add, farAngle, sgn_not]
  congr 1
  ring

/-- An edge ends at the crossing of the other dart on it. -/
@[simp] theorem edgePath_one (e : P.Dart) : P.edgePath e 1 = ((P.flipDart e).1 : S) := by
  rw [← P.edgePath_zero (P.flipDart e), edgePath_flipDart, sub_zero]

/-- An edge lies on its family. -/
theorem edgePath_mem_union (e : P.Dart) (t : ℝ) : P.edgePath e t ∈ P.union (P.family e) :=
  P.path_mem_union _ _ _

/-- An edge covers its side at each of its inner points. -/
theorem covers_edgePath (e : P.Dart) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    P.Covers e (P.family e) (P.curveIndex e)
      (P.angleOf e + sgn (P.forward e) * (P.len e * t)) (P.forward e) := by
  have hl := (P.len_spec e).1
  exact ⟨rfl, rfl, rfl, P.len e * t, ⟨mul_pos hl ht.1, mul_lt_of_lt_one_right hl ht.2⟩, rfl⟩

/-- The inner points of an edge are no crossings. -/
theorem edgePath_not_mem_crossings (e : P.Dart) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    P.edgePath e t ∉ P.crossings :=
  (P.len_spec e).2.2 _
    ⟨mul_pos (P.len_spec e).1 ht.1, mul_lt_of_lt_one_right (P.len_spec e).1 ht.2⟩

/-- An edge is no longer than its curve. -/
theorem len_le_two_pi (e : P.Dart) : P.len e ≤ 2 * π := by
  refine csInf_le ⟨0, fun w hw => hw.1.le⟩ ⟨Real.two_pi_pos, ?_⟩
  rw [P.path_congr (φ := P.angleOf e), P.path_angleOf]
  · exact e.1.2
  · rw [Circle.exp_eq_exp]
    cases P.forward e
    · exact ⟨-1, by simp⟩
    · exact ⟨1, by simp⟩

/-- An edge does not meet itself in its inner points. -/
theorem eq_of_edgePath_eq (e : P.Dart) {t t' : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (ht' : t' ∈ Ioo (0 : ℝ) 1) (h : P.edgePath e t = P.edgePath e t') : t = t' := by
  obtain ⟨-, he⟩ := P.eq_of_path_eq h
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 he
  have hl := (P.len_spec e).1
  have h1 : |(n : ℝ)| * (2 * π) < 1 * (2 * π) := by
    have habs : |(n : ℝ) * (2 * π)| = P.len e * |t - t'| := by
      rw [show (n : ℝ) * (2 * π) = sgn (P.forward e) * (P.len e * (t - t')) by linarith]
      cases P.forward e <;> simp [abs_mul, abs_of_pos hl]
    rw [abs_mul, abs_of_pos Real.two_pi_pos] at habs
    have hlt : |t - t'| < 1 := abs_sub_lt_iff.2 ⟨by linarith [ht.2, ht'.1], by linarith [ht.1, ht'.2]⟩
    rw [habs, one_mul]
    exact (mul_lt_of_lt_one_right hl hlt).trans_le (P.len_le_two_pi e)
  obtain rfl : n = 0 := by
    have h2 := lt_of_mul_lt_mul_right h1 Real.two_pi_pos.le
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast h2)
  have h3 : sgn (P.forward e) * (P.len e * (t - t')) = 0 := by
    simp only [Int.cast_zero, zero_mul] at hn
    linarith
  rcases mul_eq_zero.1 h3 with h4 | h4
  · exact absurd h4 (sgn_ne_zero _)
  · linarith [(mul_eq_zero.1 h4).resolve_left hl.ne']

/-- Edges that meet at inner points are one edge. -/
theorem eq_or_eq_flipDart_of_edgePath_eq {e e' : P.Dart} {t t' : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (ht' : t' ∈ Ioo (0 : ℝ) 1) (h : P.edgePath e t = P.edgePath e' t') :
    (e' = e ∧ t' = t) ∨ (e' = P.flipDart e ∧ t' = 1 - t) := by
  have hfam : P.family e' = P.family e := by
    by_contra hne
    refine P.edgePath_not_mem_crossings e ht (P.path_mem_crossings_iff.2 ?_)
    rw [← Bool.eq_not.2 hne, show P.path (P.family e) (P.curveIndex e) _ = P.edgePath e' t' from h]
    exact P.edgePath_mem_union e' t'
  have h' := P.covers_edgePath e' ht'
  have heq := h
  rw [edgePath, edgePath, hfam] at heq
  obtain ⟨hi, hexp⟩ := P.eq_of_path_eq heq
  have hcov : P.Covers e' (P.family e) (P.curveIndex e)
      (P.angleOf e + sgn (P.forward e) * (P.len e * t)) (P.forward e') := by
    obtain ⟨-, -, -, u, hu, hθ⟩ := h'
    exact ⟨hfam, rfl, hi.symm, u, hu, hθ.trans hexp.symm⟩
  by_cases hv : P.forward e' = P.forward e
  · rw [hv] at hcov
    obtain rfl := hcov.unique (P.covers_edgePath e ht)
    exact Or.inl ⟨rfl, (P.eq_of_edgePath_eq _ ht ht' h).symm⟩
  · rw [Bool.eq_not.2 hv] at hcov
    obtain rfl := hcov.unique (P.covers_edgePath e ht).flip
    rw [P.edgePath_flipDart] at h
    refine Or.inr ⟨rfl, ?_⟩
    linarith [P.eq_of_edgePath_eq e ht ⟨by linarith [ht'.2], by linarith [ht'.1]⟩ h]

end CurvePair

end FloerAnalysis.Cells

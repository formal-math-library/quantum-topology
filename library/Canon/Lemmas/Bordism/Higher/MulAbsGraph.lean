/-
The graph of `x ↦ x |x|` has no smooth local equation at the origin.
-/
import Canon.Bordism.Higher.Submanifold
import Canon.Lemmas.Bordism.Higher.Calculus

/-!
# The graph of `x ↦ x |x|`

The graph is cut out by a continuously differentiable equation with onto derivative, and by no
smooth one: a smooth `F` vanishing on the graph vanishes on the arcs `t ↦ (t, t²)` and
`t ↦ (-t, -t²)`, `t ≥ 0`, and the first two derivatives along them force its derivative at the
origin to be zero.
-/

open scoped ContDiff

namespace HigherBord

/-- The graph of `x ↦ x |x|` has no smooth local equation at the origin. -/
theorem not_isLocalEquation_graph_mul_abs (F : ℝ × ℝ → Fin 1 → ℝ) :
    ¬ IsLocalEquation {p : ℝ × ℝ | p.2 = p.1 * |p.1|} 0 F := by
  rintro ⟨hF, hsurj, U, hU, h0U, hMU⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU 0 h0U
  have hmin : 0 < min ε 1 := lt_min hε one_pos
  have hzero : ∀ a : ℝ, |a| = 1 → ∀ t, 0 ≤ t → t < min ε 1 → F (a * t, a * t ^ 2) = 0 := by
    intro a ha t ht0 ht
    have ht1 : t < 1 := lt_of_lt_of_le ht (min_le_right _ _)
    have htε : t < ε := lt_of_lt_of_le ht (min_le_left _ _)
    have hmem : ((a * t, a * t ^ 2) : ℝ × ℝ) ∈ {p : ℝ × ℝ | p.2 = p.1 * |p.1|} ∩ U := by
      refine ⟨?_, hball ?_⟩
      · simp only [Set.mem_ofPred_eq, abs_mul, ha, one_mul, abs_of_nonneg ht0]
        ring
      · rw [Metric.mem_ball, dist_zero_right, Prod.norm_def]
        simp only [norm_mul, Real.norm_eq_abs, ha, one_mul, abs_pow, abs_of_nonneg ht0]
        refine max_lt htε (lt_of_le_of_lt ?_ htε)
        nlinarith
    rw [hMU] at hmem
    exact hmem.1
  obtain ⟨e1, e2⟩ := fderiv_eq_zero_of_vanish_on_arc hF 1 1 hmin
    (fun t ht0 ht => hzero 1 (by simp) t ht0 ht)
  obtain ⟨-, e3⟩ := fderiv_eq_zero_of_vanish_on_arc hF (-1) (-1) hmin
    (fun t ht0 ht => hzero (-1) (by simp) t ht0 ht)
  have hneg1 : ((-1 : ℝ), (0 : ℝ)) = -((1 : ℝ), (0 : ℝ)) := by simp
  have hneg2 : ((0 : ℝ), 2 * (-1 : ℝ)) = -((0 : ℝ), 2 * (1 : ℝ)) := by simp
  rw [hneg1, hneg2] at e3
  simp only [map_neg, neg_apply, neg_neg] at e3
  have e4 : fderiv ℝ F 0 (0, 2 * 1) = 0 := by
    have h2 : (2 : ℝ) • fderiv ℝ F 0 (0, 2 * 1) = 0 := by
      rw [two_smul, ← sub_self (0 : Fin 1 → ℝ)]
      nth_rewrite 1 [← e2]
      rw [← e3]
      abel
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  have e5 : fderiv ℝ F 0 = 0 := by
    refine ContinuousLinearMap.ext fun v => ?_
    have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + (v.2 / 2) • ((0 : ℝ), 2 * (1 : ℝ)) := by
      ext <;> simp
    rw [hv, map_add, map_smul, map_smul, e1, e4]
    simp
  obtain ⟨v, hv⟩ := hsurj fun _ => 1
  rw [e5] at hv
  have := congrFun hv 0
  simp at this

end HigherBord

/-
Closing up arcs of a coordinate cube by cones over their end points.
-/
import Canon.Lemmas.Analysis.GaussLinking.Chains
import Canon.Lemmas.Analysis.GaussLinking.CubeLinking

/-!
# Cone closures of arcs in a cube

Two arcs of the cube `[-3, 3]³` with end points in the plane `z = 0` are closed up to a closed
curve by four *cone arcs*: from each end point the cone arc rises vertically to the height `2σ`
and then runs horizontally to the point `(0, 0, 2σ)` of the vertical axis.

* `GaussLinking.pairing a b`: the sum of the Gauss double integrals of all pairs of arcs of two
  finite families.
* `GaussLinking.cone σ p`: the cone arc over the point `p`.
* `GaussLinking.closure j σ`: the chain of six arcs closing up the two arcs `j 0`, `j 1`.
* `GaussLinking.IsInsidePair jP jN`: two pairs of arcs of the cube which can be closed up, one
  upwards and one downwards, to two disjoint closed curves.
-/

open Set

open scoped ContDiff

noncomputable section

namespace GaussLinking

/-- The sum of the Gauss double integrals of all pairs of an arc of the family `a` and an arc of
the family `b`. -/
def pairing {ι κ : Type*} [Fintype ι] [Fintype κ] (a : ι → ℝ → ℝ × ℝ × ℝ)
    (b : κ → ℝ → ℝ × ℝ × ℝ) : ℝ :=
  ∑ i, ∑ j, arcPairing (a i) (b j)

/-- The cone arc over the point `p`: for `0 ≤ v ≤ 1/2` it rises vertically from the point
`(p.1, p.2.1, 0)` to the height `2σ`, and for `1/2 ≤ v ≤ 1` it runs horizontally at this height
to the point `(0, 0, 2σ)`. -/
def cone (σ : ℝ) (p : ℝ × ℝ × ℝ) (v : ℝ) : ℝ × ℝ × ℝ :=
  ((1 - Real.smoothTransition (2 * v - 1)) * p.1, (1 - Real.smoothTransition (2 * v - 1)) * p.2.1,
    2 * σ * Real.smoothTransition (2 * v))

/-- The chain of six arcs closing up the two arcs `j 0` and `j 1` by cone arcs: the arc `j 0`,
the cone arc from its end point to the axis, the cone arc from the axis to the starting point of
`j 1`, the arc `j 1`, the cone arc from its end point to the axis, and the cone arc from the axis
to the starting point of `j 0`. -/
def closure (j : Fin 2 → ℝ → ℝ × ℝ × ℝ) (σ : ℝ) : ZMod 6 → ℝ → ℝ × ℝ × ℝ :=
  ![j 0, cone σ (j 0 1), fun v => cone σ (j 1 0) (1 - v), j 1, cone σ (j 1 1),
    fun v => cone σ (j 0 0) (1 - v)]

/-- Two pairs of arcs `jP 0`, `jP 1` and `jN 0`, `jN 1` of the cube `[-3, 3]³`, over the parameter
interval `[0, 1]`: the arcs are twice continuously differentiable, stay in the slab `|z| ≤ 1`,
meet the vertical faces `|x| = 3`, `|y| = 3` of the cube only at their end points, which lie in
the plane `z = 0` on these faces; no arc `jP r` meets an arc `jN r'`, and no end point of an arc
`jP r` has the same projection to the plane as an end point of an arc `jN r'`. -/
structure IsInsidePair (jP jN : Fin 2 → ℝ → ℝ × ℝ × ℝ) : Prop where
  contDiff_pos : ∀ r, ContDiff ℝ 2 (jP r)
  contDiff_neg : ∀ r, ContDiff ℝ 2 (jN r)
  mem_pos : ∀ r, ∀ v ∈ Icc (0 : ℝ) 1, jP r v ∈ cube ∧ |(jP r v).2.2| ≤ 1
  mem_neg : ∀ r, ∀ v ∈ Icc (0 : ℝ) 1, jN r v ∈ cube ∧ |(jN r v).2.2| ≤ 1
  lt_pos : ∀ r, ∀ v ∈ Ioo (0 : ℝ) 1, max |(jP r v).1| |(jP r v).2.1| < 3
  lt_neg : ∀ r, ∀ v ∈ Ioo (0 : ℝ) 1, max |(jN r v).1| |(jN r v).2.1| < 3
  end_pos : ∀ r, ∀ v, v = 0 ∨ v = 1 →
    (jP r v).2.2 = 0 ∧ max |(jP r v).1| |(jP r v).2.1| = 3
  end_neg : ∀ r, ∀ v, v = 0 ∨ v = 1 →
    (jN r v).2.2 = 0 ∧ max |(jN r v).1| |(jN r v).2.1| = 3
  ne : ∀ r r', ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, jP r u ≠ jN r' v
  end_ne : ∀ r r' u v, u = 0 ∨ u = 1 → v = 0 ∨ v = 1 →
    ((jP r u).1, (jP r u).2.1) ≠ ((jN r' v).1, (jN r' v).2.1)

/-- The cone arc starts at the point of the plane `z = 0` under or over `p`. -/
theorem cone_zero (σ : ℝ) (p : ℝ × ℝ × ℝ) : cone σ p 0 = (p.1, p.2.1, 0) := by
  simp [cone, Real.smoothTransition.zero_of_nonpos]

/-- The cone arc ends at the point `(0, 0, 2σ)` of the vertical axis. -/
theorem cone_one (σ : ℝ) (p : ℝ × ℝ × ℝ) : cone σ p 1 = (0, 0, 2 * σ) := by
  have h1 : Real.smoothTransition (2 * 1 - 1) = 1 :=
    Real.smoothTransition.one_of_one_le (by norm_num)
  have h2 : Real.smoothTransition (2 * 1) = 1 :=
    Real.smoothTransition.one_of_one_le (by norm_num)
  unfold cone
  rw [h1, h2]
  simp

/-- The cone arcs are smooth. -/
theorem contDiff_cone (σ : ℝ) (p : ℝ × ℝ × ℝ) {n : WithTop ℕ∞} (hn : n ≤ ∞) :
    ContDiff ℝ n (cone σ p) := by
  have h : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have h1 : ContDiff ℝ ∞ fun v : ℝ => Real.smoothTransition (2 * v - 1) :=
    h.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have h2 : ContDiff ℝ ∞ fun v : ℝ => Real.smoothTransition (2 * v) :=
    h.comp (contDiff_const.mul contDiff_id)
  exact ((((contDiff_const.sub h1).mul contDiff_const).prodMk
    (((contDiff_const.sub h1).mul contDiff_const).prodMk (contDiff_const.mul h2)))).of_le hn

/-- Every point of a cone arc lies on its vertical part, over or under the point `p` at a height
between `0` and `2σ`, or on its horizontal part, at the height `2σ` on the segment from `p` to
the axis. -/
theorem cone_eq (σ : ℝ) (p : ℝ × ℝ × ℝ) (v : ℝ) :
    (∃ z ∈ Icc (0 : ℝ) 2, cone σ p v = (p.1, p.2.1, σ * z)) ∨
      ∃ l ∈ Icc (0 : ℝ) 1, cone σ p v = (l * p.1, l * p.2.1, 2 * σ) := by
  rcases le_or_gt (2 * v - 1) 0 with h | h
  · left
    refine ⟨2 * Real.smoothTransition (2 * v), ⟨?_, ?_⟩, ?_⟩
    · linarith [Real.smoothTransition.nonneg (2 * v)]
    · linarith [Real.smoothTransition.le_one (2 * v)]
    · simp only [cone, Real.smoothTransition.zero_of_nonpos h, sub_zero, one_mul, Prod.mk.injEq,
        true_and]
      ring
  · right
    refine ⟨1 - Real.smoothTransition (2 * v - 1), ⟨?_, ?_⟩, ?_⟩
    · linarith [Real.smoothTransition.le_one (2 * v - 1)]
    · linarith [Real.smoothTransition.nonneg (2 * v - 1)]
    · simp [cone, Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 2 * v by linarith)]

/-- The cone arc over a point of the cube, rising to the height `2` or falling to the height
`-2`, stays in the cube. -/
theorem cone_mem_cube {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {p : ℝ × ℝ × ℝ} (hp : p ∈ cube) (v : ℝ) :
    cone σ p v ∈ cube := by
  obtain ⟨h1, h2, -⟩ := hp
  have hσ' : |σ| = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  rcases cone_eq σ p v with ⟨z, hz, e⟩ | ⟨l, hl, e⟩
  · rw [e]
    refine ⟨h1, h2, ?_⟩
    show |σ * z| ≤ 3
    rw [abs_mul, hσ', one_mul, abs_of_nonneg hz.1]
    linarith [hz.2]
  · rw [e]
    have hl' : |l| ≤ 1 := abs_le.2 ⟨by linarith [hl.1], hl.2⟩
    refine ⟨?_, ?_, ?_⟩
    · show |l * p.1| ≤ 3
      rw [abs_mul]
      nlinarith [abs_nonneg l, abs_nonneg p.1]
    · show |l * p.2.1| ≤ 3
      rw [abs_mul]
      nlinarith [abs_nonneg l, abs_nonneg p.2.1]
    · show |2 * σ| ≤ 3
      rw [abs_mul, hσ']
      norm_num

/-- The arcs of a cone closure fit together: each ends where the next one starts, provided the
end points of the two arcs lie in the plane `z = 0`. -/
theorem closure_junction {j : Fin 2 → ℝ → ℝ × ℝ × ℝ} (σ : ℝ)
    (h : ∀ r, ∀ v, v = 0 ∨ v = 1 → (j r v).2.2 = 0) (q : ZMod 6) :
    closure j σ q 1 = closure j σ (q + 1) 0 := by
  have e : ∀ r v, v = 0 ∨ v = 1 → ((j r v).1, (j r v).2.1, (0 : ℝ)) = j r v := by
    intro r v hv
    rw [← h r v hv]
  have key : ∀ q : ZMod 6, closure j σ q 1 = closure j σ (q + 1) 0 := by
    intro q
    fin_cases q
    · show j 0 1 = cone σ (j 0 1) 0
      rw [cone_zero, e 0 1 (Or.inr rfl)]
    · show cone σ (j 0 1) 1 = cone σ (j 1 0) (1 - 0)
      rw [sub_zero, cone_one, cone_one]
    · show cone σ (j 1 0) (1 - 1) = j 1 0
      rw [sub_self, cone_zero, e 1 0 (Or.inl rfl)]
    · show j 1 1 = cone σ (j 1 1) 0
      rw [cone_zero, e 1 1 (Or.inr rfl)]
    · show cone σ (j 1 1) 1 = cone σ (j 0 0) (1 - 0)
      rw [sub_zero, cone_one, cone_one]
    · show cone σ (j 0 0) (1 - 1) = j 0 0
      rw [sub_self, cone_zero, e 0 0 (Or.inl rfl)]
  exact key q

/-- The arcs of a cone closure of two arcs of class `Cⁿ` are of class `Cⁿ`. -/
theorem contDiff_closure {j : Fin 2 → ℝ → ℝ × ℝ × ℝ} (σ : ℝ) {n : WithTop ℕ∞} (hn : n ≤ ∞)
    (h : ∀ r, ContDiff ℝ n (j r)) (q : ZMod 6) : ContDiff ℝ n (closure j σ q) := by
  have hc : ∀ p : ℝ × ℝ × ℝ, ContDiff ℝ n fun v : ℝ => cone σ p (1 - v) := fun p =>
    (contDiff_cone σ p hn).comp (contDiff_const.sub contDiff_id)
  have key : ∀ q : Fin 6, ContDiff ℝ n (closure j σ q) := by
    intro q
    fin_cases q
    · exact h 0
    · exact contDiff_cone σ _ hn
    · exact hc _
    · exact h 1
    · exact contDiff_cone σ _ hn
    · exact hc _
  exact key q

/-- Every arc of a cone closure is one of the two arcs, or a cone arc over an end point of one of
them, run forwards or backwards. -/
theorem closure_eq (j : Fin 2 → ℝ → ℝ × ℝ × ℝ) (σ : ℝ) (q : ZMod 6) :
    (∃ r, closure j σ q = j r) ∨
      ∃ r e, (e = 0 ∨ e = 1) ∧
        (closure j σ q = cone σ (j r e) ∨ closure j σ q = fun v => cone σ (j r e) (1 - v)) := by
  have key : ∀ q : Fin 6, (∃ r, closure j σ q = j r) ∨
      ∃ r e, (e = 0 ∨ e = 1) ∧
        (closure j σ q = cone σ (j r e) ∨ closure j σ q = fun v => cone σ (j r e) (1 - v)) := by
    intro q
    fin_cases q
    · exact Or.inl ⟨0, rfl⟩
    · exact Or.inr ⟨0, 1, Or.inr rfl, Or.inl rfl⟩
    · exact Or.inr ⟨1, 0, Or.inl rfl, Or.inr rfl⟩
    · exact Or.inl ⟨1, rfl⟩
    · exact Or.inr ⟨1, 1, Or.inr rfl, Or.inl rfl⟩
    · exact Or.inr ⟨0, 0, Or.inl rfl, Or.inr rfl⟩
  exact key q

end GaussLinking

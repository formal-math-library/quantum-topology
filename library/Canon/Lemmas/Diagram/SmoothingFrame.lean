/-
Frames for the oriented smoothing of a crossing of a plane diagram.
-/
import Canon.Lemmas.Diagram.CornerChart
import Canon.Lemmas.Diagram.PlaneCrossings

/-!
# Frames for the oriented smoothing of a crossing

The oriented smoothing of a crossing `p` of a plane diagram `D` cuts the two branches of `D` at
`p` and joins each incoming half branch to the outgoing half of the other branch by a corner
curve `Diagram.PlaneCurve.corner`.  The result is again a family of closed curves, but the
circles change: a crossing of a component with itself splits the component into two, a crossing
of two components merges them.

At a crossing the two branches span a chart of the plane (`Diagram.PlaneCurve.IsChart`), and no
other part of the diagram enters a small square of this chart: a point of the diagram in the
square lies on one of the two branches, near the crossing.

A `Diagram.PlaneDiagram.SmoothingFrame` records the new closed curves through the two corners
together with everything that relates them to the old diagram.  The two corners are called
junctions and are indexed by `Bool`: at the junction `a` the curve arrives along the branch
through the cut `cut a` and leaves along the branch through the other cut `cut (!a)`.

## Main definitions and results

* `Diagram.PlaneDiagram.branch D x t`: the curve of `D` through the parameter point `x`,
  reparametrised so that `x` has the parameter `0`.
* `Diagram.PlaneDiagram.exists_dist_lt_imp_sameParam`: points of the diagram that are close to a
  crossing have parameters close to the two parameters of the crossing.
* `Diagram.PlaneDiagram.exists_chart_sep`: the chart and the separation property.
* `Diagram.PlaneDiagram.SmoothingFrame D Q`: a frame for the smoothing of a crossing of `D`, whose
  new closed curves through the junctions are indexed by `Q`.
-/

open Set Filter Topology

open scoped ContDiff

namespace Diagram

namespace PlaneDiagram

variable {n : ℕ}

/-! ### The two branches at a crossing -/

/-- The component of `D` through the parameter point `x = (i, s)`, with the parameter shifted so
that `x` has the parameter `0`. -/
def branch (D : PlaneDiagram n) (x : Fin n × ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  D x.1 (x.2 + t)

/-- The branch through `x` is at `x` for the parameter `0`. -/
theorem branch_zero (D : PlaneDiagram n) (x : Fin n × ℝ) : D.branch x 0 = D x.1 x.2 := by
  rw [branch, add_zero]

/-- The branch through a parameter point is a smooth curve. -/
theorem contDiff_branch (D : PlaneDiagram n) (x : Fin n × ℝ) : ContDiff ℝ ∞ (D.branch x) :=
  (D.contDiff x.1).comp (contDiff_const.add contDiff_id)

/-- The velocity of the branch through `x` is the velocity of the component of `x`. -/
theorem deriv_branch (D : PlaneDiagram n) (x : Fin n × ℝ) (t : ℝ) :
    deriv (D.branch x) t = deriv (D x.1) (x.2 + t) :=
  deriv_comp_const_add (f := D x.1) (a := x.2) (x := t)

/-- The branch through a parameter point has period `2 π`. -/
theorem periodic_branch (D : PlaneDiagram n) (x : Fin n × ℝ) :
    Function.Periodic (D.branch x) (2 * Real.pi) := by
  intro t
  rw [branch, branch, ← add_assoc]
  exact D.periodic x.1 _

/-- **Only the two branches come near a crossing.**  Let `(i, a)` and `(j, b)` be the two
parameter points of a crossing of `D`, and let `ε₀ > 0`.  There is `r > 0` such that every point
of the diagram at distance less than `r` from the crossing has a parameter within `ε₀` of `a` on
the `i`-th circle or within `ε₀` of `b` on the `j`-th circle. -/
theorem exists_dist_lt_imp_sameParam (D : PlaneDiagram n) {i j : Fin n} {a b : ℝ}
    (hp : D i a = D j b) (hne : ¬ SameParam i j a b) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ r > 0, ∀ k σ, dist (D k σ) (D i a) < r →
      (∃ x, |x| < ε₀ ∧ SameParam k i σ (a + x)) ∨ (∃ y, |y| < ε₀ ∧ SameParam k j σ (b + y)) := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  -- the zone of parameters near the crossing
  let Z : Fin n × ℝ → Prop := fun z =>
    (z.1 = i ∧ ∃ q : ℤ, |z.2 - a - q * (2 * Real.pi)| < ε₀) ∨
      (z.1 = j ∧ ∃ q : ℤ, |z.2 - b - q * (2 * Real.pi)| < ε₀)
  have hZ : ∀ k σ, Z (k, σ) →
      (∃ x, |x| < ε₀ ∧ SameParam k i σ (a + x)) ∨ (∃ y, |y| < ε₀ ∧ SameParam k j σ (b + y)) := by
    rintro k σ (⟨hk, q, hq⟩ | ⟨hk, q, hq⟩)
    · exact Or.inl ⟨σ - a - q * (2 * Real.pi), hq, hk, q, by ring⟩
    · exact Or.inr ⟨σ - b - q * (2 * Real.pi), hq, hk, q, by ring⟩
  have hZshift : ∀ k σ (m : ℤ), Z (k, σ - m * (2 * Real.pi)) → Z (k, σ) := by
    rintro k σ m (⟨hk, q, hq⟩ | ⟨hk, q, hq⟩)
    · refine Or.inl ⟨hk, q + m, ?_⟩
      have : σ - a - ((q + m : ℤ) : ℝ) * (2 * Real.pi) =
          σ - m * (2 * Real.pi) - a - q * (2 * Real.pi) := by push_cast; ring
      rw [this]
      exact hq
    · refine Or.inr ⟨hk, q + m, ?_⟩
      have : σ - b - ((q + m : ℤ) : ℝ) * (2 * Real.pi) =
          σ - m * (2 * Real.pi) - b - q * (2 * Real.pi) := by push_cast; ring
      rw [this]
      exact hq
  have hopen : ∀ (l : Fin n) (c : ℝ),
      IsOpen {z : Fin n × ℝ | z.1 = l ∧ ∃ q : ℤ, |z.2 - c - q * (2 * Real.pi)| < ε₀} := by
    intro l c
    have : {z : Fin n × ℝ | z.1 = l ∧ ∃ q : ℤ, |z.2 - c - q * (2 * Real.pi)| < ε₀} =
        ⋃ q : ℤ, (Prod.fst ⁻¹' {l}) ∩ {z : Fin n × ℝ | |z.2 - c - q * (2 * Real.pi)| < ε₀} := by
      ext z
      simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff,
        exists_and_left]
    rw [this]
    refine isOpen_iUnion fun q => ((isOpen_discrete _).preimage continuous_fst).inter ?_
    exact isOpen_lt (by fun_prop) continuous_const
  have hZopen : IsOpen {z : Fin n × ℝ | Z z} := (hopen i a).union (hopen j b)
  -- the compact set of the other parameters
  let K : Set (Fin n × ℝ) := (univ ×ˢ Icc 0 (2 * Real.pi)) ∩ {z | ¬ Z z}
  have hK : IsCompact K :=
    (isCompact_univ.prod isCompact_Icc).inter_right hZopen.isClosed_compl
  have hcont : Continuous fun z : Fin n × ℝ => dist (D z.1 z.2) (D i a) := by
    refine (continuous_prod_of_discrete_left.2 fun l => ?_).dist continuous_const
    exact (D.contDiff l).continuous
  -- reduce a parameter to the period `[0, 2π]`
  have hred : ∀ σ : ℝ, ∃ m : ℤ, σ - m * (2 * Real.pi) ∈ Icc 0 (2 * Real.pi) := by
    intro σ
    refine ⟨⌊σ / (2 * Real.pi)⌋, ?_, ?_⟩
    · have h3 : (⌊σ / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) ≤ σ / (2 * Real.pi) * (2 * Real.pi) :=
        mul_le_mul_of_nonneg_right (Int.floor_le _) hpi.le
      rw [div_mul_cancel₀ σ hpi.ne'] at h3
      linarith
    · have h3 : σ / (2 * Real.pi) * (2 * Real.pi) <
          ((⌊σ / (2 * Real.pi)⌋ : ℝ) + 1) * (2 * Real.pi) :=
        mul_lt_mul_of_pos_right (Int.lt_floor_add_one _) hpi
      rw [div_mul_cancel₀ σ hpi.ne'] at h3
      linarith
  rcases K.eq_empty_or_nonempty with hKe | hKne
  · refine ⟨1, one_pos, fun k σ _ => ?_⟩
    obtain ⟨m, hm⟩ := hred σ
    have : (k, σ - m * (2 * Real.pi)) ∉ K := by rw [hKe]; exact notMem_empty _
    have hz : Z (k, σ - m * (2 * Real.pi)) := by
      by_contra hnz
      exact this ⟨⟨mem_univ _, hm⟩, hnz⟩
    exact hZ k σ (hZshift k σ m hz)
  · obtain ⟨z₀, hz₀, hmin⟩ := hK.exists_isMinOn hKne hcont.continuousOn
    have hpos : 0 < dist (D z₀.1 z₀.2) (D i a) := by
      rw [dist_pos]
      intro heq
      apply hz₀.2
      rcases D.no_triple heq hp with h | h | h
      · exact Or.inl ⟨h.1, h.2.choose, by
          have := h.2.choose_spec
          rw [show z₀.2 - a - (h.2.choose : ℝ) * (2 * Real.pi) = 0 by linarith, abs_zero]
          exact hε₀⟩
      · exact absurd h hne
      · exact Or.inr ⟨h.1, h.2.choose, by
          have := h.2.choose_spec
          rw [show z₀.2 - b - (h.2.choose : ℝ) * (2 * Real.pi) = 0 by linarith, abs_zero]
          exact hε₀⟩
    refine ⟨_, hpos, fun k σ hlt => ?_⟩
    obtain ⟨m, hm⟩ := hred σ
    have hz : Z (k, σ - m * (2 * Real.pi)) := by
      by_contra hnz
      have hmem : (k, σ - m * (2 * Real.pi)) ∈ K := ⟨⟨mem_univ _, hm⟩, hnz⟩
      have h1 := hmin hmem
      have h2 : D k (σ - m * (2 * Real.pi)) = D k σ :=
        D.apply_eq_of_sameParam ⟨rfl, -m, by push_cast; ring⟩
      have h3 : dist (D z₀.1 z₀.2) (D i a) ≤ dist (D k (σ - m * (2 * Real.pi))) (D i a) := h1
      rw [h2] at h3
      exact absurd hlt (not_lt.2 h3)
    exact hZ k σ (hZshift k σ m hz)

/-- **The chart at a crossing.**  Let `x₀` and `x₁` be the two parameter points of a crossing of
`D`.  There is `ε₀ > 0` such that the two branches span a chart on the square `[-ε₀, ε₀]²`, with
linearly independent velocities, and for every bound `B > 0` there is `ε` with `0 < ε ≤ B` and
`3 ε ≤ ε₀` such that a point of the diagram with chart coordinates `(x, y)` in `[-3ε, 3ε]²` lies
on one of the two branches: `y = 0` and its parameter point is that of `x` on the first branch, or
`x = 0` and its parameter point is that of `y` on the second. -/
theorem exists_chart_sep (D : PlaneDiagram n) {x₀ x₁ : Fin n × ℝ}
    (hp : D x₀.1 x₀.2 = D x₁.1 x₁.2) (hne : ¬ SameParam x₀.1 x₁.1 x₀.2 x₁.2) :
    ∃ ε₀ > 0, PlaneCurve.IsChart (D.branch x₀) (D.branch x₁) ε₀ ∧
      (∀ x y : ℝ, |x| ≤ ε₀ → |y| ≤ ε₀ →
        LinearIndependent ℝ ![deriv (D.branch x₀) x, deriv (D.branch x₁) y]) ∧
      ∀ B > 0, ∃ ε > 0, ε ≤ B ∧ 3 * ε ≤ ε₀ ∧ ∀ (k : Fin n) (σ x y : ℝ), |x| ≤ 3 * ε →
        |y| ≤ 3 * ε → D k σ = D.branch x₀ x + D.branch x₁ y - D x₀.1 x₀.2 →
        (y = 0 ∧ SameParam k x₀.1 σ (x₀.2 + x)) ∨ (x = 0 ∧ SameParam k x₁.1 σ (x₁.2 + y)) := by
  have hli : LinearIndependent ℝ ![deriv (D.branch x₀) 0, deriv (D.branch x₁) 0] := by
    rw [deriv_branch, deriv_branch, add_zero, add_zero]
    exact D.transversal hp hne
  obtain ⟨ε₀, hε₀, hchart, hind⟩ :=
    PlaneCurve.exists_isChart (D.contDiff_branch x₀) (D.contDiff_branch x₁) hli
  refine ⟨ε₀, hε₀, hchart, hind, fun B hB => ?_⟩
  obtain ⟨r, hr, hsep⟩ := D.exists_dist_lt_imp_sameParam hp hne hε₀
  -- continuity of the chart at the origin
  have hcont : Continuous fun z : ℝ × ℝ => D.branch x₀ z.1 + D.branch x₁ z.2 - D x₀.1 x₀.2 :=
    (((D.contDiff_branch x₀).continuous.comp continuous_fst).add
      ((D.contDiff_branch x₁).continuous.comp continuous_snd)).sub continuous_const
  have h00 : D.branch x₀ 0 + D.branch x₁ 0 - D x₀.1 x₀.2 = D x₀.1 x₀.2 := by
    rw [branch_zero, branch_zero, ← hp, add_sub_cancel_right]
  obtain ⟨δ, hδ, hδr⟩ := Metric.continuous_iff.1 hcont ((0 : ℝ), (0 : ℝ)) r hr
  have hmin : 0 < min (δ / 4) (min (ε₀ / 3) B) := lt_min (by positivity) (lt_min (by positivity) hB)
  refine ⟨min (δ / 4) (min (ε₀ / 3) B), hmin, (min_le_right _ _).trans (min_le_right _ _), ?_, ?_⟩
  · have := (min_le_right (δ / 4) (min (ε₀ / 3) B)).trans (min_le_left _ _)
    linarith
  intro k σ x y hx hy hD
  have hε4 : min (δ / 4) (min (ε₀ / 3) B) ≤ δ / 4 := min_le_left _ _
  have hε3 : min (δ / 4) (min (ε₀ / 3) B) ≤ ε₀ / 3 := (min_le_right _ _).trans (min_le_left _ _)
  have hxδ : |x| < δ := by linarith
  have hyδ : |y| < δ := by linarith
  have hx0 : |x| ≤ ε₀ := by linarith
  have hy0 : |y| ≤ ε₀ := by linarith
  have hdist : dist (D k σ) (D x₀.1 x₀.2) < r := by
    have h1 := hδr (x, y) (by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
      exact max_lt hxδ hyδ)
    simp only [h00] at h1
    rw [hD]
    exact h1
  have hD' : D k σ + D x₀.1 x₀.2 = D.branch x₀ x + D.branch x₁ y := by
    rw [hD, sub_add_cancel]
  have hzero : |(0 : ℝ)| ≤ ε₀ := by rw [abs_zero]; exact hε₀.le
  rcases hsep k σ hdist with ⟨x', hx', hsp⟩ | ⟨y', hy', hsp⟩
  · left
    have h1 : D k σ = D.branch x₀ x' := D.apply_eq_of_sameParam hsp
    have h2 : D.branch x₀ x' + D.branch x₁ 0 = D.branch x₀ x + D.branch x₁ y := by
      rw [← hD', h1, branch_zero, hp]
    obtain ⟨e1, e2⟩ := hchart _ _ _ _ hx'.le hzero hx0 hy0 h2
    exact ⟨e2.symm, by rw [← e1]; exact hsp⟩
  · right
    have h1 : D k σ = D.branch x₁ y' := D.apply_eq_of_sameParam hsp
    have h2 : D.branch x₀ 0 + D.branch x₁ y' = D.branch x₀ x + D.branch x₁ y := by
      rw [← hD', h1, branch_zero, add_comm]
    obtain ⟨e1, e2⟩ := hchart _ _ _ _ hzero hy'.le hx0 hy0 h2
    exact ⟨e1.symm, by rw [← e2]; exact hsp⟩

/-! ### Frames -/

/-- A frame for the oriented smoothing of a crossing of the plane diagram `D`.

*Old side.*  The two parameter points `cut false` and `cut true` lie over one crossing of `D`, and
the branches of `D` through them span a chart on a square of half side `ε₀`; no other part of `D`
enters the square of half side `3 ε`.  Leaving the crossing along the branch through `cut (!a)`,
the curve of `D` meets a cut again for the first time after the parameter length `len a`, at the
cut `cut (nx a)`; these two open arcs are disjoint and cover the components through the crossing
except for the cuts.

*New side.*  `curve q` for `q : Q` are closed curves of period `2 π`.  Near the junction `a` the
curve `curve (comp a)`, in the parameter `t` with `θ = base a + speed a * t`, is the corner curve
that follows the branch through `cut a` for `t ≤ -ε` and the branch through `cut (!a)` for
`t ≥ ε`; this holds from the end of the previous corner to the beginning of the next one.  The
junction reached after the junction `a` is `nx a`, and the windows of the junctions cover all
the new curves. -/
structure SmoothingFrame (D : PlaneDiagram n) (Q : Type) where
  /-- The two parameter points over the crossing. -/
  cut : Bool → Fin n × ℝ
  /-- The half width of the corners. -/
  ε : ℝ
  /-- The half side of the chart square. -/
  ε₀ : ℝ
  /-- The parameter length of the arc of `D` from `cut (!a)` to the next cut. -/
  len : Bool → ℝ
  /-- The junction that follows the junction `a`. -/
  nx : Bool → Bool
  /-- The new curve through the junction `a`. -/
  comp : Bool → Q
  /-- The new closed curves through the junctions. -/
  curve : Q → ℝ → EuclideanSpace ℝ (Fin 2)
  /-- The parameter of the junction `a` on its new curve. -/
  base : Bool → ℝ
  /-- The speed of the new parameter against the old one near the junction `a`. -/
  speed : Bool → ℝ
  /-- The two cuts lie over the same point of the plane. -/
  cut_eq : D (cut false).1 (cut false).2 = D (cut true).1 (cut true).2
  /-- The two cuts are different points of the circles. -/
  cut_ne : ¬ SameParam (cut false).1 (cut true).1 (cut false).2 (cut true).2
  eps_pos : 0 < ε
  three_eps_le : 3 * ε ≤ ε₀
  /-- The two branches through the crossing span a chart. -/
  isChart : PlaneCurve.IsChart (D.branch (cut false)) (D.branch (cut true)) ε₀
  /-- The velocities of the two branches are independent on the chart square. -/
  indep : ∀ x y : ℝ, |x| ≤ ε₀ → |y| ≤ ε₀ →
    LinearIndependent ℝ ![deriv (D.branch (cut false)) x, deriv (D.branch (cut true)) y]
  /-- A point of the diagram in the small chart square lies on one of the two branches. -/
  sep : ∀ (k : Fin n) (σ x y : ℝ), |x| ≤ 3 * ε → |y| ≤ 3 * ε →
    D k σ = D.branch (cut false) x + D.branch (cut true) y - D (cut false).1 (cut false).2 →
    (y = 0 ∧ SameParam k (cut false).1 σ ((cut false).2 + x)) ∨
      (x = 0 ∧ SameParam k (cut true).1 σ ((cut true).2 + y))
  two_eps_lt_len : ∀ a, 2 * ε < len a
  nx_nx : ∀ a, nx (nx a) = a
  /-- The arc that leaves the junction `a` ends at the cut of the junction `nx a`. -/
  arc_end : ∀ a, SameParam (cut (!a)).1 (cut (nx a)).1 ((cut (!a)).2 + len a) (cut (nx a)).2
  /-- The arc that leaves the junction `a` meets no cut before its end. -/
  arc_ne_cut : ∀ a a' t, 0 < t → t < len a →
    ¬ SameParam (cut (!a)).1 (cut a').1 ((cut (!a)).2 + t) (cut a').2
  /-- The two open arcs are embedded in the circles and disjoint. -/
  arc_inj : ∀ a a' t t', 0 < t → t < len a → 0 < t' → t' < len a' →
    SameParam (cut (!a)).1 (cut (!a')).1 ((cut (!a)).2 + t) ((cut (!a')).2 + t') →
    a = a' ∧ t = t'
  /-- The cuts and the two open arcs cover the components through the crossing. -/
  arc_cover : ∀ (k : Fin n) (s : ℝ), k = (cut false).1 ∨ k = (cut true).1 →
    (∃ a, SameParam k (cut a).1 s (cut a).2) ∨
      ∃ a t, 0 < t ∧ t < len a ∧ SameParam k (cut (!a)).1 s ((cut (!a)).2 + t)
  contDiff_curve : ∀ q, ContDiff ℝ ∞ (curve q)
  periodic_curve : ∀ q, Function.Periodic (curve q) (2 * Real.pi)
  speed_pos : ∀ a, 0 < speed a
  /-- Near the junction `a`, from the end of the previous corner to the beginning of the next
  one, the new curve is the corner curve from the branch through `cut a` to the branch through
  `cut (!a)`. -/
  curve_eq : ∀ a t, -(len (nx a) - ε) ≤ t → t ≤ len a - ε →
    curve (comp a) (base a + speed a * t) =
      PlaneCurve.corner ε (D.branch (cut a)) (D.branch (cut (!a))) t
  /-- Every point of a new curve lies in the window of a junction on it. -/
  cover : ∀ q θ, ∃ a, comp a = q ∧ ∃ (m : ℤ) (t : ℝ), -ε ≤ t ∧ t < len a - ε ∧
    θ = base a + speed a * t + m * (2 * Real.pi)
  comp_nx : ∀ a, comp (nx a) = comp a
  speed_nx : ∀ a, speed (nx a) = speed a
  /-- The windows of consecutive junctions match. -/
  base_nx : ∀ a, ∃ m : ℤ, base (nx a) = base a + speed a * len a + m * (2 * Real.pi)
  /-- Two junctions lie on the same new curve only if one follows the other. -/
  comp_eq_iff : ∀ a a', comp a = comp a' ↔ a' = a ∨ a' = nx a

end PlaneDiagram

end Diagram

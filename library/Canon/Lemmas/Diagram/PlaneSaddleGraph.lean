/-
A criterion for a saddle between two plane diagrams.
-/
import Canon.Lemmas.Diagram.PlaneMovie
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# A criterion for a saddle between plane diagrams

In a round disc a diagram may consist of two graphs over a coordinate axis, one on each side of
the axis, run in opposite directions.  Such a diagram has two arcs without crossings in the disc.
Two diagrams which agree off the disc and are of this kind for the two axes of an orthonormal
frame differ by a saddle.

## Main definitions

* `Diagram.PlaneDiagram.IsGraphArcsIn`: in a round disc the diagram consists of two graphs over
  the first axis of a frame.

## Main results

* `Diagram.PlaneDiagram.IsGraphArcsIn.hasArcsIn`: such a diagram has two arcs in the disc, with
  explicit end points.
* `Diagram.PlaneDiagram.isSaddleIn_of_isGraphArcsIn`: the saddle criterion.
-/

open scoped ContDiff RealInnerProductSpace Topology
open Metric Set Filter

namespace Diagram

namespace PlaneDiagram

variable {n n' : ℕ}

/-- The inner product of two vectors of the plane in coordinates. -/
private theorem inner_eq_coord (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

/-- In an orthonormal frame of the plane a vector is the sum of its two components. -/
private theorem eq_inner_smul_add {e₁ e₂ : EuclideanSpace ℝ (Fin 2)} (he₁ : ‖e₁‖ = 1)
    (he₂ : ‖e₂‖ = 1) (he : ⟪e₁, e₂⟫ = 0) (w : EuclideanSpace ℝ (Fin 2)) :
    w = ⟪w, e₁⟫ • e₁ + ⟪w, e₂⟫ • e₂ := by
  have h1 : e₁ 0 ^ 2 + e₁ 1 ^ 2 = 1 := by
    have := real_inner_self_eq_norm_sq e₁
    rw [he₁, inner_eq_coord] at this
    linarith
  have h2 : e₂ 0 ^ 2 + e₂ 1 ^ 2 = 1 := by
    have := real_inner_self_eq_norm_sq e₂
    rw [he₂, inner_eq_coord] at this
    linarith
  have h3 : e₁ 0 * e₂ 0 + e₁ 1 * e₂ 1 = 0 := by rw [← inner_eq_coord, he]
  ext k
  fin_cases k
  · simp only [inner_eq_coord, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.zero_eta]
    linear_combination (-w 0 * e₂ 1 ^ 2 + w 1 * (e₂ 0 * e₂ 1)) * h1 +
      (-w 0 * (1 - e₁ 0 ^ 2) + w 1 * (e₁ 0 * e₁ 1)) * h2 +
      (-w 0 * (e₁ 0 * e₂ 0 - e₁ 1 * e₂ 1) - w 1 * (e₁ 1 * e₂ 0 + e₁ 0 * e₂ 1)) * h3
  · simp only [inner_eq_coord, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.mk_one]
    linear_combination (w 0 * (e₂ 0 * e₂ 1) - w 1 * e₂ 0 ^ 2) * h1 +
      (w 0 * (e₁ 0 * e₁ 1) - w 1 * (1 - e₁ 1 ^ 2)) * h2 +
      (-w 0 * (e₁ 1 * e₂ 0 + e₁ 0 * e₂ 1) - w 1 * (e₁ 1 * e₂ 1 - e₁ 0 * e₂ 0)) * h3

/-- In an orthonormal frame of the plane the square of the norm of a vector is the sum of the
squares of its two components. -/
private theorem norm_sq_eq_inner_sq_add {e₁ e₂ : EuclideanSpace ℝ (Fin 2)} (he₁ : ‖e₁‖ = 1)
    (he₂ : ‖e₂‖ = 1) (he : ⟪e₁, e₂⟫ = 0) (w : EuclideanSpace ℝ (Fin 2)) :
    ‖w‖ ^ 2 = ⟪w, e₁⟫ ^ 2 + ⟪w, e₂⟫ ^ 2 := by
  have h := eq_inner_smul_add he₁ he₂ he w
  have h1 : ⟪e₁, e₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₁, one_pow]
  have h2 : ⟪e₂, e₂⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₂, one_pow]
  have h3 : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm, he]
  rw [← real_inner_self_eq_norm_sq]
  conv_lhs => rw [h]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, h1, h2, h3, he,
    conj_trivial]
  ring

/-- A closed smooth curve enters the round disc of radius `r` about `x` at the point with
coordinates `(-X₁, Y₁)` in an orthonormal frame.  If in the disc the curve stays off the first
axis, runs in the direction of increasing first coordinate above the axis, and has first
coordinate `± X₁` on the boundary circle, then it leaves the disc for the first time at the point
`(X₁, Y₁)`; until then it is above the axis, it is in the open disc in between, and its first
coordinate takes every value between `-X₁` and `X₁`. -/
private theorem exists_graph_arc {c : ℝ → EuclideanSpace ℝ (Fin 2)} (hc : ContDiff ℝ ∞ c)
    (hper : Function.Periodic c (2 * Real.pi)) {x : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    {e₁ e₂ : EuclideanSpace ℝ (Fin 2)} {X₁ Y₁ : ℝ} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (he : ⟪e₁, e₂⟫ = 0) (hX : 0 < X₁) (hY : 0 < Y₁) (hr0 : 0 < r) (hr : X₁ ^ 2 + Y₁ ^ 2 = r ^ 2)
    (h : ∀ s, c s ∈ closedBall x r →
      ⟪c s - x, e₂⟫ ≠ 0 ∧ 0 < ⟪c s - x, e₂⟫ * ⟪deriv c s, e₁⟫ ∧
        |⟪c s - x, e₁⟫| ≤ X₁ ∧ (c s ∈ sphere x r → |⟪c s - x, e₁⟫| = X₁))
    {s : ℝ} (hs : c s = x - X₁ • e₁ + Y₁ • e₂) (hin : ⟪deriv c s, c s - x⟫ < 0) :
    ∃ l, 0 < l ∧ c (s + l) = x + X₁ • e₁ + Y₁ • e₂ ∧ (∀ θ ∈ Ioo 0 l, c (s + θ) ∈ ball x r) ∧
      ∀ ξ ∈ Icc (-X₁) X₁, ∃ θ ∈ Icc 0 l, c (s + θ) ∈ closedBall x r ∧
        0 < ⟪c (s + θ) - x, e₂⟫ ∧ ⟪c (s + θ) - x, e₁⟫ = ξ := by
  have h21 : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm, he]
  have hfd : ∀ θ, HasDerivAt (fun θ => c (s + θ)) (deriv c (s + θ)) θ := fun θ =>
    ((hc.differentiable (by simp)).differentiableAt.hasDerivAt).comp_const_add s θ
  have hfc : Continuous fun θ => c (s + θ) :=
    hc.continuous.comp (continuous_const.add continuous_id)
  have hX0 : ⟪c (s + 0) - x, e₁⟫ = -X₁ := by
    rw [add_zero, hs]
    simp [inner_add_left, inner_sub_left, inner_smul_left, he₁, h21]
  have hY0 : ⟪c (s + 0) - x, e₂⟫ = Y₁ := by
    rw [add_zero, hs]
    simp [inner_add_left, inner_sub_left, inner_smul_left, he₂, he]
  have hN0 : ‖c (s + 0) - x‖ ^ 2 = r ^ 2 := by
    rw [norm_sq_eq_inner_sq_add he₁ he₂ he, hX0, hY0, ← hr]
    ring
  have hd0 : dist (c (s + 0)) x = r := by
    rw [dist_eq_norm]
    exact (sq_eq_sq₀ (norm_nonneg _) hr0.le).1 hN0
  -- for a short time the curve is in the open disc
  obtain ⟨ε, hε, hεb⟩ : ∃ ε > 0, ∀ θ ∈ Ioo 0 ε, c (s + θ) ∈ ball x r := by
    have hN := ((hfd 0).sub_const x).norm_sq
    have hneg : 2 * ⟪c (s + 0) - x, deriv c (s + 0)⟫ < 0 := by
      rw [real_inner_comm, add_zero]
      linarith
    have h1 : ∀ᶠ θ in 𝓝[>] (0 : ℝ),
        slope (fun θ => ‖c (s + θ) - x‖ ^ 2) 0 θ < 0 :=
      ((hasDerivAt_iff_tendsto_slope.1 hN).eventually (gt_mem_nhds hneg)).filter_mono
        (nhdsWithin_mono _ fun y hy => ne_of_gt hy)
    obtain ⟨ε, hε, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h1
    refine ⟨ε, hε, fun θ hθ => ?_⟩
    have h2 : slope (fun θ => ‖c (s + θ) - x‖ ^ 2) 0 θ < 0 := hsub hθ
    rw [slope_def_field, sub_zero, div_neg_iff] at h2
    rcases h2 with h2 | h2
    · linarith [hθ.1, h2.2]
    · rw [mem_ball, dist_eq_norm]
      refine lt_of_pow_lt_pow_left₀ 2 hr0.le ?_
      linarith [h2.1]
  -- the first time at which the curve is not in the open disc
  have h2π : c (s + 2 * Real.pi) = c (s + 0) := by rw [hper, add_zero]
  have hTc : IsClosed {θ | ε ≤ θ ∧ c (s + θ) ∉ ball x r} :=
    isClosed_Ici.inter (isOpen_ball.preimage hfc).isClosed_compl
  have hnb : c (s + 0) ∉ ball x r := fun hb => (mem_ball.1 hb).ne hd0
  have hTne : {θ | ε ≤ θ ∧ c (s + θ) ∉ ball x r}.Nonempty := by
    refine ⟨2 * Real.pi, ?_, h2π ▸ hnb⟩
    by_contra hlt
    exact hnb (h2π ▸ hεb _ ⟨Real.two_pi_pos, not_le.1 hlt⟩)
  have hTb : BddBelow {θ | ε ≤ θ ∧ c (s + θ) ∉ ball x r} := ⟨ε, fun θ hθ => hθ.1⟩
  obtain ⟨hεl, hlnb⟩ := hTc.csInf_mem hTne hTb
  set l : ℝ := sInf {θ | ε ≤ θ ∧ c (s + θ) ∉ ball x r}
  have hl0 : 0 < l := hε.trans_le hεl
  have hball : ∀ θ ∈ Ioo 0 l, c (s + θ) ∈ ball x r := by
    intro θ hθ
    by_contra hθb
    rcases lt_or_ge θ ε with hlt | hge
    · exact hθb (hεb θ ⟨hθ.1, hlt⟩)
    · exact absurd (csInf_le hTb (show θ ∈ {θ | ε ≤ θ ∧ c (s + θ) ∉ ball x r} from ⟨hge, hθb⟩))
        (not_le.2 hθ.2)
  have hls : c (s + l) ∈ sphere x r := by
    have ht : Tendsto (fun θ => dist (c (s + θ)) x) (𝓝[<] l) (𝓝 (dist (c (s + l)) x)) :=
      ((hfc.dist continuous_const).tendsto l).mono_left nhdsWithin_le_nhds
    have hle : dist (c (s + l)) x ≤ r :=
      le_of_tendsto ht (by
        filter_upwards [Ioo_mem_nhdsLT hl0] with θ hθ using (mem_ball.1 (hball θ hθ)).le)
    exact le_antisymm hle (not_lt.1 hlnb)
  have hmem : ∀ θ ∈ Icc 0 l, c (s + θ) ∈ closedBall x r := by
    intro θ hθ
    rcases hθ.1.eq_or_lt with h0 | h0
    · rw [← h0]
      exact hd0.le
    · rcases hθ.2.eq_or_lt with h1 | h1
      · rw [h1]
        exact sphere_subset_closedBall hls
      · exact ball_subset_closedBall (hball θ ⟨h0, h1⟩)
  -- the curve stays above the axis
  have hYc : Continuous fun θ => ⟪c (s + θ) - x, e₂⟫ :=
    (hfc.sub continuous_const).inner continuous_const
  have hYpos : ∀ θ ∈ Icc 0 l, 0 < ⟪c (s + θ) - x, e₂⟫ := by
    intro θ hθ
    by_contra hneg
    obtain ⟨θ', hθ', h0⟩ := intermediate_value_Icc' hθ.1 hYc.continuousOn
      (show (0 : ℝ) ∈ Icc ⟪c (s + θ) - x, e₂⟫ ⟪c (s + 0) - x, e₂⟫ from
        ⟨not_lt.1 hneg, hY0 ▸ hY.le⟩)
    exact (h (s + θ') (hmem θ' ⟨hθ'.1, hθ'.2.trans hθ.2⟩)).1 h0
  -- the first coordinate increases
  have hXc : Continuous fun θ => ⟪c (s + θ) - x, e₁⟫ :=
    (hfc.sub continuous_const).inner continuous_const
  have hXd : ∀ θ, HasDerivAt (fun θ => ⟪c (s + θ) - x, e₁⟫) ⟪deriv c (s + θ), e₁⟫ θ := fun θ => by
    simpa using ((hfd θ).sub_const x).inner ℝ (hasDerivAt_const θ e₁)
  have hXmono : StrictMonoOn (fun θ => ⟪c (s + θ) - x, e₁⟫) (Icc 0 l) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 l) hXc.continuousOn fun θ hθ => ?_
    rw [interior_Icc] at hθ
    rw [(hXd θ).deriv]
    exact (pos_iff_pos_of_mul_pos (h (s + θ) (hmem θ (Ioo_subset_Icc_self hθ))).2.1).1
      (hYpos θ (Ioo_subset_Icc_self hθ))
  -- the exit point
  have hXl : ⟪c (s + l) - x, e₁⟫ = X₁ := by
    have h1 := (h (s + l) (hmem l ⟨hl0.le, le_rfl⟩)).2.2.2 hls
    have h2 : -X₁ < ⟪c (s + l) - x, e₁⟫ :=
      hX0 ▸ hXmono ⟨le_rfl, hl0.le⟩ ⟨hl0.le, le_rfl⟩ hl0
    rcases (abs_eq hX.le).1 h1 with h3 | h3
    · exact h3
    · linarith
  have hYl : ⟪c (s + l) - x, e₂⟫ = Y₁ := by
    have h1 : ‖c (s + l) - x‖ ^ 2 = r ^ 2 := by rw [← dist_eq_norm, mem_sphere.1 hls]
    rw [norm_sq_eq_inner_sq_add he₁ he₂ he, hXl, ← hr] at h1
    exact (sq_eq_sq₀ (hYpos l ⟨hl0.le, le_rfl⟩).le hY.le).1 (by linarith)
  refine ⟨l, hl0, ?_, hball, fun ξ hξ => ?_⟩
  · have h1 := eq_inner_smul_add he₁ he₂ he (c (s + l) - x)
    rw [hXl, hYl] at h1
    rw [add_assoc, ← h1]
    abel
  · obtain ⟨θ, hθ, hθξ⟩ := intermediate_value_Icc hl0.le hXc.continuousOn
      (show ξ ∈ Icc ⟪c (s + 0) - x, e₁⟫ ⟪c (s + l) - x, e₁⟫ from hX0 ▸ hXl ▸ hξ)
    exact ⟨θ, hθ, hmem θ hθ, hYpos θ hθ, hθξ⟩

/-- In the closed disc of radius `r` about `x`, and in the coordinates `X = ⟪z - x, e₁⟫`,
`Y = ⟪z - x, e₂⟫`, the diagram `D` consists of two graphs over the `X`-axis: no point has
`Y = 0`, the points with `Y > 0` run in the direction of increasing `X` and those with `Y < 0`
in the direction of decreasing `X`, `|X|` is at most `X₁` and equals `X₁` on the boundary circle,
two parameters with the same `X` on the same side of the axis are the same point of the diagram,
and the diagram enters the disc at the two points `(-X₁, Y₁)` and `(X₁, -Y₁)`. -/
def IsGraphArcsIn (D : PlaneDiagram n) (x : EuclideanSpace ℝ (Fin 2)) (r : ℝ)
    (e₁ e₂ : EuclideanSpace ℝ (Fin 2)) (X₁ Y₁ : ℝ) : Prop :=
  (∀ i s, D i s ∈ closedBall x r →
      ⟪D i s - x, e₂⟫ ≠ 0 ∧ 0 < ⟪D i s - x, e₂⟫ * ⟪deriv (D i) s, e₁⟫ ∧
        |⟪D i s - x, e₁⟫| ≤ X₁ ∧ (D i s ∈ sphere x r → |⟪D i s - x, e₁⟫| = X₁)) ∧
    (∀ i s j t, D i s ∈ closedBall x r → D j t ∈ closedBall x r →
      ⟪D i s - x, e₁⟫ = ⟪D j t - x, e₁⟫ → 0 < ⟪D i s - x, e₂⟫ * ⟪D j t - x, e₂⟫ →
        SameParam i j s t) ∧
    (∃ i s, D i s = x - X₁ • e₁ + Y₁ • e₂ ∧ ⟪deriv (D i) s, D i s - x⟫ < 0) ∧
    ∃ i s, D i s = x + X₁ • e₁ - Y₁ • e₂ ∧ ⟪deriv (D i) s, D i s - x⟫ < 0

/-- A diagram which consists of two graphs in a round disc for a frame `e₁`, `e₂` is also of
this kind for the opposite frame `-e₁`, `-e₂`. -/
theorem IsGraphArcsIn.neg {D : PlaneDiagram n} {x : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    {e₁ e₂ : EuclideanSpace ℝ (Fin 2)} {X₁ Y₁ : ℝ} (h : D.IsGraphArcsIn x r e₁ e₂ X₁ Y₁) :
    D.IsGraphArcsIn x r (-e₁) (-e₂) X₁ Y₁ := by
  obtain ⟨ha, hb, ⟨i, s, hs, hin⟩, j, t, ht, hjn⟩ := h
  refine ⟨fun i s his => ?_, fun i s j t hi hj hX hY => hb i s j t hi hj ?_ ?_,
    ⟨j, t, ?_, hjn⟩, i, s, ?_, hin⟩
  · simp only [inner_neg_right, neg_ne_zero, neg_mul_neg, abs_neg]
    exact ha i s his
  · simpa only [inner_neg_right, neg_inj] using hX
  · simpa only [inner_neg_right, neg_mul_neg] using hY
  · rw [ht, smul_neg, smul_neg, sub_neg_eq_add, ← sub_eq_add_neg]
  · rw [hs, smul_neg, smul_neg, sub_neg_eq_add, ← sub_eq_add_neg]

/-- A diagram which consists of two graphs in a round disc has an arc above the axis, from
`(-X₁, Y₁)` to `(X₁, Y₁)`, which contains all its points above the axis in the disc. -/
private theorem IsGraphArcsIn.exists_arc {D : PlaneDiagram n} {x : EuclideanSpace ℝ (Fin 2)}
    {r : ℝ} {e₁ e₂ : EuclideanSpace ℝ (Fin 2)} {X₁ Y₁ : ℝ} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (he : ⟪e₁, e₂⟫ = 0) (hX : 0 < X₁) (hY : 0 < Y₁) (hr0 : 0 < r) (hr : X₁ ^ 2 + Y₁ ^ 2 = r ^ 2)
    (h : D.IsGraphArcsIn x r e₁ e₂ X₁ Y₁) :
    ∃ (i : Fin n) (s l : ℝ), 0 < l ∧ D i s = x - X₁ • e₁ + Y₁ • e₂ ∧
      D i (s + l) = x + X₁ • e₁ + Y₁ • e₂ ∧ (∀ θ ∈ Ioo 0 l, D i (s + θ) ∈ ball x r) ∧
      ∀ j t, D j t ∈ closedBall x r → 0 < ⟪D j t - x, e₂⟫ →
        ∃ θ ∈ Icc 0 l, SameParam j i t (s + θ) := by
  obtain ⟨ha, hb, ⟨i, s, hs, hin⟩, -⟩ := h
  obtain ⟨l, hl, hend, hball, hcov⟩ := exists_graph_arc (D.contDiff i) (D.periodic i) he₁ he₂ he
    hX hY hr0 hr (ha i) hs hin
  refine ⟨i, s, l, hl, hs, hend, hball, fun j t hjt hpos => ?_⟩
  obtain ⟨θ, hθ, hmem, hY', hX'⟩ := hcov ⟪D j t - x, e₁⟫ (abs_le.1 (ha j t hjt).2.2.1)
  exact ⟨θ, hθ, hb j t i (s + θ) hjt hmem hX'.symm (mul_pos hpos hY')⟩

/-- A diagram which consists of two graphs in a round disc runs from `(-X₁, Y₁)` through the open
disc to a point `(0, Y)` above the axis, where its first coordinate increases. -/
private theorem IsGraphArcsIn.exists_mid {D : PlaneDiagram n} {x : EuclideanSpace ℝ (Fin 2)}
    {r : ℝ} {e₁ e₂ : EuclideanSpace ℝ (Fin 2)} {X₁ Y₁ : ℝ} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (he : ⟪e₁, e₂⟫ = 0) (hX : 0 < X₁) (hY : 0 < Y₁) (hr0 : 0 < r) (hr : X₁ ^ 2 + Y₁ ^ 2 = r ^ 2)
    (h : D.IsGraphArcsIn x r e₁ e₂ X₁ Y₁) :
    ∃ (i : Fin n) (s θ Y : ℝ), D i s = x - X₁ • e₁ + Y₁ • e₂ ∧ 0 < θ ∧
      (∀ θ' ∈ Ioc 0 θ, D i (s + θ') ∈ ball x r) ∧ 0 < Y ∧ D i (s + θ) = x + Y • e₂ ∧
      0 < ⟪deriv (D i) (s + θ), e₁⟫ := by
  obtain ⟨ha, -, ⟨i, s, hs, hin⟩, -⟩ := h
  obtain ⟨l, hl, hend, hball, hcov⟩ := exists_graph_arc (D.contDiff i) (D.periodic i) he₁ he₂ he
    hX hY hr0 hr (ha i) hs hin
  obtain ⟨θ, hθ, hmem, hY', hX'⟩ := hcov 0 ⟨by linarith, hX.le⟩
  have h21 : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm, he]
  have hθ0 : θ ≠ 0 := by
    rintro rfl
    rw [add_zero, hs] at hX'
    simp [inner_add_left, inner_sub_left, inner_smul_left, he₁, h21] at hX'
    exact hX.ne' hX'
  have hθl : θ ≠ l := by
    rintro rfl
    rw [hend] at hX'
    simp [inner_add_left, inner_sub_left, inner_smul_left, he₁, h21] at hX'
    exact hX.ne' hX'
  have hθ0' : 0 < θ := lt_of_le_of_ne hθ.1 (Ne.symm hθ0)
  have hθl' : θ < l := lt_of_le_of_ne hθ.2 hθl
  refine ⟨i, s, θ, ⟪D i (s + θ) - x, e₂⟫, hs, hθ0', fun θ' hθ' =>
    hball θ' ⟨hθ'.1, hθ'.2.trans_lt hθl'⟩, hY', ?_,
    (pos_iff_pos_of_mul_pos (ha i (s + θ) hmem).2.1).1 hY'⟩
  have h1 := eq_inner_smul_add he₁ he₂ he (D i (s + θ) - x)
  rw [hX', zero_smul, zero_add] at h1
  rw [← h1]
  abel

/-- A diagram which consists of two graphs over the first axis of a frame, the second vector of
the frame being the first turned by a quarter turn counterclockwise, has a straight segment on
the right of its two arcs: the part of the second axis between the two graphs. -/
theorem IsGraphArcsIn.hasRightBridgeIn {D : PlaneDiagram n} {x : EuclideanSpace ℝ (Fin 2)}
    {r : ℝ} {e₁ e₂ : EuclideanSpace ℝ (Fin 2)} {X₁ Y₁ : ℝ} (he₁ : ‖e₁‖ = 1)
    (he₂ : e₂ = !₂[-e₁ 1, e₁ 0]) (hn₂ : ‖e₂‖ = 1) (he : ⟪e₁, e₂⟫ = 0) (hX : 0 < X₁)
    (hY : 0 < Y₁) (hr0 : 0 < r) (hr : X₁ ^ 2 + Y₁ ^ 2 = r ^ 2)
    (h : D.IsGraphArcsIn x r e₁ e₂ X₁ Y₁) :
    D.HasRightBridgeIn x r (x + X₁ • e₁ - Y₁ • e₂) (x - X₁ • e₁ + Y₁ • e₂) := by
  obtain ⟨i₁, s₁, θ₁, Y, hs₁, hθ₁, hball₁, hYpos, hP₁, hd₁⟩ :=
    h.exists_mid he₁ hn₂ he hX hY hr0 hr
  obtain ⟨i₀, s₀, θ₀, Z, hs₀, hθ₀, hball₀, hZpos, hP₀, hd₀⟩ :=
    h.neg.exists_mid (by rwa [norm_neg]) (by rwa [norm_neg]) (by rwa [inner_neg_neg]) hX hY hr0
      hr
  rw [smul_neg, smul_neg, sub_neg_eq_add, ← sub_eq_add_neg] at hs₀
  rw [inner_neg_right, neg_pos] at hd₀
  have h21 : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm, he]
  have h22 : ⟪e₂, e₂⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn₂, one_pow]
  have hdet : ∀ (v : EuclideanSpace ℝ (Fin 2)) (a : ℝ), planeDet v (a • e₂) = a * ⟪v, e₁⟫ := by
    intro v a
    have h0 : e₂ 0 = -e₁ 1 := by rw [he₂]; rfl
    have h1 : e₂ 1 = e₁ 0 := by rw [he₂]; rfl
    rw [inner_eq_coord]
    show v 0 * (a • e₂) 1 - v 1 * (a • e₂) 0 = _
    rw [PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, h0, h1]
    ring
  have hmem₁ : D i₁ (s₁ + θ₁) ∈ ball x r := hball₁ θ₁ ⟨hθ₁, le_rfl⟩
  have hmem₀ : D i₀ (s₀ + θ₀) ∈ ball x r := hball₀ θ₀ ⟨hθ₀, le_rfl⟩
  have hYr : Y < r := by
    have := hmem₁
    rw [hP₁, mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hn₂, mul_one,
      Real.norm_eq_abs, abs_of_pos hYpos] at this
    exact this
  have hZr : Z < r := by
    have := hmem₀
    rw [hP₀, mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_neg, hn₂, mul_one,
      Real.norm_eq_abs, abs_of_pos hZpos] at this
    exact this
  have hdiff : D i₁ (s₁ + θ₁) - D i₀ (s₀ + θ₀) = (Y + Z) • e₂ := by
    rw [hP₁, hP₀, add_smul, smul_neg]
    abel
  have hdiff' : D i₀ (s₀ + θ₀) - D i₁ (s₁ + θ₁) = (-(Y + Z)) • e₂ := by
    rw [neg_smul, ← hdiff, neg_sub]
  refine ⟨i₀, i₁, s₀, s₁, θ₀, θ₁, hs₀, hs₁, hθ₀, hθ₁, hball₀, hball₁, fun u hu j t hjt => ?_,
    ?_, ?_⟩
  · -- a point of the diagram on the segment is one of the two ends
    have hq : D j t = x + (u * (Y + Z) - Z) • e₂ := by
      rw [hjt, hdiff, hP₀, smul_smul, sub_smul, smul_neg]
      abel
    have hlt : u * (Y + Z) - Z < Y := by nlinarith [hu.2]
    have hgt : -Z < u * (Y + Z) - Z := by nlinarith [hu.1]
    have hjmem : D j t ∈ closedBall x r := by
      rw [hq, mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hn₂, mul_one,
        Real.norm_eq_abs, abs_le]
      exact ⟨by linarith, by linarith⟩
    have hXq : ⟪D j t - x, e₁⟫ = 0 := by
      rw [hq, add_sub_cancel_left, inner_smul_left, h21, mul_zero]
    have hYq : ⟪D j t - x, e₂⟫ = u * (Y + Z) - Z := by
      rw [hq, add_sub_cancel_left, inner_smul_left, h22, mul_one]
      rfl
    have hX₁ : ⟪D i₁ (s₁ + θ₁) - x, e₁⟫ = 0 := by
      rw [hP₁, add_sub_cancel_left, inner_smul_left, h21, mul_zero]
    have hY₁ : ⟪D i₁ (s₁ + θ₁) - x, e₂⟫ = Y := by
      rw [hP₁, add_sub_cancel_left, inner_smul_left, h22, mul_one]
      rfl
    have hX₀ : ⟪D i₀ (s₀ + θ₀) - x, e₁⟫ = 0 := by
      rw [hP₀, add_sub_cancel_left, inner_smul_left, inner_neg_left, h21, neg_zero, mul_zero]
    have hY₀ : ⟪D i₀ (s₀ + θ₀) - x, e₂⟫ = -Z := by
      rw [hP₀, add_sub_cancel_left, inner_smul_left, inner_neg_left, h22, mul_neg, mul_one]
      rfl
    rcases lt_or_gt_of_ne (hYq ▸ (h.1 j t hjmem).1) with hneg | hpos
    · have hsp := h.2.1 j t i₀ (s₀ + θ₀) hjmem (ball_subset_closedBall hmem₀)
        (hXq.trans hX₀.symm) (by rw [hYq, hY₀]; nlinarith)
      have := congrArg (fun z => ⟪z - x, e₂⟫) (D.apply_eq_of_sameParam hsp)
      simp only [hYq, hY₀] at this
      linarith
    · have hsp := h.2.1 j t i₁ (s₁ + θ₁) hjmem (ball_subset_closedBall hmem₁)
        (hXq.trans hX₁.symm) (by rw [hYq, hY₁]; nlinarith)
      have := congrArg (fun z => ⟪z - x, e₂⟫) (D.apply_eq_of_sameParam hsp)
      simp only [hYq, hY₁] at this
      linarith
  · rw [hdiff, hdet]
    nlinarith
  · rw [hdiff', hdet]
    nlinarith

/-- A diagram which consists of two graphs in a round disc has two arcs there: one from
`(X₁, -Y₁)` to `(-X₁, -Y₁)` and one from `(-X₁, Y₁)` to `(X₁, Y₁)`. -/
theorem IsGraphArcsIn.hasArcsIn {D : PlaneDiagram n} {x : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    {e₁ e₂ : EuclideanSpace ℝ (Fin 2)} {X₁ Y₁ : ℝ}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he : ⟪e₁, e₂⟫ = 0) (hX : 0 < X₁) (hY : 0 < Y₁)
    (hr0 : 0 < r) (hr : X₁ ^ 2 + Y₁ ^ 2 = r ^ 2) (h : D.IsGraphArcsIn x r e₁ e₂ X₁ Y₁) :
    D.HasArcsIn x r ![x + X₁ • e₁ - Y₁ • e₂, x - X₁ • e₁ + Y₁ • e₂]
      ![x - X₁ • e₁ - Y₁ • e₂, x + X₁ • e₁ + Y₁ • e₂] := by
  obtain ⟨i₁, s₁, l₁, hl₁, hp₁, hq₁, hball₁, hcov₁⟩ := h.exists_arc he₁ he₂ he hX hY hr0 hr
  obtain ⟨i₀, s₀, l₀, hl₀, hp₀, hq₀, hball₀, hcov₀⟩ := h.neg.exists_arc (by rwa [norm_neg])
    (by rwa [norm_neg]) (by rwa [inner_neg_neg]) hX hY hr0 hr
  rw [smul_neg, smul_neg, sub_neg_eq_add, ← sub_eq_add_neg] at hp₀
  rw [smul_neg, smul_neg, ← sub_eq_add_neg, ← sub_eq_add_neg] at hq₀
  refine ⟨?_, ![i₀, i₁], ![s₀, s₁], ![l₀, l₁], ?_, ?_, ?_, fun j t hjt => ?_⟩
  · rintro z ⟨i, j, s, t, hi, hj, hne⟩ hz
    have hi' : D i s ∈ closedBall x r := hi ▸ hz
    have hj' : D j t ∈ closedBall x r := hj ▸ hz
    refine hne (h.2.1 i s j t hi' hj' (by rw [hi, hj]) ?_)
    rw [hj, ← hi]
    exact mul_self_pos.2 (h.1 i s hi').1
  · rw [Fin.forall_fin_two]
    exact ⟨hl₀, hl₁⟩
  · rw [Fin.forall_fin_two]
    exact ⟨⟨hp₀, hq₀⟩, hp₁, hq₁⟩
  · rw [Fin.forall_fin_two]
    exact ⟨hball₀, hball₁⟩
  · rcases lt_or_gt_of_ne (h.1 j t hjt).1 with hneg | hpos
    · obtain ⟨θ, hθ, hsp⟩ := hcov₀ j t hjt (by rw [inner_neg_right]; linarith)
      exact ⟨0, θ, hθ, hsp⟩
    · obtain ⟨θ, hθ, hsp⟩ := hcov₁ j t hjt hpos
      exact ⟨1, θ, hθ, hsp⟩

/-- The two arcs of a diagram in a round disc may be listed in the other order. -/
theorem HasArcsIn.swap {D : PlaneDiagram n} {x : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    {p q : Fin 2 → EuclideanSpace ℝ (Fin 2)} (h : D.HasArcsIn x r p q) :
    D.HasArcsIn x r ![p 1, p 0] ![q 1, q 0] := by
  obtain ⟨hc, i, s, l, hl, hpq, hball, hcov⟩ := h
  refine ⟨hc, ![i 1, i 0], ![s 1, s 0], ![l 1, l 0], ?_, ?_, ?_, fun j t hjt => ?_⟩
  · rw [Fin.forall_fin_two]
    exact ⟨hl 1, hl 0⟩
  · rw [Fin.forall_fin_two]
    exact ⟨hpq 1, hpq 0⟩
  · rw [Fin.forall_fin_two]
    exact ⟨hball 1, hball 0⟩
  · obtain ⟨k, θ, hθ, hsp⟩ := hcov j t hjt
    fin_cases k
    · exact ⟨1, θ, hθ, hsp⟩
    · exact ⟨0, θ, hθ, hsp⟩

/-- A point of the unit circle has an angle in `(-π, π]`. -/
private theorem exists_cos_sin_eq_mem_Ioc {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) :
    ∃ θ : ℝ, Real.cos θ = a ∧ Real.sin θ = b ∧ -Real.pi < θ ∧ θ ≤ Real.pi := by
  have hn : ‖(⟨a, b⟩ : ℂ)‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_mk]
    linarith
  have h0 : (⟨a, b⟩ : ℂ) ≠ 0 := fun h0 => by simp [h0] at hn
  refine ⟨Complex.arg ⟨a, b⟩, ?_, ?_, Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
  · rw [Complex.cos_arg h0, hn, div_one]
  · rw [Complex.sin_arg, hn, div_one]

/-- **Saddle criterion.**  Let `e₁` be a unit vector and `e₂` its rotation by a quarter
turn counterclockwise.  If `D` and `D'` have the same branches off the open disc of radius `r`
about `x`, `D` consists of two graphs over the `e₁`-axis in the closed disc and `D'` of two
graphs over the `e₂`-axis, then `D` and `D'` differ by a saddle in this disc. -/
theorem isSaddleIn_of_isGraphArcsIn {D : PlaneDiagram n} {D' : PlaneDiagram n'}
    {x : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {e₁ e₂ : EuclideanSpace ℝ (Fin 2)} {X₁ Y₁ : ℝ}
    (he₁ : ‖e₁‖ = 1) (he₂ : e₂ = !₂[-e₁ 1, e₁ 0]) (hX : 0 < X₁) (hY : 0 < Y₁)
    (hr0 : 0 < r) (hr : X₁ ^ 2 + Y₁ ^ 2 = r ^ 2)
    (hoff : ∀ i s, D i s ∉ ball x r →
      ∃ j t, SameBranch D D' i s j t ∧ (D'.IsOver j t ↔ D.IsOver i s))
    (hoff' : ∀ j t, D' j t ∉ ball x r →
      ∃ i s, SameBranch D D' i s j t ∧ (D'.IsOver j t ↔ D.IsOver i s))
    (hD : D.IsGraphArcsIn x r e₁ e₂ X₁ Y₁) (hD' : D'.IsGraphArcsIn x r e₂ e₁ Y₁ X₁) :
    D.IsSaddleIn D' x r := by
  have h1 : e₁ 0 ^ 2 + e₁ 1 ^ 2 = 1 := by
    have := real_inner_self_eq_norm_sq e₁
    rw [he₁, inner_eq_coord] at this
    linarith
  have he₂0 : e₂ 0 = -e₁ 1 := by rw [he₂]; rfl
  have he₂1 : e₂ 1 = e₁ 0 := by rw [he₂]; rfl
  have hn₂ : ‖e₂‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq, inner_eq_coord,
      he₂0, he₂1]
    linarith
  have he : ⟪e₁, e₂⟫ = 0 := by
    rw [inner_eq_coord, he₂0, he₂1]
    ring
  have hA := hD.hasArcsIn he₁ hn₂ he hX hY hr0 hr
  have hA' := (hD'.hasArcsIn hn₂ he₁ (by rw [real_inner_comm, he]) hY hX hr0
    (by rw [add_comm, hr])).swap
  obtain ⟨β, hβc, hβs, -, -⟩ := exists_cos_sin_eq_mem_Ioc h1
  obtain ⟨φ, hφc, hφs, hφ1, hφ2⟩ := exists_cos_sin_eq_mem_Ioc (a := X₁ / r) (b := Y₁ / r) (by
    rw [div_pow, div_pow, ← add_div, hr, div_self (pow_ne_zero 2 hr0.ne')])
  have hφ0 : 0 < φ := by
    by_contra hle
    have := Real.sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.1 hle) hφ1.le
    rw [hφs] at this
    exact absurd (div_pos hY hr0) (not_lt.2 this)
  have hφ3 : φ < Real.pi / 2 := by
    by_contra hle
    have := Real.cos_nonpos_of_pi_div_two_le_of_le (not_lt.1 hle) (by linarith [Real.pi_pos])
    rw [hφc] at this
    exact absurd (div_pos hX hr0) (not_lt.2 this)
  have hXr : X₁ = r * Real.cos φ := by rw [hφc, mul_div_cancel₀ _ hr0.ne']
  have hYr : Y₁ = r * Real.sin φ := by rw [hφs, mul_div_cancel₀ _ hr0.ne']
  refine ⟨hr0, hoff, hoff', ![x + X₁ • e₁ - Y₁ • e₂, x + X₁ • e₁ + Y₁ • e₂,
    x - X₁ • e₁ + Y₁ • e₂, x - X₁ • e₁ - Y₁ • e₂],
    ⟨![β - φ, β + φ, β + Real.pi - φ, β + Real.pi + φ], ?_, ?_, ?_⟩, hA, ?_,
    hD.hasRightBridgeIn he₁ he₂ hn₂ he hX hY hr0 hr⟩
  · refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    fin_cases i
    · show β - φ < β + φ
      linarith
    · show β + φ < β + Real.pi - φ
      linarith
    · show β + Real.pi - φ < β + Real.pi + φ
      linarith
  · show β + Real.pi + φ < β - φ + 2 * Real.pi
    linarith
  · intro k
    fin_cases k
    · show x + X₁ • e₁ - Y₁ • e₂ = x + !₂[r * Real.cos (β - φ), r * Real.sin (β - φ)]
      ext j
      fin_cases j
      · simp [he₂0, Real.cos_sub, hXr, hYr, ← hβc, ← hβs]
        ring
      · simp [he₂1, Real.sin_sub, hXr, hYr, ← hβc, ← hβs]
        ring
    · show x + X₁ • e₁ + Y₁ • e₂ = x + !₂[r * Real.cos (β + φ), r * Real.sin (β + φ)]
      ext j
      fin_cases j
      · simp [he₂0, Real.cos_add, hXr, hYr, ← hβc, ← hβs]
        ring
      · simp [he₂1, Real.sin_add, hXr, hYr, ← hβc, ← hβs]
        ring
    · show x - X₁ • e₁ + Y₁ • e₂ =
        x + !₂[r * Real.cos (β + Real.pi - φ), r * Real.sin (β + Real.pi - φ)]
      ext j
      fin_cases j
      · simp [he₂0, Real.cos_sub, Real.cos_add_pi, Real.sin_add_pi, hXr, hYr, ← hβc, ← hβs]
        ring
      · simp [he₂1, Real.sin_sub, Real.cos_add_pi, Real.sin_add_pi, hXr, hYr, ← hβc, ← hβs]
        ring
    · show x - X₁ • e₁ - Y₁ • e₂ =
        x + !₂[r * Real.cos (β + Real.pi + φ), r * Real.sin (β + Real.pi + φ)]
      ext j
      fin_cases j
      · simp [he₂0, Real.cos_add, Real.sin_add_pi, hXr, hYr, ← hβc, ← hβs]
        ring
      · simp [he₂1, Real.sin_add, Real.cos_add_pi, hXr, hYr, ← hβc, ← hβs]
        ring
  · have e1 : x - Y₁ • e₂ + X₁ • e₁ = x + X₁ • e₁ - Y₁ • e₂ := by abel
    have e2 : x + Y₁ • e₂ - X₁ • e₁ = x - X₁ • e₁ + Y₁ • e₂ := by abel
    have e3 : x + Y₁ • e₂ + X₁ • e₁ = x + X₁ • e₁ + Y₁ • e₂ := by abel
    have e4 : x - Y₁ • e₂ - X₁ • e₁ = x - X₁ • e₁ - Y₁ • e₂ := by abel
    rw [e1, e2, e3, e4] at hA'
    exact hA'

end PlaneDiagram

end Diagram

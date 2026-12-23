/-
Tests of links in the boundary and of distances to them.
-/
import Canon.Gauge.NahmPole.Knot.Condition
import Canon.Gauge.NahmPole.Knot.Model.Sanity
import Canon.Gauge.NahmPole.Sanity
import Canon.Lemmas.StatementNotions.NahmPole.KnotPoleEmpty
import Canon.Lemmas.StatementNotions.NahmPole.KnotPoleExamples
import Canon.Lemmas.StatementNotions.NahmPole.KnotPoleWitnesses
import Canon.Lemmas.StatementNotions.NahmPole.RotationKnot
import Canon.Lemmas.StatementNotions.NahmPole.KnotCircles
import Canon.Lemmas.FurtherTheory.NahmPole.CentralKnot
import Canon.Lemmas.FurtherTheory.NahmPole.KnotCorner
import Canon.Lemmas.FurtherTheory.NahmPole.KnotDistance
import Canon.Lemmas.FurtherTheory.NahmPole.KnotLines
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Tests for links in the boundary, distances to them and the knot pole

On the half space the circle `(x⁰)² + (x¹)² = r²`, `x² = y = 0` is a knot, two concentric circles
are a link of two components, and no circles are a link.  The straight line `K = ℝ` is a knot
too, and parallel lines are a link; on a compact manifold the components are compact.  A point, an
open half line, two crossing lines, a line with a corner and the empty set are no knots, and a
circle taken twice is no link.  The distance to the circle is a distance; its square, which vanishes
to second order, is none, and the distance to one of two lines is none to both.  Distances are
comparable near every point, keep their bounds in every straightening chart, may be rescaled and
exist on compact manifolds.

Along the empty link the modified condition is the Nahm pole condition, so the pole of the
principal triple of `SU(2)` has it and the zero fields do not.  Along the axis the pole has it with
the label zero, and for `SO(3)` the model of charge one with the label `t₀`.  The Nahm pole has it
not with that label, nor has the model with the tangential components of its one-form permuted, so
that the knot does not run along the first of them; nor has the model without a link.  The knot is
oriented: no fields have the condition with a direction that vanishes, or that turns round at the
origin, and only the positive ray of the direction counts.  In `U(2)` the model of the label `i`,
which is not its own dual, is a knot pole along the axis, and not along the axis run backwards.
-/

noncomputable section

namespace KapustinWitten.KnotConditionSanity

universe w

open Set Filter HalfSpace KnotCircles
open scoped Manifold ContDiff Topology Matrix Matrix.Norms.Frobenius Bundle

set_option maxSynthPendingDepth 3

variable {r : ℝ}

/-- **Example: a circle in the boundary plane is a knot.** -/
theorem isBoundaryLink_circle (hr : 0 < r) : IsBoundaryLink ![circle r] := by
  refine ⟨fun i j h => absurd (Subsingleton.elim i j) h, fun j => ?_⟩
  rw [Subsingleton.elim j 0]
  refine ⟨KnotLines.isClosed_circle r, (isCompact_circle hr).2, circle_subset_boundary r,
    fun q hq => ?_⟩
  obtain ⟨σ, s, hs, hsrc⟩ := exists_circleChart hr hq
  exact ⟨_, circleChart_mem_maximalAtlas σ s hr, hsrc, isStraightAlong_circleChart σ s hr hs⟩

/-- **Example: two concentric circles are a link of two components.** -/
theorem isBoundaryLink_two_circles : IsBoundaryLink ![circle 1, circle 2] := by
  have hd : Disjoint (circle 1) (circle 2) :=
    disjoint_left.2 fun q h1 h2 => by have := h1.1.symm.trans h2.1; norm_num at this
  refine ⟨fun i j h => ?_, fun j => ?_⟩
  · fin_cases i <;> fin_cases j
    · exact absurd rfl h
    · exact hd
    · exact hd.symm
    · exact absurd rfl h
  · fin_cases j
    · exact (isBoundaryLink_circle one_pos).2 0
    · exact (isBoundaryLink_circle two_pos).2 0

/-- Example: no circles are a link, the one of the boundary condition without knots. -/
theorem isBoundaryLink_empty : IsBoundaryLink (![] : Fin 0 → Set Half) :=
  ⟨fun i => i.elim0, fun j => j.elim0⟩

/-- Non-example: a point is no knot, since near it a knot is a whole axis. -/
theorem not_isBoundaryLink_point : ¬ IsBoundaryLink ![({marked} : Set Half)] := by
  intro h
  obtain ⟨φ, hφ, hx, hK⟩ := (h.2 0).2.2.2 marked rfl
  have hw := (hK marked hx).1 rfl
  have hd := coords_mem_domain hx
  obtain ⟨U, hU, hDU⟩ := exists_isOpen_domain_eq φ
  rw [hDU] at hd
  set w := coords φ marked with hwdef
  have hc : Continuous fun t : ℝ => w + t • (Pi.single 0 1 : Coord) := by fun_prop
  obtain ⟨δ, hδ, hb⟩ :=
    Metric.isOpen_iff.1 (hU.preimage hc) 0 (by simpa using hd.1)
  have hmem : w + (δ / 2) • (Pi.single 0 1 : Coord) ∈ domain φ := by
    rw [hDU]
    refine ⟨hb ?_, by simpa using hd.2⟩
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hδ)]
    linarith
  have hmk : param φ (w + (δ / 2) • (Pi.single 0 1 : Coord)) = marked :=
    (hK _ (param_mem_source hmem)).2 (by simpa [coords_param hmem] using hw)
  have h0 := coords_param hmem
  rw [hmk] at h0
  have := congrFun h0 0
  simp at this
  linarith

/-- Non-example: a circle taken twice is no link. -/
theorem not_isBoundaryLink_twice : ¬ IsBoundaryLink ![circle 1, circle 1] := fun h =>
  Set.disjoint_left.1 (h.1 (show (0 : Fin 2) ≠ 1 by decide)) marked_mem marked_mem

open KnotLines

/-- **Example: the straight line of the model case is a knot.** -/
theorem isBoundaryLink_axis : IsBoundaryLink ![axis] :=
  ⟨fun i j h => absurd (Subsingleton.elim i j) h, fun j => by
    rw [Subsingleton.elim j 0]
    exact ⟨line_zero ▸ isClosed_line 0, line_zero ▸ isConnected_line 0,
      line_zero ▸ line_subset_boundary 0, fun q _ =>
        ⟨chart, chart_mem_maximalAtlas, mem_source_chart q, isStraightAlong_axis⟩⟩⟩

/-- **Example: two parallel lines are a link of two components.** -/
theorem isBoundaryLink_two_lines : IsBoundaryLink ![line 0, line 1] := by
  have key : ∀ a, IsClosed (line a) ∧ IsConnected (line a) ∧ line a ⊆ (𝓡∂ 4).boundary Half ∧
      ∀ x ∈ line a, ∃ φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ Half,
        x ∈ φ.source ∧ IsStraightAlong φ (line a) := fun a =>
    ⟨isClosed_line a, isConnected_line a, line_subset_boundary a, fun q hq =>
      ⟨_, lineChart_mem_maximalAtlas a, (source_lineChart a).symm ▸ mem_strip_of_mem_line hq,
        isStraightAlong_lineChart a⟩⟩
  have hd : Disjoint (line 0) (line 1) :=
    disjoint_left.2 fun q h0 h1 => zero_ne_one (h0.2.1.symm.trans h1.2.1)
  refine ⟨fun i j h => ?_, fun j => ?_⟩
  · fin_cases i <;> fin_cases j
    exacts [absurd rfl h, hd, hd.symm, absurd rfl h]
  · fin_cases j
    exacts [key 0, key 1]

/-- Non-example: an open half of the axis is straight and connected but no knot, as it is not
closed. -/
theorem not_isBoundaryLink_ray : ¬ IsBoundaryLink ![ray] := fun h => not_isClosed_ray (h.2 0).1

/-- Non-example: two crossing lines are no knot, as a knot is embedded. -/
theorem not_isBoundaryLink_cross : ¬ IsBoundaryLink ![axis ∪ crossLine] := fun h => by
  obtain ⟨φ, hφ, hx, hS⟩ := (h.2 0).2.2.2 (point 0 0) (.inl (point_mem_line 0 0))
  exact not_isStraightAlong_cross hφ hx hS

/-- Non-example: a line with a corner is no knot, as a knot is smooth, although a homeomorphism of
the half space makes it the axis. -/
theorem not_isBoundaryLink_corner : ¬ IsBoundaryLink ![KnotCorner.corner] := fun h => by
  obtain ⟨φ, hφ, hx, hS⟩ := (h.2 0).2.2.2 _ (KnotCorner.cornerPoint_mem 0)
  exact KnotCorner.not_isStraightAlong_corner hφ hx hS

/-- Non-example: the empty set is no component of a link. -/
theorem not_isBoundaryLink_emptyComponent : ¬ IsBoundaryLink ![(∅ : Set Half)] := fun h =>
  (h.2 0).2.1.nonempty.ne_empty rfl

/-- **On a compact manifold the components are compact**, so that they are circles. -/
theorem isBoundaryLink_iff_isCompact {W : Type*} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W] [CompactSpace W] [T2Space W]
    {k : ℕ} (K : Fin k → Set W) :
    IsBoundaryLink K ↔ Pairwise (fun i j => Disjoint (K i) (K j)) ∧
      ∀ j, IsCompact (K j) ∧ IsConnected (K j) ∧ K j ⊆ (𝓡∂ 4).boundary W ∧
        ∀ x ∈ K j, ∃ φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W,
          x ∈ φ.source ∧ IsStraightAlong φ (K j) :=
  ⟨fun h => ⟨h.1, fun j => ⟨(h.2 j).1.isCompact, (h.2 j).2⟩⟩,
    fun h => ⟨h.1, fun j => ⟨(h.2 j).1.isClosed, (h.2 j).2⟩⟩⟩

/-- Non-example: two circles are no single component, as a component is connected. -/
theorem not_isBoundaryLink_union : ¬ IsBoundaryLink ![circle 1 ∪ circle 2] := by
  intro h
  have hc := ((h.2 0).2.1.isPreconnected.image _
    ((((continuous_apply 0).comp continuous_co).pow 2).add
      (((continuous_apply 1).comp continuous_co).pow 2)).continuousOn).ordConnected
  have h4 : pt ![2, 0, 0, 0] ∈ circle 2 := by
    simp [circle, co_pt (z := ![2, 0, 0, 0]) (by simp)]
  obtain ⟨q, hq, h'⟩ := hc.out ⟨_, Or.inl marked_mem, marked_mem.1⟩ ⟨_, Or.inr h4, h4.1⟩
    (show (2 : ℝ) ∈ Icc ((1 : ℝ) ^ 2) (2 ^ 2) from ⟨by norm_num, by norm_num⟩)
  simp only [Pi.pow_apply, Pi.add_apply, Function.comp_apply] at h'
  rcases hq with hq | hq <;> rw [hq.1] at h' <;> norm_num at h'

/-! ### Distances -/

/-- The distance to the axis sees both transverse coordinates and the height, by their squares. -/
theorem axisDist_values :
    axisDist ![5, -2, 0, 0] = 2 ∧ axisDist ![5, 0, -3, 0] = 3 ∧ axisDist ![5, 0, 0, 1] = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [axisDist]

/-- **Example: the distance to a circle is a distance to it.** -/
theorem isKnotDistance_circleDist : IsKnotDistance ![circle 1] circleDist := by
  have hU : ⋃ j, (![circle 1] : Fin 1 → Set Half) j = circle 1 := by
    ext q; simp
  refine ⟨?_, fun q => Real.sqrt_nonneg _, fun q => ?_, fun q hq => ?_⟩
  · exact (by unfold radial; fun_prop : Continuous radial).comp continuous_co
  · rw [hU, circleDist, radial, Real.sqrt_eq_zero (by positivity)]
    simp only [circle, mem_ofPred_eq, one_pow]
    rw [add_eq_zero_iff_of_nonneg (by positivity) (sq_nonneg _),
      add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _), pow_eq_zero_iff two_ne_zero,
      sub_eq_zero, Real.sqrt_eq_one, pow_eq_zero_iff two_ne_zero, pow_eq_zero_iff two_ne_zero,
      and_assoc]
  · rw [hU] at hq ⊢
    obtain ⟨σ, s, hs, hsrc⟩ := exists_circleChart one_pos hq
    refine ⟨_, circleChart_mem_maximalAtlas σ s one_pos, 1 / 8, 1, hsrc,
      isStraightAlong_circleChart σ s one_pos hs, by norm_num, fun w hw => ?_⟩
    obtain ⟨h1, h2, -⟩ := circleDist_bounds σ s hs hw
    exact ⟨h1, h2.trans (one_mul _).ge⟩

/-- Property: near each of its points, in every chart straightening a link, a function that is
Lipschitz in coordinates and zero on the link is at most a multiple of the distance to the axis. -/
theorem exists_le_axisDist {φ : OpenPartialHomeomorph Half (EuclideanHalfSpace 4)} {K : Set Half}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ Half) (hK : IsStraightAlong φ K) {x : Half}
    (hx : x ∈ φ.source) (hxK : x ∈ K) {f : Coord → ℝ} {L : NNReal} (hf : LipschitzWith L f)
    (h0 : ∀ q ∈ K, f (co q) = 0) :
    ∃ M : ℝ, ∃ N ∈ 𝓝[domain φ] (coords φ x),
      ∀ w ∈ N, |f (co (param φ w))| ≤ M * axisDist w := by
  set w₀ := coords φ x with hw₀
  have hw : w₀ ∈ domain φ := coords_mem_domain hx
  obtain ⟨U, hU, hDU⟩ := exists_isOpen_domain_eq φ
  have hwU : w₀ ∈ U := (hDU ▸ hw : w₀ ∈ U ∩ _).1
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 hU w₀ hwU
  have hsub : Metric.ball w₀ δ ∩ {z : Coord | 0 ≤ z 3} ⊆ domain φ := by
    rw [hDU]; exact inter_subset_inter_left _ hb
  have hconv : Convex ℝ (Metric.ball w₀ δ ∩ {z : Coord | 0 ≤ z 3}) :=
    (convex_ball w₀ δ).inter (convex_halfSpace_ge (LinearMap.proj (3 : Fin 4)).isLinear 0)
  have hF : ContDiffWithinAt ℝ 1 (co ∘ param φ) (Metric.ball w₀ δ ∩ {z : Coord | 0 ≤ z 3}) w₀ :=
    (((contDiffOn_coords_param hφ chart_mem_maximalAtlas) w₀
      ⟨hw, mem_source_chart (param φ w₀)⟩).mono fun z hz =>
        ⟨hsub hz, mem_source_chart (param φ z)⟩).of_le (by simp)
  obtain ⟨Kl, t, ht, hLip⟩ := hF.exists_lipschitzOnWith hconv
  obtain ⟨ε, hε, hεt⟩ := Metric.mem_nhdsWithin_iff.1 ht
  refine ⟨L * Kl, Metric.ball w₀ (min ε δ) ∩ domain φ,
    inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds _ (lt_min hε hδ))) self_mem_nhdsWithin,
    fun w hw' => ?_⟩
  obtain ⟨hw1, hwd⟩ := hw'
  rw [Metric.mem_ball, lt_min_iff] at hw1
  obtain ⟨ha, ha2, ha3⟩ := (hK x hx).1 hxK
  set v : Coord := ![w 0, 0, 0, 0] with hv
  have hvd : dist v w₀ ≤ dist w w₀ := by
    refine (dist_pi_le_iff dist_nonneg).2 fun μ => ?_
    fin_cases μ
    · simpa [hv] using dist_le_pi_dist w w₀ 0
    · simp [hv, hw₀, ha]
    · simp [hv, hw₀, ha2]
    · simp [hv, hw₀, ha3]
  have hmem : ∀ z : Coord, dist z w₀ < ε → dist z w₀ < δ → 0 ≤ z 3 → z ∈ t :=
    fun z h1 h2 h3 => hεt ⟨h1, h2, h3⟩
  have hvD : v ∈ domain φ := hsub ⟨lt_of_le_of_lt hvd hw1.2, by simp [hv]⟩
  have hvK : f (co (param φ v)) = 0 :=
    h0 _ ((hK _ (param_mem_source hvD)).2 (by rw [coords_param hvD]; simp [hv]))
  have h1 : dist (co (param φ w)) (co (param φ v)) ≤ Kl * dist w v :=
    hLip.dist_le_mul w (hmem w hw1.1 hw1.2 (nonneg_of_mem_domain hwd)) v
      (hmem v (hvd.trans_lt hw1.1) (hvd.trans_lt hw1.2) (by simp [hv]))
  have h2 : dist w v ≤ axisDist w := by
    refine (dist_pi_le_iff (Real.sqrt_nonneg _)).2 fun μ => ?_
    fin_cases μ
    · simp [hv]
    all_goals
      simp only [hv, Real.dist_eq]
      simp
      exact Real.abs_le_sqrt (by nlinarith [sq_nonneg (w 1), sq_nonneg (w 2), sq_nonneg (w 3)])
  have h3 := hf.dist_le_mul (co (param φ w)) (co (param φ v))
  rw [Real.dist_eq, hvK, sub_zero] at h3
  calc |f (co (param φ w))| ≤ L * dist (co (param φ w)) (co (param φ v)) := h3
    _ ≤ L * (Kl * axisDist w) := by gcongr; exact h1.trans (by gcongr)
    _ = L * Kl * axisDist w := by ring

theorem lipschitzWith_radial : LipschitzWith 6 radial := by
  refine LipschitzWith.of_le_add_mul _ fun z z' => ?_
  have hd := dist_nonneg (x := z) (y := z')
  have hμ : ∀ μ, |z μ - z' μ| ≤ dist z z' := fun μ => by
    rw [← Real.dist_eq]; exact dist_le_pi_dist z z' μ
  set d := dist z z'
  have hn : ∀ u : Coord, Real.sqrt (u 0 ^ 2 + u 1 ^ 2) = ‖(⟨u 0, u 1⟩ : ℂ)‖ := fun u => by
    simp [Complex.norm_def, Complex.normSq_mk, sq]
  have ht : |Real.sqrt (z 0 ^ 2 + z 1 ^ 2) - Real.sqrt (z' 0 ^ 2 + z' 1 ^ 2)| ≤ 2 * d := by
    rw [hn, hn]
    refine (abs_norm_sub_norm_le _ _).trans ((Complex.norm_le_abs_re_add_abs_im _).trans ?_)
    simp only [Complex.sub_re, Complex.sub_im]
    linarith [hμ 0, hμ 1]
  set A := Real.sqrt (z 0 ^ 2 + z 1 ^ 2) - 1 with hA
  set A' := Real.sqrt (z' 0 ^ 2 + z' 1 ^ 2) - 1 with hA'
  have hE : ∀ a b c : ℝ, Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) = ‖!₂[a, b, c]‖ := fun a b c => by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  have hsub : !₂[A, z 2, z 3] - !₂[A', z' 2, z' 3] = !₂[A - A', z 2 - z' 2, z 3 - z' 3] := by
    ext i; fin_cases i <;> simp
  have h1 : Real.sqrt (A ^ 2 + z 2 ^ 2 + z 3 ^ 2) ≤ Real.sqrt (A' ^ 2 + z' 2 ^ 2 + z' 3 ^ 2) +
      Real.sqrt ((A - A') ^ 2 + (z 2 - z' 2) ^ 2 + (z 3 - z' 3) ^ 2) := by
    rw [hE, hE, hE, ← hsub]
    linarith [norm_sub_norm_le (!₂[A, z 2, z 3]) (!₂[A', z' 2, z' 3])]
  have h2 : Real.sqrt ((A - A') ^ 2 + (z 2 - z' 2) ^ 2 + (z 3 - z' 3) ^ 2) ≤ 6 * d := by
    refine (Real.sqrt_le_left (by positivity)).2 ?_
    have hb : ∀ x c : ℝ, |x| ≤ c → x ^ 2 ≤ c ^ 2 := fun x c h =>
      sq_le_sq' (abs_le.1 h).1 (abs_le.1 h).2
    have := hb (A - A') (2 * d) (by rw [hA, hA']; simpa using ht)
    nlinarith [hb _ _ (hμ 2), hb _ _ (hμ 3)]
  simp only [radial, NNReal.coe_ofNat]
  linarith

/-- Non-example: the square of the distance has the right zero set but is no distance. -/
theorem not_isKnotDistance_sq : ¬ IsKnotDistance ![circle 1] fun q => circleDist q ^ 2 := by
  rintro ⟨-, -, -, h⟩
  have hU : ⋃ j, (![circle 1] : Fin 1 → Set Half) j = circle 1 := by
    ext q; simp
  obtain ⟨φ, hφ, c, C, hx, hK, hc, hbd⟩ := h marked (by rw [hU]; exact marked_mem)
  rw [hU] at hK
  obtain ⟨M, N, hN, hM⟩ := exists_le_axisDist hφ hK hx marked_mem lipschitzWith_radial
    (fun q hq => by simp [radial, hq.1, hq.2.1, hq.2.2])
  set q : ℝ → Half := fun u => pt ![1, 0, 0, u] with hq
  have hco : ∀ u, 0 ≤ u → co (q u) = ![1, 0, 0, u] := fun u hu =>
    co_pt (z := ![1, 0, 0, u]) (by simpa using hu)
  have hq0 : Tendsto q (𝓝[>] 0) (𝓝 marked) := by
    have hcont : ContinuousWithinAt q (Ici 0) 0 :=
      ((contMDiffOn_param chart_mem_maximalAtlas).continuousOn _
        (mem_domain_chart.2 (by simp))).comp
        (continuous_pi fun μ => by fin_cases μ <;> simp <;> fun_prop).continuousWithinAt
        fun u hu => mem_domain_chart.2 (by simpa using hu)
    exact hcont.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  have hs : ∀ᶠ u in 𝓝[>] (0 : ℝ), q u ∈ φ.source := hq0.eventually (φ.open_source.mem_nhds hx)
  have hT : Tendsto (fun u => coords φ (q u)) (𝓝[>] 0) (𝓝[domain φ] (coords φ marked)) :=
    tendsto_nhdsWithin_iff.2 ⟨((contMDiffOn_coords hφ).continuousOn.continuousAt
      (φ.open_source.mem_nhds hx)).tendsto.comp hq0, hs.mono fun u hu => coords_mem_domain hu⟩
  have hsmall : ∀ᶠ u in 𝓝[>] (0 : ℝ), u * M < c :=
    nhdsWithin_le_nhds ((continuous_id.mul continuous_const).tendsto' 0 0 (by simp)
      |>.eventually (gt_mem_nhds hc))
  obtain ⟨u, hu, hu', hus, hu2⟩ :=
    ((hT.eventually hN).and (hs.and (hsmall.and self_mem_nhdsWithin))).exists
  have hu3 : (0 : ℝ) < u := hu2
  have hr : circleDist (q u) = u := by
    simp [circleDist, radial, hco u hu3.le, Real.sqrt_sq hu3.le]
  have h1 := (hbd _ (coords_mem_domain hu')).1
  have h2 := hM _ hu
  rw [param_coords hu'] at h1 h2
  simp only at h1
  rw [hr] at h1
  rw [show radial (co (q u)) = u from hr, abs_of_pos hu3] at h2
  have h3 : 0 ≤ axisDist (coords φ (q u)) := Real.sqrt_nonneg _
  rcases h3.eq_or_lt with h4 | h4
  · rw [← h4] at h2
    linarith
  · nlinarith [mul_le_mul_of_nonneg_left h2 hu3.le, mul_lt_mul_of_pos_right hus h4]

/-- **Example: the nearer of the distances to two lines is a distance to their link.** -/
theorem isKnotDistance_two_lines :
    IsKnotDistance ![line 0, line 1] fun q => min (lineDist 0 q) (lineDist 1 q) := by
  have hU : ⋃ j, (![line 0, line 1] : Fin 2 → Set Half) j = line 0 ∪ line 1 := by
    ext q; simp [Fin.exists_fin_two]
  have hn : ∀ a q, 0 ≤ lineDist a q := fun a q => Real.sqrt_nonneg _
  refine ⟨(continuous_lineDist 0).min (continuous_lineDist 1), fun q => le_min (hn 0 q) (hn 1 q),
    fun q => ?_, fun q hq => ?_⟩
  · rw [hU, mem_union, ← lineDist_eq_zero_iff, ← lineDist_eq_zero_iff]
    constructor
    · intro h
      rcases min_choice (lineDist 0 q) (lineDist 1 q) with e | e
      exacts [.inl (e ▸ h), .inr (e ▸ h)]
    · rintro (h | h) <;> simp [h, hn]
  · rw [hU] at hq ⊢
    have key : ∀ a b, |b - a| = 1 → q ∈ line a → line 0 ∪ line 1 = line a ∪ line b →
        (∀ p ∈ strip a, min (lineDist 0 p) (lineDist 1 p) = lineDist a p) →
        ∃ φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ Half, ∃ c C : ℝ,
          q ∈ φ.source ∧ IsStraightAlong φ (line 0 ∪ line 1) ∧ 0 < c ∧ ∀ z ∈ domain φ,
            c * axisDist z ≤ min (lineDist 0 (param φ z)) (lineDist 1 (param φ z)) ∧
              min (lineDist 0 (param φ z)) (lineDist 1 (param φ z)) ≤ C * axisDist z := by
      intro a b hab hqa hun hmin
      refine ⟨lineChart a, lineChart_mem_maximalAtlas a, 1, 1,
        (source_lineChart a).symm ▸ mem_strip_of_mem_line hqa, fun p hp => ?_, one_pos,
        fun z hz => ?_⟩
      · rw [hun, ← isStraightAlong_lineChart a p hp]
        rw [source_lineChart] at hp
        exact or_iff_left (disjoint_left.1
          (disjoint_strip_line (by rw [hab]; norm_num)) hp)
      · have hp := param_mem_source hz
        rw [source_lineChart] at hp
        have hz' := coords_lineChart a (param (lineChart a) z)
        rw [coords_param hz] at hz'
        have he : lineDist a (param (lineChart a) z) = axisDist z := by
          conv_rhs => rw [hz']
          simp [lineDist, axisDist, shift]
        rw [hmin _ hp, he, one_mul]
        exact ⟨le_rfl, le_rfl⟩
    rcases hq with hq | hq
    · exact key 0 1 (by norm_num) hq rfl fun p hp => min_eq_left (lineDist_le (by norm_num) hp)
    · exact key 1 0 (by norm_num) hq (union_comm _ _) fun p hp =>
        min_eq_right (lineDist_le (by norm_num) hp)

/-- Non-example: the distance to one of two lines is no distance to their link. -/
theorem not_isKnotDistance_oneLine : ¬ IsKnotDistance ![line 0, line 1] (lineDist 0) := fun h => by
  have h' := (h.2.2.1 (point 1 0)).2 (mem_iUnion.2 ⟨1, point_mem_line 1 0⟩)
  exact zero_ne_one (((lineDist_eq_zero_iff 0 _).1 h').2.1.symm.trans (point_mem_line 1 0).2.1)

/-- **Property: a positive multiple of a distance is a distance, and so is a product with a
positive continuous function.** -/
theorem isKnotDistance_rescale {W : Type*} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace 4) W] {k : ℕ} {K : Fin k → Set W} {ρ : W → ℝ}
    (h : IsKnotDistance K ρ) {a : ℝ} (ha : 0 < a) {u : W → ℝ} (hu : Continuous u)
    (hpos : ∀ x, 0 < u x) :
    (IsKnotDistance K fun x => a * ρ x) ∧ IsKnotDistance K fun x => u x * ρ x :=
  ⟨h.const_mul ha, h.mul_pos hu hpos⟩

/-- **Property: two distances to a link are comparable near every point**, so the weighted spaces
do not depend on the choice. -/
theorem isKnotDistance_comparable {W : Type*} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace 4) W] {k : ℕ} {K : Fin k → Set W} {ρ ρ' : W → ℝ}
    (h : IsKnotDistance K ρ) (h' : IsKnotDistance K ρ') (x : W) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ y in 𝓝 x, ρ y ≤ L * ρ' y ∧ ρ' y ≤ L * ρ y :=
  h.eventually_comparable h' x

/-- **Property: the chart is no choice**: the bounds hold in every chart straightening the link. -/
theorem isKnotDistance_every_chart {W : Type*} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace 4) W] {k : ℕ} {K : Fin k → Set W} {ρ : W → ℝ}
    (h : IsKnotDistance K ρ) {ψ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)}
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) (hS : IsStraightAlong ψ (⋃ j, K j)) {x : W}
    (hx : x ∈ ⋃ j, K j) (hxψ : x ∈ ψ.source) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ᶠ y in 𝓝 x, c * axisDist (coords ψ y) ≤ ρ y ∧ ρ y ≤ C * axisDist (coords ψ y) :=
  h.eventually_bounds hψ hS hx hxψ

/-- **Property: straightening is forced**: a chart with the two bounds straightens the whole link,
so it cannot straighten one component and meet another. -/
theorem isKnotDistance_straightens {W : Type*} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace 4) W] {k : ℕ} {K : Fin k → Set W} {ρ : W → ℝ}
    (h : IsKnotDistance K ρ) {φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)} {c C : ℝ}
    (hc : 0 < c)
    (hb : ∀ z ∈ domain φ, c * axisDist z ≤ ρ (param φ z) ∧ ρ (param φ z) ≤ C * axisDist z) :
    IsStraightAlong φ (⋃ j, K j) :=
  IsKnotDistance.isStraightAlong_of_bounds h.2.2.1 hc hb

/-- **Property: every link in a compact manifold has a distance.** -/
theorem exists_isKnotDistance_of_link {W : Type*} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W] [CompactSpace W] [T2Space W]
    {k : ℕ} {K : Fin k → Set W} (hK : IsBoundaryLink K) : ∃ ρ : W → ℝ, IsKnotDistance K ρ :=
  exists_isKnotDistance hK

/-- Property: without a link a positive constant is a distance, and zero is none. -/
theorem isKnotDistance_empty_iff :
    IsKnotDistance (![] : Fin 0 → Set Half) (fun _ => 1) ∧
      ¬ IsKnotDistance (![] : Fin 0 → Set Half) fun _ => 0 := by
  refine ⟨⟨continuous_const, fun _ => zero_le_one, fun x => ?_, fun x hx => ?_⟩, fun h => ?_⟩
  · simp
  · simp at hx
  · simpa using (h.2.2.1 marked).1 rfl

/-! ### The empty link -/

section EmptyLink

open scoped Matrix.Norms.Frobenius
open Gauge.PrincipalTripleSanity (standardTriple)

/-- **Without knots this is the Nahm pole condition.** -/
theorem isKnotPole_empty_iff {n : Type*} [Fintype n] [DecidableEq n]
    {G : Submonoid (Matrix n n ℂ)} (hG : Gauge.IsCompactSimpleUnitaryGroup G)
    {t : Fin 3 → Matrix n n ℂ} (ht : Gauge.IsPrincipalTriple G t)
    {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
    [IsManifold (𝓡∂ 4) ∞ W] {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G}
    (g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x))
    (o : Manifold.Orientation (𝓡∂ 4) W) (K : Fin 0 → Set W)
    (d : Fin 0 → (x : W) → TangentSpace (𝓡∂ 4) x) (H : Fin 0 → Matrix n n ℂ)
    (F : Fields P) : IsKnotPole g o t K d H F ↔ IsNahmPole g o t F :=
  KnotPoleEmpty.isKnotPole_iff_isNahmPole hG ht g o K d H F

/-- Example: the Nahm pole of the principal triple of `SU(2)`, without knots. -/
theorem exists_isKnotPole_empty :
    ∃ F : Fields (bundle (Matrix.specialUnitaryGroup (Fin 2) ℂ)),
      IsKnotPole metric HalfSpace.orientation standardTriple (![] : Fin 0 → Set Half) (KnotLines.alongAxis 0)
        ![] F := by
  obtain ⟨ht, F, -, hF⟩ := NahmPoleSanity.exists_solution_with_nahmPole
  exact ⟨F, (isKnotPole_empty_iff
    Gauge.PrincipalTripleSanity.isCompactSimpleUnitaryGroup_specialUnitaryGroup_two ht _ _ _ _ _
    F).2 hF⟩

/-- Non-example: the zero fields have no pole, with or without knots. -/
theorem not_isKnotPole_zero_diagonal :
    ¬ IsKnotPole metric HalfSpace.orientation SU2Knot.diagonalTriple (![] : Fin 0 → Set Half)
        (KnotLines.alongAxis 0) ![]
      (fields (G := Matrix.specialUnitaryGroup (Fin 2) ℂ) (fun _ => 0) contDiffOn_const
        fun _ _ => Submodule.zero_mem _) := fun h => by
  refine NahmPoleSanity.not_isNahmPole_zeroFields (fun h0 => ?_) ((isKnotPole_empty_iff
    Gauge.PrincipalTripleSanity.isCompactSimpleUnitaryGroup_specialUnitaryGroup_two
    KnotPoleWitnesses.isPrincipalTriple_diagonalTriple _ _ _ _ _ _).1 h)
  simpa [SU2Knot.diagonalTriple, SU2Rep.su2Mat] using congrFun (congrFun (congrFun h0 1) 0) 1

end EmptyLink

/-! ### The knot pole -/

section Pole

open NahmPoleSanity KnotModelOne Module
open KnotPoleWitnesses (isPrincipalTriple_diagonalTriple)
open RotationKnot (rotationGroup rotationTriple rotationTriple_mem_span isPrincipalTriple_rotationTriple)
open SU2Knot (diagonalTriple)

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Submonoid (Matrix n n ℂ)}
  {t : Fin 3 → Matrix n n ℂ}

/-- **With the trivial label the pole is a knot pole along a straight knot.** -/
theorem isKnotPole_axis_trivialLabel :
    IsKnotPole metric HalfSpace.orientation diagonalTriple ![axis]
      (KnotLines.alongAxis 1) ![0]
      (poleFields (G := Matrix.specialUnitaryGroup (Fin 2) ℂ) diagonalTriple
        SU2Knot.diagonalTriple_mem) := by
  refine ⟨⟨isPrincipalTriple_diagonalTriple,
      fun j => by fin_cases j; exact Sanity.isKnotLabel_zero⟩,
    1, one_pos, fun x _ _ => ⟨chart, PUnit.unit, fun _ => 1, mem_source_chart x, ?_⟩,
    fun j x _ => ⟨chart, PUnit.unit, fun _ => 1, 0, Sanity.poleHiggs diagonalTriple,
      mem_source_chart x, ?_, ?_, fun _ _ _ => rfl,
      fun z hz _ => ⟨1, one_pos, (KnotLines.alongAxis_eq_frame j
        (nonneg_of_mem_domain hz)).trans (one_smul ℝ _).symm⟩, ?_, ?_⟩⟩
  rotate_left
  · fin_cases j; exact isStraightAlong_axis
  · exact fun l hl => absurd (Subsingleton.elim l j) hl
  · fin_cases j
    exact Sanity.isModelKnotSolution_pole isPrincipalTriple_diagonalTriple
  all_goals
    refine ⟨⟨isOrientedChart_chart, isProductChart_chart, subset_univ _⟩,
      ⟨fun _ _ => contDiffOn_const, fun z hz => one_orthonormal hz⟩, 1, 1, 0,
      ⟨contDiffOn_const, contDiffOn_const,
        fun z _ => ⟨Submonoid.one_mem _, Submonoid.one_mem _, by simp, by simp⟩⟩,
      fun z _ hpos μ => ?_⟩
    set F := poleFields (G := Matrix.specialUnitaryGroup (Fin 2) ℂ) diagonalTriple
      SU2Knot.diagonalTriple_mem
    have hA : F.connectionIn chart PUnit.unit z = 0 := congrFun (connectionIn_poleFields _ _) z
    have hH : F.higgsIn chart PUnit.unit z μ =
        (z 3)⁻¹ • (Fin.snoc diagonalTriple 0 : Fin 4 → _) μ :=
      higgsIn_poleFields hpos _ μ
    rw [hA, hH]
    induction μ using Fin.lastCases with
    | last => simp [Sanity.poleHiggs, Fin.snoc]
    | cast b =>
      fin_cases b <;> simp [Sanity.poleHiggs, Fin.snoc, Fin.castPred, Fin.castLT, Matrix.one_apply]

/-- **The model of charge one is, for `SO(3)`, a knot pole along the axis with the label `t₀`.** -/
theorem isKnotPole_modelFields :
    IsKnotPole metric HalfSpace.orientation rotationTriple ![axis]
      (KnotLines.alongAxis 1) ![rotationTriple 0]
      (modelFields (G := rotationGroup)
        RotationKnot.span_lieAlgebra_subset
        rotationTriple_mem_span) := by
  refine ⟨⟨isPrincipalTriple_rotationTriple,
      fun j => by fin_cases j; simpa using RotationKnot.isKnotLabel_smul 1⟩,
    1, one_pos, fun x hx hK => ?_, fun j x _ => ⟨chart, PUnit.unit, fun _ => 1,
      connection rotationTriple, higgs rotationTriple, mem_source_chart x, ?_, ?_,
      fun _ _ _ => rfl, fun z hz _ => ⟨1, one_pos, (KnotLines.alongAxis_eq_frame j
        (nonneg_of_mem_domain hz)).trans (one_smul ℝ _).symm⟩, ?_, ?_⟩⟩
  rotate_left
  · fin_cases j; exact isStraightAlong_axis
  · exact fun l hl => absurd (Subsingleton.elim l j) hl
  · fin_cases j
    exact RotationKnot.isModelKnotSolution_connection
  · refine ⟨⟨isOrientedChart_chart, isProductChart_chart, subset_univ _⟩,
      ⟨fun _ _ => contDiffOn_const, fun z hz => one_orthonormal hz⟩, 1, 1, 0,
      ⟨contDiffOn_const, contDiffOn_const,
        fun z _ => ⟨Submonoid.one_mem _, Submonoid.one_mem _, by simp, by simp⟩⟩,
      fun z _ hpos μ => ?_⟩
    set F := modelFields (G := rotationGroup)
      RotationKnot.span_lieAlgebra_subset
      rotationTriple_mem_span
    have hA : F.connectionIn chart PUnit.unit z = connection rotationTriple z :=
      (components_modelFields hpos _).1
    have hH : F.higgsIn chart PUnit.unit z = higgs rotationTriple z :=
      (components_modelFields hpos _).2
    rw [hA, hH]
    induction μ using Fin.lastCases with
    | last => simp [higgs, Fin.snoc]
    | cast b =>
      fin_cases b <;> simp [higgs, Fin.snoc, Fin.castPred, Fin.castLT, Matrix.one_apply]
  rw [iUnion_axis] at hK
  obtain ⟨δ, hδ, hxU⟩ := exists_mem_offAxis hx hK
  refine ⟨chartOn (offAxis δ) (isOpen_offAxis δ), PUnit.unit, angleFrame,
    source_chartOn.symm ▸ hxU, ⟨isOrientedChart_chartOn, isProductChart_chartOn, subset_univ _⟩,
    ⟨contDiffOn_angleFrame δ hδ, fun z hz => ?_⟩, 1, 1,
    (‖rotationTriple 0‖ + ‖rotationTriple 1‖ + ‖rotationTriple 2‖) / Real.sqrt δ,
    ⟨contDiffOn_const, contDiffOn_const,
      fun z _ => ⟨Submonoid.one_mem _, Submonoid.one_mem _, by simp, by simp⟩⟩,
    fun z hz hpos μ => ?_⟩
  · exact angleFrame_orthonormal hδ hz
  · obtain ⟨h0', h⟩ := mem_domain_chartOn hz
    rw [offAxis, mem_ofPred_eq, co_pt h0'] at h
    obtain ⟨e1, e2⟩ := norm_sub_pole_le (t := rotationTriple) hδ hpos h μ
    set F := modelFields (G := rotationGroup)
      RotationKnot.span_lieAlgebra_subset
      rotationTriple_mem_span
    have hA : F.connectionIn (chartOn (offAxis δ) (isOpen_offAxis δ)) PUnit.unit z μ =
        connection rotationTriple z μ :=
      (component_chartOn _ hz μ).trans (congrFun (components_modelFields hpos _).1 μ)
    have hH : F.higgsIn (chartOn (offAxis δ) (isOpen_offAxis δ)) PUnit.unit z μ =
        higgs rotationTriple z μ :=
      (component_chartOn _ hz μ).trans (congrFun (components_modelFields hpos _).2 μ)
    rw [hA, hH]
    refine ⟨by simpa using e1, le_trans (le_of_eq ?_) (e2.trans_eq (by simp))⟩
    fin_cases μ <;> simp [Fin.snoc, Fin.sum_univ_three, Fin.castLT]

omit [Fintype n] [DecidableEq n] in
/-- The scaling of the model of charge one. -/
theorem higgs_smul {c : ℝ} (hc : 0 < c) (z : Coord) :
    higgs t (c • z) = c⁻¹ • higgs t z ∧ turnedHiggs t (c • z) = c⁻¹ • turnedHiggs t z := by
  have e : sqDist (c • z) = c ^ 2 * sqDist z := by simp [sqDist]; ring
  have e' : heightDist (c • z) = c ^ 2 * heightDist z := by
    simp only [heightDist, e, Pi.smul_apply, smul_eq_mul]
    rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
    ring
  have h : higgs t (c • z) = c⁻¹ • higgs t z := by
    funext μ
    fin_cases μ <;> simp [higgs, e, e'] <;> match_scalars <;> field_simp
  refine ⟨h, ?_⟩
  funext μ
  fin_cases μ <;> simp [turnedHiggs, h]

/-- The unit normal vector. -/
abbrev normal : Coord := Pi.single 3 1

/-- **The blow-up limit of the one-form**: for components of degree `-1` in the standard chart,
`s Φ` on the normal line of an oriented product chart at the origin tends to their values at the
unit normal, moved by the Jacobian. -/
theorem tendsto_smul_higgsIn {F : Fields (bundle G)} {f : Coord → Fin 4 → Matrix n n ℂ}
    (hf : ∀ z : Coord, 0 < z 3 → ∀ i, F.higgsIn chart i z = f z)
    (hhom : ∀ c : ℝ, 0 < c → ∀ z : Coord, f (c • z) = c⁻¹ • f z)
    (hcont : ContinuousAt f normal) (h3f : f normal 3 = 0)
    {φ : OpenPartialHomeomorph Half (EuclideanHalfSpace 4)}
    (hφ : IsOrientedChart HalfSpace.orientation φ) (hp : IsProductChart metric φ)
    (hx : param chart 0 ∈ φ.source) (i : (bundle G).ι) (b : Fin 3) :
    Tendsto (fun s : ℝ =>
        s • F.higgsIn φ i (coords φ (param chart 0) + s • normal) b.castSucc) (𝓝[>] 0)
      (𝓝 (∑ c : Fin 3, jacobianWithin φ (coords φ (param chart 0)) b.castSucc c.castSucc •
        f normal c.castSucc)) := by
  set z := coords φ (param chart 0) with hzdef
  have hz : z ∈ domain φ := coords_mem_domain hx
  have h3 : z 3 = 0 := coords_zero hφ.1 hx
  obtain ⟨hBdet, h33, hJa, -⟩ := jacobianWithin_boundary hφ hp hz h3
  set J := jacobianWithin φ z with hJdef
  set line : ℝ → Coord := fun s => z + s • normal with hline
  set p : ℝ → Coord := fun s => coords chart (param φ (line s)) with hpdef
  have hlz : line 0 = z := by simp [hline]
  have hlt : Tendsto line (𝓝[>] 0) (𝓝[domain φ] z) := by
    refine tendsto_nhdsWithin_iff.2
      ⟨?_, (eventually_mem_domain hz h3).mono fun s hs => hs.1⟩
    have hc : Continuous line := by fun_prop
    exact hlz ▸ hc.continuousAt.mono_left nhdsWithin_le_nhds
  have hS := contDiffOn_change hφ.1
  have hJc : ∀ μ ν, Tendsto (fun s => jacobianWithin φ (line s) μ ν) (𝓝[>] 0) (𝓝 (J μ ν)) :=
    fun μ ν => by
    have hc := ((continuous_apply ν).comp_continuousOn ((hS.continuousOn_fderivWithin
      (uniqueDiffOn_domain φ) (by simp)).clm_apply
        (continuousOn_const (c := (Pi.single μ 1 : Coord)))))
    exact (hc z hz).tendsto.comp hlt
  have hrow : fderivWithin ℝ (coords chart ∘ param φ) (domain φ) z normal = normal := by
    have hmul : (J.submatrix Fin.castSucc Fin.castSucc).mulVec (fun c => J 3 c.castSucc) = 0 :=
      funext fun a => by
      have hg : gram metric φ z a.castSucc 3 = ∑ κ, J a.castSucc κ * J 3 κ := by
        refine (Manifold.halfSpaceFlatMetric_inner 4 _ _ _).trans ?_
        rw [frame_eq_jacobianWithin hφ.1 hz, frame_eq_jacobianWithin hφ.1 hz]
        simp only [← map_smul, ← map_sum, inner_reorder]
        simp [Finset.sum_apply, Pi.single_apply, J]
      rw [(hp.2.1 z hz).2 a, Fin.sum_univ_castSucc] at hg
      simpa [Matrix.mulVec, dotProduct, hJa a] using hg.symm
    have h0 := congrFun (Matrix.eq_zero_of_mulVec_eq_zero hBdet.ne' hmul)
    funext ν
    induction ν using Fin.lastCases with
    | last =>
      rw [show normal (Fin.last 3) = 1 by simp [normal, show (Fin.last 3 : Fin 4) = 3 from rfl]]
      exact h33
    | cast c =>
      rw [show normal c.castSucc = 0 from Pi.single_eq_of_ne (i := (3 : Fin 4))
        (Fin.castSucc_lt_last c).ne 1]
      exact h0 c
  have hpq : Tendsto (fun s => s⁻¹ • p s) (𝓝[>] 0) (𝓝 normal) := by
    have hl : HasDerivAt line normal 0 := by
      simpa [hline] using ((hasDerivAt_id (0 : ℝ)).smul_const normal).const_add z
    have hd := ((hS z hz).differentiableWithinAt (by simp)).hasFDerivWithinAt
    rw [← hlz] at hd
    have h1 := hd.comp_hasDerivWithinAt (0 : ℝ) (s := line ⁻¹' domain φ) hl.hasDerivWithinAt
      fun _ hr => hr
    have h1' := hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi |>.1
      (h1.mono_of_mem_nhdsWithin ((eventually_mem_domain hz h3).mono fun r hr => hr.1))
    rw [hlz, hrow] at h1'
    refine h1'.congr' (Eventually.of_forall fun s => ?_)
    have h0 : (coords chart ∘ param φ ∘ line) 0 = 0 := by
      show co (param φ (line 0)) = 0
      rw [hlz, hzdef, param_coords hx]
      exact co_pt le_rfl
    show slope (coords chart ∘ param φ ∘ line) 0 s = s⁻¹ • p s
    rw [slope_def_module, h0, sub_zero, sub_zero]
    rfl
  have hfq := hcont.tendsto.comp hpq
  have hev : (fun s => ∑ ν, jacobianWithin φ (line s) b.castSucc ν • f (s⁻¹ • p s) ν) =ᶠ[𝓝[>] 0]
      fun s => s • F.higgsIn φ i (line s) b.castSucc := by
    filter_upwards [eventually_mem_domain hz h3, self_mem_nhdsWithin] with s hs (hs0 : 0 < s)
    have hpos' : 0 < p s 3 :=
      (coords_param_pos_iff hφ.1 chart_mem_maximalAtlas hs.1 trivial).2 hs.2
    rw [hhom _ (inv_pos.2 hs0), inv_inv]
    refine Eq.trans ?_ (congrArg (s • ·)
      (component_eq_sum _ hφ.1 chart_mem_maximalAtlas hs.1 hs.2 trivial _).symm)
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [show domain φ ∩ param φ ⁻¹' chart.source = domain φ from
      inter_eq_left.2 fun w _ => mem_source_chart (param φ w), Pi.smul_apply, smul_comm]
    exact congrArg _ (congrArg _ (congrFun (hf _ hpos' i) ν).symm)
  have hR := (tendsto_finsetSum (Finset.univ : Finset (Fin 4)) fun ν _ =>
    (hJc b.castSucc ν).smul ((continuous_apply ν).continuousAt.tendsto.comp hfq)).congr' hev
  rw [Fin.sum_univ_castSucc] at hR
  simpa [show f normal (Fin.last 3) = 0 from h3f, show f normal 3 = 0 from h3f] using hR

/-- Fields whose one-form at the unit normal is a commuting family have no knot pole without a
link. -/
theorem not_isKnotPole_of_commute {F : Fields (bundle G)} {f : Coord → Fin 4 → Matrix n n ℂ}
    (hf : ∀ z : Coord, 0 < z 3 → ∀ i, F.higgsIn chart i z = f z)
    (hhom : ∀ c : ℝ, 0 < c → ∀ z : Coord, f (c • z) = c⁻¹ • f z)
    (hcont : ContinuousAt f normal) (h3f : f normal 3 = 0)
    (hcomm : ∀ c d, Commute (f normal c) (f normal d)) (ht : t 2 ≠ 0) :
    ¬ IsKnotPole metric HalfSpace.orientation t (![] : Fin 0 → Set Half) (KnotLines.alongAxis 0)
        ![] F := by
  rintro ⟨⟨⟨-, ⟨h0, -, -⟩, -⟩, -⟩, ε, hε, h, -⟩
  obtain ⟨φ, i, e, hx, ⟨hφ, hp, -⟩, ⟨-, he⟩, u, v, C, ⟨hu, hv, huv⟩, hb⟩ :=
    h _ param_zero_mem_boundary (by simp)
  set z := coords φ (param chart 0) with hzdef
  have hz : z ∈ domain φ := coords_mem_domain hx
  have h3 : z 3 = 0 := coords_zero hφ.1 hx
  set E := e (Fin.init z)
  set B := (jacobianWithin φ z).submatrix Fin.castSucc Fin.castSucc
  have hlt : Tendsto (fun s : ℝ => z + s • normal) (𝓝[>] 0) (𝓝[domain φ] z) := by
    refine tendsto_nhdsWithin_iff.2
      ⟨?_, (eventually_mem_domain hz h3).mono fun s hs => hs.1⟩
    have hc : Continuous fun s : ℝ => z + s • normal := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  set L : Fin 3 → Matrix n n ℂ := fun b => ∑ c, B b c • f normal c.castSucc with hLdef
  have hW : ∀ b : Fin 3, ∑ a, E a b • t a = v z * L b * u z := by
    intro b
    refine tendsto_nhds_unique (l := 𝓝[>] (0 : ℝ))
      (f := fun s => s • (v (z + s • normal) * F.higgsIn φ i (z + s • normal) b.castSucc *
        u (z + s • normal))) (tendsto_of_bound (C := C) hε ?_) ?_
    · filter_upwards [eventually_mem_domain hz h3] with s hs
      have h := (hb _ hs.1 hs.2 b.castSucc).2
      have hi : Fin.init (z + s • normal) = Fin.init z := funext fun a => by
        simp [normal, Fin.init, Pi.single_eq_of_ne (show a.castSucc ≠ (3 : Fin 4) from
          (Fin.castSucc_lt_last a).ne)]
      rw [Fin.snoc_castSucc, hi] at h
      simpa [normal, h3, E, Fin.snoc_castSucc, Finset.smul_sum, smul_comm s⁻¹] using h
    · refine ((((hv z hz).continuousWithinAt.tendsto.comp hlt).mul
        (tendsto_smul_higgsIn hf hhom hcont h3f hφ hp hx i b)).mul
          ((hu z hz).continuousWithinAt.tendsto.comp hlt)).congr fun s => ?_
      simp only [Function.comp_apply, smul_mul_assoc, mul_smul_comm]
      rfl
  have hvu : u z * v z = 1 := (huv z hz).2.2.1
  have hLc : ∀ b d, Commute (v z * L b * u z) (v z * L d * u z) := fun b d => by
    have hc : Commute (L b) (L d) := Commute.sum_left _ _ _ fun c _ => Commute.sum_right _ _ _
      fun c' _ => ((hcomm c.castSucc c'.castSucc).smul_left _).smul_right _
    have e : ∀ X Y : Matrix n n ℂ, v z * X * u z * (v z * Y * u z) = v z * (X * Y) * u z :=
      fun X Y => by
      simp only [mul_assoc]; rw [← mul_assoc (u z) (v z), hvu, one_mul]
    show _ * _ = _ * _
    rw [e, e, hc.eq]
  have hEu : IsUnit E.det := isUnit_iff_ne_zero.2 (he z hz).1.ne'
  have htL : ∀ a, t a = ∑ b, E⁻¹ b a • (v z * L b * u z) := fun a => by
    simp only [← hW, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, mul_comm (E⁻¹ _ a), ← Matrix.mul_apply,
      Matrix.mul_nonsing_inv _ hEu, Matrix.one_apply]
    simp
  refine ht ?_
  rw [← h0, htL 0, htL 1, sub_eq_zero]
  exact (Commute.sum_left _ _ _ fun b _ => Commute.sum_right _ _ _ fun d _ =>
    ((hLc b d).smul_left _).smul_right _).eq

/-- **Non-example: the model of charge one has no knot pole without a link.** -/
theorem not_isKnotPole_modelFields_noLink :
    ¬ IsKnotPole metric HalfSpace.orientation rotationTriple (![] : Fin 0 → Set Half)
        (KnotLines.alongAxis 0) ![]
      (modelFields (G := rotationGroup)
        RotationKnot.span_lieAlgebra_subset
        rotationTriple_mem_span) := by
  refine not_isKnotPole_of_commute (f := higgs rotationTriple)
    (fun z hz i => (components_modelFields hz i).2) (fun c hc z => (higgs_smul hc z).1)
    ((contDiffOn_model.2.continuousOn).continuousAt ((isOpen_lt continuous_const
      (continuous_apply 3)).mem_nhds (by simp [normal])))
    (by simp [higgs]) (fun c d => ?_) ?_
  · fin_cases c <;> fin_cases d <;> simp [higgs, normal]
  · intro h
    have := congrFun (congrFun h 1) 0
    simp [rotationTriple, Gauge.so3Mat] at this

/-- **Above the knot the transverse components of a model solution of the label `t₀` vanish**:
there `Φ₁ - i Φ₂` is odd and continuous. -/
theorem modelHiggs_transverse (h0 : t 0 * t 1 - t 1 * t 0 = t 2)
    (h2 : t 2 * t 0 - t 0 * t 2 = t 1) {A Φ : Coord → Fin 4 → Matrix n n ℂ}
    (hM : IsModelKnotSolution G t (t 0) A Φ) {w : Coord} (hw : 0 < w 3) (hw1 : w 1 = 0)
    (hw2 : w 2 = 0) : Φ w 1 - Complex.I • Φ w 2 = 0 := by
  obtain ⟨-, -, hΦ, -, Q, -, hQ, -, hform⟩ := hM
  set g : ℝ → Matrix n n ℂ := fun r =>
    Φ (w + r • Pi.single 1 1) 1 - Complex.I • Φ (w + r • Pi.single 1 1) 2 with hgdef
  have hpath : Continuous fun r : ℝ => w + r • (Pi.single 1 1 : Coord) := by fun_prop
  have hΦc : ∀ μ, ContinuousAt (fun r : ℝ => Φ (w + r • Pi.single 1 1) μ) 0 := fun μ =>
    (ContinuousAt.comp (g := fun v => Φ v μ) ((((contDiffOn_pi.1 hΦ μ).continuousOn).continuousAt
      ((isOpen_lt continuous_const (continuous_apply 3)).mem_nhds (by simpa using hw))))
      hpath.continuousAt :)
  have hg : ContinuousAt g 0 := (hΦc 1).sub ((hΦc 2).const_smul Complex.I)
  have hodd : ∀ r : ℝ, 0 < r → g (-r) = -g r := by
    intro r hr
    have hval : ∀ x : ℝ, x ≠ 0 → g x = (x : ℂ) •
        (NormedSpace.exp (Complex.I • Q (w + x • Pi.single 1 1)) * (t 1 - Complex.I • t 2) *
          NormedSpace.exp (-(Complex.I • Q (w + x • Pi.single 1 1)))) := by
      intro x hx
      have e1 : (w + x • (Pi.single 1 1 : Coord)) 1 = x := by simp [hw1]
      have e2 : (w + x • (Pi.single 1 1 : Coord)) 2 = 0 := by simp [hw2]
      have e3 : 0 < (w + x • (Pi.single 1 1 : Coord)) 3 := by simpa using hw
      have hf := (hform _ e3).2 (by rw [e1, e2]; simpa using hx)
      rw [e1, e2, show (⟨x, 0⟩ : ℂ) = (x : ℂ) from rfl] at hf
      refine hf.trans ?_
      set U := NormedSpace.exp (Complex.I • Q (w + x • Pi.single 1 1))
      set V := NormedSpace.exp (-(Complex.I • Q (w + x • Pi.single 1 1)))
      set c : ℂ := -Complex.I * Complex.log x
      rw [show Complex.I * Complex.log x = -c by simp [c], neg_smul,
        show U * NormedSpace.exp (c • t 0) * (t 1 - Complex.I • t 2) *
          (NormedSpace.exp (-(c • t 0)) * V) = U * (NormedSpace.exp (c • t 0) *
            (t 1 - Complex.I • t 2) * NormedSpace.exp (-(c • t 0))) * V by simp only [mul_assoc],
        exp_smul_conj h0 h2, show c * Complex.I = Complex.log x by
          linear_combination -Complex.log (x : ℂ) * Complex.I_mul_I,
        Complex.exp_log (by exact_mod_cast hx)]
      simp
    have hQe : Q (w + (-r) • Pi.single 1 1) = Q (w + r • Pi.single 1 1) :=
      (hQ _ (by simpa using hw)).2.2.1 _ (by simp) (by simp [hw1, hw2])
    rw [hval _ hr.ne', hval _ (neg_ne_zero.2 hr.ne'), hQe, Complex.ofReal_neg, neg_smul]
  have h1 : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) := hg.mono_left nhdsWithin_le_nhds
  have h2' : Tendsto (fun r => g (-r)) (𝓝[>] 0) (𝓝 (g 0)) := by
    have hn : ContinuousAt (fun r => g (-r)) 0 :=
      ContinuousAt.comp (g := g) (by simpa using hg) continuous_neg.continuousAt
    simpa using hn.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hsum : g 0 + g 0 = 0 := tendsto_nhds_unique (h1.add h2') (tendsto_const_nhds.congr'
    (by filter_upwards [self_mem_nhdsWithin] with r hr; rw [hodd r hr, add_neg_cancel]))
  have h00 : g 0 = 0 :=
    (smul_eq_zero.1 ((two_smul ℝ (g 0)).trans hsum)).resolve_left two_ne_zero
  simpa [hgdef] using h00

/-- **A knot pole of charge one has no transverse one-form above the knot**: in a product chart at
a point of the straight knot the blow-up limit of `Φ₁ - i Φ₂` vanishes. -/
theorem transverse_eq_zero {F : Fields (bundle G)} {f : Coord → Fin 4 → Matrix n n ℂ}
    (hf : ∀ z : Coord, 0 < z 3 → ∀ i, F.higgsIn chart i z = f z)
    (hhom : ∀ c : ℝ, 0 < c → ∀ z : Coord, f (c • z) = c⁻¹ • f z)
    (hcont : ContinuousAt f normal) (h3f : f normal 3 = 0)
    (h : IsKnotPole metric HalfSpace.orientation t ![axis]
      (KnotLines.alongAxis 1) ![t 0] F) :
    ∃ B : Matrix (Fin 3) (Fin 3) ℝ, B.det ≠ 0 ∧ B 0 1 = 0 ∧ B 0 2 = 0 ∧
      ∑ c, B 1 c • f normal c.castSucc - Complex.I • ∑ c, B 2 c • f normal c.castSucc = 0 := by
  obtain ⟨⟨⟨-, ⟨h0, -, h2⟩, -⟩, -⟩, ε, hε, -, h⟩ := h
  obtain ⟨φ, i, e, A₀, Φ₀, hx, hK, -, he1, -, hM, ⟨hφ, hp, -⟩, -, u, v, C, ⟨hu, hv, huv⟩, hb⟩ :=
    h 0 (param chart 0) (by simp [axis, co_pt (z := (0 : Coord)) le_rfl])
  set z := coords φ (param chart 0) with hzdef
  have hz : z ∈ domain φ := coords_mem_domain hx
  have h3 : z 3 = 0 := coords_zero hφ.1 hx
  obtain ⟨hBdet, -, -, -⟩ := jacobianWithin_boundary hφ hp hz h3
  set J := jacobianWithin φ z with hJdef
  have hax : param chart 0 ∈ axis := by simp [axis, co_pt (z := (0 : Coord)) le_rfl]
  obtain ⟨hz1, hz2, -⟩ := (hK _ hx).1 hax
  rw [← hzdef] at hz1 hz2
  have hrow : ∀ c : Fin 4, c = 1 ∨ c = 2 → J 0 c = 0 := by
    intro c hc
    set line : ℝ → Coord := fun r => z + r • (Pi.single 0 1 : Coord) with hline
    have hl : HasDerivAt line (Pi.single 0 1) 0 := by
      simpa [hline] using ((hasDerivAt_id (0 : ℝ)).smul_const
        (Pi.single 0 1 : Coord)).const_add z
    have hlz : line 0 = z := by simp [hline]
    obtain ⟨U, hU, hDU⟩ := exists_isOpen_domain_eq φ
    have hzU : z ∈ U := by rw [hDU] at hz; exact hz.1
    have hev : ∀ᶠ r in 𝓝 (0 : ℝ), line r ∈ domain φ := by
      filter_upwards [hl.continuousAt.preimage_mem_nhds (hU.mem_nhds (hlz ▸ hzU))] with r hr
      rw [hDU]
      exact ⟨hr, by simp [hline, h3]⟩
    have hzero : ∀ r, line r ∈ domain φ → coords chart (param φ (line r)) c = 0 := by
      intro r hr
      have ha : param φ (line r) ∈ axis := (hK _ (param_mem_source hr)).2 (by
        rw [coords_param hr]; simp [hline, hz1, hz2, h3])
      rcases hc with rfl | rfl
      exacts [ha.1, ha.2.1]
    have hd := hasFDerivWithinAt_pi'.1
      (((contDiffOn_change hφ.1) z hz).differentiableWithinAt (by simp)).hasFDerivWithinAt c
    rw [← hlz] at hd
    have h2 := hd.comp_hasDerivAt (0 : ℝ) hl hev
    have h3' := h2.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
      (hev.mono fun r hr => hzero r hr))
    rw [hlz] at h3'
    exact h3'
  set B := J.submatrix Fin.castSucc Fin.castSucc
  refine ⟨B, hBdet.ne', hrow 1 (Or.inl rfl), hrow 2 (Or.inr rfl), ?_⟩
  have hlt : Tendsto (fun s : ℝ => z + s • normal) (𝓝[>] 0) (𝓝[domain φ] z) := by
    refine tendsto_nhdsWithin_iff.2
      ⟨?_, (eventually_mem_domain hz h3).mono fun s hs => hs.1⟩
    have hc : Continuous fun s : ℝ => z + s • normal := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  set L := fun b : Fin 3 => ∑ c, B b c • f normal c.castSucc
  set q : ℝ → Fin 3 → Matrix n n ℂ := fun s b =>
    v (z + s • normal) * F.higgsIn φ i (z + s • normal) b.castSucc * u (z + s • normal) with hq
  have hlim : ∀ b : Fin 3, Tendsto (fun s => s • q s b) (𝓝[>] 0) (𝓝 (v z * L b * u z)) := by
    intro b
    refine ((((hv z hz).continuousWithinAt.tendsto.comp hlt).mul
      (tendsto_smul_higgsIn hf hhom hcont h3f hφ hp hx i b)).mul
        ((hu z hz).continuousWithinAt.tendsto.comp hlt)).congr fun s => ?_
    simp only [hq, Function.comp_apply, smul_mul_assoc, mul_smul_comm]
    rfl
  have hzero : Tendsto (fun s => s • q s 1 - Complex.I • (s • q s 2)) (𝓝[>] 0) (𝓝 0) := by
    have hC : Tendsto (fun s : ℝ => C * s ^ ε + C * s ^ ε) (𝓝[>] 0) (𝓝 0) := by
      have := ((Real.continuous_rpow_const hε.le).tendsto 0).const_mul C
      rw [Real.zero_rpow hε.ne', mul_zero] at this
      simpa using (this.add this).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    refine squeeze_zero_norm' ?_ hC
    filter_upwards [eventually_mem_domain hz h3, self_mem_nhdsWithin] with s hs (hs0 : 0 < s)
    have hi : Fin.init (z + s • normal) = Fin.init z := funext fun a => by
      simp [normal, Fin.init, Pi.single_eq_of_ne (show a.castSucc ≠ (3 : Fin 4) from
        (Fin.castSucc_lt_last a).ne)]
    have he : e (Fin.init (z + s • normal)) = 1 := by
      rw [hi]
      exact he1 z hz (by rw [hzdef, param_coords hx]; exact hax)
    have hpw : (z + s • normal) 3 = s := by simp [normal, h3]
    have hbb : ∀ b : Fin 3, ‖q s b - Φ₀ (z + s • normal) b.castSucc‖ ≤ C * s ^ (ε - 1) :=
      fun b => by
      have h := (hb _ hs.1 hs.2 b.castSucc).2
      rw [Fin.snoc_castSucc, he] at h
      simpa [hq, hpw, Matrix.one_apply] using h
    have ht : Φ₀ (z + s • normal) 1 - Complex.I • Φ₀ (z + s • normal) 2 = 0 :=
      modelHiggs_transverse h0 h2 hM (by rw [hpw]; exact hs0) (by simp [normal, hz1])
        (by simp [normal, hz2])
    calc ‖s • q s 1 - Complex.I • s • q s 2‖
        = ‖s • ((q s 1 - Φ₀ (z + s • normal) 1) -
            Complex.I • (q s 2 - Φ₀ (z + s • normal) 2))‖ := by
          rw [smul_sub Complex.I, sub_sub_sub_comm, ht, sub_zero, smul_sub s,
            smul_comm s Complex.I]
      _ ≤ s * (C * s ^ (ε - 1) + C * s ^ (ε - 1)) := by
          rw [norm_smul, Real.norm_of_nonneg hs0.le]
          gcongr
          refine (norm_sub_le _ _).trans (add_le_add (hbb 1) ?_)
          rw [norm_smul, Complex.norm_I, one_mul]
          exact hbb 2
      _ = C * s ^ ε + C * s ^ ε := by
          rw [Real.rpow_sub hs0, Real.rpow_one]
          field_simp
  have hkey : v z * L 1 * u z - Complex.I • (v z * L 2 * u z) = 0 :=
    tendsto_nhds_unique ((hlim 1).sub ((hlim 2).const_smul Complex.I)) hzero
  have hvu : u z * v z = 1 := (huv z hz).2.2.1
  show L 1 - Complex.I • L 2 = 0
  calc L 1 - Complex.I • L 2
      = u z * (v z * L 1 * u z - Complex.I • (v z * L 2 * u z)) * v z := by
        simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, ← mul_assoc, hvu, one_mul]
        simp only [mul_assoc, hvu, mul_one]
    _ = 0 := by rw [hkey, mul_zero, zero_mul]

/-- **Non-example: the label is not ignored**: the pole without singularity along the axis is no
knot pole with the label `t₀` there. -/
theorem not_isKnotPole_axis_charged :
    ¬ IsKnotPole metric HalfSpace.orientation rotationTriple ![axis]
      (KnotLines.alongAxis 1) ![rotationTriple 0]
      (poleFields (G := rotationGroup) rotationTriple
        rotationTriple_mem_span) := by
  intro h
  obtain ⟨B, hB, -, -, hsum⟩ := transverse_eq_zero
    (f := fun z μ => (z 3)⁻¹ • (Fin.snoc rotationTriple 0 : Fin 4 → _) μ)
    (fun z hz i => funext fun μ => higgsIn_poleFields hz i μ)
    (fun c hc z => funext fun μ => by simp [smul_smul, mul_comm])
    (((contDiffOn_poleComponents rotationTriple).continuousOn).continuousAt ((isOpen_lt
      continuous_const (continuous_apply 3)).mem_nhds (by simp [normal])))
    (by simp [Fin.snoc]) h
  simp only [Fin.snoc_castSucc, Fin.sum_univ_three, normal, Pi.single_eq_same, inv_one,
    one_smul] at hsum
  refine hB (Matrix.det_eq_zero_of_row_eq_zero 1 fun c => ?_)
  have e00 := congrFun (congrFun hsum 2) 1
  have e01 := congrFun (congrFun hsum 0) 2
  have e10 := congrFun (congrFun hsum 1) 0
  simp [rotationTriple, Gauge.so3Mat, Complex.ext_iff] at e00 e01 e10
  fin_cases c <;> grind

/-- **Non-example: the coframe runs along the knot**: the model with the tangential components of
its one-form permuted is no knot pole of the label `t₀` along the axis. -/
theorem not_isKnotPole_turnedFields :
    ¬ IsKnotPole metric HalfSpace.orientation rotationTriple ![axis]
      (KnotLines.alongAxis 1) ![rotationTriple 0]
      (turnedFields (G := rotationGroup)
        RotationKnot.span_lieAlgebra_subset
        rotationTriple_mem_span) := by
  intro h
  obtain ⟨B, hB, -, h02, hsum⟩ := transverse_eq_zero (f := turnedHiggs rotationTriple)
    (fun z hz i => (components_halfFields hz i).2) (fun c hc z => (higgs_smul hc z).2)
    ((contDiffOn_turnedHiggs.continuousOn).continuousAt ((isOpen_lt
      continuous_const (continuous_apply 3)).mem_nhds (by simp [normal])))
    (by simp [turnedHiggs, higgs]) h
  refine hB (Matrix.det_eq_zero_of_column_eq_zero 2 fun b => ?_)
  have e := congrFun (congrFun hsum 2) 1
  simp [turnedHiggs, higgs, normal, sqDist, Fin.sum_univ_three, rotationTriple, Gauge.so3Mat,
    Complex.ext_iff] at e
  fin_cases b
  · exact h02
  · simpa using e.1
  · simpa using e.2

/-- **The frame along the knot is the direction, of length one**: at a point of a component the
first coordinate vector of the chart has length one and is a positive multiple of the
direction. -/
theorem exists_chart_direction {K : Fin 1 → Set Half}
    {d : Fin 1 → (x : Half) → TangentSpace (𝓡∂ 4) x} {H : Fin 1 → Matrix n n ℂ}
    {F : Fields (bundle G)} (h : IsKnotPole metric HalfSpace.orientation t K d H F) {x : Half}
    (hx : x ∈ K 0) :
    ∃ φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ Half, x ∈ φ.source ∧ IsStraightAlong φ (K 0) ∧
      ∀ z ∈ domain φ, param φ z ∈ K 0 →
        gram metric φ z 0 0 = 1 ∧ ∃ c : ℝ, 0 < c ∧ d 0 (param φ z) = c • frame φ z 0 := by
  obtain ⟨-, ε, -, -, h⟩ := h
  obtain ⟨φ, i, e, A₀, Φ₀, hxφ, hK, -, he1, hd, -, ⟨hφ, -, -⟩, ⟨-, he⟩, -⟩ := h 0 x hx
  refine ⟨φ, hφ.1, hxφ, hK, fun z hz hzK => ⟨?_, hd z hz hzK⟩⟩
  have hg := congrFun (congrFun (he z hz).2 0) 0
  rw [he1 z hz hzK] at hg
  simpa using hg.symm

/-- **Non-example: a direction does not vanish.** -/
theorem not_isKnotPole_zeroDirection :
    ¬ IsKnotPole metric HalfSpace.orientation diagonalTriple ![axis] (fun _ _ => 0) ![0]
      (poleFields (G := Matrix.specialUnitaryGroup (Fin 2) ℂ) diagonalTriple
        SU2Knot.diagonalTriple_mem) := by
  intro h
  obtain ⟨φ, hφ, hx, -, hd⟩ := exists_chart_direction h (x := param chart 0)
    (by simp [axis, co_pt (z := (0 : Coord)) le_rfl])
  obtain ⟨hg, c, hc, hz⟩ := hd _ (coords_mem_domain hx)
    (by rw [param_coords hx]; simp [axis, co_pt (z := (0 : Coord)) le_rfl])
  rw [eq_comm, smul_eq_zero, or_iff_right hc.ne'] at hz
  simp [gram, hz] at hg

/-- **Non-example: a direction does not turn round**: away from the origin in both senses orients
no component. -/
theorem not_isKnotPole_awayFromOrigin :
    ¬ IsKnotPole metric HalfSpace.orientation diagonalTriple ![axis]
      (KnotLines.awayFromOrigin 1) ![0]
      (poleFields (G := Matrix.specialUnitaryGroup (Fin 2) ℂ) diagonalTriple
        SU2Knot.diagonalTriple_mem) := by
  intro h
  obtain ⟨φ, hφ, hx, hK, hd⟩ := exists_chart_direction h (x := param chart 0)
    (by simp [axis, co_pt (z := (0 : Coord)) le_rfl])
  exact KnotLines.false_of_awayFromOrigin hφ hx hK fun z hz hzK => by
    obtain ⟨-, c, hc, hz'⟩ := hd z hz hzK
    exact ⟨c, hc, hz'⟩

/-- **Property: only the positive ray of the direction counts.** -/
theorem isKnotPole_direction_rescale {W : Type*} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
    {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G}
    {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x)}
    {o : Manifold.Orientation (𝓡∂ 4) W} {k : ℕ} {K : Fin k → Set W}
    {d : Fin k → (x : W) → TangentSpace (𝓡∂ 4) x} {H : Fin k → Matrix n n ℂ} {F : Fields P}
    (h : IsKnotPole g o t K d H F) {s : Fin k → W → ℝ} (hs : ∀ j x, 0 < s j x) :
    IsKnotPole g o t K (fun j x => s j x • d j x) H F := by
  obtain ⟨h1, ε, hε, h2, h3⟩ := h
  refine ⟨h1, ε, hε, h2, fun j x hx => ?_⟩
  obtain ⟨φ, i, e, A₀, Φ₀, a, b, c, f, hd, g'⟩ := h3 j x hx
  refine ⟨φ, i, e, A₀, Φ₀, a, b, c, f, fun z hz hzK => ?_, g'⟩
  obtain ⟨r, hr, hrd⟩ := hd z hz hzK
  exact ⟨s j (param φ z) * r, mul_pos (hs j _) hr,
    (congrArg (s j (param φ z) • ·) hrd).trans (smul_smul _ _ _)⟩

/-- Non-example: the triple is principal, so the zero fields are none of the zero triple. -/
theorem not_isKnotPole_zeroTriple :
    ¬ IsKnotPole metric HalfSpace.orientation (fun _ => 0) (![] : Fin 0 → Set Half)
        (KnotLines.alongAxis 0) ![]
      (fields (G := Matrix.specialUnitaryGroup (Fin 2) ℂ) (fun _ => 0) contDiffOn_const
        fun _ _ => Submodule.zero_mem _) := fun h =>
  Gauge.PrincipalTripleSanity.not_isPrincipalTriple_zero h.1.1

/-- Non-example: the labels are dominant, so the pole has no negative label on an empty
component. -/
theorem not_isKnotPole_negativeLabel :
    ¬ IsKnotPole metric HalfSpace.orientation diagonalTriple ![(∅ : Set Half)]
      (KnotLines.alongAxis 1) ![-diagonalTriple 0]
      (poleFields (G := Matrix.specialUnitaryGroup (Fin 2) ℂ) diagonalTriple
        SU2Knot.diagonalTriple_mem) := fun h => by
  obtain ⟨k, hk⟩ := (Sanity.isKnotLabel_su2_iff _).1 (h.1.2 0)
  have h00 := congrArg Complex.im (congrFun (congrFun hk 0) 0)
  simp [diagonalTriple, SU2Rep.su2Mat] at h00
  linarith [k.cast_nonneg (α := ℝ)]

end Pole

/-! ### A label that is not its own dual -/

section Central

open NahmPoleSanity Module CentralKnot
open KnotModelOne (sqDist one_orthonormal chartOn offAxis isOpen_offAxis exists_mem_offAxis
  source_chartOn isOrientedChart_chartOn isProductChart_chartOn mem_domain_chartOn gram_chartOn
  component_chartOn iUnion_axis)
open SU2Knot (diagonalTriple)

variable {n : Type*} [Fintype n] [DecidableEq n] {t : Fin 3 → Matrix n n ℂ}

/-- **The model of the label `i` is a knot pole along the axis.** -/
theorem isKnotPole_centralFields :
    IsKnotPole metric HalfSpace.orientation diagonalTriple ![axis]
      (KnotLines.alongAxis 1) ![centralLabel] centralFields := by
  refine ⟨⟨isPrincipalTriple_unitary,
      fun j => by fin_cases j; simpa using isKnotLabel_centralLabel⟩,
    1, one_pos, fun x hx hK => ?_, fun j x _ => ⟨chart, PUnit.unit, fun _ => 1,
      CentralKnot.connection centralLabel, CentralKnot.higgs diagonalTriple centralLabel,
      mem_source_chart x, ?_, ?_,
      fun _ _ _ => rfl, fun z hz _ => ⟨1, one_pos, (KnotLines.alongAxis_eq_frame j
        (nonneg_of_mem_domain hz)).trans (one_smul ℝ _).symm⟩, ?_, ?_⟩⟩
  rotate_left
  · fin_cases j; exact isStraightAlong_axis
  · exact fun l hl => absurd (Subsingleton.elim l j) hl
  · fin_cases j
    have h := CentralKnot.isModelKnotSolution (a := 1) isPrincipalTriple_unitary
      (by simpa using isKnotLabel_centralLabel)
    simpa using h
  · refine ⟨⟨isOrientedChart_chart, isProductChart_chart, subset_univ _⟩,
      ⟨fun _ _ => contDiffOn_const, fun z hz => one_orthonormal hz⟩, 1, 1, 0,
      ⟨contDiffOn_const, contDiffOn_const,
        fun z _ => ⟨Submonoid.one_mem _, Submonoid.one_mem _, by simp, by simp⟩⟩,
      fun z _ hpos μ => ?_⟩
    have hA : centralFields.connectionIn chart PUnit.unit z =
        CentralKnot.connection centralLabel z := (components_centralFields hpos _).1
    have hH : centralFields.higgsIn chart PUnit.unit z =
        CentralKnot.higgs diagonalTriple centralLabel z := (components_centralFields hpos _).2
    rw [hA, hH]
    induction μ using Fin.lastCases with
    | last => simp [CentralKnot.higgs, Fin.snoc]
    | cast b =>
      fin_cases b <;>
        simp [CentralKnot.higgs, Fin.snoc, Fin.castPred, Fin.castLT, Matrix.one_apply]
  rw [iUnion_axis] at hK
  obtain ⟨δ, hδ, hxU⟩ := exists_mem_offAxis hx hK
  refine ⟨chartOn (offAxis δ) (isOpen_offAxis δ), PUnit.unit, fun _ => 1,
    source_chartOn.symm ▸ hxU, ⟨isOrientedChart_chartOn, isProductChart_chartOn, subset_univ _⟩,
    ⟨fun _ _ => contDiffOn_const, fun z hz => ⟨by simp, by
      ext a b; simp [gram_chartOn hz, Matrix.one_apply]⟩⟩, 1, 1,
    ‖centralLabel‖ / Real.sqrt δ,
    ⟨contDiffOn_const, contDiffOn_const,
      fun z _ => ⟨Submonoid.one_mem _, Submonoid.one_mem _, by simp, by simp⟩⟩,
    fun z hz hpos μ => ?_⟩
  obtain ⟨h0', h⟩ := mem_domain_chartOn hz
  rw [offAxis, mem_ofPred_eq, co_pt h0'] at h
  have hA : centralFields.connectionIn (chartOn (offAxis δ) (isOpen_offAxis δ)) PUnit.unit z μ =
      CentralKnot.connection centralLabel z μ :=
    (component_chartOn _ hz μ).trans (congrFun (components_centralFields hpos _).1 μ)
  have hH : centralFields.higgsIn (chartOn (offAxis δ) (isOpen_offAxis δ)) PUnit.unit z μ =
      CentralKnot.higgs diagonalTriple centralLabel z μ :=
    (component_chartOn _ hz μ).trans (congrFun (components_centralFields hpos _).2 μ)
  rw [hA, hH]
  obtain ⟨e1, e2⟩ := norm_sub_pole_le (t := diagonalTriple) (H := centralLabel) hδ hpos h μ
  refine ⟨by simpa using e1, le_trans (le_of_eq ?_) (e2.trans_eq (by simp))⟩
  fin_cases μ <;> simp [Fin.snoc, Fin.castLT, Matrix.one_apply]

/-- Along the normal line over the knot every model solution has `s Φ₀ = t₀ + H`. -/
theorem modelHiggs_above {G : Submonoid (Matrix n n ℂ)} {H : Matrix n n ℂ}
    {A Φ : Coord → Fin 4 → Matrix n n ℂ} (hM : IsModelKnotSolution G t H A Φ) {w : Coord}
    (hw : 0 < w 3) (hw1 : w 1 = 0) (hw2 : w 2 = 0) : w 3 • Φ w 0 = t 0 + H := by
  obtain ⟨-, -, -, -, Q, hQc, hQ, -, hform⟩ := hM
  set v : Coord := Pi.single 3 (w 3) with hv
  have hv3 : v 3 = w 3 := by simp [hv]
  have hQv : Q w = Q v := (hQ v (hv3 ▸ hw)).2.2.1 w hv3.symm (by simp [hv, hw1, hw2])
  have heq : ∀ c : ℝ, 0 < c → Q (w + (c - 1) • v) = Q w + Real.log c • (t 0 + H) := fun c hc => by
    have h3 : (w + (c - 1) • v) 3 = c * v 3 := by simp [hv3]; ring
    rw [(hQ (c • v) (by simpa [hv3] using mul_pos hc hw)).2.2.1 (w + (c - 1) • v)
      (by rw [h3]; simp) (by simp [hv, hw1, hw2]), (hQ v (hv3 ▸ hw)).2.2.2 c hc, hQv]
  have hl : HasDerivAt (fun c : ℝ => w + (c - 1) • v) v 1 := by
    simpa using (((hasDerivAt_id (1 : ℝ)).sub_const 1).smul_const v).const_add w
  have hd : HasFDerivAt Q (fderiv ℝ Q w) (w + ((1 : ℝ) - 1) • v) := by
    rw [sub_self, zero_smul, add_zero]
    exact ((hQc.differentiableOn (by simp)).differentiableAt
      ((isOpen_lt continuous_const (continuous_apply 3)).mem_nhds hw)).hasFDerivAt
  have h1 := hd.comp_hasDerivAt (1 : ℝ) hl
  have h2 : HasDerivAt (fun c : ℝ => Q w + Real.log c • (t 0 + H)) (t 0 + H) 1 :=
    (((Real.hasDerivAt_log one_ne_zero).smul_const (t 0 + H)).const_add (Q w)).congr_deriv
      (by rw [inv_one, one_smul])
  have := h1.unique (h2.congr_of_eventuallyEq
    (eventually_of_mem (isOpen_Ioi.mem_nhds (one_pos (α := ℝ))) fun c hc => heq c hc))
  rw [(hform w hw).1.2.2.2.2.2, ← map_smul, show w 3 • (Pi.single 3 1 : Coord) = v by
    funext i; by_cases h : i = 3 <;> simp [hv, h]]
  exact this

/-- **Non-example: the direction of a knot is seen**: the model of the label `i` is no knot pole
of that label along the axis run backwards, the label not being its own dual. -/
theorem not_isKnotPole_centralFields_reversed :
    ¬ IsKnotPole metric HalfSpace.orientation diagonalTriple ![axis]
      (-KnotLines.alongAxis 1) ![centralLabel] centralFields := by
  rintro ⟨-, ε, hε, -, h⟩
  obtain ⟨φ, i, e, A₀, Φ₀, hx, hK, -, he1, hd, hM, ⟨hφ, hp, -⟩, -, u, v, C, ⟨hu, hv, huv⟩, hb⟩ :=
    h 0 (param chart 0) (by simp [axis, co_pt (z := (0 : Coord)) le_rfl])
  set f := CentralKnot.higgs diagonalTriple centralLabel with hf
  set z := coords φ (param chart 0) with hzdef
  have hz : z ∈ domain φ := coords_mem_domain hx
  have h3 : z 3 = 0 := coords_zero hφ.1 hx
  have hax : param φ z ∈ axis := by
    rw [hzdef, param_coords hx]; simp [axis, co_pt (z := (0 : Coord)) le_rfl]
  obtain ⟨hz1, hz2, -⟩ := (hK _ hx).1 (by simp [axis, co_pt (z := (0 : Coord)) le_rfl])
  rw [← hzdef] at hz1 hz2
  obtain ⟨c, hc, hcd⟩ := hd z hz hax
  set J := jacobianWithin φ z with hJdef
  have hrow : ∀ ν, c * J 0 ν = if ν = 0 then -1 else 0 := by
    have e : reorder (Pi.single 0 (-1) : Coord) =
        reorder (c • ∑ ν, J 0 ν • (Pi.single ν 1 : Coord)) := by
      rw [map_smul, map_sum]
      simp only [map_smul]
      rw [← frame_eq_jacobianWithin hφ.1 hz 0, Pi.single_neg, map_neg]
      exact hcd
    intro ν
    have := congrFun (reorder.injective e) ν
    simp [Finset.sum_apply, Pi.single_apply] at this
    exact this.symm
  have hlt : Tendsto (fun s : ℝ => z + s • normal) (𝓝[>] 0) (𝓝[domain φ] z) := by
    refine tendsto_nhdsWithin_iff.2
      ⟨?_, (eventually_mem_domain hz h3).mono fun s hs => hs.1⟩
    have hcs : Continuous fun s : ℝ => z + s • normal := by fun_prop
    simpa using (hcs.tendsto 0).mono_left nhdsWithin_le_nhds
  set q : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun s =>
    v (z + s • normal) * centralFields.higgsIn φ i (z + s • normal) 0 * u (z + s • normal) with hq
  set L := ∑ c : Fin 3, J 0 c.castSucc • f normal c.castSucc with hL
  have hlim : Tendsto (fun s => s • q s) (𝓝[>] 0) (𝓝 (v z * L * u z)) := by
    refine ((((hv z hz).continuousWithinAt.tendsto.comp hlt).mul
      (tendsto_smul_higgsIn (f := f) (fun w hw i => (components_centralFields hw i).2)
        (fun c hc w => CentralKnot.higgs_smul hc w)
        ((contDiffOn_higgs.continuousOn).continuousAt ((isOpen_lt
          continuous_const (continuous_apply 3)).mem_nhds (by simp [normal])))
        (by simp [hf, CentralKnot.higgs]) hφ hp hx i 0)).mul
        ((hu z hz).continuousWithinAt.tendsto.comp hlt)).congr fun s => ?_
    simp only [hq, Function.comp_apply, smul_mul_assoc, mul_smul_comm]
    rfl
  have hkey : v z * L * u z = diagonalTriple 0 + centralLabel := by
    refine tendsto_nhds_unique hlim (tendsto_of_bound (C := C) hε ?_)
    filter_upwards [eventually_mem_domain hz h3, self_mem_nhdsWithin] with s hs (hs0 : 0 < s)
    have hi : Fin.init (z + s • normal) = Fin.init z := funext fun a => by
      simp [normal, Fin.init, Pi.single_eq_of_ne (show a.castSucc ≠ (3 : Fin 4) from
        (Fin.castSucc_lt_last a).ne)]
    have hpw : (z + s • normal) 3 = s := by simp [normal, h3]
    have h := (hb _ hs.1 hs.2 (0 : Fin 3).castSucc).2
    rw [Fin.snoc_castSucc, hi, he1 z hz hax] at h
    have hm := modelHiggs_above hM (w := z + s • normal) hs.2 (by simp [normal, hz1])
      (by simp [normal, hz2])
    rw [hpw] at hm h
    have hΦ : Φ₀ (z + s • normal) 0 = s⁻¹ • (diagonalTriple 0 + centralLabel) := by
      rw [eq_inv_smul_iff₀ hs0.ne', hm]; simp
    simpa [hq, Matrix.one_apply, hΦ] using h
  have htr := congrArg (fun M => M.trace.im) hkey
  simp only [Matrix.trace_mul_comm (v z * L), ← mul_assoc, (huv z hz).2.2.1, one_mul] at htr
  have r0 := hrow 0
  have r1 := hrow 1
  have r2 := hrow 2
  simp at r0 r1 r2
  simp [hL, hf, CentralKnot.higgs, normal, radius, sqDist, Fin.sum_univ_three, Matrix.trace_fin_two,
    diagonalTriple, SU2Rep.su2Mat, centralLabel, r1.resolve_left hc.ne',
    r2.resolve_left hc.ne'] at htr
  nlinarith

end Central

end KapustinWitten.KnotConditionSanity

end

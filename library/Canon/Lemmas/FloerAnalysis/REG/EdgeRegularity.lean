/-
A continuous solution with the boundary condition on the edge is smooth up to the edge.
-/
import Canon.Lemmas.FloerAnalysis.REG.Bootstrap
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Regularity at a point of the edge

A solution of `∂u/∂s + A (z, u) ∂u/∂t = B (z, u)` that is continuous up to the edge `s = 0`,
smooth inside and in the kernel of `P` on the edge is smooth up to the edge near a point at which
`v ↦ (P v, P (A v))` is injective.
-/

open Set Filter Metric
open scoped ContDiff Topology

namespace FloerAnalysis

variable {X E W : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Near an operator `T` for which `v ↦ (P v, P (T v))` is injective these maps are uniformly
injective. -/
theorem exists_injective_bound_near [FiniteDimensional ℝ E] (P : E →L[ℝ] W) {T : E →L[ℝ] E}
    (hT : ∀ v, P v = 0 → P (T v) = 0 → v = 0) :
    ∃ δ > 0, ∃ c ≥ (0 : ℝ), ∀ S : E →L[ℝ] E, ‖S - T‖ < δ →
      ∀ v, ‖v‖ ≤ c * (‖P v‖ + ‖P (S v)‖) := by
  set Φ : E →L[ℝ] W × W := P.prod (P.comp T)
  have hker : Φ.toLinearMap.ker = ⊥ := LinearMap.ker_eq_bot'.2 fun v hv =>
    hT v (congrArg Prod.fst hv) (congrArg Prod.snd hv)
  obtain ⟨K, hK, hΦ⟩ := Φ.toLinearMap.exists_antilipschitzWith hker
  have hKv : ∀ v, ‖v‖ ≤ K * ‖Φ v‖ := fun v => by
    simpa using hΦ.le_mul_dist v 0
  refine ⟨1 / (2 * (K * ‖P‖ + 1)), by positivity, 2 * K, by positivity, fun S hS v => ?_⟩
  have h1 : ‖P (T v)‖ ≤ ‖P (S v)‖ + ‖P‖ * (1 / (2 * (K * ‖P‖ + 1))) * ‖v‖ := by
    have h2 : ‖P ((S - T) v)‖ ≤ ‖P‖ * (1 / (2 * (K * ‖P‖ + 1))) * ‖v‖ :=
      calc ‖P ((S - T) v)‖ ≤ ‖P‖ * ‖(S - T) v‖ := P.le_opNorm _
        _ ≤ ‖P‖ * (‖S - T‖ * ‖v‖) := by gcongr; exact (S - T).le_opNorm v
        _ ≤ ‖P‖ * (1 / (2 * (K * ‖P‖ + 1)) * ‖v‖) := by gcongr
        _ = _ := by ring
    have h3 : P (T v) = P (S v) - P ((S - T) v) := by simp
    rw [h3]
    exact (norm_sub_le _ _).trans (by linarith)
  have h4 : ‖Φ v‖ ≤ ‖P v‖ + ‖P (T v)‖ := by
    rw [show Φ v = (P v, P (T v)) from rfl, Prod.norm_mk]
    exact max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)
  have h5 : (K : ℝ) * ‖P‖ * (1 / (2 * (K * ‖P‖ + 1))) ≤ 1 / 2 := by
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  have h6 := hKv v
  have h7 : (K : ℝ) * ‖P (T v)‖ ≤ K * ‖P (S v)‖ + 1 / 2 * ‖v‖ :=
    calc (K : ℝ) * ‖P (T v)‖ ≤ K * (‖P (S v)‖ + ‖P‖ * (1 / (2 * (K * ‖P‖ + 1))) * ‖v‖) := by
          gcongr
      _ = K * ‖P (S v)‖ + K * ‖P‖ * (1 / (2 * (K * ‖P‖ + 1))) * ‖v‖ := by ring
      _ ≤ _ := by gcongr
  nlinarith [mul_le_mul_of_nonneg_left h4 K.coe_nonneg]

/-- Near a compact set of injective points the operators are uniformly injective. -/
theorem exists_isOpen_injective_bound [FiniteDimensional ℝ E] (P : E →L[ℝ] W)
    {A : X → E →L[ℝ] E} {D K : Set X} (hA : ContinuousOn A D) (hK : IsCompact K) (hKD : K ⊆ D)
    (hinj : ∀ x ∈ K, ∀ v, P v = 0 → P (A x v) = 0 → v = 0) :
    ∃ U, IsOpen U ∧ K ⊆ U ∧ ∃ c ≥ (0 : ℝ), ∀ x ∈ U ∩ D, ∀ v,
      ‖v‖ ≤ c * (‖P v‖ + ‖P (A x v)‖) := by
  refine hK.induction_on (p := fun s => ∃ U, IsOpen U ∧ s ⊆ U ∧ ∃ c ≥ (0 : ℝ), ∀ x ∈ U ∩ D,
    ∀ v, ‖v‖ ≤ c * (‖P v‖ + ‖P (A x v)‖))
    ⟨∅, isOpen_empty, Subset.rfl, 0, le_rfl, fun x hx => absurd hx.1 (notMem_empty x)⟩
    (fun s t hst ⟨U, hU, hsU, h⟩ => ⟨U, hU, hst.trans hsU, h⟩) ?_ fun x hx => ?_
  · rintro s t ⟨U, hU, hsU, c, hc, h⟩ ⟨V, hV, htV, d, hd, h'⟩
    refine ⟨U ∪ V, hU.union hV, union_subset_union hsU htV, max c d, hc.trans (le_max_left _ _),
      fun x hx v => ?_⟩
    rcases hx.1 with hx1 | hx1
    · exact (h x ⟨hx1, hx.2⟩ v).trans (by gcongr; exact le_max_left _ _)
    · exact (h' x ⟨hx1, hx.2⟩ v).trans (by gcongr; exact le_max_right _ _)
  · obtain ⟨δ, hδ, c, hc, h⟩ := exists_injective_bound_near P (hinj x hx)
    obtain ⟨U, hU, hxU, hUD⟩ := mem_nhdsWithin.1
      (hA x (hKD hx) (Metric.ball_mem_nhds (A x) hδ))
    exact ⟨U, mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hxU), U, hU, Subset.rfl, c, hc,
      fun y hy => h _ (by simpa [← dist_eq_norm] using hUD hy)⟩

/-- A solution of `∂u/∂s + A (z, u) ∂u/∂t = B (z, u)` on the half rectangle that is continuous up
to the boundary, smooth inside and in the kernel of `P` on the edge `s = 0` is smooth up to the
edge near the origin, if `v ↦ (P v, P (A v))` is injective there. -/
theorem exists_contDiffOn_closedRect [FiniteDimensional ℝ E] [FiniteDimensional ℝ W]
    {P : E →L[ℝ] W} {O : Set E} (hO : IsOpen O) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {A : (ℝ × ℝ) × E → E →L[ℝ] E} {B : (ℝ × ℝ) × E → E} {u : ℝ × ℝ → E}
    (hA : ContDiffOn ℝ ∞ A (closedRect a b ×ˢ O))
    (hB : ContDiffOn ℝ ∞ B (closedRect a b ×ˢ O))
    (hsq : ∀ x ∈ closedRect a b ×ˢ O, ∀ v, A x (A x v) = -v)
    (hinj : ∀ v, P v = 0 → P (A ((0, 0), u (0, 0)) v) = 0 → v = 0)
    (hu : ContinuousOn u (closedRect a b)) (hmem : MapsTo u (closedRect a b) O)
    (hsm : ContDiffOn ℝ ∞ u (openRect a b))
    (heq : ∀ z ∈ openRect a b,
      dirDeriv (1, 0) u z + A (z, u z) (dirDeriv (0, 1) u z) = B (z, u z))
    (hedge : ∀ t ∈ Icc (-b) b, P (u (0, t)) = 0) :
    ∃ r > 0, ContDiffOn ℝ ∞ u (closedRect r r) := by
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ closedRect a b :=
    ⟨⟨le_rfl, ha.le⟩, by linarith, hb.le⟩
  set x₀ := u (0, 0) with hx₀
  obtain ⟨U, hU, hKU, c, hc, hbound⟩ := exists_isOpen_injective_bound P hA.continuousOn
    (isCompact_singleton (x := (((0 : ℝ), (0 : ℝ)), x₀)))
    (singleton_subset_iff.2 ⟨h00, hmem h00⟩) (fun x hx => by rwa [mem_singleton_iff.1 hx])
  obtain ⟨δ₁, hδ₁, hUb⟩ := Metric.isOpen_iff.1 hU _ (singleton_subset_iff.1 hKU)
  obtain ⟨δ₂, hδ₂, hOb⟩ := Metric.isOpen_iff.1 hO _ (hmem h00)
  obtain ⟨δ, hδ, hδ1, hδ2⟩ : ∃ δ > 0, δ < δ₁ ∧ δ < δ₂ :=
    ⟨min δ₁ δ₂ / 2, by positivity, (half_lt_self (by positivity)).trans_le (min_le_left _ _),
      (half_lt_self (by positivity)).trans_le (min_le_right _ _)⟩
  obtain ⟨ε, hε, hεu⟩ := Metric.continuousWithinAt_iff.1 (hu _ h00) δ hδ
  obtain ⟨r₀, hr₀, hra, hrb, hrε, hrδ⟩ :
      ∃ r₀ > 0, r₀ ≤ a ∧ r₀ ≤ b ∧ r₀ < ε ∧ r₀ < δ₁ := by
    refine ⟨min (min a b) (min ε δ₁) / 2, by positivity, ?_, ?_, ?_, ?_⟩ <;>
      linarith [min_le_left (min a b) (min ε δ₁), min_le_right (min a b) (min ε δ₁),
        min_le_left a b, min_le_right a b, min_le_left ε δ₁, min_le_right ε δ₁,
        lt_min (lt_min ha hb) (lt_min hε hδ₁)]
  have hrect : closedRect r₀ r₀ ⊆ closedRect a b := closedRect_mono hra hrb
  have hnear : ∀ z ∈ closedRect r₀ r₀, dist z (0, 0) ≤ r₀ := fun z hz => by
    rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
    exact ⟨abs_le.2 ⟨by linarith [hz.1.1], hz.1.2⟩, abs_le.2 hz.2⟩
  have hmaps : MapsTo u (closedRect r₀ r₀) (ball x₀ δ) := fun z hz =>
    hεu (hrect hz) ((hnear z hz).trans_lt hrε)
  have hballO : closedBall x₀ δ ⊆ O := (closedBall_subset_ball hδ2).trans hOb
  have hsub : closedRect r₀ r₀ ×ˢ closedBall x₀ δ ⊆ closedRect a b ×ˢ O := Set.prod_mono hrect hballO
  have hsub' : closedRect r₀ r₀ ×ˢ ball x₀ δ ⊆ closedRect a b ×ˢ O :=
    (Set.prod_mono Subset.rfl ball_subset_closedBall).trans hsub
  have hs := uniqueDiffOn_closedRect_prod hr₀ hr₀ (isOpen_ball (x := x₀) (ε := δ))
  have hbd : ∀ {Z : Type _} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {f : (ℝ × ℝ) × E → Z},
      ContDiffOn ℝ ∞ f (closedRect a b ×ˢ O) →
      HasUniformDerivBounds ⊤ (fun _ : Unit => f) (closedRect r₀ r₀ ×ˢ ball x₀ δ) :=
    fun hf => HasUniformDerivBounds.of_contDiffOn_isCompact hf
      (uniqueDiffOn_closedRect_prod ha hb hO)
      (isCompact_closedRect.prod (isCompact_closedBall x₀ δ)) hsub
      (Set.prod_mono Subset.rfl ball_subset_closedBall) hs
  have h : IsEdgeFamily P (ball x₀ δ) r₀ r₀ (fun _ : Unit => A) (fun _ => B) (fun _ => u) :=
    { pos_left := hr₀
      pos_right := hr₀
      isOpen_range := isOpen_ball
      convex_range := convex_ball _ _
      isBounded_range := isBounded_ball
      coeff := hbd hA
      inhom := hbd hB
      sq_apply := fun _ x hx => hsq x (hsub' hx)
      injective_bound := ⟨c, fun _ x hx => hbound x ⟨hUb (by
        rw [mem_ball, Prod.dist_eq]
        exact max_lt ((hnear _ hx.1).trans_lt hrδ) ((mem_ball.1 hx.2).trans hδ1)), hsub' hx⟩⟩
      continuousOn := fun _ => hu.mono hrect
      mapsTo := fun _ => hmaps
      contDiffOn := fun _ => hsm.mono (openRect_mono hra hrb)
      equation := fun _ z hz => heq z (openRect_mono hra hrb hz)
      boundary := fun _ t ht => hedge t (Icc_subset_Icc (neg_le_neg hrb) hrb ht) }
  obtain ⟨η, hη, L, hL⟩ := h.exists_gradient_bound_of_small
  have hP0 : P x₀ = 0 := hedge 0 ⟨by linarith, hb.le⟩
  obtain ⟨ε', hε', hPu⟩ := Metric.continuousWithinAt_iff.1
    (P.continuous.comp_continuousOn hu _ h00) η hη
  obtain ⟨r, hr, hrr₀, hrε', hr1⟩ : ∃ r > 0, r ≤ r₀ ∧ r < ε' ∧ r ≤ 1 := by
    refine ⟨min (min r₀ 1) (ε' / 2), by positivity, ?_, ?_, ?_⟩ <;>
      linarith [min_le_left (min r₀ 1) (ε' / 2), min_le_right (min r₀ 1) (ε' / 2),
        min_le_left r₀ 1, min_le_right r₀ 1]
  have hgrad := hL () 0 r hr hr1 hrr₀ (by simpa using hrr₀) fun z hz => by
    rw [zero_sub, zero_add] at hz
    have hz' : z ∈ closedRect r₀ r₀ := closedRect_mono hrr₀ hrr₀ hz
    have hd : dist z (0, 0) ≤ r := by
      rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
      exact ⟨abs_le.2 ⟨by linarith [hz.1.1], hz.1.2⟩, abs_le.2 hz.2⟩
    have := hPu (hrect hz') (hd.trans_lt hrε')
    rw [Function.comp_apply, Function.comp_apply, show P (u (0, 0)) = 0 from hP0,
      dist_zero_right] at this
    exact this.le
  have hgrad' : ∀ i : Unit, ∀ z ∈ openRect (r / 2) (r / 2), ‖fderiv ℝ u z‖ ≤ L / r :=
    fun _ z hz => hgrad z (by rw [zero_sub, zero_add]; exact hz)
  refine ⟨r / 4, by positivity, ?_⟩
  exact ((h.mono (by positivity) (by linarith) (by positivity)
    (by linarith : r / 2 ≤ r₀)).hasUniformDerivBounds hgrad' (by positivity)
    (by linarith : r / 4 < r / 2) (by positivity) (by linarith : r / 4 < r / 2)).1 ()

end FloerAnalysis

/-
A solution of finite energy has a limit at an isolated puncture.
-/
import Canon.Lemmas.FloerAnalysis.REG.Removal.ChartEquation
import Canon.Lemmas.FloerAnalysis.REG.Removal.GradientDecay
import Canon.Lemmas.FloerAnalysis.REG.Removal.Movement
import Canon.Lemmas.FloerAnalysis.REG.Removal.PolarEnd
import Canon.Lemmas.FloerAnalysis.REG.Removal.TamingForm

/-!
# The limit at a puncture

In logarithmic polar coordinates about a puncture, inside or on an edge of the strip, a solution
becomes a map of a half infinite rectangle whose two sides are glued or lie in one boundary set.
Its derivatives tend to zero along the rectangle, since the gradient is small compared with the
inverse of the distance.  Near any limit value a constant form tames it in a chart, so it moves by
at most a constant times the bound of its derivatives: the limit value is its limit.

## Main results

* `FloerAnalysis.exists_polar_coordinates_puncture`: the coordinates.
* `FloerAnalysis.IsStripSolution.exists_tendsto_puncture`: the limit.
-/

open Set Metric Filter MeasureTheory
open scoped Manifold ContDiff Topology Real

namespace FloerAnalysis

/-- Logarithmic polar coordinates about a point `z₀` of the closed strip: late times go into the
part of the strip in the neighbourhood `D`, every other point of the strip is reached, and the
two sides are glued or lie on the line through `z₀`, which is then an edge. -/
theorem exists_polar_coordinates_puncture {D : Set (ℝ × ℝ)} (hD : IsOpen D) {z₀ : ℝ × ℝ}
    (hz : z₀ ∈ D ∩ Icc (0 : ℝ) 1 ×ˢ univ) :
    ∃ κ θ₀ t₁ : ℝ, 0 < κ ∧
      (∀ p : ℝ × ℝ, p.1 ∈ Icc (0 : ℝ) 1 → t₁ ≤ p.2 →
        polarMap z₀ κ θ₀ p ∈ (D \ {z₀}) ∩ Icc (0 : ℝ) 1 ×ˢ univ) ∧
      (∀ w ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), w ≠ z₀ →
        ∃ p : ℝ × ℝ, p.1 ∈ Icc (0 : ℝ) 1 ∧ polarMap z₀ κ θ₀ p = w) ∧
      ((∀ t, polarMap z₀ κ θ₀ (0, t) = polarMap z₀ κ θ₀ (1, t)) ∨
        ((z₀.1 = 0 ∨ z₀.1 = 1) ∧ ∀ t, (polarMap z₀ κ θ₀ (0, t)).1 = z₀.1 ∧
          (polarMap z₀ κ θ₀ (1, t)).1 = z₀.1)) := by
  obtain ⟨hzD, ⟨h0, h1⟩, -⟩ := hz
  obtain ⟨R, hR, hRD⟩ := Metric.isOpen_iff.1 hD z₀ hzD
  have hlate : ∀ κ : ℝ, 0 < κ → ∀ m : ℝ, 0 < m → ∀ θ₀ : ℝ, ∀ p : ℝ × ℝ,
      -Real.log m / κ < p.2 → dist (polarMap z₀ κ θ₀ p) z₀ < m := fun κ hκ m hm θ₀ p hp => by
    refine (dist_polarMap.1).trans_lt ?_
    rw [← Real.exp_log hm, Real.exp_lt_exp]
    rw [div_lt_iff₀ hκ] at hp
    linarith
  rcases eq_or_lt_of_le h0 with e0 | e0
  · refine ⟨π, -(π / 2), -Real.log (min R 1) / π + 1, Real.pi_pos, fun p hp1 hp2 => ?_,
      fun w hw hne => exists_polarMap_eq_right hne (e0 ▸ hw.1.1),
      Or.inr ⟨Or.inl e0.symm, fun t => ⟨?_, ?_⟩⟩⟩
    · have hd := hlate π Real.pi_pos _ (lt_min hR one_pos) (-(π / 2)) p (by linarith)
      refine ⟨⟨hRD (hd.trans_le (min_le_left _ _)), polarMap_ne⟩, ⟨?_, ?_⟩, mem_univ _⟩
      · have hsin : 0 ≤ Real.sin (π * p.1) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hp1.1)
            (mul_le_of_le_one_right Real.pi_pos.le hp1.2)
        simp only [polarMap, ← sub_eq_add_neg, Real.cos_sub_pi_div_two, ← e0, zero_add]
        positivity
      · rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, ← e0, sub_zero, abs_lt] at hd
        linarith [hd.1.2, min_le_right R 1]
    · simp [polarMap]
    · simp [polarMap, show π + -(π / 2) = π / 2 by ring]
  rcases eq_or_lt_of_le h1 with e1 | e1
  · refine ⟨π, π / 2, -Real.log (min R 1) / π + 1, Real.pi_pos, fun p hp1 hp2 => ?_,
      fun w hw hne => exists_polarMap_eq_left hne (e1.symm ▸ hw.1.2),
      Or.inr ⟨Or.inr e1, fun t => ⟨?_, ?_⟩⟩⟩
    · have hd := hlate π Real.pi_pos _ (lt_min hR one_pos) (π / 2) p (by linarith)
      refine ⟨⟨hRD (hd.trans_le (min_le_left _ _)), polarMap_ne⟩, ⟨?_, ?_⟩, mem_univ _⟩
      · rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, e1, abs_lt] at hd
        linarith [hd.1.1, min_le_right R 1]
      · have hsin : 0 ≤ Real.sin (π * p.1) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hp1.1)
            (mul_le_of_le_one_right Real.pi_pos.le hp1.2)
        simp only [polarMap, Real.cos_add_pi_div_two, e1]
        nlinarith [Real.exp_pos (-π * p.2)]
    · simp [polarMap]
    · simp [polarMap, Real.cos_add_pi_div_two]
  · refine ⟨2 * π, 0, -Real.log (min R (min z₀.1 (1 - z₀.1))) / (2 * π) + 1, Real.two_pi_pos,
      fun p _ hp2 => ?_, fun w _ hne => exists_polarMap_eq_full hne,
      Or.inl fun t => by simp [polarMap]⟩
    have hd := hlate _ Real.two_pi_pos _ (lt_min hR (lt_min e0 (sub_pos.2 e1))) 0 p (by linarith)
    refine ⟨⟨hRD (hd.trans_le (min_le_left _ _)), polarMap_ne⟩, ?_, mem_univ _⟩
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, abs_lt] at hd
    have hm := min_le_right R (min z₀.1 (1 - z₀.1))
    constructor <;> linarith [hd.1.1, hd.1.2, min_le_left z₀.1 (1 - z₀.1),
      min_le_right z₀.1 (1 - z₀.1)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ}

/-- On a side that goes into a subspace the time derivative lies in the subspace. -/
theorem rectDeriv_mem_of_edge [FiniteDimensional ℝ E] {u : ℝ × ℝ → E} {L : Submodule ℝ E}
    (hab : a < b) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc a b)
    (hu : DifferentiableWithinAt ℝ u (timeRect a b) (s, t))
    (hL : ∀ τ ∈ Icc a b, u (s, τ) ∈ L) : rectDeriv u a b (0, 1) (s, t) ∈ L := by
  have hd : HasDerivWithinAt (fun τ => u (s, τ)) (rectDeriv u a b (0, 1) (s, t)) (Icc a b) t :=
    hu.hasFDerivWithinAt.comp_hasDerivWithinAt t
      ((hasDerivWithinAt_const t (Icc a b) s).prodMk (hasDerivWithinAt_id t (Icc a b)))
      fun τ hτ => ⟨hs, hτ⟩
  have : (𝓝[Icc a b \ {t}] t).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot]
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · exact closure_mono (show Ioo a t ⊆ Icc a t \ {t} from fun τ hτ =>
          ⟨Ioo_subset_Icc_self hτ, hτ.2.ne⟩)
        (by rw [closure_Ioo hab.ne]; exact ht)
    · exact closure_mono (show Ioo t b ⊆ Icc a b \ {t} from fun τ hτ =>
          ⟨⟨ht.1.trans hτ.1.le, hτ.2.le⟩, hτ.1.ne'⟩)
        (by rw [closure_Ioo hlt.ne]; exact left_mem_Icc.2 hlt.le)
  refine L.closed_of_finiteDimensional.mem_of_tendsto (hasDerivWithinAt_iff_tendsto_slope.1 hd) ?_
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  rw [slope_def_module]
  exact L.smul_mem _ (L.sub_mem (hL τ hτ.1) (hL t ht))

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {T₀ T₁ : Set X} {e : X → W} {ι : Type*}
  {J : ι → ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {i : ι}
  {D : Set (ℝ × ℝ)} {v : ℝ × ℝ → X} {z₀ : ℝ × ℝ} {κ θ₀ : ℝ}

/-- In a chart, in polar coordinates, a rectangle of a solution with values where a constant form
tames the structure is tamed by the form, and its derivatives are those of the solution after
those of the coordinates. -/
theorem IsStripSolution.isTamedRect_polar [FiniteDimensional ℝ E]
    (hJ : IsStructureFamily T₀ T₁ J) (hv : IsStripSolution T₀ T₁ (J i) D v)
    {φ : OpenPartialHomeomorph X E} (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X)
    {Ω : E →L[ℝ] E →L[ℝ] ℝ} (hΩ : ∀ x, Ω x x = 0) {L : Submodule ℝ E}
    (hΩL : ∀ x ∈ L, ∀ y ∈ L, Ω x y = 0) {c M : ℝ} (hc : 0 < c) (hab : a < b)
    (hmem : ∀ p ∈ timeRect a b, polarMap z₀ κ θ₀ p ∈ D ∩ Icc (0 : ℝ) 1 ×ˢ univ)
    (hsrc : ∀ p ∈ timeRect a b, v (polarMap z₀ κ θ₀ p) ∈ φ.source)
    (htame : ∀ p ∈ timeRect a b, ‖chartCoeff φ (J i)
        (polarMap z₀ κ θ₀ p, φ (v (polarMap z₀ κ θ₀ p)))‖ ≤ M ∧
      ∀ x, c * ‖x‖ ^ 2 ≤ Ω x (chartCoeff φ (J i)
        (polarMap z₀ κ θ₀ p, φ (v (polarMap z₀ κ θ₀ p))) x))
    (hedge : (∀ t, polarMap z₀ κ θ₀ (0, t) = polarMap z₀ κ θ₀ (1, t)) ∨
      ∀ t ∈ Icc a b, φ (v (polarMap z₀ κ θ₀ (0, t))) ∈ L ∧
        φ (v (polarMap z₀ κ θ₀ (1, t))) ∈ L) :
    IsTamedRect Ω (c / (1 + M ^ 2)) a b (φ ∘ v ∘ polarMap z₀ κ θ₀) ∧
      ∀ p ∈ timeRect a b, ∀ d, rectDeriv (φ ∘ v ∘ polarMap z₀ κ θ₀) a b d p =
        fderivWithin ℝ (φ ∘ v) (Icc (0 : ℝ) 1 ×ˢ univ) (polarMap z₀ κ θ₀ p)
          (fderiv ℝ (polarMap z₀ κ θ₀) p d) := by
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  set Φ := polarMap z₀ κ θ₀ with hΦ
  have hΦd : ∀ p, HasFDerivAt Φ (fderiv ℝ Φ p) p := fun p =>
    ((contDiff_polarMap (n := 1)).differentiable one_ne_zero p).hasFDerivAt
  have hw : ∀ p ∈ timeRect a b, HasFDerivWithinAt (φ ∘ v ∘ Φ)
      ((fderivWithin ℝ (φ ∘ v) S (Φ p)).comp (fderiv ℝ Φ p)) (timeRect a b) p := fun p hp =>
    ((hv.contDiffWithinAt_chart hφ (hmem p hp).1 (hmem p hp).2
      (hsrc p hp)).differentiableWithinAt (by simp)).hasFDerivWithinAt.comp p
      (hΦd p).hasFDerivWithinAt fun q hq => (hmem q hq).2
  have hder : ∀ p ∈ timeRect a b, ∀ d, rectDeriv (φ ∘ v ∘ Φ) a b d p =
      fderivWithin ℝ (φ ∘ v) S (Φ p) (fderiv ℝ Φ p d) := fun p hp d => by
    rw [rectDeriv, (hw p hp).fderivWithin
      (((uniqueDiffOn_Icc one_pos).prod (uniqueDiffOn_Icc hab)) p hp)]
    rfl
  refine ⟨⟨hab, by positivity, fun p hp => ?_, hΩ, fun t ht => ?_, fun t ht => ?_,
    fun p hp => ?_⟩, hder⟩
  · exact ((hv.contDiffWithinAt_chart hφ (hmem p hp).1 (hmem p hp).2 (hsrc p hp)).of_le
      (WithTop.coe_le_coe.2 le_top)).comp p contDiff_polarMap.contDiffWithinAt
      fun q hq => (hmem q hq).2
  · rcases hedge with hper | hedge
    · have hd : fderiv ℝ Φ (1, t) (0, 1) = fderiv ℝ Φ (0, t) (0, 1) := by
        have h : ∀ s : ℝ, HasDerivAt (fun τ => Φ (s, τ)) (fderiv ℝ Φ (s, t) (0, 1)) t := fun s =>
          (hΦd (s, t)).comp_hasDerivAt t ((hasDerivAt_const t s).prodMk (hasDerivAt_id' t))
        have h0 := h 0
        simp only [hper] at h0
        exact (h 1).unique h0
      rw [hder _ ⟨right_mem_Icc.2 zero_le_one, ht⟩, hder _ ⟨left_mem_Icc.2 zero_le_one, ht⟩,
        hd, show Φ (1, t) = Φ (0, t) from (hper t).symm]
      simp only [Function.comp_apply, hper t]
    · simp only [Function.comp_apply]
      rw [hΩL _ (hedge t ht).2 _ (rectDeriv_mem_of_edge hab (right_mem_Icc.2 zero_le_one) ht
          (hw _ ⟨right_mem_Icc.2 zero_le_one, ht⟩).differentiableWithinAt
          fun τ hτ => (hedge τ hτ).2),
        hΩL _ (hedge t ht).1 _ (rectDeriv_mem_of_edge hab (left_mem_Icc.2 zero_le_one) ht
          (hw _ ⟨left_mem_Icc.2 zero_le_one, ht⟩).differentiableWithinAt
          fun τ hτ => (hedge τ hτ).1)]
  · rcases hedge with hper | hedge
    · simp only [Function.comp_apply, hper t, hΩ]
    · exact hΩL _ (hedge t ht).1 _ (hedge t ht).2
  · obtain ⟨hM, ht⟩ := htame p hp
    have hzero := hv.fderivWithin_chart_equation hJ hφ (hmem p hp).1 (hmem p hp).2 (hsrc p hp)
    have hsq : ∀ x, chartCoeff φ (J i) (Φ p, φ (v (Φ p)))
        (chartCoeff φ (J i) (Φ p, φ (v (Φ p))) x) = -x :=
      chartCoeff_sq hφ (φ.map_source (hsrc p hp)) (hJ.sq_apply i _ (hmem p hp).2 _)
    rw [hder p hp, hder p hp, apply_fderiv_polarMap_equation hsq hzero]
    set x := fderivWithin ℝ (φ ∘ v) S (Φ p) (fderiv ℝ Φ p (1, 0))
    set A := chartCoeff φ (J i) (Φ p, φ (v (Φ p)))
    have hAx : ‖A x‖ ^ 2 ≤ M ^ 2 * ‖x‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) ((A.le_opNorm x).trans
        (mul_le_mul_of_nonneg_right hM (norm_nonneg _))) 2
    refine le_trans ?_ (ht x)
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) hc.le

/-- In polar coordinates about a puncture at which the gradient is small compared with the
inverse of the distance, a solution with values in a compact set has a limit, if its two sides
are glued or go into one closed set that is straightened by charts in which the subspace is
totally real. -/
theorem IsStripSolution.exists_polar_limit [FiniteDimensional ℝ E]
    (hT : IsStripTarget (E := E) T₀ T₁ e) (hJ : IsStructureFamily T₀ T₁ J)
    (hv : IsStripSolution T₀ T₁ (J i) D v) (hz : z₀ ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))
    {K : Set X} (hK : IsCompact K)
    (hvK : ∀ w ∈ D ∩ Icc (0 : ℝ) 1 ×ˢ univ, v w ∈ K)
    (hdec : ∀ η > 0, ∃ δ > 0, ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), w ≠ z₀ → dist w z₀ < δ →
      dist w z₀ * ‖fderivWithin ℝ (e ∘ v) (Icc (0 : ℝ) 1 ×ˢ univ) w‖ ≤ η)
    (hκ : 0 < κ) {t₁ : ℝ}
    (hmem : ∀ p : ℝ × ℝ, p.1 ∈ Icc (0 : ℝ) 1 → t₁ ≤ p.2 →
      polarMap z₀ κ θ₀ p ∈ D ∩ Icc (0 : ℝ) 1 ×ˢ univ)
    (hedge : (∀ t, polarMap z₀ κ θ₀ (0, t) = polarMap z₀ κ θ₀ (1, t)) ∨
      ∃ T : Set X, IsClosed T ∧ (∀ t ≥ t₁,
          v (polarMap z₀ κ θ₀ (0, t)) ∈ T ∧ v (polarMap z₀ κ θ₀ (1, t)) ∈ T) ∧
        ∀ x ∈ T, ∃ (φ : OpenPartialHomeomorph X E) (L : Submodule ℝ E), x ∈ φ.source ∧
          IsStraightened φ L T ∧ ∀ y ∈ L, chartCoeff φ (J i) (z₀, φ x) y ∈ L → y = 0) :
    ∃ q, ∀ U ∈ 𝓝 q, ∃ t₂, ∀ p : ℝ × ℝ, p.1 ∈ Icc (0 : ℝ) 1 → t₂ ≤ p.2 →
      v (polarMap z₀ κ θ₀ p) ∈ U := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : T2Space X := hT.isClosedEmbedding.isEmbedding.t2Space
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  set Φ := polarMap z₀ κ θ₀ with hΦ
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  -- a limit value along the side `s = 0`
  obtain ⟨_, ⟨q, hqK, rfl⟩, ψ, hψ, hlim⟩ :=
    (hK.image hT.isClosedEmbedding.continuous).tendsto_subseq
      (x := fun n : ℕ => e (v (Φ (0, t₁ + n)))) fun n => mem_image_of_mem e
      (hvK _ (hmem (0, t₁ + n) h01 (le_add_of_nonneg_right n.cast_nonneg)))
  have hlimX : Tendsto (fun n => v (Φ (0, t₁ + (ψ n : ℕ)))) atTop (𝓝 q) :=
    hT.isClosedEmbedding.isInducing.tendsto_nhds_iff.2 hlim
  -- a chart at the limit value, with the subspace of the sides
  obtain ⟨φ, L, hqs, hφ, htr, hside⟩ : ∃ (φ : OpenPartialHomeomorph X E) (L : Submodule ℝ E),
      q ∈ φ.source ∧ φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X ∧
        (∀ y ∈ L, chartCoeff φ (J i) (z₀, φ q) y ∈ L → y = 0) ∧
        ((∀ t, Φ (0, t) = Φ (1, t)) ∨ ∀ t ≥ t₁,
          (v (Φ (0, t)) ∈ φ.source → φ (v (Φ (0, t))) ∈ L) ∧
            (v (Φ (1, t)) ∈ φ.source → φ (v (Φ (1, t))) ∈ L)) := by
    rcases hedge with hper | ⟨T, hTc, hvT, hchart⟩
    · exact ⟨chartAt E q, ⊥, mem_chart_source E q, IsManifold.chart_mem_maximalAtlas q,
        fun y hy _ => (Submodule.mem_bot ℝ).1 hy, Or.inl hper⟩
    · have hqT : q ∈ T := hTc.mem_of_tendsto hlimX (Filter.Eventually.of_forall fun n =>
        (hvT _ (le_add_of_nonneg_right (Nat.cast_nonneg _))).1)
      obtain ⟨φ, L, hqs, hstr, htr⟩ := hchart q hqT
      exact ⟨φ, L, hqs, hstr.1, htr, Or.inr fun t ht =>
        ⟨fun h => (hstr.2 _ h).1 (hvT t ht).1, fun h => (hstr.2 _ h).1 (hvT t ht).2⟩⟩
  set y₀ := φ q with hy₀
  have hy₀T : y₀ ∈ φ.target := φ.map_source hqs
  set A₀ := chartCoeff φ (J i) (z₀, y₀) with hA₀
  obtain ⟨Ω, hΩ, hΩL, c, hc, δΩ, hδΩ, htame⟩ := exists_totallyReal_tamingForm
    (chartCoeff_sq hφ hy₀T (hJ.sq_apply i z₀ hz _)) htr
  set M := ‖A₀‖ + δΩ with hM
  -- a ball on which the form tames the structure
  obtain ⟨r₁, hr₁, hr₁T⟩ := nhds_basis_closedBall.mem_iff.1 (φ.open_target.mem_nhds hy₀T)
  obtain ⟨r₂, hr₂, hr₂A⟩ := Metric.continuousWithinAt_iff.1
    (hJ.continuousOn_chartCoeff i hφ (z₀, y₀) ⟨hz, hy₀T⟩) δΩ hδΩ
  set r₀ := min r₁ (r₂ / 2) with hr₀def
  have hr₀ : 0 < r₀ := lt_min hr₁ (half_pos hr₂)
  have hball : closedBall y₀ r₀ ⊆ φ.target :=
    (closedBall_subset_closedBall (min_le_left _ _)).trans hr₁T
  have hnear : ∀ z ∈ S, dist z z₀ < r₂ → ∀ y ∈ closedBall y₀ r₀,
      ‖chartCoeff φ (J i) (z, y)‖ ≤ M ∧
        ∀ x, c * ‖x‖ ^ 2 ≤ Ω x (chartCoeff φ (J i) (z, y) x) := by
    intro z hzS hd y hy
    have h : dist (chartCoeff φ (J i) (z, y)) A₀ < δΩ := hr₂A ⟨hzS, hball hy⟩ (max_lt hd
      (((mem_closedBall.1 hy).trans (min_le_right _ _)).trans_lt (by linarith)))
    rw [dist_eq_norm] at h
    refine ⟨?_, htame _ h.le⟩
    linarith [norm_le_norm_add_norm_sub' (chartCoeff φ (J i) (z, y)) A₀]
  obtain ⟨C, hC0, hC⟩ := exists_norm_le_fderiv_embedding hφ hT.contMDiff hT.injective_mfderiv
    (isCompact_closedBall y₀ r₀) hball
  set Kc := 2 + 4 * Real.sqrt ((‖Ω‖ / (2 * (c / (1 + M ^ 2))) + 1) / (c / (1 + M ^ 2))) *
    Real.sqrt (2 * (‖Ω‖ / (2 * (c / (1 + M ^ 2))) + 1) * ‖Ω‖) with hKc
  have hKc0 : 0 ≤ Kc := by positivity
  refine ⟨q, fun U hU => ?_⟩
  -- the scales
  obtain ⟨ε, hε, hεr, hεU⟩ : ∃ ε > 0, ε ≤ r₀ ∧
      ∀ x ∈ φ.source, φ x ∈ closedBall y₀ ε → x ∈ U := by
    have h : φ.symm ⁻¹' U ∈ 𝓝 y₀ :=
      (φ.continuousAt_symm hy₀T).preimage_mem_nhds (by rwa [φ.left_inv hqs])
    obtain ⟨ε, hε, hsub⟩ := nhds_basis_closedBall.mem_iff.1 h
    refine ⟨min ε r₀, lt_min hε hr₀, min_le_right _ _, fun x hx hxb => ?_⟩
    have : φ.symm (φ x) ∈ U := hsub (closedBall_subset_closedBall (min_le_left _ _) hxb)
    rwa [φ.left_inv hx] at this
  obtain ⟨δe, hδe, hamb⟩ : ∃ δe > 0, ∀ x, dist (e x) (e q) < δe →
      x ∈ φ.source ∧ φ x ∈ ball y₀ (ε / 4) := by
    have h : φ.source ∩ φ ⁻¹' ball y₀ (ε / 4) ∈ 𝓝 q :=
      inter_mem (φ.open_source.mem_nhds hqs)
        ((φ.continuousAt hqs).preimage_mem_nhds (ball_mem_nhds _ (by positivity)))
    rw [hT.isClosedEmbedding.isInducing.nhds_eq_comap q, Filter.mem_comap] at h
    obtain ⟨V, hV, hVs⟩ := h
    obtain ⟨δe, hδe, hδeV⟩ := Metric.mem_nhds_iff.1 hV
    exact ⟨δe, hδe, fun x hx => hVs (hδeV hx)⟩
  set η := min (ε / (4 * (Kc * (C * (2 * κ)) + 1))) (δe / (8 * κ)) with hηdef
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  obtain ⟨δ, hδ, hdec⟩ := hdec η hη
  -- a starting time
  obtain ⟨n, hn, hnt⟩ := ((hlim.eventually (ball_mem_nhds (e q) (half_pos hδe))).and
    ((tendsto_atTop_add_const_left atTop t₁ (tendsto_natCast_atTop_atTop.comp
      hψ.tendsto_atTop)).eventually_gt_atTop
      (-Real.log (min δ r₂) / κ))).exists
  set a := t₁ + (ψ n : ℕ) with ha
  have hat₁ : t₁ ≤ a := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hclose : ∀ p : ℝ × ℝ, a ≤ p.2 → dist (Φ p) z₀ < min δ r₂ := fun p hp => by
    refine (dist_polarMap.1).trans_lt ?_
    rw [← Real.exp_log (lt_min hδ hr₂), Real.exp_lt_exp]
    have := (show -Real.log (min δ r₂) / κ < a from hnt).trans_le hp
    rw [div_lt_iff₀ hκ] at this
    linarith
  have hgrad : ∀ p : ℝ × ℝ, p.1 ∈ Icc (0 : ℝ) 1 → a ≤ p.2 →
      ∀ d ∈ ({((1 : ℝ), (0 : ℝ)), ((0 : ℝ), (1 : ℝ))} : Set (ℝ × ℝ)),
      ‖fderivWithin ℝ (e ∘ v) S (Φ p)‖ * ‖fderiv ℝ Φ p d‖ ≤ 2 * κ * η := by
    intro p hp1 hp2 d hd
    have hΦd : ‖fderiv ℝ Φ p d‖ ≤ κ * Real.exp (-κ * p.2) := by
      have hn := norm_fderiv_polarMap_le (z₀ := z₀) (κ := κ) (θ₀ := θ₀) (p := p)
      rw [abs_of_pos hκ] at hn
      rcases hd with rfl | rfl
      exacts [hn.1, hn.2]
    have h2 := hdec (Φ p) (hmem p hp1 (hat₁.trans hp2)).2 polarMap_ne
      ((hclose p hp2).trans_le (min_le_left _ _))
    have h3 : Real.exp (-κ * p.2) / 2 ≤ dist (Φ p) z₀ := dist_polarMap.2
    calc ‖fderivWithin ℝ (e ∘ v) S (Φ p)‖ * ‖fderiv ℝ Φ p d‖
        ≤ ‖fderivWithin ℝ (e ∘ v) S (Φ p)‖ * (κ * (2 * dist (Φ p) z₀)) := by
          refine mul_le_mul_of_nonneg_left (hΦd.trans ?_) (norm_nonneg _)
          exact mul_le_mul_of_nonneg_left (by linarith) hκ.le
      _ = 2 * κ * (dist (Φ p) z₀ * ‖fderivWithin ℝ (e ∘ v) S (Φ p)‖) := by ring
      _ ≤ 2 * κ * η := mul_le_mul_of_nonneg_left h2 (by positivity)
  -- the first segment
  have hfirst : ∀ s ∈ Icc (0 : ℝ) 1,
      v (Φ (s, a)) ∈ φ.source ∧ φ (v (Φ (s, a))) ∈ ball y₀ (ε / 4) := by
    intro s hs
    refine hamb _ ?_
    have hd : ∀ σ ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun σ => e (v (Φ (σ, a))))
        (fderivWithin ℝ (e ∘ v) S (Φ (σ, a)) (fderiv ℝ Φ (σ, a) (1, 0))) (Icc 0 1) σ := by
      intro σ hσ
      obtain ⟨hD', hS'⟩ := hmem (σ, a) hσ hat₁
      have hev : DifferentiableWithinAt ℝ (e ∘ v) S (Φ (σ, a)) :=
        (((hv.contDiffOn_embedding hT.contMDiff).differentiableOn (by simp)) _
          ⟨hS', hD'⟩).mono_of_mem_nhdsWithin
          (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (hv.isOpen.mem_nhds hD')))
      have hΦσ : HasFDerivAt Φ (fderiv ℝ Φ (σ, a)) (σ, a) :=
        ((contDiff_polarMap (n := 1)).differentiable one_ne_zero (σ, a)).hasFDerivAt
      have hline : HasDerivWithinAt (fun σ => Φ (σ, a)) (fderiv ℝ Φ (σ, a) (1, 0)) (Icc 0 1) σ :=
        hΦσ.comp_hasDerivWithinAt (f := fun σ => (σ, a)) σ
          ((hasDerivWithinAt_id σ _).prodMk (hasDerivWithinAt_const σ _ a))
      exact hev.hasFDerivWithinAt.comp_hasDerivWithinAt (f := fun σ => Φ (σ, a)) σ hline
        fun τ hτ => (hmem (τ, a) hτ hat₁).2
    have h := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hd
      (C := 2 * κ * η) (fun σ hσ => (ContinuousLinearMap.le_opNorm _ _).trans
        (hgrad (σ, a) hσ le_rfl _ (Or.inl rfl))) h01 hs
    have hn' : dist (e (v (Φ (0, a)))) (e q) < δe / 2 := hn
    have hη' : η * (8 * κ) ≤ δe := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    rw [← dist_eq_norm, Real.norm_eq_abs, sub_zero, abs_of_nonneg hs.1] at h
    have hs1 : 2 * κ * η * s ≤ 2 * κ * η := mul_le_of_le_one_right (by positivity) hs.2
    linarith [dist_triangle (e (v (Φ (s, a)))) (e (v (Φ (0, a)))) (e q)]
  -- the times at which a segment stays in the ball
  set N := φ.source ∩ φ ⁻¹' ball y₀ ε with hN
  have hNo : IsOpen N := φ.isOpen_inter_preimage isOpen_ball
  set Kx := φ.symm '' closedBall y₀ ε with hKx
  have hKxc : IsClosed Kx := ((isCompact_closedBall y₀ ε).image_of_continuousOn
    (φ.continuousOn_symm.mono ((closedBall_subset_closedBall hεr).trans hball))).isClosed
  have hNK : N ⊆ Kx := fun x hx => ⟨φ x, ball_subset_closedBall hx.2, φ.left_inv hx.1⟩
  have hKxN : ∀ x ∈ Kx, x ∈ φ.source ∧ φ x ∈ closedBall y₀ ε := by
    rintro _ ⟨y, hy, rfl⟩
    have hyT := hball (closedBall_subset_closedBall hεr hy)
    exact ⟨φ.map_target hyT, by rwa [φ.right_inv hyT]⟩
  set g : ℝ × ℝ → X := fun p => v (Φ ((projIcc 0 1 zero_le_one p.2 : ℝ), max p.1 a)) with hgdef
  have hgc : Continuous g := by
    refine hv.contMDiffOn.continuousOn.comp_continuous
      ((contDiff_polarMap (n := 1)).continuous.comp (by fun_prop)) fun p => ?_
    exact hmem _ (Subtype.prop _) (hat₁.trans (le_max_right _ _))
  have hg : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ≥ a, g (t, s) = v (Φ (s, t)) := fun s hs t ht => by
    simp only [hgdef, projIcc_of_mem zero_le_one hs, max_eq_left ht]
  set G := {t : ℝ | ∀ s ∈ Icc (0 : ℝ) 1, g (t, s) ∈ N} with hG
  have hGo : IsOpen G := isOpen_iff_mem_nhds.2 fun t ht =>
    isCompact_Icc.eventually_forall_of_forall_eventually (P := fun t s => g (t, s) ∈ N)
      fun s hs => hgc.continuousAt.preimage_mem_nhds (hNo.mem_nhds (ht s hs))
  have hall : ∀ t ≥ a, t ∈ G := by
    by_contra! hcon
    set B := Ici a ∩ Gᶜ with hB
    have hBc : IsClosed B := isClosed_Ici.inter hGo.isClosed_compl
    obtain ⟨t', ht', htG'⟩ := hcon
    set T := sInf B with hTdef
    have hbdd : BddBelow B := ⟨a, fun τ hτ => hτ.1⟩
    have hTB : T ∈ B := hBc.csInf_mem ⟨t', ht', htG'⟩ hbdd
    have haG : a ∈ G := fun s hs => by
      rw [hg s hs a le_rfl]
      exact ⟨(hfirst s hs).1, ball_subset_ball (by linarith) (hfirst s hs).2⟩
    have haT : a < T := lt_of_le_of_ne hTB.1 fun h => hTB.2 (h ▸ haG)
    have hbefore : ∀ t ∈ Icc a T, ∀ s ∈ Icc (0 : ℝ) 1, v (Φ (s, t)) ∈ Kx := by
      have h1 : Ico a T ⊆ {t | ∀ s ∈ Icc (0 : ℝ) 1, g (t, s) ∈ Kx} := fun t ht s hs =>
        hNK (not_not.1 (fun h => ht.2.not_ge (csInf_le hbdd ⟨ht.1, h⟩)) s hs)
      have h2 : IsClosed {t | ∀ s ∈ Icc (0 : ℝ) 1, g (t, s) ∈ Kx} := by
        simp only [ofPred_forall]
        exact isClosed_iInter fun s => isClosed_iInter fun _ =>
          hKxc.preimage (hgc.comp (Continuous.prodMk_left s))
      intro t ht s hs
      rw [← hg s hs t ht.1]
      exact closure_minimal h1 h2 (by rwa [closure_Ico haT.ne]) s hs
    have hrect : ∀ p ∈ timeRect a T, v (Φ p) ∈ φ.source ∧ φ (v (Φ p)) ∈ closedBall y₀ r₀ :=
      fun p hp => ⟨(hKxN _ (hbefore _ hp.2 _ hp.1)).1,
        closedBall_subset_closedBall hεr (hKxN _ (hbefore _ hp.2 _ hp.1)).2⟩
    obtain ⟨htamed, hder⟩ := hv.isTamedRect_polar hJ hφ hΩ hΩL (M := M) hc haT
      (fun p hp => hmem p hp.1 (hat₁.trans hp.2.1)) (fun p hp => (hrect p hp).1)
      (fun p hp => hnear _ (hmem p hp.1 (hat₁.trans hp.2.1)).2
        ((hclose p hp.2.1).trans_le (min_le_right _ _)) _ (hrect p hp).2)
      (hside.imp id fun h t ht =>
        ⟨(h t (hat₁.trans ht.1)).1 (hrect (0, t) ⟨h01, ht⟩).1,
          (h t (hat₁.trans ht.1)).2 (hrect (1, t) ⟨right_mem_Icc.2 zero_le_one, ht⟩).1⟩)
    have hbound : ∀ d ∈ ({((1 : ℝ), (0 : ℝ)), ((0 : ℝ), (1 : ℝ))} : Set (ℝ × ℝ)),
        ∀ p ∈ timeRect a T, ‖rectDeriv (φ ∘ v ∘ Φ) a T d p‖ ≤ C * (2 * κ * η) := by
      intro d hd p hp
      rw [hder p hp]
      obtain ⟨hD', hS'⟩ := hmem p hp.1 (hat₁.trans hp.2.1)
      exact (hv.norm_fderivWithin_chart_le hφ hT.contMDiff hC0 hD' hS' (hrect p hp).1
        (hC _ (hrect p hp).2) _).trans
        (mul_le_mul_of_nonneg_left (hgrad p hp.1 hp.2.1 d hd) hC0)
    refine hTB.2 fun s hs => ?_
    rw [hg s hs T haT.le]
    refine ⟨(hrect (s, T) ⟨hs, right_mem_Icc.2 haT.le⟩).1, ?_⟩
    have hosc : ‖φ (v (Φ (s, T))) - φ (v (Φ (0, a)))‖ ≤ Kc * (C * (2 * κ * η)) :=
      htamed.oscillation_le (hbound _ (Or.inl rfl)) (hbound _ (Or.inr rfl))
        (z := (0, a)) (z' := (s, T)) ⟨h01, left_mem_Icc.2 haT.le⟩ ⟨hs, right_mem_Icc.2 haT.le⟩
    have hsmall : Kc * (C * (2 * κ * η)) ≤ ε / 4 := by
      have h1 : η * (4 * (Kc * (C * (2 * κ)) + 1)) ≤ ε :=
        (le_div_iff₀ (by positivity)).1 (min_le_left _ _)
      linarith [hη]
    have hstart : dist (φ (v (Φ (0, a)))) y₀ < ε / 4 := (hfirst 0 h01).2
    rw [← dist_eq_norm] at hosc
    simp only [mem_preimage, mem_ball]
    linarith [dist_triangle (φ (v (Φ (s, T)))) (φ (v (Φ (0, a)))) y₀]
  refine ⟨a, fun p hp1 hp2 => ?_⟩
  have h := hall p.2 hp2 p.1 hp1
  rw [hg p.1 hp1 p.2 hp2] at h
  exact hεU _ h.1 (ball_subset_closedBall h.2)

/-- **The limit at a puncture.**  A solution on a punctured neighbourhood of a point of the closed
strip, with values in a compact set and finite energy near the point, has a limit at the point. -/
theorem IsStripSolution.exists_tendsto_puncture [FiniteDimensional ℝ E]
    (hT : IsStripTarget (E := E) T₀ T₁ e) (hJ : IsStructureFamily T₀ T₁ J) (hD : IsOpen D)
    (hz : z₀ ∈ D ∩ Icc (0 : ℝ) 1 ×ˢ univ) (hv : IsStripSolution T₀ T₁ (J i) (D \ {z₀}) v)
    {K : Set X} (hK : IsCompact K)
    (hvK : ∀ w ∈ (D \ {z₀}) ∩ Icc (0 : ℝ) 1 ×ˢ univ, v w ∈ K) {r : ℝ} (hr : 0 < r)
    (hE : ∫⁻ w in Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall z₀ r,
      ENNReal.ofReal (‖fderiv ℝ (e ∘ v) w‖ ^ 2) ≠ ⊤) :
    ∃ q, Tendsto v (𝓝[(D ∩ Icc (0 : ℝ) 1 ×ˢ univ) \ {z₀}] z₀) (𝓝 q) := by
  obtain ⟨κ, θ₀, t₁, hκ, hmem, hsurj, hedge⟩ := exists_polar_coordinates_puncture hD hz
  have hedge' : (∀ t, polarMap z₀ κ θ₀ (0, t) = polarMap z₀ κ θ₀ (1, t)) ∨
      ∃ T : Set X, IsClosed T ∧ (∀ t ≥ t₁,
          v (polarMap z₀ κ θ₀ (0, t)) ∈ T ∧ v (polarMap z₀ κ θ₀ (1, t)) ∈ T) ∧
        ∀ x ∈ T, ∃ (φ : OpenPartialHomeomorph X E) (L : Submodule ℝ E), x ∈ φ.source ∧
          IsStraightened φ L T ∧ ∀ y ∈ L, chartCoeff φ (J i) (z₀, φ x) y ∈ L → y = 0 := by
    refine hedge.imp id ?_
    rintro ⟨hz01, hline⟩
    have hpt : ∀ s ∈ Icc (0 : ℝ) 1, (s = 0 ∨ s = 1) → ∀ t ≥ t₁, ∀ w,
        w = polarMap z₀ κ θ₀ (s, t) → w.1 = z₀.1 ∧ ((z₀.1, w.2) : ℝ × ℝ) ∈ D \ {z₀} ∧
          v w = v (z₀.1, w.2) := by
      rintro s hs h t ht w rfl
      have h1 : (polarMap z₀ κ θ₀ (s, t)).1 = z₀.1 := by
        rcases h with rfl | rfl
        exacts [(hline t).1, (hline t).2]
      have h2 : ((z₀.1, (polarMap z₀ κ θ₀ (s, t)).2) : ℝ × ℝ) = polarMap z₀ κ θ₀ (s, t) := by
        rw [← h1]
      rw [h2]
      exact ⟨h1, (hmem (s, t) hs ht).1, rfl⟩
    have h00 := hpt 0 (left_mem_Icc.2 zero_le_one) (Or.inl rfl)
    have h11 := hpt 1 (right_mem_Icc.2 zero_le_one) (Or.inr rfl)
    have hz' : z₀ = (z₀.1, z₀.2) := rfl
    rcases hz01 with h | h
    · refine ⟨T₀, hT.isClosed_zero, fun t ht => ⟨?_, ?_⟩, fun x hx => ?_⟩
      · obtain ⟨-, hD', heq⟩ := h00 t ht _ rfl
        rw [heq, h] at *
        exact hv.edge_zero _ hD'
      · obtain ⟨-, hD', heq⟩ := h11 t ht _ rfl
        rw [heq, h] at *
        exact hv.edge_zero _ hD'
      · obtain ⟨φ, L, hxs, -, hstr⟩ := hT.straight_zero x hx
        obtain ⟨C, hC⟩ := hJ.totallyReal_zero φ L hstr {φ x}
          (singleton_subset_iff.2 (φ.map_source hxs)) isCompact_singleton
        refine ⟨φ, L, hxs, hstr, fun y => eq_zero_of_totallyReal_bound (C := C) ?_⟩
        rw [hz', h]
        exact hC i z₀.2 _ rfl ((hstr.2 x hxs).1 hx)
    · refine ⟨T₁, hT.isClosed_one, fun t ht => ⟨?_, ?_⟩, fun x hx => ?_⟩
      · obtain ⟨-, hD', heq⟩ := h00 t ht _ rfl
        rw [heq, h] at *
        exact hv.edge_one _ hD'
      · obtain ⟨-, hD', heq⟩ := h11 t ht _ rfl
        rw [heq, h] at *
        exact hv.edge_one _ hD'
      · obtain ⟨φ, L, hxs, -, hstr⟩ := hT.straight_one x hx
        obtain ⟨C, hC⟩ := hJ.totallyReal_one φ L hstr {φ x}
          (singleton_subset_iff.2 (φ.map_source hxs)) isCompact_singleton
        refine ⟨φ, L, hxs, hstr, fun y => eq_zero_of_totallyReal_bound (C := C) ?_⟩
        rw [hz', h]
        exact hC i z₀.2 _ rfl ((hstr.2 x hxs).1 hx)
  obtain ⟨q, hq⟩ := hv.exists_polar_limit hT hJ hz.2 hK hvK
    (fun η hη => hv.exists_gradient_decay_puncture hT hJ hD hz.1 hK hvK hr hE hη)
    hκ hmem hedge'
  refine ⟨q, fun U hU => ?_⟩
  obtain ⟨t₂, ht₂⟩ := hq U hU
  rw [Filter.mem_map, mem_nhdsWithin_iff]
  refine ⟨Real.exp (-κ * t₂) / 2, by positivity, fun w hw => ?_⟩
  obtain ⟨hwb, hwS, hne⟩ := hw
  obtain ⟨p, hp1, rfl⟩ := hsurj w hwS.2 hne
  refine ht₂ p hp1 (le_of_not_gt fun hlt => ?_)
  have h1 : Real.exp (-κ * t₂) < Real.exp (-κ * p.2) :=
    Real.exp_lt_exp.2 (mul_lt_mul_of_neg_left hlt (neg_lt_zero.2 hκ))
  linarith [mem_ball.1 hwb, (dist_polarMap (z₀ := z₀) (κ := κ) (θ₀ := θ₀) (p := p)).2]

end FloerAnalysis

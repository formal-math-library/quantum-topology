/-
The propagator from a point near the boundary to the boundary.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Convergence.TameDomination
import Canon.Lemmas.FieldTheory.BVBFV.Faces.CollapseChart
import Canon.Lemmas.FieldTheory.BVBFV.Faces.Lift
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.Basic
import Canon.Lemmas.Manifold.BoundaryKernel.Correction
import Canon.Lemmas.Manifold.DifferentialForm.FunctionForm
import Canon.Lemmas.Manifold.LocalCohomology.ProductConditions
import Canon.Lemmas.Manifold.Integral.ParametricContinuity

/-!
# The propagator from a point near the boundary to the boundary

A form that is smooth on the blown-up pairs of points and vanishes when its first point stands at a
boundary point `y` behaves like the Poisson kernel of the half space: seen from the height `t` above
`y`, its density at the boundary point with relative position `b` is at most a multiple of
`(1 + |b|²) ^ (-(n + 1) / 2)`, uniformly in `t`.

## Main definitions

* `BVBFV.VanishesAt η y`: the form vanishes if the first point stands at `y`.
* `BVBFV.pointAbove P y t`: the point at the height `t` above `y`.
* `BVBFV.sliceDensity η y t b`: the density of the form at a boundary point, seen from there.
* `BVBFV.sliceForm η x`: the form on the boundary, the first point being `x`.

## Main results

* `BVBFV.exists_sliceDensity_bound`: **the density decays**.
* `BVBFV.tendsto_integral_sliceForm_far`: away from `y` the integral tends to zero.
-/

open Filter MeasureTheory Module Set
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

section Analysis

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- A function smooth up to a wall that vanishes on the wall is bounded by the distance from the
wall, uniformly on compact sets. -/
theorem exists_norm_le_mul_of_vanishes {f : ℝ × X → E} {S S' : Set X} (hS : Convex ℝ S)
    (hS' : S' ⊆ S) {A : Set (ℝ × X)} (hA : IsCompact A) (hA₀ : ∀ k ∈ A, 0 ≤ k.1)
    (hf : ∀ k ∈ A, ContDiffWithinAt ℝ 1 f (Ici 0 ×ˢ S) k)
    (h0 : ∀ x, (0, x) ∈ A → ∀ᶠ x' in 𝓝 x, x' ∈ S' → f (0, x') = 0) :
    ∃ K, 0 ≤ K ∧ ∀ k ∈ A, k.2 ∈ S' → ‖f k‖ ≤ K * k.1 := by
  suffices h : ∃ K, 0 ≤ K ∧ ∀ k ∈ A, 0 ≤ k.1 → k.2 ∈ S' → ‖f k‖ ≤ K * k.1 from
    h.imp fun K h => ⟨h.1, fun k hk => h.2 k hk (hA₀ k hk)⟩
  refine hA.induction_on
    (p := fun B => ∃ K, 0 ≤ K ∧ ∀ k ∈ B, 0 ≤ k.1 → k.2 ∈ S' → ‖f k‖ ≤ K * k.1)
    ⟨0, le_rfl, fun k hk => hk.elim⟩ (fun B B' h ⟨K, hK, hB'⟩ => ⟨K, hK, fun k hk => hB' k (h hk)⟩)
    (fun B B' ⟨K, hK, hB⟩ ⟨K', _, hB'⟩ => ⟨max K K', hK.trans (le_max_left _ _), fun k hk h1 h2 =>
      hk.elim (fun hk => (hB k hk h1 h2).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h1))
        fun hk => (hB' k hk h1 h2).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) h1)⟩)
    fun k₀ hk₀ => ?_
  rcases (hA₀ k₀ hk₀).eq_or_lt with hk | hk
  · obtain ⟨K, U, hU, hK⟩ := (hf k₀ hk₀).exists_lipschitzOnWith ((convex_Ici 0).prod hS)
    obtain ⟨V, hV, hVU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hU
    obtain ⟨r, x₀⟩ := k₀
    obtain rfl : 0 = r := hk
    obtain ⟨V₁, hV₁, V₂, hV₂, hV₁₂⟩ := mem_nhds_prod_iff.1 hV
    refine ⟨V₁ ×ˢ (V₂ ∩ {x' | x' ∈ S' → f (0, x') = 0}), mem_nhdsWithin_of_mem_nhds
      (prod_mem_nhds hV₁ (inter_mem hV₂ (h0 x₀ hk₀))), K, K.2, fun k hk h1 h2 => ?_⟩
    have h3 := hK.dist_le_mul k (hVU ⟨hV₁₂ ⟨hk.1, hk.2.1⟩, h1, hS' h2⟩) (0, k.2)
      (hVU ⟨hV₁₂ ⟨mem_of_mem_nhds hV₁, hk.2.1⟩, mem_Ici.2 le_rfl, hS' h2⟩)
    rwa [hk.2.2 h2, dist_zero_right, Prod.dist_eq, dist_self, max_eq_left dist_nonneg,
      Real.dist_eq, sub_zero, abs_of_nonneg h1] at h3
  · have h1 : ∀ᶠ k in 𝓝[Ici 0 ×ˢ S] k₀, ‖f k‖ < ‖f k₀‖ + 1 :=
      (hf k₀ hk₀).continuousWithinAt.norm.eventually (eventually_lt_nhds (lt_add_one _))
    obtain ⟨V, hV, hVU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 h1
    refine ⟨V ∩ {k | k₀.1 / 2 < k.1}, mem_nhdsWithin_of_mem_nhds (inter_mem hV
      ((isOpen_lt continuous_const continuous_fst).mem_nhds (half_lt_self hk))),
      (‖f k₀‖ + 1) / (k₀.1 / 2), by positivity, fun k hk' h1 h2 => ?_⟩
    refine (hVU ⟨hk'.1, h1, hS' h2⟩).le.trans ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ (half_pos hk)]
    exact mul_le_mul_of_nonneg_left hk'.2.le (by positivity)

end Analysis

variable {n : ℕ}

/-- Coordinates of the pair of the point at the height `s ε` over the boundary point `h₀` and of the
boundary point `h₀ + s q`. -/
def lowPair (h₀ : EuclideanSpace ℝ (Fin n)) (s ε : ℝ) (q : EuclideanSpace ℝ (Fin n)) :
    NearbyPair n :=
  (h₀, s, ε • EuclideanSpace.single 0 1, 1, horizontalLift n q - ε • EuclideanSpace.single 0 1)

/-- The two points described by the coordinates. -/
theorem nearbyPairMap_lowPair (h₀ : EuclideanSpace ℝ (Fin n)) (s ε : ℝ)
    (q : EuclideanSpace ℝ (Fin n)) : nearbyPairMap (lowPair h₀ s ε q) =
      (horizontalLift n h₀ + (s * ε) • EuclideanSpace.single 0 1,
        horizontalLift n (h₀ + s • q)) := by
  simp [nearbyPairMap_eq, lowPair, smul_smul]

variable (n) in
/-- The velocity of the second direction of a nearby pair along the boundary. -/
def directionLift : EuclideanSpace ℝ (Fin n) →L[ℝ] NearbyPair n :=
  (0 : _ →L[ℝ] _).prod ((0 : _ →L[ℝ] _).prod ((0 : _ →L[ℝ] _).prod
    ((0 : _ →L[ℝ] _).prod (horizontalLift n))))

/-- The values of the velocity. -/
theorem directionLift_apply (v : EuclideanSpace ℝ (Fin n)) :
    directionLift n v = (0, 0, 0, 0, horizontalLift n v) :=
  rfl

variable {P : PolarisedManifold n} {η : P.PairForm n} {y : P.N}
  {F : NearbyPair n → NearbyPair n [⋀^Fin n]→L[ℝ] ℝ}

/-- Points of the half space have a nonnegative first coordinate. -/
theorem mem_range_halfSpace {x : EuclideanSpace ℝ (Fin (n + 1))} :
    x ∈ range (𝓡∂ (n + 1)) ↔ 0 ≤ x 0 := by
  rw [range_modelWithCornersEuclideanHalfSpace]
  rfl

/-- The two points are different. -/
theorem lowPair_ne {ε : ℝ} {q : EuclideanSpace ℝ (Fin n)} (h : (ε, q) ≠ 0) :
    horizontalLift n q - ε • EuclideanSpace.single 0 1 ≠ 0 := fun h0 => h (by
  have h1 : ε = 0 := by
    simpa using congrArg (fun x : EuclideanSpace ℝ (Fin (n + 1)) => x 0) h0
  subst h1
  rw [zero_smul, sub_zero] at h0
  rw [← horizontalPart_horizontalLift q, h0]
  exact Prod.ext rfl (by ext i; rfl))

/-- At small scales the coordinates describe two points in the chart at `y`. -/
theorem exists_lowPair_mem (y : P.N) (L : ℝ) : ∃ R, 0 < R ∧ ∀ s ε q, 0 ≤ s → s ≤ R → 0 ≤ ε →
    ε ≤ 1 → ‖q‖ ≤ L → (ε, q) ≠ 0 →
      lowPair (boundaryCoord P y y) s ε q ∈ nearbyPairDomain P (P.incl y) := by
  have h := extChartAt_target_mem_nhdsWithin (I := 𝓡∂ (n + 1)) (P.incl y)
  rw [extChartAt_incl (mem_extChartAt_source _)] at h
  obtain ⟨δ, hδ, h⟩ := Metric.mem_nhdsWithin_iff.1 h
  set h₀ := boundaryCoord P y y
  refine ⟨δ / 2 / (1 + ‖horizontalLift n‖ * |L|), by positivity,
    fun s ε q hs hsR hε hε1 hq hne => ?_⟩
  rw [le_div_iff₀ (by positivity)] at hsR
  have hL : 0 ≤ s * (‖horizontalLift n‖ * |L|) := by positivity
  refine ⟨hs, zero_le_one, lowPair_ne hne, by simpa [lowPair] using hε, by simp [lowPair],
    Or.inr one_pos, ?_, ?_⟩
  · rw [nearbyPairMap_lowPair]
    refine h ⟨?_, mem_range_halfSpace.2 (by simpa using mul_nonneg hs hε)⟩
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, PiLp.norm_single, norm_one, mul_one,
      Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hs hε)]
    nlinarith
  · rw [nearbyPairMap_lowPair]
    refine h ⟨?_, mem_range_halfSpace.2 (by simp)⟩
    rw [mem_ball_iff_norm, map_add, add_sub_cancel_left, map_smul, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hs]
    have h1 := mul_le_mul_of_nonneg_left ((horizontalLift n).le_opNorm_of_le
      (hq.trans (le_abs_self L))) hs
    nlinarith

/-- The form `η` vanishes if the first point is the boundary point `y` and does not move. -/
def VanishesAt (η : P.PairForm n) (y : P.N) : Prop :=
  ∀ x, P.incl y ≠ x → ∀ w : Fin n → EuclideanSpace ℝ (Fin (n + 1)),
    η (P.incl y, x) (fun i => ((0, w i) :
      EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))) = 0

/-- If the first point stands at `y`, the form vanishes on velocities of the second point. -/
theorem comp_directionLift_eq_zero (hF : IsNearbyExtension P (P.incl y) η F)
    (h0 : VanishesAt η y) {s : ℝ} (hs : 0 < s) {q : EuclideanSpace ℝ (Fin n)} (hq : q ≠ 0)
    (hmem : lowPair (boundaryCoord P y y) s 0 q ∈ nearbyPairDomain P (P.incl y)) :
    (F (lowPair (boundaryCoord P y y) s 0 q)).compContinuousLinearMap (directionLift n) = 0 := by
  ext v
  obtain ⟨h₁, h₂⟩ := hmem.2.2.2.2.2.2
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, hF.2 _ hmem hs one_pos,
    ContinuousAlternatingMap.compContinuousLinearMap_apply,
    Manifold.LocalCohomology.formInChartB_prod_apply _ h₁ h₂]
  have key : ∀ p x : P.M, p = P.incl y → p ≠ x →
      ∀ u : Fin n → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)),
        (∀ i, (u i).1 = 0) → η (p, x) u = 0 := by
    rintro _ x rfl hx u hu
    rw [show u = fun i => (0, (u i).2) from funext fun i => Prod.ext (hu i) rfl]
    exact h0 x hx _
  refine key _ _ ?_ (fun h => ?_) _ fun i => ?_
  · rw [nearbyPairMap_lowPair, mul_zero, zero_smul, add_zero,
      ← extChartAt_incl (mem_extChartAt_source _)]
    exact (extChartAt _ _).left_inv (mem_extChartAt_source _)
  · have h3 := (extChartAt _ _).symm.injOn h₁ h₂ h
    rw [nearbyPairMap_lowPair] at h3
    have h4 := congrArg horizontalPart h3
    simp only [mul_zero, zero_smul, add_zero, horizontalPart_horizontalLift, left_eq_add,
      smul_eq_zero] at h4
    exact h4.elim hs.ne' hq
  · simp [fderiv_nearbyPairMap, directionLift_apply]

/-- The coordinates depend smoothly on height, scale and position. -/
theorem contDiff_lowPair (h₀ : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ ∞ fun k : ℝ × ℝ × EuclideanSpace ℝ (Fin n) => lowPair h₀ k.2.1 k.1 k.2.2 := by
  unfold lowPair
  fun_prop

/-- The coordinates stay in their domain. -/
theorem eventually_lowPair_mem {h₀ : EuclideanSpace ℝ (Fin n)}
    {k : ℝ × ℝ × EuclideanSpace ℝ (Fin n)} (hk : (k.1, k.2.2) ≠ 0)
    (hm : lowPair h₀ k.2.1 k.1 k.2.2 ∈ nearbyPairDomain P (P.incl y)) :
    ∀ᶠ k' in 𝓝[Ici 0 ×ˢ Ici 0 ×ˢ univ] k,
      lowPair h₀ k'.2.1 k'.1 k'.2.2 ∈ nearbyPairDomain P (P.incl y) := by
  obtain ⟨h₁, h₂⟩ := hm.2.2.2.2.2.2
  have hc := ((continuous_nearbyPairMap.comp (contDiff_lowPair h₀).continuous).tendsto k).mono_left
    (nhdsWithin_le_nhds (s := Ici 0 ×ˢ Ici 0 ×ˢ univ))
  have hne : ∀ᶠ k' : ℝ × ℝ × EuclideanSpace ℝ (Fin n) in 𝓝 k, (k'.1, k'.2.2) ≠ 0 :=
    (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousAt.eventually_ne hk
  have hr : ∀ᶠ k' in 𝓝[Ici 0 ×ˢ Ici 0 ×ˢ univ] k,
      (nearbyPairMap (lowPair h₀ k'.2.1 k'.1 k'.2.2)).1 ∈ range (𝓡∂ (n + 1)) ∧
      (nearbyPairMap (lowPair h₀ k'.2.1 k'.1 k'.2.2)).2 ∈ range (𝓡∂ (n + 1)) := by
    filter_upwards [self_mem_nhdsWithin] with k' hk'
    rw [nearbyPairMap_lowPair]
    exact ⟨mem_range_halfSpace.2 (by simpa using mul_nonneg hk'.2.1 hk'.1),
      mem_range_halfSpace.2 (by simp)⟩
  filter_upwards [(tendsto_nhdsWithin_iff.2 ⟨(continuous_fst.tendsto _).comp hc,
      hr.mono fun _ h => h.1⟩).eventually (extChartAt_target_mem_nhdsWithin_of_mem h₁),
    (tendsto_nhdsWithin_iff.2 ⟨(continuous_snd.tendsto _).comp hc,
      hr.mono fun _ h => h.2⟩).eventually (extChartAt_target_mem_nhdsWithin_of_mem h₂),
    nhdsWithin_le_nhds hne, self_mem_nhdsWithin] with k' h1 h2 h3 h4
  exact ⟨h4.2.1, zero_le_one, lowPair_ne h3, by simpa [lowPair] using h4.1, by simp [lowPair],
    Or.inr one_pos, h1, h2⟩

/-- On a bounded region away from the first point, the form is bounded by the height of this
point. -/
theorem exists_lowPair_bound (hF : IsNearbyExtension P (P.incl y) η F) (h0 : VanishesAt η y)
    (L c : ℝ) : ∃ R, 0 < R ∧ ∃ K, 0 ≤ K ∧ ∀ s ε q, 0 < s → s ≤ R → 0 ≤ ε → ε ≤ 1 → ‖q‖ ≤ L →
      1 ≤ ε ^ 2 + (c * ‖q‖) ^ 2 →
        lowPair (boundaryCoord P y y) s ε q ∈ nearbyPairDomain P (P.incl y) ∧
        ‖(F (lowPair (boundaryCoord P y y) s ε q)).compContinuousLinearMap (directionLift n)‖ ≤
          K * ε := by
  obtain ⟨R, hR, hmem⟩ := exists_lowPair_mem y L
  set h₀ := boundaryCoord P y y
  have hne : ∀ {ε : ℝ} {q : EuclideanSpace ℝ (Fin n)}, 1 ≤ ε ^ 2 + (c * ‖q‖) ^ 2 → (ε, q) ≠ 0 :=
    fun h h' => by
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
      norm_num at h
  let A : Set (ℝ × ℝ × EuclideanSpace ℝ (Fin n)) :=
    (Icc 0 1 ×ˢ Icc 0 R ×ˢ Metric.closedBall 0 L) ∩ {k | 1 ≤ k.1 ^ 2 + (c * ‖k.2.2‖) ^ 2}
  have hA : IsCompact A := (isCompact_Icc.prod (isCompact_Icc.prod
    (isCompact_closedBall 0 L))).inter_right (isClosed_le continuous_const (by fun_prop))
  have hAm : ∀ k ∈ A, lowPair h₀ k.2.1 k.1 k.2.2 ∈ nearbyPairDomain P (P.incl y) := fun k hk =>
    hmem _ _ _ hk.1.2.1.1 hk.1.2.1.2 hk.1.1.1 hk.1.1.2 (by simpa using hk.1.2.2) (hne hk.2)
  let f : ℝ × ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin n]→L[ℝ] ℝ :=
    fun k => (F (lowPair h₀ k.2.1 k.1 k.2.2)).compContinuousLinearMap (directionLift n)
  have hf : ∀ k ∈ A, ContDiffWithinAt ℝ 1 f (Ici 0 ×ˢ Ici 0 ×ˢ univ) k := fun k hk => by
    have h1 : ContDiffWithinAt ℝ 1 (fun k : ℝ × ℝ × EuclideanSpace ℝ (Fin n) =>
        F (lowPair h₀ k.2.1 k.1 k.2.2)) (Ici 0 ×ˢ Ici 0 ×ˢ univ) k :=
      ((hF.1 _ (hAm k hk)).of_le (by simp)).comp_of_preimage_mem_nhdsWithin k
        ((contDiff_lowPair h₀).contDiffWithinAt.of_le (by simp))
        (eventually_lowPair_mem (hne hk.2) (hAm k hk))
    exact (ContinuousAlternatingMap.compContinuousLinearMapCLM
      (directionLift n)).contDiff.comp_contDiffWithinAt h1
  have hf0 : ∀ x, (0, x) ∈ A → ∀ᶠ x' in 𝓝 x, x' ∈ Ioi 0 ×ˢ univ → f (0, x') = 0 := fun x hx => by
    have hq : x.2 ≠ 0 := fun h => hne hx.2 (Prod.ext rfl h)
    filter_upwards [(Continuous.prodMk_right (0 : ℝ)).continuousAt.eventually
        (eventually_nhdsWithin_iff.1 (eventually_lowPair_mem (hne hx.2) (hAm _ hx))),
      continuous_snd.continuousAt.eventually_ne hq] with x' h1 h2 h3
    exact comp_directionLift_eq_zero hF h0 h3.1 h2
      (h1 ⟨mem_Ici.2 le_rfl, mem_Ici.2 (mem_Ioi.1 h3.1).le, trivial⟩)
  obtain ⟨K, hK, hb⟩ := exists_norm_le_mul_of_vanishes ((convex_Ici 0).prod convex_univ)
    (prod_mono Ioi_subset_Ici_self subset_rfl) hA (fun k hk => hk.1.1.1) hf hf0
  refine ⟨R, hR, K, hK, fun s ε q hs hsR hε hε1 hq h => ?_⟩
  have hk : (ε, s, q) ∈ A := ⟨⟨⟨hε, hε1⟩, ⟨hs.le, hsR⟩, by simpa using hq⟩, h⟩
  exact ⟨hAm (ε, s, q) hk, hb (ε, s, q) hk ⟨hs, trivial⟩⟩

/-- The point at the height `t` above the boundary point `y`, in the chart there. -/
def pointAbove (P : PolarisedManifold n) (y : P.N) (t : ℝ) : P.M :=
  (extChartAt (𝓡∂ (n + 1)) (P.incl y)).symm
    (extChartAt (𝓡∂ (n + 1)) (P.incl y) (P.incl y) + t • EuclideanSpace.single 0 1)

/-- The point at the height `t` above `y`, with a boundary point at relative position `b`. -/
def boundaryPair (P : PolarisedManifold n) (y : P.N) (t : ℝ) (b : EuclideanSpace ℝ (Fin n)) :
    P.M × P.M :=
  (pointAbove P y t, P.incl (collapseBase y (t • b)))

/-- The density of the form `η` on the boundary points, seen from the height `t` above `y`. -/
def sliceDensity (η : P.PairForm n) (y : P.N) (t : ℝ) (b : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (Manifold.pullback 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
    (boundaryPair P y t) η b : EuclideanSpace ℝ (Fin n) [⋀^Fin n]→L[ℝ] ℝ)
      fun i => EuclideanSpace.single i 1

/-- The boundary coordinates of a collapsing boundary point. -/
def boundaryShift (P : PolarisedManifold n) (y : P.N) (h : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  boundaryCoord P y (collapseBase y h)

/-- The boundary coordinates are smooth. -/
theorem contDiffAt_boundaryShift (y : P.N) : ContDiffAt ℝ ∞ (boundaryShift P y) 0 := by
  have h := (contDiffAt_boundaryCoord_symm (P := P) (y₀ := y) (y := y) (mem_extChartAt_source _)).1
  rw [← add_zero (extChartAt (𝓡 n) y y)] at h
  exact h.comp 0 (contDiffAt_const.add contDiffAt_id)

/-- The density in terms of the extension of the form to the blown-up pairs. -/
theorem sliceDensity_eq (hF : IsNearbyExtension P (P.incl y) η F) {s ε : ℝ} (hs : 0 < s)
    {b : EuclideanSpace ℝ (Fin n)}
    (hm : lowPair (boundaryCoord P y y) s ε
      (s⁻¹ • (boundaryShift P y ((s * ε) • b) - boundaryCoord P y y)) ∈
        nearbyPairDomain P (P.incl y))
    (hd : DifferentiableAt ℝ (boundaryShift P y) ((s * ε) • b))
    (hb : ∀ᶠ h in 𝓝 ((s * ε) • b), P.incl (collapseBase y h) ∈
      (extChartAt (𝓡∂ (n + 1)) (P.incl y)).source) :
    sliceDensity η y (s * ε) b =
      (F (lowPair (boundaryCoord P y y) s ε
        (s⁻¹ • (boundaryShift P y ((s * ε) • b) - boundaryCoord P y y)))).compContinuousLinearMap
        (directionLift n) fun i => ε • fderiv ℝ (boundaryShift P y) ((s * ε) • b)
          (EuclideanSpace.single i 1) := by
  set h₀ := boundaryCoord P y y
  let C : EuclideanSpace ℝ (Fin n) → NearbyPair n := fun b' =>
    lowPair h₀ s ε (s⁻¹ • (boundaryShift P y ((s * ε) • b') - h₀))
  have hκ : HasFDerivAt (fun b' => s⁻¹ • (boundaryShift P y ((s * ε) • b') - h₀))
      (ε • fderiv ℝ (boundaryShift P y) ((s * ε) • b)) b := by
    have h := ((hd.hasFDerivAt.comp b ((hasFDerivAt_id b).const_smul (s * ε))).sub_const
      h₀).const_smul s⁻¹
    refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [smul_smul, hs.ne']
  have hC : HasFDerivAt C
      ((directionLift n).comp (ε • fderiv ℝ (boundaryShift P y) ((s * ε) • b))) b :=
    ((hasFDerivAt_const h₀ b).prodMk ((hasFDerivAt_const s b).prodMk
      ((hasFDerivAt_const (ε • EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)) b).prodMk
        ((hasFDerivAt_const (1 : ℝ) b).prodMk (((horizontalLift n).hasFDerivAt.comp b
          hκ).sub_const (ε • EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)))))) :)
  have hval : ∀ b', nearbyPairMap (C b') = (horizontalLift n h₀ +
      (s * ε) • EuclideanSpace.single 0 1, horizontalLift n (boundaryShift P y ((s * ε) • b'))) :=
    fun b' => by
      rw [nearbyPairMap_lowPair, smul_inv_smul₀ hs.ne', add_sub_cancel]
  have hsrc : ∀ᶠ b' in 𝓝 b, P.incl (collapseBase y ((s * ε) • b')) ∈
      (extChartAt (𝓡∂ (n + 1)) (P.incl y)).source :=
    (continuous_const_smul (s * ε)).continuousAt.eventually hb
  have htar : horizontalLift n h₀ + (s * ε) • EuclideanSpace.single 0 1 ∈
      (extChartAt (𝓡∂ (n + 1)) (P.incl y)).target := by
    have h := hm.2.2.2.2.2.2.1
    rwa [nearbyPairMap_lowPair] at h
  have hread := comp_mfderiv_eq (I := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η
    (f := boundaryPair P y (s * ε)) (g := nearbyPairMap ∘ C) (z := b) (x₀ := (P.incl y, P.incl y))
    ((contDiff_nearbyPairMap.differentiable (by simp) _).comp b hC.differentiableAt)
    (hsrc.mono fun b' hb' => by
      rw [Function.comp_apply, hval, extChartAt_prod]
      refine ⟨htar, ?_⟩
      have h := (extChartAt (𝓡∂ (n + 1)) (P.incl y)).map_source hb'
      rwa [extChartAt_incl hb'] at h)
    (hsrc.mono fun b' hb' => by
      rw [Function.comp_apply, Function.comp_apply, hval, extChartAt_prod]
      refine Prod.ext ?_ ?_
      · show pointAbove P y (s * ε) = (extChartAt _ _).symm _
        rw [pointAbove, extChartAt_incl (mem_extChartAt_source _)]
      · show P.incl (collapseBase y ((s * ε) • b')) = (extChartAt _ _).symm _
        rw [boundaryShift, ← extChartAt_incl hb']
        exact ((extChartAt _ _).left_inv hb').symm)
  rw [Function.comp_apply, ← nearbyPull_eq_of_pos hF hC.differentiableAt hm hs one_pos] at hread
  refine (DFunLike.congr_fun hread _).trans ?_
  rw [nearbyPull, hC.fderiv]
  rfl

/-- The boundary coordinates at the point itself. -/
theorem boundaryShift_zero (y : P.N) : boundaryShift P y 0 = boundaryCoord P y y := by
  rw [boundaryShift, collapseBase_zero]

/-- The differential of the boundary coordinates is invertible. -/
theorem hasFDerivAt_boundaryShift (y : P.N) :
    HasFDerivAt (boundaryShift P y) (boundaryFrame P y y) 0 := by
  obtain ⟨h, h'⟩ :=
    contDiffAt_boundaryCoord_symm (P := P) (y₀ := y) (y := y) (mem_extChartAt_source _)
  have h1 := (h.differentiableAt (by simp)).hasFDerivAt
  rw [h', ← add_zero (extChartAt (𝓡 n) y y)] at h1
  exact (hasFDerivAt_comp_add_left (extChartAt (𝓡 n) y y)).2 h1

/-- **The density of the boundary points decays** with the relative position as the density of the
Poisson kernel of the half space. -/
theorem exists_sliceDensity_bound (hη : IsSmoothOnTwoPoints P η) (h0 : VanishesAt η y) :
    ∃ R, 0 < R ∧ ∃ K, 0 ≤ K ∧ ∀ t b, 0 < t → t * √(1 + ‖b‖ ^ 2) ≤ R →
      |sliceDensity η y t b| ≤ K * (√(1 + ‖b‖ ^ 2))⁻¹ ^ (n + 1) := by
  obtain ⟨F, hF⟩ := hη.2 (P.incl y)
  set κ := boundaryShift P y with hκd
  have hκ : HasFDerivAt κ (boundaryFrame P y y) 0 := hasFDerivAt_boundaryShift y
  let T := (LinearEquiv.ofBijective (boundaryFrame P y y).toLinearMap
    (boundaryFrame_bijective (mem_extChartAt_source _))).toContinuousLinearEquiv
  have hΘ := hκ.isTheta_sub T.toHomeomorph.isInducing
  obtain ⟨L, hL, h1⟩ := hΘ.1.exists_pos
  obtain ⟨c, hc, h2⟩ := hΘ.2.exists_pos
  have h3 : ∀ᶠ h in 𝓝 (0 : EuclideanSpace ℝ (Fin n)), DifferentiableAt ℝ κ h :=
    (((contDiffAt_boundaryShift y).of_le (m := 1) (by simp)).eventually (by simp)).mono
      fun h hh => hh.differentiableAt one_ne_zero
  have h4 : ∀ᶠ h in 𝓝 (0 : EuclideanSpace ℝ (Fin n)),
      ‖fderiv ℝ κ h‖ < ‖fderiv ℝ κ 0‖ + 1 :=
    ((contDiffAt_boundaryShift y).continuousAt_fderiv (by simp)).norm.eventually
      (eventually_lt_nhds (lt_add_one _))
  have h5 : ∀ᶠ h in 𝓝 (0 : EuclideanSpace ℝ (Fin n)), P.incl (collapseBase y h) ∈
      (extChartAt (𝓡∂ (n + 1)) (P.incl y)).source := by
    refine (P.smooth_incl.continuous.continuousAt.comp continuousAt_collapseBase).eventually ?_
    rw [Function.comp_apply, collapseBase_zero]
    exact extChartAt_source_mem_nhds _
  obtain ⟨r, hr, hev⟩ := Metric.eventually_nhds_iff_ball.1
    (h1.bound.and (h2.bound.and (h3.and (h4.and h5.eventually_nhds))))
  obtain ⟨R, hR, K, hK, hb⟩ := exists_lowPair_bound hF h0 L c
  refine ⟨min R (r / 2), by positivity, K * (‖fderiv ℝ κ 0‖ + 1) ^ n, by positivity,
    fun t b ht hbt => ?_⟩
  set σ := √(1 + ‖b‖ ^ 2)
  have hσ2 : σ ^ 2 = 1 + ‖b‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hσ1 : 1 ≤ σ := Real.one_le_sqrt.2 (by nlinarith [sq_nonneg ‖b‖])
  have hσ : 0 < σ := one_pos.trans_le hσ1
  have hbσ : ‖b‖ ≤ σ := Real.le_sqrt_of_sq_le (by linarith)
  have hs : 0 < t * σ := mul_pos ht hσ
  have hts : t * σ * σ⁻¹ = t := mul_inv_cancel_right₀ hσ.ne' t
  have hball : t • b ∈ Metric.ball 0 r := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    calc t * ‖b‖ ≤ t * σ := mul_le_mul_of_nonneg_left hbσ ht.le
      _ ≤ r / 2 := hbt.trans (min_le_right _ _)
      _ < r := half_lt_self hr
  obtain ⟨hL', hc', hd, hn, hsrc⟩ := hev _ hball
  rw [sub_zero, hκd, boundaryShift_zero, ← hκd, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    at hL' hc'
  set q := (t * σ)⁻¹ • (κ (t • b) - boundaryCoord P y y)
  have hqn : ‖q‖ = (t * σ)⁻¹ * ‖κ (t • b) - boundaryCoord P y y‖ := by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hs]
  have hq : ‖q‖ ≤ L := by
    rw [hqn, inv_mul_le_iff₀ hs]
    exact hL'.trans (by nlinarith [mul_le_mul_of_nonneg_left hbσ (mul_nonneg hL.le ht.le)])
  have hq' : ‖b‖ ≤ σ * (c * ‖q‖) := by
    rw [hqn, ← mul_le_mul_iff_right₀ ht]
    refine hc'.trans_eq ?_
    field_simp
  have h1 : 1 ≤ σ⁻¹ ^ 2 + (c * ‖q‖) ^ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg b) hq' 2
    rw [mul_pow] at h
    rw [← mul_le_mul_iff_right₀ (pow_pos hσ 2), mul_one, mul_add, ← mul_pow,
      mul_inv_cancel₀ hσ.ne', one_pow]
    linarith
  obtain ⟨hm, hΦ⟩ := hb (t * σ) σ⁻¹ q hs (hbt.trans (min_le_left _ _)) (by positivity)
    (inv_le_one_of_one_le₀ hσ1) hq h1
  have heq := sliceDensity_eq hF (s := t * σ) (ε := σ⁻¹) (b := b) hs (by rwa [hts])
    (by rwa [hts]) (by rwa [hts])
  rw [hts] at heq
  rw [heq, ← Real.norm_eq_abs]
  refine (ContinuousAlternatingMap.le_opNorm _ _).trans ?_
  have hv : ∀ i ∈ Finset.univ, ‖σ⁻¹ • fderiv ℝ κ (t • b) (EuclideanSpace.single i 1)‖ ≤
      σ⁻¹ * (‖fderiv ℝ κ 0‖ + 1) := fun i _ => by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hσ]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine ((fderiv ℝ κ (t • b)).le_opNorm _).trans ?_
    rw [PiLp.norm_single, norm_one, mul_one]
    exact hn.le
  refine (mul_le_mul hΦ (Finset.prod_le_prod (fun _ _ => norm_nonneg _) hv)
    (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)).trans_eq ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, pow_succ]
  ring

/-- The form `η` on the boundary points, the first point being `x`. -/
def sliceForm (η : P.PairForm n) (x : P.M) :
    (z : P.N) → TangentSpace (𝓡 n) z [⋀^Fin n]→L[ℝ] ℝ :=
  Manifold.pullback (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (fun z => (x, P.incl z)) η

/-- **Away from the boundary point the integral tends to zero**, as the first point tends to it. -/
theorem tendsto_integral_sliceForm_far (hη : IsSmoothOnTwoPoints P η) (h0 : VanishesAt η y)
    {ρ : P.N → ℝ} (hρ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ ρ) (hρ0 : ∀ᶠ z in 𝓝 y, ρ z = 0) :
    Tendsto (fun x => Manifold.integral (𝓡 n) P.boundaryOrientation fun z =>
      ρ z • sliceForm η x z) (𝓝 (P.incl y)) (𝓝 0) := by
  rw [P.isBoundary.2.1.isInducing.nhds_eq_comap] at hρ0
  obtain ⟨V, hV, hVρ⟩ := mem_comap.1 hρ0
  obtain ⟨V₂, hV₂, hV₂o, hyV₂⟩ := mem_nhds_iff.1 hV
  obtain ⟨C, hC, hCc, hCV⟩ := exists_mem_nhds_isClosed_subset (hV₂o.mem_nhds hyV₂)
  obtain ⟨η', hη', hout, -⟩ := Manifold.BoundaryKernel.exists_isSmoothForm_eq_outside
    (I := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) isClosed_diagonal
    (hCc.prod hV₂o.isClosed_compl).isOpen_compl
    (fun p (hp : p.1 = p.2) h => h.2 (hp ▸ hCV h.1)) (fun p hp => hη.contDiffWithinAt p hp)
  have hf : ContMDiff ((𝓡∂ (n + 1)).prod (𝓡 n)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ∞
      (Prod.map id P.incl : P.M × P.N → P.M × P.M) := contMDiff_id.prodMap P.smooth_incl
  have hγ := (hη'.pullback hf).fun_smul (hρ.comp contMDiff_snd)
  have hlim := (Manifold.continuous_integral_pullback_slice finrank_euclideanSpace_fin.symm
    P.boundaryOrientation hγ).tendsto (P.incl y)
  have hslice : ∀ x z, (Manifold.pullback (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡 n)) (fun z => (x, z))
      (fun p => (ρ ∘ Prod.snd) p • Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡 n))
        ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (Prod.map id P.incl) η' p) z) =
      ρ z • sliceForm η' x z := fun x z => by
    have h := congrFun (Manifold.pullback_comp (η := η') (hf.mdifferentiable (by simp))
      ((contMDiff_const.prodMk contMDiff_id : ContMDiff (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡 n)) ∞
        fun z : P.N => (x, z)).mdifferentiable (by simp))) z
    exact congrArg (ρ z • ·) h.symm
  have hval : ∀ x ∈ C, ∀ z, ρ z • sliceForm η' x z = ρ z • sliceForm η x z :=
    fun x hx z => by
      by_cases hz : P.incl z ∈ V₂
      · rw [show ρ z = 0 from hVρ (hV₂ hz), zero_smul, zero_smul]
      · rw [sliceForm, Manifold.pullback, (hout (x, P.incl z) (not_not.2 ⟨hx, hz⟩)).1]
        rfl
  have hzero : ∀ z, ρ z • sliceForm η (P.incl y) z = 0 := fun z => by
    by_cases hz : ρ z = 0
    · rw [hz, zero_smul]
    · have hne : P.incl y ≠ P.incl z := fun h => hz (hVρ (hV₂ (show P.incl z ∈ V₂ from h ▸ hyV₂)))
      refine (congrArg (ρ z • ·) (ContinuousAlternatingMap.ext fun v => ?_)).trans (smul_zero _)
      refine Eq.trans ?_ (h0 _ hne fun i => mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl z (v i))
      have hd := mfderiv_prodMk (I := 𝓡 n) (I' := 𝓡∂ (n + 1)) (I'' := 𝓡∂ (n + 1)) (x := z)
        (f := fun _ => P.incl y) (g := P.incl) mdifferentiableAt_const
        (P.smooth_incl.mdifferentiableAt (by simp))
      rw [mfderiv_const] at hd
      rw [sliceForm, Manifold.pullback, hd]
      rfl
  rw [Manifold.BoundaryKernel.integral_eq_zero _ fun z =>
    (hslice _ z).trans ((hval _ (mem_of_mem_nhds hC) z).trans (hzero z))] at hlim
  refine hlim.congr' (eventually_of_mem hC fun x hx => ?_)
  exact congrArg (Manifold.integral (𝓡 n) P.boundaryOrientation)
    (funext fun z => (hslice x z).trans (hval x hx z))

end BVBFV

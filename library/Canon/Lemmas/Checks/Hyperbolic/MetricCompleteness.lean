/-
A hyperbolic 3-manifold is complete exactly when it is complete as a metric space.
-/
import Canon.Hyperbolic.Completion
import Canon.Hyperbolic.ManifoldCompletion
import Canon.Lemmas.Checks.Hyperbolic.PathLifts
import Canon.Lemmas.Covering.SimplyConnectedCover
import Canon.Lemmas.Hyperbolic.DevelopedDistance
import Canon.Lemmas.Hyperbolic.PathDistanceTopology

/-!
# Complete hyperbolic structures and complete metrics

A hyperbolic structure on a 3-manifold is complete when its developing map is a covering map.  By
Thurston this holds exactly when the manifold is a complete metric space for the distance of the
structure, the infimum of the lengths of the paths between two points.

## Main results

* `Checks.MetricCompleteness.isComplete_iff`: both notions of completeness agree.
* `Checks.MetricCompleteness.isComplete_iff_forall_cauchy`: the same with Cauchy sequences for the
  distance along developed paths.
-/

open Set Filter Topology unitInterval
open scoped ENNReal

namespace Checks.MetricCompleteness

open Hyperbolic

variable {X : Type*} [TopologicalSpace X] {E : Type*} [TopologicalSpace E] {Γ : Type*} [Group Γ]
  [MulAction Γ E] {e : X ≃ₜ MulAction.orbitRel.Quotient Γ E}

/-- The developing map is a local homeomorphism. -/
theorem isLocalHomeomorph_dev (P : DevelopingPair e) : IsLocalHomeomorph P.dev := by
  refine IsLocalHomeomorph.mk _ fun p => ?_
  obtain ⟨φ, hφ, hp⟩ := P.exists_mem_atlas (e.symm (Quotient.mk _ p))
  obtain ⟨g, hg⟩ := P.dev_eventuallyEq φ hφ p hp
  obtain ⟨e₁, hp₁, he₁⟩ := P.isQuotientCoveringMap_proj.isCoveringMap.isLocalHomeomorph p
  obtain ⟨U, hU, hUo, hpU⟩ := mem_nhds_iff.1 hg
  refine ⟨((e₁.trans φ).trans g.toHomeomorph.toOpenPartialHomeomorph).restr U, ?_, ?_⟩
  · rw [OpenPartialHomeomorph.restr_source' _ _ hUo]
    refine ⟨?_, hpU⟩
    simp only [OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source,
      preimage_univ, inter_univ]
    exact ⟨hp₁, by rw [mem_preimage, ← he₁]; exact hp⟩
  · intro q hq
    rw [OpenPartialHomeomorph.restr_source' _ _ hUo] at hq
    exact (hU hq.2).trans (congrArg (fun x => g (φ x)) (congrFun he₁ q))

/-- The universal cover of a developing pair is Hausdorff. -/
theorem t2Space_cover (P : DevelopingPair e) : T2Space E := by
  have := P.t2Space
  have hcov := P.isQuotientCoveringMap_proj.isCoveringMap
  refine ⟨fun p q hpq => ?_⟩
  by_cases h : e.symm (Quotient.mk _ p) = e.symm (Quotient.mk _ q)
  · exact hcov.isSeparatedMap p q h hpq
  · obtain ⟨u, v, hu, hv, hpu, hqv, huv⟩ := t2_separation h
    exact ⟨_, _, hu.preimage hcov.continuous, hv.preimage hcov.continuous, hpu, hqv, huv.preimage _⟩

/-- The distance of two points on a curve of the universal cover is at most the length of the
developed curve between them. -/
theorem pathEDist_le (P : DevelopingPair e) {a : ℝ → E} {s s' : ℝ} (hs : s ≤ s')
    (ha : ContinuousOn a (Icc s s')) {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ r ∈ Icc s s', ∀ r' ∈ Icc s s', r ≤ r' →
      edist (P.dev (a r')) (P.dev (a r)) ≤ ENNReal.ofReal (L * (r' - r))) :
    P.manifoldStructure.pathEDist (e.symm (Quotient.mk _ (a s))) (e.symm (Quotient.mk _ (a s'))) ≤
      ENNReal.ofReal (L * (s' - s)) := by
  have hmem : ∀ u : I, s + u * (s' - s) ∈ Icc s s' := fun u =>
    ⟨by nlinarith [u.2.1], by nlinarith [u.2.2]⟩
  let b : C(I, E) := ⟨fun u => a (s + u * (s' - s)), ha.comp_continuous (by fun_prop) hmem⟩
  have hb := P.pathEDist_manifoldStructure_le b
  have h0 : b 0 = a s := congrArg a (by simp)
  have h1 : b 1 = a s' := congrArg a (by simp)
  rw [h0, h1] at hb
  refine hb.trans (eVariationOn_univ_le_of_edist_le (mul_nonneg hL (sub_nonneg.2 hs))
    fun u v huv => ?_)
  have huv' : (u : ℝ) ≤ v := huv
  refine (hlip _ (hmem u) _ (hmem v) (by nlinarith)).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  ring

/-- In a complete manifold the projection of a partial lift of a Lipschitz path has a limit. -/
theorem exists_tendsto_proj (P : DevelopingPair e) (hS : CompleteSpace P.manifoldStructure.Metrized)
    {c : ℝ → Hyperbolic.UpperHalfSpace} {L : ℝ} (hL : 0 ≤ L) (hc : ∀ r r', 0 ≤ r → r ≤ r' → r' ≤ 1 →
      edist (c r') (c r) ≤ ENNReal.ofReal (L * (r' - r)))
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) {a : ℝ → E} (ha : ContinuousOn a (Ico 0 t))
    (hac : ∀ s ∈ Ico 0 t, P.dev (a s) = c s) :
    ∃ x : X, Tendsto (fun s => e.symm (Quotient.mk _ (a s))) (𝓝[<] t) (𝓝 x) := by
  let S := P.manifoldStructure
  have hlt : ∀ s ∈ Ico 0 t, ∀ s' ∈ Ico 0 t, s ≤ s' →
      S.pathEDist (e.symm (Quotient.mk _ (a s))) (e.symm (Quotient.mk _ (a s'))) ≤
        ENNReal.ofReal (L * (s' - s)) := by
    intro s hs s' hs' hss'
    have hsub : Icc s s' ⊆ Ico 0 t := fun r hr => ⟨hs.1.trans hr.1, hr.2.trans_lt hs'.2⟩
    refine pathEDist_le P hss' (ha.mono hsub) hL fun r hr r' hr' hrr' => ?_
    rw [hac r (hsub hr), hac r' (hsub hr')]
    exact hc r r' (hsub hr).1 hrr' ((hsub hr').2.le.trans ht.2)
  let u : ℝ → S.Metrized := fun s => e.symm (Quotient.mk _ (a s))
  have hcauchy : Cauchy (map u (𝓝[<] t)) := by
    refine EMetric.cauchy_iff.2 ⟨map_neBot.ne, fun ε hε => ?_⟩
    obtain ⟨r, hr0, hrε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
    have hr0' : (0 : ℝ) < r := by exact_mod_cast hr0
    have hδ : 0 < r / (L + 1) := by positivity
    have hsmall : ∀ s ∈ Ioo (t - r / (L + 1)) t ∩ Ico 0 t,
        ∀ s' ∈ Ioo (t - r / (L + 1)) t ∩ Ico 0 t, s ≤ s' →
        S.pathEDist (e.symm (Quotient.mk _ (a s))) (e.symm (Quotient.mk _ (a s'))) < ε := by
      intro s hs s' hs' hss'
      refine (hlt s hs.2 s' hs'.2 hss').trans_lt (lt_of_le_of_lt ?_ hrε)
      rw [← ENNReal.ofReal_coe_nnreal]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : s' - s ≤ r / (L + 1) := by linarith [hs.1.1, hs'.1.2]
      calc L * (s' - s) ≤ (L + 1) * (r / (L + 1)) :=
            mul_le_mul (by linarith) h1 (sub_nonneg.2 hss') (by linarith)
        _ = r := by field_simp
    refine ⟨_, image_mem_map (inter_mem (Ioo_mem_nhdsLT (sub_lt_self t hδ))
      (Ico_mem_nhdsLT ht.1)), ?_⟩
    rintro _ ⟨s, hs, rfl⟩ _ ⟨s', hs', rfl⟩
    rcases le_total s s' with h | h
    · exact hsmall s hs s' hs' h
    · exact (S.pathEDist_comm _ _).trans_lt (hsmall s' hs' s hs h)
  have : CompleteSpace S.Metrized := hS
  obtain ⟨x, hx⟩ := CompleteSpace.complete hcauchy
  exact ⟨x, hx.trans_eq (S.nhds_metrized_eq x)⟩

/-- The straight path from `o` to a point in the coordinates of the upper half-space. -/
noncomputable def contraction (o : Hyperbolic.UpperHalfSpace) :
    C(I × Hyperbolic.UpperHalfSpace, Hyperbolic.UpperHalfSpace) where
  toFun q := upperHalfSpaceIsometryEquiv.symm
    (HalfSpaceModel.segment (upperHalfSpaceIsometryEquiv o) (upperHalfSpaceIsometryEquiv q.2) q.1)
  continuous_toFun := by
    refine upperHalfSpaceIsometryEquiv.symm.continuous.comp (Continuous.subtype_mk ?_ _)
    have h := continuous_subtype_val.comp
      (upperHalfSpaceIsometryEquiv.continuous.comp (continuous_snd (X := I)))
    exact (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      continuous_const).add ((continuous_subtype_val.comp continuous_fst).smul h))

/-- The straight path from `o` to `x` starts at `o`. -/
theorem contraction_zero (o x : Hyperbolic.UpperHalfSpace) : contraction o (0, x) = o :=
  (congrArg _ (HalfSpaceModel.segment _ _).source).trans
    (upperHalfSpaceIsometryEquiv.symm_apply_apply o)

/-- The straight path from `o` to `x` ends at `x`. -/
theorem contraction_one (o x : Hyperbolic.UpperHalfSpace) : contraction o (1, x) = x :=
  (congrArg _ (HalfSpaceModel.segment _ _).target).trans
    (upperHalfSpaceIsometryEquiv.symm_apply_apply x)

/-- The straight path from `o` to itself is constant. -/
theorem contraction_self (o : Hyperbolic.UpperHalfSpace) (t : I) : contraction o (t, o) = o := by
  refine (congrArg _ (Subtype.ext ?_)).trans (upperHalfSpaceIsometryEquiv.symm_apply_apply o)
  rw [HalfSpaceModel.segment_apply_coe]
  module

/-- A straight path is Lipschitz for the hyperbolic distance. -/
theorem exists_edist_contraction_le (o x : Hyperbolic.UpperHalfSpace) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ r r' : I, r ≤ r' →
      edist (contraction o (r', x)) (contraction o (r, x)) ≤ ENNReal.ofReal (L * (r' - r)) := by
  refine ⟨‖(upperHalfSpaceIsometryEquiv o).1 - (upperHalfSpaceIsometryEquiv x).1‖ /
    min (upperHalfSpaceIsometryEquiv o).height (upperHalfSpaceIsometryEquiv x).height,
    div_nonneg (norm_nonneg _) (lt_min (upperHalfSpaceIsometryEquiv o).2
      (upperHalfSpaceIsometryEquiv x).2).le, fun r r' h => ?_⟩
  refine (upperHalfSpaceIsometryEquiv.symm.edist_eq _ _).trans_le ?_
  rw [edist_dist]
  exact ENNReal.ofReal_le_ofReal (HalfSpaceModel.dist_segment_le _ _ h)

/-- The developing map is bijective when it lifts straight paths. -/
theorem bijective_dev_of_lifts (P : DevelopingPair e) (p : E) (h : ∀ x, ∃ a : C(I, E), a 0 = p ∧
    ∀ t, P.dev (a t) = contraction (P.dev p) (t, x)) : Function.Bijective P.dev := by
  have := P.simplyConnectedSpace
  have := t2Space_cover P
  exact ChecksPathLifts.bijective_of_contraction (isLocalHomeomorph_dev P)
    (T2Space.isSeparatedMap P.dev) (contraction (P.dev p)) (contraction_one _)
    (contraction_self _) h

/-- If the manifold is a complete metric space, then its developing map is bijective. -/
theorem bijective_dev (P : DevelopingPair e) (hS : CompleteSpace P.manifoldStructure.Metrized) :
    Function.Bijective P.dev := by
  have := P.simplyConnectedSpace
  have := t2Space_cover P
  obtain ⟨p⟩ := (inferInstance : Nonempty E)
  refine bijective_dev_of_lifts P p fun x => ?_
  obtain ⟨L, hL, hlip⟩ := exists_edist_contraction_le (P.dev p) x
  let c : ℝ → Hyperbolic.UpperHalfSpace := fun s =>
    contraction (P.dev p) (projIcc 0 1 zero_le_one s, x)
  have hc : Continuous c := by fun_prop
  have hc0 : P.dev p = c 0 := by
    simp only [c, projIcc_left]
    exact (contraction_zero _ _).symm
  obtain ⟨a, ha⟩ := ChecksPathLifts.exists_lift (isLocalHomeomorph_dev P)
    (T2Space.isSeparatedMap P.dev) hc hc0 fun t ht a ha _ hac => by
    obtain ⟨y, hy⟩ := exists_tendsto_proj P hS hL (fun r r' hr hrr' hr' => by
      have h := hlip _ _ (monotone_projIcc (zero_le_one (α := ℝ)) hrr')
      rwa [coe_projIcc, coe_projIcc, min_eq_right (hrr'.trans hr'), max_eq_right hr,
        min_eq_right hr', max_eq_right (hr.trans hrr')] at h) ht ha hac
    exact ChecksPathLifts.exists_tendsto_of_isCoveringMap
      P.isQuotientCoveringMap_proj.isCoveringMap ht.1 ha hy
  refine ⟨⟨fun t => a t, ha.1.comp_continuous continuous_subtype_val fun t => t.2⟩, ha.2.1,
    fun t => (ha.2.2 t t.2).trans ?_⟩
  simp only [c, projIcc_val]

/-- The developing map of a complete structure is bijective, as a covering map. -/
theorem bijective_dev_of_isComplete (P : DevelopingPair e) (h : P.IsComplete) :
    Function.Bijective P.dev := by
  have := P.simplyConnectedSpace
  obtain ⟨p⟩ := (inferInstance : Nonempty E)
  refine bijective_dev_of_lifts P p fun x => ?_
  have h' : IsCoveringMap P.dev := h
  let c : C(I, Hyperbolic.UpperHalfSpace) :=
    (contraction (P.dev p)).comp ⟨fun t => (t, x), by fun_prop⟩
  have hc : c 0 = P.dev p := contraction_zero _ _
  exact ⟨h'.liftPath c p hc, h'.liftPath_zero c p hc,
    fun t => congrFun (h'.liftPath_lifts c p hc) t⟩

/-- A point near the image of `p` is the image of a point whose developed image is near that of
`p`. -/
theorem exists_edist_dev_lt (P : DevelopingPair e) (p : E) (y : X) {ε : ℝ≥0∞}
    (h : P.manifoldStructure.pathEDist (e.symm (Quotient.mk _ p)) y < ε) :
    ∃ q : E, e.symm (Quotient.mk _ q) = y ∧ edist (P.dev p) (P.dev q) < ε := by
  rw [P.pathEDist_manifoldStructure] at h
  obtain ⟨a, h⟩ := iInf_lt_iff.1 h
  obtain ⟨h0, h⟩ := iInf_lt_iff.1 h
  obtain ⟨h1, h⟩ := iInf_lt_iff.1 h
  obtain ⟨γ, hγ⟩ := P.isQuotientCoveringMap_proj.apply_eq_iff_mem_orbit.1 h0.symm
  refine ⟨γ • a 1, ?_, ?_⟩
  · rw [← h1]
    exact P.isQuotientCoveringMap_proj.apply_eq_iff_mem_orbit.2 ⟨γ, rfl⟩
  · have h2 := eVariationOn.edist_le (fun t => P.dev (a t)) (mem_univ (0 : I)) (mem_univ (1 : I))
    refine lt_of_le_of_lt ?_ h
    rw [← hγ]
    change edist (P.dev (γ • a 0)) _ ≤ _
    rw [P.dev_apply, P.dev_apply, (P.hol γ).isometry.edist_eq]
    exact h2

/-- **A hyperbolic structure is complete exactly when the manifold is a complete metric space**: its
developing map is a covering map exactly when every Cauchy sequence for the path distance
converges. -/
theorem isComplete_iff (P : DevelopingPair e) :
    P.IsComplete ↔ CompleteSpace P.manifoldStructure.Metrized := by
  refine ⟨fun h => ?_, fun h =>
    ((isLocalHomeomorph_dev P).toHomeomorphOfBijective (bijective_dev P h)).isCoveringMap⟩
  let S := P.manifoldStructure
  let φ : E ≃ₜ Hyperbolic.UpperHalfSpace :=
    (isLocalHomeomorph_dev P).toHomeomorphOfBijective (bijective_dev_of_isComplete P h)
  refine EMetric.complete_of_convergent_controlled_sequences (α := S.Metrized)
    (fun n => 1 / 2 ^ n) (fun n => by simp) fun u hu => ?_
  -- the points of the sequence are lifted one after the other
  obtain ⟨p₀, hp₀⟩ := P.isQuotientCoveringMap_proj.surjective (u 0)
  have step : ∀ (n : ℕ) (q : {q : E // e.symm (Quotient.mk _ q) = u n}),
      ∃ q' : {q : E // e.symm (Quotient.mk _ q) = u (n + 1)},
        edist (P.dev q) (P.dev q') < 1 / 2 ^ n := fun n q => by
    obtain ⟨q', hq', h'⟩ := exists_edist_dev_lt P q.1 (u (n + 1)) (ε := 1 / 2 ^ n) (by
      rw [q.2]
      exact hu n n (n + 1) le_rfl n.le_succ)
    exact ⟨⟨q', hq'⟩, h'⟩
  choose F hF using step
  let p : ∀ n, {q : E // e.symm (Quotient.mk _ q) = u n} := fun n =>
    Nat.rec ⟨p₀, hp₀⟩ (fun n q => F n q) n
  have hcauchy : CauchySeq fun n => φ (p n).1 :=
    cauchySeq_of_edist_le_geometric_two 1 ENNReal.one_ne_top fun n => (hF n (p n)).le
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hp : Tendsto (fun n => (p n).1) atTop (𝓝 (φ.symm y)) :=
    ((φ.symm.continuous.tendsto y).comp hy).congr fun n => φ.symm_apply_apply (p n).1
  refine ⟨(e.symm (Quotient.mk _ (φ.symm y)) : X), ?_⟩
  have hlim := (P.isQuotientCoveringMap_proj.continuous.tendsto (φ.symm y)).comp hp
  exact (hlim.congr fun n => (p n).2).trans_eq (S.nhds_metrized_eq _).symm

/-- A hyperbolic structure is complete exactly when every sequence of points that is a Cauchy
sequence for the distance along developed paths converges for this distance. -/
theorem isComplete_iff_forall_cauchy (P : DevelopingPair e) :
    P.IsComplete ↔ ∀ u : ℕ → X,
      (∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, P.hyperbolicEDist (u m) (u n) < ε) →
        ∃ x, Tendsto (fun n => P.hyperbolicEDist (u n) x) atTop (𝓝 0) := by
  have hd : P.hyperbolicEDist = P.manifoldStructure.pathEDist :=
    funext₂ fun x y => (P.pathEDist_manifoldStructure x y).symm
  rw [isComplete_iff, hd]
  constructor
  · intro h u hu
    have : CompleteSpace P.manifoldStructure.Metrized := h
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete (β := ℕ)
      (EMetric.cauchySeq_iff.2 hu : CauchySeq (α := P.manifoldStructure.Metrized) u)
    exact ⟨x, tendsto_iff_edist_tendsto_0.1 hx⟩
  · intro h
    refine EMetric.complete_of_cauchySeq_tendsto (α := P.manifoldStructure.Metrized) fun u hu => ?_
    obtain ⟨x, hx⟩ := h u (EMetric.cauchySeq_iff.1 hu)
    exact ⟨x, tendsto_iff_edist_tendsto_0.2 hx⟩

end Checks.MetricCompleteness

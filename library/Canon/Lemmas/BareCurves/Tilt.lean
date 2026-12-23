/-
Lemmas only: small displacements of a vector space that fix a submanifold.
-/
import Canon.Lemmas.Manifold.EmbeddedFactor

/-!
# Displacements that fix a submanifold

An open subset of a vector space is displaced a little, so that a submanifold stays fixed, no other
point comes to it, and the normal vectors of the submanifold are turned in a given direction.

## Main results

* `BareCurves.exists_contDiffOn_factor`: functions extend from a submanifold that is closed in an
  open set.
* `BareCurves.exists_tilt`: the displacements.
* `BareCurves.exists_isCompact_of_norm_le`: they are proper.
-/

open Filter Function Manifold Metric Set Topology TopologicalSpace
open scoped ContDiff

noncomputable section

namespace BareCurves


/-- **Extension from a submanifold** that is closed in an open set. -/
theorem exists_contDiffOn_factor {F K M W V : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [TopologicalSpace K] {J : ModelWithCorners ℝ F K} [J.Boundaryless]
    [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M] [NormedAddCommGroup W]
    [NormedSpace ℝ W] [FiniteDimensional ℝ W] [NormedAddCommGroup V] [NormedSpace ℝ V] {e : M → W}
    {f : M → V} (he : ContMDiff J 𝓘(ℝ, W) ∞ e) (hemb : IsEmbedding e)
    (himm : ∀ p, Injective (mfderiv J 𝓘(ℝ, W) e p)) (hf : ContMDiff J 𝓘(ℝ, V) ∞ f) {O : Set W}
    (hO : IsOpen O) (heO : ∀ p, e p ∈ O) (hc : ∀ r ∈ O \ range e, ∀ᶠ s in 𝓝 r, s ∉ range e) :
    ∃ g : W → V, ContDiffOn ℝ ∞ g O ∧ ∀ p, g (e p) = f p := by
  let N : Opens W := ⟨O, hO⟩
  have : LocallyCompactSpace N := N.isOpen.locallyCompactSpace
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ, W) (M := N) (n := ⊤)
    (t := fun r => {v : V | ∀ p, e p = r → v = f p})
    (fun r v hv v' hv' a b _ _ hab p hp => by
      rw [hv p hp, hv' p hp, ← add_smul, hab, one_smul]) fun r => by
    by_cases hr : r.1 ∈ range e
    · obtain ⟨p, hp⟩ := hr
      obtain ⟨S, O₁, g, hS, hpS, hO₁, hpO₁, hg, hgS⟩ :=
        exists_local_factor_of_injective_mfderiv he hf (himm p)
      obtain ⟨O₂, hO₂, rfl⟩ := hemb.isInducing.isOpen_iff.1 hS
      refine ⟨Subtype.val ⁻¹' (O₁ ∩ O₂), continuous_subtype_val.continuousAt.preimage_mem_nhds
        ((hO₁.inter hO₂).mem_nhds (hp ▸ ⟨hpO₁, hpS⟩)), g ∘ Subtype.val,
        (hg.mono inter_subset_left).contMDiffOn.comp contMDiff_subtype_val.contMDiffOn
          fun z hz => hz, fun z hz x hx => ?_⟩
      rw [comp_apply, ← hx]
      exact (hgS x (show e x ∈ O₂ from hx ▸ hz.2)).2
    · exact ⟨_, continuous_subtype_val.continuousAt.eventually (hc r ⟨r.2, hr⟩), 0,
        contMDiffOn_const, fun z hz x hx => (hz ⟨x, hx⟩).elim⟩
  obtain ⟨k, hk⟩ : ∃ k : W → V, ∀ z (h : z ∈ N), k z = g ⟨z, h⟩ := by
    classical exact ⟨fun z => if h : z ∈ N then g ⟨z, h⟩ else 0, fun z h => dif_pos h⟩
  refine ⟨k, fun z hz => ?_, fun p => ?_⟩
  · refine ContDiffAt.contDiffWithinAt (contMDiffAt_iff_contDiffAt.1 ?_)
    refine (contMDiffAt_subtype_iff (U := N) (x := ⟨z, hz⟩)).1 ?_
    refine (g.contMDiff.contMDiffAt (x := ⟨z, hz⟩)).congr_of_eventuallyEq (Eventually.of_forall ?_)
    exact fun y => hk y.1 y.2
  · rw [hk _ (heO p)]
    exact hg ⟨e p, heO p⟩ p rfl

/-- Small displacements of an open set carry only points of a compact part into a compact part. -/
theorem exists_isCompact_of_norm_le {W : Type*} [NormedAddCommGroup W] [ProperSpace W] {O Z : Set W}
    (hO : IsOpen O) (hZ : IsCompact Z) (hZO : Z ⊆ O) :
    ∃ Y ⊆ O, IsCompact Y ∧ ∀ r d, ‖d‖ ≤ 1 → (∀ s ∉ O, ‖d‖ ≤ ‖r - s‖ / 2) → r + d ∈ Z → r ∈ Y := by
  obtain ⟨δ, hδ, hδO⟩ := hZ.exists_cthickening_subset_open hO hZO
  refine ⟨cthickening 1 Z ∩ {r | ∀ s ∉ O, δ / 2 ≤ ‖r - s‖}, fun r hr => ?_, ?_,
    fun r d hd hd' hr => ⟨?_, fun s hs => ?_⟩⟩
  · by_contra h
    have := hr.2 r h
    rw [sub_self, norm_zero] at this
    linarith
  · refine hZ.cthickening.inter_right ?_
    simp only [ofPred_forall]
    exact isClosed_iInter fun s => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_id.sub continuous_const).norm
  · exact mem_cthickening_of_dist_le r (r + d) 1 Z hr (by simpa [dist_eq_norm] using hd)
  · by_contra! h
    refine hs (hδO (mem_cthickening_of_dist_le s (r + d) δ Z hr ?_))
    rw [dist_eq_norm, show s - (r + d) = -(r - s) - d by abel]
    have h1 := norm_sub_le (-(r - s)) d
    rw [norm_neg] at h1
    linarith [hd' s hs]

/-- Near a point of the submanifold a constant factor is small enough. -/
private theorem exists_const {P W B : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {O L G : Set W} (hO : IsOpen O)
    (hG : IsOpen G) {F : P × W → B}
    (hF : ContDiffOn ℝ 1 F (univ ×ˢ G)) (hF0 : ∀ p, ∀ r ∈ L, F (p, r) = 0) {b : P × W → ℝ}
    (hb : ContinuousOn b (univ ×ˢ G)) {p : P} {r : W} (hr : r ∈ L) (hrO : r ∈ O) (hrG : r ∈ G)
    (hb0 : 0 < b (p, r)) :
    ∃ c > 0, ∀ᶠ z in 𝓝 (p, r), c < b z ∧ c * ‖F z‖ ≤ 1 ∧
      ∀ s, s ∈ L ∨ s ∉ O → c * ‖F z‖ ≤ ‖z.2 - s‖ / 2 := by
  have hn : univ ×ˢ G ∈ 𝓝 (p, r) := (isOpen_univ.prod hG).mem_nhds ⟨mem_univ _, hrG⟩
  obtain ⟨K, T, hT, hK⟩ := (hF.contDiffAt hn).exists_lipschitzOnWith
  obtain ⟨δ, hδ, hδT⟩ := Metric.mem_nhds_iff.1 hT
  obtain ⟨ε, hε, hεO⟩ := Metric.mem_nhds_iff.1 (hO.mem_nhds hrO)
  have hη : 0 < min δ ε := lt_min hδ hε
  have hF1 : ∀ᶠ z in 𝓝 (p, r), ‖F z‖ < 1 := by
    have h := ((hF.continuousOn.continuousAt hn).norm).eventually_lt_const
      (u := 1) (by simp [hF0 p r hr])
    exact h
  have hb1 : ∀ᶠ z in 𝓝 (p, r), b (p, r) / 2 < b z :=
    (hb.continuousAt hn).eventually_const_lt (half_lt_self hb0)
  refine ⟨min (b (p, r) / 2) (min 1 (min (2 * (K + 1 : ℝ))⁻¹ (min δ ε / 4))), by positivity, ?_⟩
  filter_upwards [hF1, hb1, Metric.ball_mem_nhds (p, r) (half_pos hη)] with z hz hz' hz2
  set c := min (b (p, r) / 2) (min 1 (min (2 * (K + 1 : ℝ))⁻¹ (min δ ε / 4))) with hc
  have hc0 : 0 < c := by positivity
  have hc1 : c ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hc2 : c ≤ (2 * (K + 1 : ℝ))⁻¹ :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hc3 : c ≤ min δ ε / 4 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨(min_le_left _ _).trans_lt hz', mul_le_one₀ hc1 (norm_nonneg _) hz.le, fun s hs => ?_⟩
  have hz3 : dist z.2 r < min δ ε / 2 := (le_max_right _ _).trans_lt (mem_ball.1 hz2)
  by_cases h : dist s r < min δ ε
  · have hsL : s ∈ L := hs.resolve_right fun h' => h' (hεO (h.trans_le (min_le_right _ _)))
    have h1 : (z.1, s) ∈ T := hδT (mem_ball.2 (max_lt
      ((le_max_left _ _).trans_lt ((mem_ball.1 hz2).trans ((half_lt_self hη).trans_le
        (min_le_left _ _)))) (h.trans_le (min_le_left _ _))))
    have h2 : z ∈ T := hδT (mem_ball.2 ((mem_ball.1 hz2).trans ((half_lt_self hη).trans_le
        (min_le_left _ _))))
    have h3 := hK.dist_le_mul z h2 (z.1, s) h1
    rw [dist_eq_norm, hF0 _ _ hsL, sub_zero, dist_eq_norm,
      show z - (z.1, s) = (0, z.2 - s) by ext <;> simp] at h3
    have h4 : ‖((0 : P), z.2 - s)‖ = ‖z.2 - s‖ := by simp [Prod.norm_def]
    rw [h4] at h3
    calc c * ‖F z‖ ≤ (2 * (K + 1 : ℝ))⁻¹ * (K * ‖z.2 - s‖) := by gcongr
      _ ≤ (2 * (K + 1 : ℝ))⁻¹ * ((K + 1) * ‖z.2 - s‖) := by gcongr; linarith
      _ = ‖z.2 - s‖ / 2 := by field_simp
  · have h1 : min δ ε / 2 ≤ ‖z.2 - s‖ := by
      have h2 := dist_triangle s z.2 r
      rw [dist_comm s z.2, dist_eq_norm z.2 s] at h2
      linarith [not_lt.1 h]
    calc c * ‖F z‖ ≤ min δ ε / 4 * 1 := by gcongr
      _ ≤ ‖z.2 - s‖ / 2 := by linarith

/-- **A small factor.** A function `F` that vanishes on the submanifold `L` of the open set `O` is
made small by a positive factor: smaller than the distance from `L` and from the complement of `O`.
Off the neighbourhood `G` of `L` the factor vanishes. -/
theorem exists_factor {P W B : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {O L G : Set W} (hO : IsOpen O) (hLO : L ⊆ O)
    (hL : ∀ r ∈ O \ L, ∀ᶠ s in 𝓝 r, s ∉ L) (hG : IsOpen G) (hLG : L ⊆ G) {F : P × W → B}
    (hF : ContDiffOn ℝ 1 F (univ ×ˢ G)) (hF0 : ∀ p, ∀ r ∈ L, F (p, r) = 0) {b : P × W → ℝ}
    (hb : ContinuousOn b (univ ×ˢ G)) (hb0 : ∀ p, ∀ r ∈ L, 0 < b (p, r)) :
    ∃ κ : P × W → ℝ, ContDiffOn ℝ ∞ κ (univ ×ˢ O) ∧
      (∀ p, ∀ r ∈ L, 0 < κ (p, r) ∧ κ (p, r) < b (p, r)) ∧
      (∀ p, ∀ r ∈ O \ G, ∀ᶠ z in 𝓝 (p, r), κ z = 0) ∧
      ∀ p, ∀ r ∈ O, ‖κ (p, r) • F (p, r)‖ ≤ 1 ∧
        ∀ s, s ∈ L ∨ s ∉ O → ‖κ (p, r) • F (p, r)‖ ≤ ‖r - s‖ / 2 := by
  -- a smaller neighbourhood of the submanifold
  obtain ⟨u, hu, hLu, huG⟩ : ∃ u : Set O, IsOpen u ∧ Subtype.val ⁻¹' L ⊆ u ∧
      closure u ⊆ Subtype.val ⁻¹' G := by
    refine normal_exists_closure_subset ?_ (hG.preimage continuous_subtype_val)
      (preimage_mono hLG)
    refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx => ?_)
    exact continuous_subtype_val.continuousAt.preimage_mem_nhds (hL x ⟨x.2, hx⟩)
  let M : Opens (P × W) := ⟨univ ×ˢ O, isOpen_univ.prod hO⟩
  have : LocallyCompactSpace M := M.isOpen.locallyCompactSpace
  let pr (q : M) : O := ⟨q.1.2, q.2.2⟩
  have hpr : Continuous pr := (continuous_snd.comp continuous_subtype_val).subtype_mk _
  let ν (q : M) : ℝ := ‖F q.1‖
  let t (q : M) : Set ℝ := {κ | 0 ≤ κ ∧ (q.1.2 ∈ L → 0 < κ ∧ κ < b q.1) ∧ (pr q ∉ u → κ = 0) ∧
    κ * ν q ≤ 1 ∧ ∀ s, s ∈ L ∨ s ∉ O → κ * ν q ≤ ‖q.1.2 - s‖ / 2}
  have ht (q : M) : Convex ℝ (t q) := by
    refine OrdConnected.convex ⟨fun x hx y hy z hz => ?_⟩
    have h0 : z * ν q ≤ y * ν q := mul_le_mul_of_nonneg_right hz.2 (norm_nonneg _)
    exact ⟨hx.1.trans hz.1, fun h => ⟨(hx.2.1 h).1.trans_le hz.1, hz.2.trans_lt (hy.2.1 h).2⟩,
      fun h => le_antisymm (hz.2.trans (hy.2.2.1 h).le) ((hx.2.2.1 h).ge.trans hz.1),
      h0.trans hy.2.2.2.1, fun s hs => h0.trans (hy.2.2.2.2 s hs)⟩
  have hloc (q : M) : ∃ c, ∀ᶠ y in 𝓝 q, c ∈ t y := by
    by_cases hq : q.1.2 ∈ L
    · obtain ⟨c, hc, h⟩ := exists_const hO hG hF hF0 hb (p := q.1.1) hq q.2.2 (hLG hq) (hb0 _ _ hq)
      refine ⟨c, ?_⟩
      filter_upwards [continuous_subtype_val.continuousAt.eventually h,
        hpr.continuousAt.preimage_mem_nhds (hu.mem_nhds (hLu (show (pr q).1 ∈ L from hq)))]
        with y hy hy'
      exact ⟨hc.le, fun _ => ⟨hc, hy.1⟩, fun h' => (h' hy').elim, hy.2.1, hy.2.2⟩
    · refine ⟨0, ?_⟩
      filter_upwards [(continuous_subtype_val.snd.continuousAt (x := q)).eventually
        (hL q.1.2 ⟨q.2.2, hq⟩)] with y hy
      exact ⟨le_rfl, fun h => (hy h).elim, fun _ => rfl, by simp, fun s _ => by
        rw [zero_mul]; positivity⟩
  obtain ⟨κ, hκ⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const 𝓘(ℝ, P × W)
    (n := (⊤ : ℕ∞)) ht hloc
  obtain ⟨k, hk⟩ : ∃ k : P × W → ℝ, ∀ z (h : z ∈ M), k z = κ ⟨z, h⟩ := by
    classical exact ⟨fun z => if h : z ∈ M then κ ⟨z, h⟩ else 0, fun z h => dif_pos h⟩
  refine ⟨k, fun z hz => ?_, fun p r hr => ?_, fun p r hr => ?_, fun p r hr => ?_⟩
  · refine ContDiffAt.contDiffWithinAt (contMDiffAt_iff_contDiffAt.1 ?_)
    refine (contMDiffAt_subtype_iff (U := M) (x := ⟨z, hz⟩)).1 ?_
    refine (κ.contMDiff.contMDiffAt (x := ⟨z, hz⟩)).congr_of_eventuallyEq (Eventually.of_forall ?_)
    exact fun y => hk y.1 y.2
  · rw [hk _ ⟨mem_univ _, hLO hr⟩]
    exact (hκ ⟨(p, r), mem_univ _, hLO hr⟩).2.1 hr
  · have h1 : pr ⟨(p, r), mem_univ _, hr.1⟩ ∈ (closure u)ᶜ := fun h => hr.2 (huG h)
    have h2 := hpr.continuousAt.preimage_mem_nhds (x := ⟨(p, r), mem_univ _, hr.1⟩)
      (isClosed_closure.isOpen_compl.mem_nhds h1)
    rw [← M.isOpen.isOpenEmbedding_subtypeVal.image_mem_nhds] at h2
    filter_upwards [h2] with z hz
    obtain ⟨y, hy, rfl⟩ := hz
    rw [hk _ y.2]
    exact (hκ y).2.2.1 fun h => hy (subset_closure h)
  · have h1 := hκ ⟨(p, r), mem_univ _, hr⟩
    rw [hk (p, r) ⟨mem_univ _, hr⟩, norm_smul, Real.norm_of_nonneg h1.1]
    exact h1.2.2.2

/-- A field of covectors with the value one at given vectors. -/
private theorem exists_covector {Z W : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {S : Set Z} {w : Z → W}
    (hw : ContDiffOn ℝ ∞ w S) (hw0 : ∀ z ∈ S, w z ≠ 0) :
    ∃ A : Z → W →L[ℝ] ℝ, ContDiffOn ℝ ∞ A S ∧ ∀ z ∈ S, A z (w z) = 1 := by
  let e := toEuclidean (E := W)
  have hn (z : Z) (hz : z ∈ S) : ‖e (w z)‖ ≠ 0 := norm_ne_zero_iff.2 <|
    (map_ne_zero_iff e e.injective).2 (hw0 z hz)
  refine ⟨fun z => (‖e (w z)‖ ^ 2)⁻¹ • (innerSL ℝ (e (w z))).comp (e : W →L[ℝ] _), ?_,
    fun z hz => ?_⟩
  · have h1 : ContDiffOn ℝ ∞ (fun z => e (w z)) S := e.contDiff.comp_contDiffOn hw
    refine ((h1.norm_sq ℝ).inv fun z hz => pow_ne_zero 2 (hn z hz)).smul ?_
    exact ((innerSL ℝ).contDiff.comp_contDiffOn h1).clm_comp contDiffOn_const
  · have h1 := hn z hz
    simp [h1]

/-- The derivative of a product whose second factor vanishes. -/
private theorem fderiv_smul_of_eq_zero {W B : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {f : W → ℝ} {F : W → B} {r : W}
    (hf : DifferentiableAt ℝ f r) (hF : DifferentiableAt ℝ F r) (h : F r = 0) (v : W) :
    fderiv ℝ (fun r => f r • F r) r v = f r • fderiv ℝ F r v := by
  have := (hf.hasFDerivAt.smul hF.hasFDerivAt).fderiv
  rw [show (fun r => f r • F r) = f • F from rfl, this]
  simp [h]

/-- A function of two variables in one of them. -/
private theorem differentiableAt_slice {P W B : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup B] [NormedSpace ℝ B] {G : Set W}
    (hG : IsOpen G) {f : P × W → B} (hf : ContDiffOn ℝ ∞ f (univ ×ˢ G)) (p : P) {r : W}
    (hr : r ∈ G) : DifferentiableAt ℝ (fun r => f (p, r)) r := by
  have h1 := hf.contDiffAt (x := (p, r)) ((isOpen_univ.prod hG).mem_nhds ⟨mem_univ p, hr⟩)
  exact (h1.comp r (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)

/-- **Small displacements** of an open part of a vector space that fix a submanifold and have a
given derivative there, up to a factor. -/
theorem exists_tilt {P V V' W : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V']
    [NormedSpace ℝ V'] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {U : Set V}
    {O : Set W} (hU : IsOpen U) (hO : IsOpen O) {j : V → W} {q : W → V}
    (hj : ContDiffOn ℝ ∞ j U) (hjO : MapsTo j U O) (hq : ContDiffOn ℝ ∞ q O)
    (hqj : ∀ m ∈ U, q (j m) = m) (hL : ∀ r ∈ O \ j '' U, ∀ᶠ s in 𝓝 r, s ∉ j '' U)
    {N : P × V → V' →L[ℝ] W} (hN : ContDiffOn ℝ ∞ N (univ ×ˢ U)) {v : P × V → W}
    (hv : ContDiffOn ℝ ∞ v (univ ×ˢ U)) (hv' : ∀ p, ∀ m ∈ U, ∀ x, fderiv ℝ j m x ≠ v (p, m))
    {b : P × V → ℝ} (hb : ContinuousOn b (univ ×ˢ U)) (hb0 : ∀ p, ∀ m ∈ U, 0 < b (p, m)) :
    ∃ (ρ : P × V → ℝ) (T : P × W → V' →L[ℝ] W), ContDiffOn ℝ ∞ ρ (univ ×ˢ U) ∧
      ContDiffOn ℝ ∞ T (univ ×ˢ O) ∧
      (∀ p, ∀ m ∈ U, 0 < ρ (p, m) ∧ ρ (p, m) < b (p, m) ∧ T (p, j m) = 0 ∧
        fderiv ℝ (fun r => T (p, r)) (j m) (v (p, m)) = ρ (p, m) • N (p, m)) ∧
      ∀ p, ∀ r ∈ O, ‖T (p, r)‖ ≤ 1 ∧
        ∀ s, s ∈ j '' U ∨ s ∉ O → ‖T (p, r)‖ ≤ ‖r - s‖ / 2 := by
  let G : Set W := O ∩ q ⁻¹' U
  have hG : IsOpen G := hq.continuousOn.isOpen_inter_preimage hO hU
  have hjd (m : V) (hm : m ∈ U) : DifferentiableAt ℝ j m :=
    (hj.contDiffAt (hU.mem_nhds hm)).differentiableAt (by simp)
  have hqd (r : W) (hr : r ∈ O) : DifferentiableAt ℝ q r :=
    (hq.contDiffAt (hO.mem_nhds hr)).differentiableAt (by simp)
  -- the part of the given vectors that is not tangent
  let w (z : P × V) : W := v z - fderiv ℝ j z.2 (fderiv ℝ q (j z.2) (v z))
  have hs : MapsTo Prod.snd ((univ : Set P) ×ˢ U) U := fun z hz => hz.2
  have hw : ContDiffOn ℝ ∞ w (univ ×ˢ U) := by
    have h1 : ContDiffOn ℝ ∞ (fun z : P × V => fderiv ℝ j z.2) (univ ×ˢ U) :=
      (hj.fderiv_of_isOpen hU (by simp)).comp contDiffOn_snd hs
    have h2 : ContDiffOn ℝ ∞ (fun z : P × V => fderiv ℝ q (j z.2)) (univ ×ˢ U) :=
      (hq.fderiv_of_isOpen hO (by simp)).comp (hj.comp contDiffOn_snd hs) fun z hz => hjO hz.2
    exact hv.sub (h1.clm_apply (h2.clm_apply hv))
  obtain ⟨A, hA, hA1⟩ := exists_covector hw fun z hz h => hv' z.1 z.2 hz.2 _ (sub_eq_zero.1 h).symm
  -- the displacement, before it is made small
  have hGU : MapsTo (fun z : P × W => (z.1, q z.2)) (univ ×ˢ G) (univ ×ˢ U) :=
    fun z hz => ⟨mem_univ _, hz.2.2⟩
  have hqG : ContDiffOn ℝ ∞ (fun z : P × W => q z.2) (univ ×ˢ G) :=
    hq.comp contDiffOn_snd fun z hz => hz.2.1
  have hpq : ContDiffOn ℝ ∞ (fun z : P × W => (z.1, q z.2)) (univ ×ˢ G) :=
    contDiffOn_fst.prodMk hqG
  let h (z : P × W) : ℝ := A (z.1, q z.2) (z.2 - j (q z.2))
  have hh : ContDiffOn ℝ ∞ h (univ ×ˢ G) :=
    (hA.comp hpq hGU).clm_apply (contDiffOn_snd.sub (hj.comp hqG fun z hz => hz.2.2))
  let F (z : P × W) : V' →L[ℝ] W := h z • N (z.1, q z.2)
  have hF : ContDiffOn ℝ ∞ F (univ ×ˢ G) := hh.smul (hN.comp hpq hGU)
  have hLG : j '' U ⊆ G := by
    rintro _ ⟨m, hm, rfl⟩
    exact ⟨hjO hm, by simpa [hqj m hm] using hm⟩
  have hh0 (p : P) (m : V) (hm : m ∈ U) : h (p, j m) = 0 := by simp [h, hqj m hm]
  have hF0 (p : P) : ∀ r ∈ j '' U, F (p, r) = 0 := by
    rintro _ ⟨m, hm, rfl⟩
    simp [F, hh0 p m hm]
  obtain ⟨κ, hκ, hκ0, hκ1, hκ2⟩ := exists_factor (b := fun z => b (z.1, q z.2)) hO
    (image_subset_iff.2 hjO) hL hG hLG (hF.of_le (by simp)) hF0 (hb.comp hpq.continuousOn hGU)
    (by rintro p _ ⟨m, hm, rfl⟩; simpa [hqj m hm] using hb0 p m hm)
  refine ⟨fun z => κ (z.1, j z.2), fun z => κ z • F z,
    hκ.comp (contDiffOn_fst.prodMk (hj.comp contDiffOn_snd hs)) fun z hz => ⟨mem_univ _, hjO hz.2⟩,
    fun z hz => ?_,
    fun p m hm => ⟨(hκ0 p _ ⟨m, hm, rfl⟩).1, ?_, by simp [hF0 p _ ⟨m, hm, rfl⟩], ?_⟩, hκ2⟩
  · by_cases hz' : z.2 ∈ G
    · have h1 : univ ×ˢ G ∈ 𝓝 z := (isOpen_univ.prod hG).mem_nhds ⟨mem_univ _, hz'⟩
      exact ((hκ.contDiffAt ((isOpen_univ.prod hO).mem_nhds hz)).smul
        (hF.contDiffAt h1)).contDiffWithinAt
    · have h1 : (fun z => κ z • F z) =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [hκ1 z.1 z.2 ⟨hz.2, hz'⟩] with y hy
        simp [hy]
      exact (contDiffAt_const.congr_of_eventuallyEq h1).contDiffWithinAt
  · simpa [hqj m hm] using (hκ0 p _ ⟨m, hm, rfl⟩).2
  · have hr : j m ∈ G := hLG ⟨m, hm, rfl⟩
    have h2 : fderiv ℝ (fun r => h (p, r)) (j m) (v (p, m)) = 1 := by
      have h3 := (differentiableAt_slice hG (hA.comp hpq hGU) p hr).hasFDerivAt
      have h4 : HasFDerivAt (fun r => r - j (q r))
          (ContinuousLinearMap.id ℝ W - (fderiv ℝ j m).comp (fderiv ℝ q (j m))) (j m) := by
        refine (hasFDerivAt_id _).sub (HasFDerivAt.comp (j m) ?_ (hqd _ hr.1).hasFDerivAt)
        rw [hqj m hm]
        exact (hjd m hm).hasFDerivAt
      have h5 := (h3.clm_apply h4).fderiv
      rw [show (fun r => h (p, r)) = fun r => A (p, q r) (r - j (q r)) from rfl]
      refine (DFunLike.congr_fun h5 _).trans ?_
      simpa [hqj m hm, w] using hA1 (p, m) ⟨mem_univ _, hm⟩
    rw [fderiv_smul_of_eq_zero (f := fun r => κ (p, r)) (F := fun r => F (p, r))
      (differentiableAt_slice hO hκ p hr.1) (differentiableAt_slice hG hF p hr)
      (hF0 p _ ⟨m, hm, rfl⟩)]
    congr 1
    have h3 := ((differentiableAt_slice hG hh p hr).hasFDerivAt.smul
      (differentiableAt_slice hG (hN.comp hpq hGU) p hr).hasFDerivAt).fderiv
    refine (DFunLike.congr_fun h3 _).trans ?_
    simp [hh0 p m hm, h2, hqj m hm]

end BareCurves

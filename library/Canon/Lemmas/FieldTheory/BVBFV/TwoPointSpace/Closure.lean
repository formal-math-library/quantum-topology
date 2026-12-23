/-
The two-point space of a manifold with boundary in Euclidean space.
-/
import Canon.Lemmas.FieldTheory.BVBFV.TwoPointSpace.Faces
import Canon.Lemmas.FieldTheory.BVBFV.TwoPointSpace.Hausdorff
import Canon.Lemmas.FieldTheory.BVBFV.TwoPointSpace.SmoothForm
import Canon.Lemmas.Manifold.DenseExtension
import Canon.Lemmas.Manifold.NeatEmbedding
import Canon.Lemmas.Manifold.NeatEmbedding.Chart

/-!
# The two-point space as a closure in Euclidean space

Let `e` be a neat embedding of a manifold `M` with boundary in a half space `{z | 0 ≤ z 0}`.  To a
pair of distinct points belong their images `e x` and `e y`, the direction of `e y - e x`, and the
height of `e x` over the wall as a part of its sum with the distance `|e y - e x|`.  The two-point
space `C₂(M)` is the closure of the set of these data: it compactifies the configuration space by
adding the limits of directions, and at the boundary those of the relative heights.

## Main definition

* `BVBFV.secantData`: the data of two points.

## Main result

* `BVBFV.TwoPointSpace.exists_isClosedEmbedding_range_eq_closure`: the two-point space is the
  closure.
-/

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n N : ℕ}

/-- The space of two points, a direction and a relative height. -/
abbrev SecantSpace (N : ℕ) : Type :=
  EuclideanSpace ℝ (Fin (N + 1)) × EuclideanSpace ℝ (Fin (N + 1)) ×
    EuclideanSpace ℝ (Fin (N + 1)) × ℝ

/-- Two points, the direction from the first to the second, and the height of the first relative to
their distance. -/
def secantData (z : EuclideanSpace ℝ (Fin (N + 1)) × EuclideanSpace ℝ (Fin (N + 1))) :
    SecantSpace N :=
  (z.1, z.2, ‖z.2 - z.1‖⁻¹ • (z.2 - z.1), z.1 0 / (z.1 0 + ‖z.2 - z.1‖))

/-- The data of two points with difference `t r w`, the first at height `t q`. -/
theorem secantData_eq {z : EuclideanSpace ℝ (Fin (N + 1)) × EuclideanSpace ℝ (Fin (N + 1))}
    {w : EuclideanSpace ℝ (Fin (N + 1))} {t r q : ℝ} (ht : 0 < t) (hr : 0 < r)
    (hw : z.2 - z.1 = (t * r) • w) (hq : z.1 0 = t * q) :
    secantData z = (z.1, z.2, ‖w‖⁻¹ • w, q / (q + r * ‖w‖)) := by
  have htr : 0 < t * r := mul_pos ht hr
  rw [secantData, hw, hq, norm_smul, Real.norm_of_nonneg htr.le, smul_smul, mul_inv_rev,
    mul_assoc _ _ (t * r), inv_mul_cancel₀ htr.ne', mul_one, mul_assoc t, ← mul_add,
    mul_div_mul_left _ _ ht.ne']

variable {P : PolarisedManifold n} {e : P.M → EuclideanSpace ℝ (Fin (N + 1))}

/-- **The data of nearby pairs up to vanishing scales.**  Near the coordinates `(h, t, p, r, w)` of
a pair `(p, p)` the data of the images of two points are the restriction of a smooth map `F`, and
coordinates of `(p, p)` with the same value of `F` differ by a rescaling. -/
theorem exists_secantExtension (he : Manifold.IsNeatEmbedding (n := n) e) {x₀ p : P.M}
    (hp : p ∈ (extChartAt (𝓡∂ (n + 1)) x₀).source) :
    ∃ (U : Set (NearbyPair n)) (F : NearbyPair n → SecantSpace N), IsOpen U ∧ ContDiffOn ℝ ∞ F U ∧
      (∀ b ∈ U ∩ nearbyPairDomain P x₀, (nearbyPoints P x₀ b).1 ≠ (nearbyPoints P x₀ b).2 →
        F b = secantData (Prod.map e e (nearbyPoints P x₀ b))) ∧
      ∀ a ∈ nearbyPairDomain P x₀, nearbyPoints P x₀ a = (p, p) → a ∈ U ∧
        ∀ a' ∈ nearbyPairDomain P x₀, nearbyPoints P x₀ a' = (p, p) → F a = F a' →
          IsRescaled a a' := by
  obtain ⟨f, K, g, δ, hδ, hf, hK, hg, hKf, hball, hval⟩ := Manifold.exists_neatChart he.contMDiff
    he.injective_mfderiv he.nonneg he.eq_zero_iff he.mfderiv_ne_zero hp
  set X₀ := extChartAt (𝓡∂ (n + 1)) x₀ p
  have hN : ContDiff ℝ ∞ (nearbyPairMap (n := n)) := contDiff_nearbyPairMap
  set v : NearbyPair n → EuclideanSpace ℝ (Fin (N + 1)) := fun b => K (nearbyPairMap b) b.2.2.2.2
    with hv
  have hvs : ContDiff ℝ ∞ v := (hK.comp hN).clm_apply contDiff_snd.snd.snd.snd
  set d : NearbyPair n → ℝ := fun b =>
    b.2.2.1 0 * g (nearbyPairMap b).1 + b.2.2.2.1 * ‖v b‖ with hd
  have hp0 : ContDiff ℝ ∞ fun b : NearbyPair n => b.2.2.1 0 * g (nearbyPairMap b).1 :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).contDiff.comp contDiff_snd.snd.fst).mul
      (hg.comp (contDiff_fst.comp hN))
  have hdc : Continuous d := hp0.continuous.add (continuous_snd.snd.snd.fst.mul hvs.continuous.norm)
  -- the first point has height `t p₀`, and the difference of the points is `t r w`
  have hheight (b : NearbyPair n) : (nearbyPairMap b).1 0 = b.2.1 * b.2.2.1 0 := by
    rw [nearbyPairMap_eq]
    simp [horizontalLift_apply_zero]
  have hsep (b : NearbyPair n) : f (nearbyPairMap b).2 - f (nearbyPairMap b).1 =
      (b.2.1 * b.2.2.2.1) • v b := by
    rw [← hKf, ← map_smul]
    congr 1
    have := nearbyPairMap_sub b
    rw [this]
    module
  refine ⟨{b | (nearbyPairMap b).1 ∈ ball X₀ δ ∧ (nearbyPairMap b).2 ∈ ball X₀ δ ∧ v b ≠ 0 ∧
    0 < d b}, fun b => (f (nearbyPairMap b).1, f (nearbyPairMap b).2, ‖v b‖⁻¹ • v b,
      b.2.2.1 0 * g (nearbyPairMap b).1 / d b), ?_, fun b hb => ?_, fun b hb hne => ?_,
        fun a ha hap => ?_⟩
  · exact (isOpen_ball.preimage (continuous_fst.comp hN.continuous)).inter
      ((isOpen_ball.preimage (continuous_snd.comp hN.continuous)).inter
        ((isOpen_ne_fun hvs.continuous continuous_const).inter (isOpen_lt continuous_const hdc)))
  · have h1 : ContDiffAt ℝ ∞ (fun b => ‖v b‖) b := hvs.contDiffAt.norm ℝ hb.2.2.1
    have h2 : ContDiffAt ℝ ∞ d b := hp0.contDiffAt.add (contDiffAt_snd.snd.snd.fst.mul h1)
    exact ((hf.comp (contDiff_fst.comp hN)).contDiffAt.prodMk
      ((hf.comp (contDiff_snd.comp hN)).contDiffAt.prodMk
        (((h1.inv (norm_ne_zero_iff.2 hb.2.2.1)).smul hvs.contDiffAt).prodMk
          (hp0.contDiffAt.div h2 hb.2.2.2.ne')))).contDiffWithinAt
  · obtain ⟨ht, hr⟩ := pos_of_nearbyPoints_ne hb.2 hne
    have hX := (hval _ ⟨hb.1.1, extChartAt_target_subset_range x₀ hb.2.2.2.2.2.2.2.1⟩).2
    have hY := (hval _ ⟨hb.1.2.1, extChartAt_target_subset_range x₀ hb.2.2.2.2.2.2.2.2⟩).2
    have hq : f (nearbyPairMap b).1 0 = b.2.1 * (b.2.2.1 0 * g (nearbyPairMap b).1) := by
      rw [(hball _ hb.1.1).2.1, hheight, mul_assoc]
    rw [show Prod.map e e (nearbyPoints P x₀ b) = Prod.map f f (nearbyPairMap b) from
      Prod.ext hX.symm hY.symm]
    exact (secantData_eq (z := Prod.map f f (nearbyPairMap b)) ht hr (hsep b) hq).symm
  · have hpt : ∀ a ∈ nearbyPairDomain P x₀, nearbyPoints P x₀ a = (p, p) →
        nearbyPairMap a = (X₀, X₀) := fun a ha hap => Prod.ext
      (((extChartAt (𝓡∂ (n + 1)) x₀).right_inv ha.2.2.2.2.2.2.1).symm.trans
        (congrArg (extChartAt (𝓡∂ (n + 1)) x₀) (congrArg Prod.fst hap)))
      (((extChartAt (𝓡∂ (n + 1)) x₀).right_inv ha.2.2.2.2.2.2.2).symm.trans
        (congrArg (extChartAt (𝓡∂ (n + 1)) x₀) (congrArg Prod.snd hap)))
    have hX₀ : X₀ ∈ ball X₀ δ := mem_ball_self hδ
    have hL : Injective (K (X₀, X₀)) := (hball _ hX₀).2.2 _ hX₀
    have hg0 : 0 < g X₀ := (hball _ hX₀).1
    have hv0 : ∀ a ∈ nearbyPairDomain P x₀, nearbyPoints P x₀ a = (p, p) → v a ≠ 0 ∧
        0 < a.2.2.1 0 * g X₀ + a.2.2.2.1 * ‖v a‖ := fun a ha hap => by
      have h1 : v a ≠ 0 := by
        simp only [hv, hpt a ha hap]
        exact (map_ne_zero_iff _ hL).2 ha.2.2.1
      refine ⟨h1, ?_⟩
      rcases ha.2.2.2.2.2.1 with h | h
      · exact add_pos_of_pos_of_nonneg (mul_pos h hg0) (mul_nonneg ha.2.1 (norm_nonneg _))
      · exact add_pos_of_nonneg_of_pos (mul_nonneg ha.2.2.2.1 hg0.le)
          (mul_pos h (norm_pos_iff.2 h1))
    refine ⟨?_, fun a' ha' hap' h => ?_⟩
    · show (nearbyPairMap a).1 ∈ _ ∧ (nearbyPairMap a).2 ∈ _ ∧ v a ≠ 0 ∧ 0 < d a
      simp only [hd]
      rw [hpt a ha hap]
      exact ⟨hX₀, hX₀, hv0 a ha hap⟩
    · simp only [hd, hpt a ha hap, hpt a' ha' hap', Prod.mk.injEq, true_and] at h
      obtain ⟨h1, h2⟩ := hv0 a ha hap
      obtain ⟨h1', h2'⟩ := hv0 a' ha' hap'
      have hve : ∀ a ∈ nearbyPairDomain P x₀, nearbyPoints P x₀ a = (p, p) →
          v a = K (X₀, X₀) a.2.2.2.2 := fun a ha hap => by simp only [hv, hpt a ha hap]
      have hw : a'.2.2.2.2 = (‖v a'‖ / ‖v a‖) • a.2.2.2.2 := by
        refine hL ?_
        rw [map_smul, ← hve a ha hap, ← hve a' ha' hap', div_eq_mul_inv, mul_smul, h.1, smul_smul,
          mul_inv_cancel₀ (norm_ne_zero_iff.2 h1'), one_smul]
      have hv1 := norm_pos_iff.2 h1
      have hv1' := norm_pos_iff.2 h1'
      have hwn : ‖a'.2.2.2.2‖ = ‖v a'‖ / ‖v a‖ * ‖a.2.2.2.2‖ := by
        rw [hw, norm_smul, Real.norm_of_nonneg (by positivity)]
      have h3 := h.2
      rw [div_eq_div_iff h2.ne' h2'.ne'] at h3
      refine isRescaled_of_pairShape_eq (nearbyPairDomain_subset x₀ ha)
        (nearbyPairDomain_subset x₀ ha') (mul_eq_zero_of_nearbyPoints_eq ha (by rw [hap]))
        (mul_eq_zero_of_nearbyPoints_eq ha' (by rw [hap'])) ((hpt a' ha' hap').trans
          (hpt a ha hap).symm) (Prod.ext ?_ ?_)
      · show ‖a'.2.2.2.2‖⁻¹ • a'.2.2.2.2 = ‖a.2.2.2.2‖⁻¹ • a.2.2.2.2
        rw [hwn, hw, smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
      · show a'.2.2.1 0 / (a'.2.2.1 0 + a'.2.2.2.1 * ‖a'.2.2.2.2‖) =
          a.2.2.1 0 / (a.2.2.1 0 + a.2.2.2.1 * ‖a.2.2.2.2‖)
        rw [div_eq_div_iff (pairShape_denominator_pos (nearbyPairDomain_subset x₀ ha')).ne'
          (pairShape_denominator_pos (nearbyPairDomain_subset x₀ ha)).ne', hwn]
        have h5 : a.2.2.1 0 * (a'.2.2.2.1 * ‖v a'‖) = a'.2.2.1 0 * (a.2.2.2.1 * ‖v a‖) :=
          mul_left_cancel₀ hg0.ne' (by linear_combination h3)
        field_simp
        linear_combination (-‖a.2.2.2.2‖) * h5

/-- The data of two distinct points depend smoothly on them. -/
theorem contDiffAt_secantData {z : EuclideanSpace ℝ (Fin (N + 1)) × EuclideanSpace ℝ (Fin (N + 1))}
    (hz : z.1 ≠ z.2) (h0 : 0 ≤ z.1 0) : ContDiffAt ℝ ∞ secantData z := by
  have h1 := (contDiffAt_snd (𝕜 := ℝ) (n := ∞) (p := z)).sub contDiffAt_fst
  have hne : z.2 - z.1 ≠ 0 := sub_ne_zero.2 hz.symm
  have h2 := h1.norm ℝ hne
  have h3 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (N + 1))).contDiff.contDiffAt.comp z
    (contDiffAt_fst (n := ∞))
  exact contDiffAt_fst.prodMk (contDiffAt_snd.prodMk
    (((h2.inv (norm_ne_zero_iff.2 hne)).smul h1).prodMk
      (h3.div (h3.add h2) (add_pos_of_nonneg_of_pos h0 (norm_pos_iff.2 hne)).ne')))

namespace TwoPointSpace

/-- The data of the pairs of distinct points extend to a smooth map of the two-point space. -/
theorem exists_secantMap (he : Manifold.IsNeatEmbedding (n := n) e) :
    ∃ Θ : TwoPointSpace n P.M → SecantSpace N, ContMDiff (twoPointModel n) 𝓘(ℝ, SecantSpace N) ∞ Θ ∧
      ∀ c, (blowDown n P.M c).1 ≠ (blowDown n P.M c).2 →
        Θ c = secantData (Prod.map e e (blowDown n P.M c)) := by
  refine Manifold.exists_contMDiff_of_dense (dense_blowDown_preimage n P.M)
    (f := fun c => secantData (Prod.map e e (blowDown n P.M c))) fun c => ?_
  by_cases hc : (blowDown n P.M c).1 = (blowDown n P.M c).2
  · obtain ⟨x₀, σ, hσ, hσD⟩ := exists_nearbyPair c hc
    obtain ⟨h1, h2⟩ := hσD _ (mem_extChartAt_target c)
    rw [(extChartAt (twoPointModel n) c).left_inv (mem_extChartAt_source c)] at h2
    have hp : (blowDown n P.M c).1 ∈ (extChartAt (𝓡∂ (n + 1)) x₀).source := by
      rw [← h2]
      exact (extChartAt (𝓡∂ (n + 1)) x₀).map_target h1.2.2.2.2.2.2.1
    obtain ⟨U, F, hU, hF, hFe, hFp⟩ := exists_secantExtension he hp
    refine ⟨(extChartAt (twoPointModel n) c).source ∩ extChartAt (twoPointModel n) c ⁻¹' (σ ⁻¹' U),
      F ∘ σ ∘ extChartAt (twoPointModel n) c, (continuousOn_extChartAt c).isOpen_inter_preimage
        (isOpen_extChartAt_source c) (hU.preimage hσ.continuous), ⟨mem_extChartAt_source c, ?_⟩,
      ?_, fun y hy => ?_⟩
    · exact (hFp _ h1 (h2.trans (Prod.ext rfl hc.symm))).1
    · refine hF.contMDiffOn.comp (hσ.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt.mono ?_))
        fun y hy => hy.2
      rw [← extChartAt_source (twoPointModel n)]
      exact inter_subset_left
    · obtain ⟨h3, h4⟩ := hσD _ ((extChartAt (twoPointModel n) c).map_source hy.1.1)
      rw [(extChartAt (twoPointModel n) c).left_inv hy.1.1] at h4
      rw [comp_apply, comp_apply, hFe _ ⟨hy.1.2, h3⟩ (by rw [h4]; exact hy.2), h4]
  · refine ⟨_, _, isClosed_diagonal.isOpen_compl.preimage (contMDiff_blowDown n P.M).continuous, hc,
      fun y hy => ContMDiffAt.contMDiffWithinAt ?_, fun y _ => rfl⟩
    have h1 : ContMDiff (twoPointModel n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (N + 1)) ×
        EuclideanSpace ℝ (Fin (N + 1))) ∞ fun c => Prod.map e e (blowDown n P.M c) :=
      (he.contMDiff.comp (contMDiff_fst.comp (contMDiff_blowDown n P.M))).prodMk_space
        (he.contMDiff.comp (contMDiff_snd.comp (contMDiff_blowDown n P.M)))
    exact (contDiffAt_secantData (he.injective.ne hy) (he.nonneg _)).contMDiffAt.comp y
      h1.contMDiffAt

/-- **The two-point space is the closure of the configuration space** in Euclidean space: under a
smooth closed embedding, its image is the closure of the data of the pairs of distinct points. -/
theorem exists_isClosedEmbedding_range_eq_closure
    (he : Manifold.IsNeatEmbedding (n := n) e) :
    ∃ Θ : TwoPointSpace n P.M → SecantSpace N, ContMDiff (twoPointModel n) 𝓘(ℝ, SecantSpace N) ∞ Θ ∧
      Topology.IsClosedEmbedding Θ ∧ (∀ c, (blowDown n P.M c).1 ≠ (blowDown n P.M c).2 →
        Θ c = secantData (Prod.map e e (blowDown n P.M c))) ∧
      range Θ = closure (secantData ∘ Prod.map e e '' {z | z.1 ≠ z.2}) := by
  obtain ⟨Θ, hΘ, hΘe⟩ := exists_secantMap he
  have hpair : (fun c => ((Θ c).1, (Θ c).2.1)) = fun c => Prod.map e e (blowDown n P.M c) := by
    refine Continuous.ext_on (dense_blowDown_preimage n P.M)
      (hΘ.continuous.fst.prodMk hΘ.continuous.snd.fst)
      ((he.contMDiff.continuous.prodMap he.contMDiff.continuous).comp
        (contMDiff_blowDown n P.M).continuous) fun c hc => ?_
    simp only [hΘe c hc]
    rfl
  have hinj : Injective Θ := fun c c' hcc => by
    have hβ : blowDown n P.M c = blowDown n P.M c' := he.injective.prodMap he.injective
      ((congrFun hpair c).symm.trans ((congrArg (fun s : SecantSpace N => (s.1, s.2.1)) hcc).trans
        (congrFun hpair c')))
    by_cases hc : (blowDown n P.M c).1 = (blowDown n P.M c).2
    · set p := (blowDown n P.M c).1 with hp
      have hcp : blowDown n P.M c = (p, p) := Prod.ext rfl hc.symm
      obtain ⟨Q, hQ, hQβ, hQs, hQe⟩ :=
        isPairBlowDown_blowDown.exists_quotient (injOn_blowDown n P.M) p
      have hps : (p, p) ∈ (extChartAt (𝓡∂ (n + 1)) p).source ×ˢ
        (extChartAt (𝓡∂ (n + 1)) p).source := ⟨mem_extChartAt_source p, mem_extChartAt_source p⟩
      obtain ⟨a, ha, rfl⟩ := hQs c (hcp ▸ hps)
      obtain ⟨a', ha', rfl⟩ := hQs c' (hβ ▸ hcp ▸ hps)
      obtain ⟨U, F, hU, hF, hFe, hFp⟩ := exists_secantExtension he (mem_extChartAt_source p)
      have hlim : ∀ a ∈ nearbyPairDomain P p, nearbyPoints P p a = (p, p) → Θ (Q a) = F a := by
        intro a ha hap
        have := neBot_positiveDomain ha
        have hUa := hU.mem_nhds (hFp a ha hap).1
        refine tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[positiveDomain P p] a)
          ((hΘ.continuous.tendsto _).comp ((hQ a ha).mono fun b hb => hb.1))
          ((hF.continuousOn.continuousAt hUa).mono_left nhdsWithin_le_nhds) ?_
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hUa] with b hb hbU
        have hne := nearbyPoints_fst_ne_snd hb.1 hb.2.1 hb.2.2
        rw [comp_apply, hΘe _ (by rw [hQβ b hb.1]; exact hne), hFe b ⟨hbU, hb.1⟩ hne, hQβ b hb.1]
      have hap : nearbyPoints P p a = (p, p) := (hQβ a ha).symm.trans hcp
      have hap' : nearbyPoints P p a' = (p, p) := (hQβ a' ha').symm.trans (hβ.symm.trans hcp)
      refine (hQe a ha a' ha').2 ((hFp a ha hap).2 a' ha' hap' ?_)
      rw [← hlim a ha hap, ← hlim a' ha' hap', hcc]
    · exact injOn_blowDown n P.M hc (by rw [mem_preimage, ← hβ]; exact hc) hβ
  have hcl : Topology.IsClosedEmbedding Θ := hΘ.continuous.isClosedEmbedding hinj
  refine ⟨Θ, hΘ, hcl, hΘe, Subset.antisymm ?_ (closure_minimal ?_ hcl.isClosed_range)⟩
  · rintro _ ⟨c, rfl⟩
    refine map_mem_closure hΘ.continuous (dense_blowDown_preimage n P.M c) fun c hc => ?_
    exact ⟨_, hc, (hΘe c hc).symm⟩
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨ℓ, hℓ⟩ := exists_blowDown_inverse (n := n) hz
    have h := hℓ.self_of_nhds.2
    exact ⟨ℓ z, (hΘe _ (by rw [h]; exact hz)).trans (by rw [h, comp_apply])⟩

end TwoPointSpace

end BVBFV

/-
The two-point space is a compact Hausdorff space.
-/
import Canon.Lemmas.FieldTheory.BVBFV.TwoPointSpace.Distinct
import Canon.Lemmas.FieldTheory.BVBFV.TwoPointSpace.Lift
import Canon.Lemmas.Manifold.CornerGluing.Separation

/-!
# The two-point space is compact and Hausdorff

Two points of the two-point space that are limits of the same pairs of distinct points are equal.
Near the diagonal the distinct pairs have coordinates of nearby pairs in a compact set, scales zero
included, and this maps continuously to the two-point space.

## Main results

* `BVBFV.TwoPointSpace.t2Space`: the two-point space is Hausdorff.
* `BVBFV.TwoPointSpace.compactSpace`: it is compact.
-/

open Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n}

namespace TwoPointPiece

/-- Points over the diagonal that are limits of the same pairs of distinct points are joined by a
smooth map. -/
theorem exists_carries {i j : TwoPointPiece P.M n} {z w : TwoPointModel n} (hz : z ∈ i.domain)
    (hw : w ∈ j.domain) (hzz : (i.pair z).1 = (i.pair z).2)
    (hlim : (map i.pair (𝓝[i.core] z) ⊓ map j.pair (𝓝[j.core] w)).NeBot) :
    ∃ G : PairCoordinates n → PairCoordinates n,
      (twoPointPieces n P.M).Carries (twoPointModel n) i j G z ∧
        G (twoPointModel n z) = twoPointModel n w := by
  obtain ⟨hi, x₁, hx₁⟩ := exists_center_of_pair_eq hz hzz
  obtain ⟨ha, hap⟩ := toNearby_mem_nearbyPairDomain hi hx₁ hz
  have h0 := mul_eq_zero_of_nearbyPoints_eq ha (by rw [hap, hzz])
  have hcont : Continuous fun x : TwoPointModel n => i.toNearby (twoPointModel n x) :=
    (contDiff_toNearby hi).continuous.comp (twoPointModel n).continuous
  have hle : map i.pair (𝓝[i.core] z) ≤
      map (nearbyPoints P x₁) (𝓝[positiveDomain P x₁] (i.toNearby (twoPointModel n z))) := by
    refine le_trans (le_of_eq ?_) (map_mono (tendsto_nhdsWithin_iff.2
      ⟨(hcont.tendsto z).mono_left nhdsWithin_le_nhds, eventually_of_mem self_mem_nhdsWithin
        fun x hx => toNearby_mem_positiveDomain hi hx₁ hx⟩))
    rw [map_map]
    exact map_congr (eventually_of_mem self_mem_nhdsWithin fun x hx =>
      (toNearby_mem_nearbyPairDomain hi hx₁ hx.1).2.symm)
  obtain ⟨ν, U, hU, haU, hν, hνa, hνU⟩ := TwoPointSpace.exists_transition ha h0 hw
    (hlim.mono (inf_le_inf_right _ hle))
  refine ⟨ν ∘ i.toNearby, ?_, hνa⟩
  filter_upwards [i.isOpen_domain.mem_nhds hz, hcont.continuousAt.preimage_mem_nhds
    (hU.mem_nhds haU)] with x hx hxU
  obtain ⟨hx1, hx2⟩ := toNearby_mem_nearbyPairDomain hi hx₁ hx
  obtain ⟨y, hy, hye, hyp⟩ := hνU _ ⟨hxU, hx1⟩
  rw [hx2] at hyp
  have hsymm : (twoPointModel n).symm ((ν ∘ i.toNearby) (twoPointModel n x)) = y := by
    rw [Function.comp_apply, ← hye, (twoPointModel n).left_inv]
  refine ⟨((hν.contDiffAt (hU.mem_nhds hxU)).comp _
    (contDiff_toNearby hi).contDiffAt).contDiffWithinAt, ⟨y, hye⟩, fun hxc => ?_⟩
  rw [hsymm]
  exact ⟨⟨hy, by rw [hyp]; exact hxc.2⟩, hyp⟩

end TwoPointPiece

namespace TwoPointSpace

/-- **The two-point space is Hausdorff.** -/
instance t2Space : T2Space (TwoPointSpace n P.M) := by
  refine Manifold.GluingPieces.t2Space_of_glued fun i j z w hlim => ?_
  have hpt : (i : TwoPointPiece P.M n).pair z = (j : TwoPointPiece P.M n).pair w := by
    have h : ∀ (i : TwoPointPiece P.M n) {z}, z ∈ i.domain →
        map i.pair (𝓝[i.core] z) ≤ 𝓝 (i.pair z) := fun i z hz =>
      ((i.contMDiffOn_pair.continuousOn z hz).mono fun y hy => hy.1).tendsto
    exact eq_of_nhds_neBot (hlim.mono (inf_le_inf (h i z.2) (h j w.2)))
  by_cases hzz : ((i : TwoPointPiece P.M n).pair z).1 = ((i : TwoPointPiece P.M n).pair z).2
  · obtain ⟨G, hG, hGz⟩ := TwoPointPiece.exists_carries z.2 w.2 hzz hlim
    obtain ⟨G', hG', hGw⟩ := TwoPointPiece.exists_carries w.2 z.2 (by rw [← hpt, hzz])
      (by rw [inf_comm]; exact hlim)
    exact Manifold.GluingPieces.glued_of_contDiff hG hG' hGz hGw
  · exact TwoPointPiece.glued_of_pair_eq ⟨z.2, hzz⟩ w.2 hpt

/-- Near given coordinates of nearby pairs there is a continuous map to the two-point space. -/
theorem exists_continuousOn_lift (x₀ : P.M) {a : NearbyPair n} (ha : a ∈ nearbyPairDomain P x₀) :
    ∃ (U : Set (NearbyPair n)) (q : NearbyPair n → TwoPointSpace n P.M), IsOpen U ∧ a ∈ U ∧
      ContinuousOn q (U ∩ nearbyPairDomain P x₀) ∧
        ∀ b ∈ U ∩ nearbyPairDomain P x₀, blowDown n P.M (q b) = nearbyPoints P x₀ b := by
  by_cases h0 : a.2.1 * a.2.2.2.1 = 0
  · obtain ⟨c, U, ν, hU, haU, hν, hνU⟩ := exists_lift x₀ ha h0
    exact ⟨U, (extChartAt (twoPointModel n) c).symm ∘ ν, hU, haU,
      (continuousOn_extChartAt_symm c).comp (hν.continuousOn.mono inter_subset_left)
        fun b hb => (hνU b hb).1, fun b hb => (hνU b hb).2⟩
  · have hne := nearbyPoints_fst_ne_snd ha (lt_of_le_of_ne ha.1 (left_ne_zero_of_mul h0).symm)
      (lt_of_le_of_ne ha.2.1 (right_ne_zero_of_mul h0).symm)
    obtain ⟨ℓ, hℓ⟩ := exists_blowDown_inverse (n := n) hne
    obtain ⟨O, hO, hOo, haO⟩ := eventually_nhds_iff.1 hℓ
    obtain ⟨U, hU, hUe⟩ := exists_isOpen_regionDomain_eq hOo x₀
    have hsub : ∀ b ∈ U ∩ nearbyPairDomain P x₀, nearbyPoints P x₀ b ∈ O := fun b hb => by
      have h : b ∈ regionDomain P O x₀ := by
        rw [hUe]
        exact ⟨nearbyPairDomain_subset x₀ hb.2, hb.1⟩
      exact h.2
    refine ⟨U, ℓ ∘ nearbyPoints P x₀, hU, ?_, ?_, fun b hb => (hO _ (hsub b hb)).2⟩
    · have h : a ∈ regionDomain P O x₀ := ⟨ha, haO⟩
      rw [hUe] at h
      exact h.2
    · exact ContinuousOn.comp (t := O) (fun z hz => (hO z hz).1.continuousAt.continuousWithinAt)
        ((continuousOn_nearbyPoints x₀).mono inter_subset_right) hsub

/-- The coordinates of nearby pairs of points in `B` for which the direction has length one and the
height of the first point and the distance have sum one after scaling. -/
def unitScales (B : Set (EuclideanSpace ℝ (Fin (n + 1)))) : Set (NearbyPair n) :=
  {c | 0 ≤ c.2.1 ∧ 0 ≤ c.2.2.2.1 ∧ c.2.2.2.1 ≤ 1 ∧ ‖c.2.2.2.2‖ = 1 ∧
    c.2.2.1 = (1 - c.2.2.2.1) • EuclideanSpace.single 0 1 ∧
    0 ≤ (c.2.2.1 + c.2.2.2.1 • c.2.2.2.2) 0 ∧ (nearbyPairMap c).1 ∈ B ∧ (nearbyPairMap c).2 ∈ B}

/-- This set is compact. -/
theorem isCompact_unitScales {B : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hB : IsCompact B) :
    IsCompact (unitScales B) := by
  have hn := (contDiff_nearbyPairMap (n := n)).continuous
  have ht : Continuous fun c : NearbyPair n => c.2.1 := continuous_snd.fst
  have hp : Continuous fun c : NearbyPair n => c.2.2.1 := continuous_snd.snd.fst
  have hr : Continuous fun c : NearbyPair n => c.2.2.2.1 := continuous_snd.snd.snd.fst
  have hw : Continuous fun c : NearbyPair n => c.2.2.2.2 := continuous_snd.snd.snd.snd
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact (isClosed_le continuous_const ht).inter ((isClosed_le continuous_const hr).inter
      ((isClosed_le hr continuous_const).inter ((isClosed_eq hw.norm continuous_const).inter
        ((isClosed_eq hp ((continuous_const.sub hr).smul continuous_const)).inter
          ((isClosed_le continuous_const (TwoPointPiece.contDiff_relativePair 1).continuous).inter
            ((hB.isClosed.preimage (continuous_fst.comp hn)).inter
              (hB.isClosed.preimage (continuous_snd.comp hn))))))))
  · obtain ⟨R, hR⟩ := hB.isBounded.exists_norm_le
    refine isBounded_iff_forall_norm_le.2 ⟨max (‖horizontalProj n‖ * R) (max (3 * R) 1),
      fun c hc => ?_⟩
    obtain ⟨ht, hr, hr1, hw, hp, -, h1, h2⟩ := hc
    have e0 : (nearbyPairMap c).1 0 = c.2.1 * (1 - c.2.2.2.1) := by
      rw [nearbyPairMap_fst_apply_zero, hp]
      simp
    have e1 : ‖(nearbyPairMap c).2 - (nearbyPairMap c).1‖ = c.2.1 * c.2.2.2.1 := by
      rw [nearbyPairMap_snd_sub_fst, norm_smul, hw, mul_one,
        Real.norm_of_nonneg (mul_nonneg ht hr)]
    have e2 : c.1 = horizontalProj n (nearbyPairMap c).1 := by
      rw [horizontalProj_nearbyPairMap, footPoint, hp]
      ext j
      simp [horizontalProj_apply]
    have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR _ h1)
    have ht3 : c.2.1 ≤ 3 * R := by
      have k1 := (le_abs_self _).trans ((PiLp.norm_apply_le (nearbyPairMap c).1 0).trans (hR _ h1))
      have k2 := (norm_sub_le (nearbyPairMap c).2 (nearbyPairMap c).1).trans
        (add_le_add (hR _ h2) (hR _ h1))
      rw [e0] at k1
      rw [e1] at k2
      linarith
    refine max_le ?_ (max_le ?_ (max_le ?_ (max_le ?_ ?_)))
    · rw [e2]
      exact ((horizontalProj n).le_opNorm_of_le (hR _ h1)).trans (le_max_left _ _)
    · rw [Real.norm_of_nonneg ht]
      exact ht3.trans ((le_max_left _ _).trans (le_max_right _ _))
    · refine le_trans ?_ ((le_max_right _ _).trans (le_max_right _ _))
      rw [hp, norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    · rw [Real.norm_of_nonneg hr]
      exact hr1.trans ((le_max_right _ _).trans (le_max_right _ _))
    · rw [hw]
      exact (le_max_right _ _).trans (le_max_right _ _)

/-- Two distinct points of the half space have such coordinates. -/
theorem exists_mem_unitScales {B : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {v : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))} (h1 : v.1 ∈ B)
    (h2 : v.2 ∈ B) (h01 : 0 ≤ v.1 0) (h02 : 0 ≤ v.2 0) (hne : v.1 ≠ v.2) :
    ∃ c ∈ unitScales B, nearbyPairMap c = v := by
  set d := ‖v.2 - v.1‖ with hd
  have hd0 : 0 < d := norm_pos_iff.2 (sub_ne_zero.2 hne.symm)
  set t := v.1 0 + d with ht
  have ht0 : 0 < t := by positivity
  set c : NearbyPair n := (horizontalProj n v.1, t, (1 - d / t) • EuclideanSpace.single 0 1, d / t,
    d⁻¹ • (v.2 - v.1)) with hc
  have e1 : t * (1 - d / t) = v.1 0 := by
    field_simp
    linarith
  have e2 : t * (d / t * d⁻¹) = 1 := by field_simp
  have hmap : nearbyPairMap c = v := by
    rw [nearbyPairMap_eq]
    simp only [hc, smul_add, smul_smul, e1, e2, one_smul, ← add_assoc,
      horizontalLift_add_vertical, add_sub_cancel]
  refine ⟨c, ⟨ht0.le, by positivity, ?_, ?_, rfl, ?_, by rwa [hmap], by rwa [hmap]⟩, hmap⟩
  · exact (div_le_one ht0).2 (by linarith)
  · rw [norm_smul, norm_inv, Real.norm_of_nonneg hd0.le]
    exact inv_mul_cancel₀ hd0.ne'
  · have h : (nearbyPairMap c).2 0 = c.2.1 * (c.2.2.1 + c.2.2.2.1 • c.2.2.2.2) 0 := by
      rw [nearbyPairMap_eq, PiLp.add_apply, horizontalLift_apply_zero, zero_add]
      rfl
    rw [hmap] at h
    exact nonneg_of_mul_nonneg_right (h ▸ h02) ht0

/-- Over a neighbourhood of a pair of points the two-point space is contained in a compact set. -/
theorem exists_isCompact_preimage (z : P.M × P.M) :
    ∃ N ∈ 𝓝 z, ∃ S : Set (TwoPointSpace n P.M), IsCompact S ∧ blowDown n P.M ⁻¹' N ⊆ S := by
  by_cases hz : z.1 = z.2
  · obtain ⟨x, y⟩ := z
    obtain rfl : x = y := hz
    set φ := extChartAt (𝓡∂ (n + 1)) x
    obtain ⟨ρ, hρ, hsub⟩ := Metric.mem_nhdsWithin_iff.1
      (extChartAt_target_mem_nhdsWithin (I := 𝓡∂ (n + 1)) x)
    set B := Metric.closedBall (φ x) (ρ / 2) ∩ range (𝓡∂ (n + 1))
    have hBt : B ⊆ φ.target := fun b hb =>
      hsub ⟨Metric.closedBall_subset_ball (half_lt_self hρ) hb.1, hb.2⟩
    have hB : IsCompact B := (isCompact_closedBall _ _).inter_right (𝓡∂ (n + 1)).isClosed_range
    have hBD : unitScales B ⊆ nearbyPairDomain P x := by
      rintro c ⟨ht, hr, hr1, hw, hp, hq, h1, h2⟩
      have hp0 : c.2.2.1 0 = 1 - c.2.2.2.1 := by simp [hp]
      refine ⟨ht, hr, norm_pos_iff.1 (by rw [hw]; exact one_pos), by rw [hp0]; linarith, hq, ?_,
        hBt h1, hBt h2⟩
      rw [hp0]
      by_contra! h
      linarith [h.1, h.2]
    -- a compact set that contains the distinct pairs
    obtain ⟨S, hS, hSc⟩ : ∃ S : Set (TwoPointSpace n P.M), IsCompact S ∧
        ∀ b ∈ unitScales B, ∀ c, blowDown n P.M c = nearbyPoints P x b →
          (blowDown n P.M c).1 ≠ (blowDown n P.M c).2 → c ∈ S := by
      refine (isCompact_unitScales hB).induction_on
        (p := fun T => ∃ S : Set (TwoPointSpace n P.M), IsCompact S ∧
          ∀ b ∈ T, ∀ c, blowDown n P.M c = nearbyPoints P x b →
            (blowDown n P.M c).1 ≠ (blowDown n P.M c).2 → c ∈ S)
        ⟨∅, isCompact_empty, by simp⟩ ?_ ?_ ?_
      · exact fun T T' hT ⟨S, hS, h⟩ => ⟨S, hS, fun b hb => h b (hT hb)⟩
      · rintro T T' ⟨S, hS, h⟩ ⟨S', hS', h'⟩
        exact ⟨S ∪ S', hS.union hS', fun b hb c hc hne => hb.imp (fun hb => h b hb c hc hne)
          fun hb => h' b hb c hc hne⟩
      · intro a ha
        obtain ⟨U, q, hU, haU, hq, hqU⟩ := exists_continuousOn_lift x (hBD ha)
        obtain ⟨V, hV, hVU, hVc⟩ := local_compact_nhds (hU.mem_nhds haU)
        have hc := (isCompact_unitScales hB).inter_left hVc.isClosed
        have hsubD : V ∩ unitScales B ⊆ U ∩ nearbyPairDomain P x := fun b hb =>
          ⟨hVU hb.1, hBD hb.2⟩
        refine ⟨V ∩ unitScales B, inter_mem (mem_nhdsWithin_of_mem_nhds hV) self_mem_nhdsWithin,
          q '' (V ∩ unitScales B), hc.image_of_continuousOn (hq.mono hsubD),
          fun b hb c hbc hne => ⟨b, hb, ?_⟩⟩
        have h := (hqU b (hsubD hb)).trans hbc.symm
        exact injOn_blowDown n P.M (by rw [mem_preimage, h]; exact hne) hne h
    set N : Set P.M := φ.source ∩ φ ⁻¹' Metric.ball (φ x) (ρ / 2) with hN
    have hNo : IsOpen N :=
      (continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x)
        Metric.isOpen_ball
    have hxN : x ∈ N := ⟨mem_extChartAt_source x, Metric.mem_ball_self (half_pos hρ)⟩
    refine ⟨N ×ˢ N, (hNo.prod hNo).mem_nhds ⟨hxN, hxN⟩, S, hS, fun c hc => ?_⟩
    refine hS.isClosed.closure_subset (closure_mono (fun d hd => ?_)
      ((dense_blowDown_preimage n P.M).open_subset_closure_inter
        ((hNo.prod hNo).preimage (contMDiff_blowDown n P.M).continuous) hc))
    obtain ⟨⟨hd1, hd2⟩, hne⟩ := hd
    have hr : ∀ {y}, y ∈ φ.source → φ y ∈ range (𝓡∂ (n + 1)) := fun hy =>
      extChartAt_target_subset_range x (φ.map_source hy)
    have h0 : ∀ {y}, y ∈ φ.source → 0 ≤ φ y 0 := fun hy => by
      have := hr hy
      rwa [range_modelWithCornersEuclideanHalfSpace] at this
    obtain ⟨b, hb, hbv⟩ := exists_mem_unitScales (B := B)
      (v := (φ (blowDown n P.M d).1, φ (blowDown n P.M d).2))
      ⟨Metric.ball_subset_closedBall hd1.2, hr hd1.1⟩
      ⟨Metric.ball_subset_closedBall hd2.2, hr hd2.1⟩ (h0 hd1.1) (h0 hd2.1)
      fun h => hne (φ.injOn hd1.1 hd2.1 h)
    refine hSc b hb d (Prod.ext ?_ ?_) hne
    · show _ = φ.symm (nearbyPairMap b).1
      rw [hbv, φ.left_inv hd1.1]
    · show _ = φ.symm (nearbyPairMap b).2
      rw [hbv, φ.left_inv hd2.1]
  · obtain ⟨ℓ, hℓ⟩ := exists_blowDown_inverse (n := n) hz
    obtain ⟨K, hK, hKO, hKc⟩ := local_compact_nhds
      (inter_mem hℓ (isClosed_diagonal.isOpen_compl.mem_nhds (show z ∈ (diagonal P.M)ᶜ from hz)))
    refine ⟨K, hK, ℓ '' K, hKc.image_of_continuousOn fun y hy =>
      (hKO hy).1.1.continuousAt.continuousWithinAt, fun c hc => ⟨_, hc, ?_⟩⟩
    have h := (hKO hc).1.2
    refine injOn_blowDown n P.M ?_ (hKO hc).2 h
    rw [mem_preimage, h]
    exact (hKO hc).2

/-- **The two-point space is compact.** -/
instance compactSpace : CompactSpace (TwoPointSpace n P.M) := by
  choose N hN S hS hNS using exists_isCompact_preimage (n := n) (P := P)
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover N hN
  refine ⟨(t.isCompact_biUnion fun z _ => hS z).of_isClosed_subset isClosed_univ fun c _ => ?_⟩
  have hc : blowDown n P.M c ∈ ⋃ z ∈ t, N z := by
    rw [ht]
    trivial
  obtain ⟨z, hz, hcz⟩ := mem_iUnion₂.1 hc
  exact mem_iUnion₂.2 ⟨z, hz, hNS z hcz⟩

end TwoPointSpace

end BVBFV

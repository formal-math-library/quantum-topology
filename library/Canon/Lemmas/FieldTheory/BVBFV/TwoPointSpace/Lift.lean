/-
The coordinates of nearby pairs map to the two-point space.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.GaugeChange.ChartLift
import Canon.Lemmas.FieldTheory.BVBFV.TwoPointSpace.Coordinates
import Canon.Lemmas.FieldTheory.BVBFV.TwoPointSpace.Criterion
import Canon.Lemmas.FieldTheory.BVBFV.TwoPointSpace.Normalise

/-!
# The coordinates of nearby pairs and the pieces of the two-point space

Where two points have run together, coordinates of nearby pairs are determined, up to a shift of the
base point and changes of the scales, by the limits of two numbers of the pairs of distinct points
nearby: the direction from the first to the second point, and the height of the first compared
with their distance.  So coordinates of nearby pairs and a point of a piece that are limits of the
same pairs of points belong together, whatever the charts, and near them the first map smoothly to
the piece.

## Main results

* `BVBFV.TwoPointSpace.exists_transition`: this map.
* `BVBFV.TwoPointSpace.exists_lift`: coordinates of nearby pairs map smoothly to the two-point
  space.
-/

open Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ}

/-- The direction of the second point from the first, and the height of the first as a part of its
sum with their distance. -/
def pairShape (c : NearbyPair n) : EuclideanSpace ℝ (Fin (n + 1)) × ℝ :=
  (‖c.2.2.2.2‖⁻¹ • c.2.2.2.2, c.2.2.1 0 / (c.2.2.1 0 + c.2.2.2.1 * ‖c.2.2.2.2‖))

/-- The height and the distance do not both vanish. -/
theorem pairShape_denominator_pos {c : NearbyPair n} (hc : c ∈ nearbyScales n) :
    0 < c.2.2.1 0 + c.2.2.2.1 * ‖c.2.2.2.2‖ := by
  obtain ⟨-, hr, hw, hp, -, hor⟩ := hc
  have hw' := norm_pos_iff.2 hw
  rcases hor with h | h
  · positivity
  · positivity

/-- The shape of a pair depends continuously on the coordinates, scales zero allowed. -/
theorem continuousOn_pairShape : ContinuousOn (pairShape (n := n)) (nearbyScales n) := by
  have hw : Continuous fun c : NearbyPair n => c.2.2.2.2 := continuous_snd.snd.snd.snd
  have hp : Continuous fun c : NearbyPair n => c.2.2.1 0 := by fun_prop
  have hd : Continuous fun c : NearbyPair n => c.2.2.1 0 + c.2.2.2.1 * ‖c.2.2.2.2‖ := by fun_prop
  exact ((hw.norm.continuousOn.inv₀ fun c hc => norm_ne_zero_iff.2 hc.2.2.1).smul
    hw.continuousOn).prodMk (hp.continuousOn.div hd.continuousOn fun c hc =>
      (pairShape_denominator_pos hc).ne')

/-- Rescaled coordinates have the same shape. -/
theorem IsRescaled.pairShape_eq {c c' : NearbyPair n} (h : IsRescaled c c') :
    pairShape c' = pairShape c := by
  obtain ⟨-, κ, μ, hκ, hμ, -, h0, hw, hr⟩ := h
  have hn : ‖c'.2.2.2.2‖ = μ * ‖c.2.2.2.2‖ := by
    rw [hw, norm_smul, Real.norm_of_nonneg hμ.le]
  refine Prod.ext ?_ ?_
  · show ‖c'.2.2.2.2‖⁻¹ • c'.2.2.2.2 = ‖c.2.2.2.2‖⁻¹ • c.2.2.2.2
    rw [hn, hw, smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hμ.ne', mul_one]
  · show c'.2.2.1 0 / (c'.2.2.1 0 + c'.2.2.2.1 * ‖c'.2.2.2.2‖) =
      c.2.2.1 0 / (c.2.2.1 0 + c.2.2.2.1 * ‖c.2.2.2.2‖)
    rw [hn, ← mul_assoc, hr, h0, mul_assoc, ← mul_add, mul_div_mul_left _ _ hκ.ne']

/-- **Collapsed pairs with the same point and the same shape differ by a rescaling.** -/
theorem isRescaled_of_pairShape_eq {c c' : NearbyPair n} (hc : c ∈ nearbyScales n)
    (hc' : c' ∈ nearbyScales n) (h0 : c.2.1 * c.2.2.2.1 = 0) (h0' : c'.2.1 * c'.2.2.2.1 = 0)
    (hp : nearbyPairMap c' = nearbyPairMap c) (hs : pairShape c' = pairShape c) :
    IsRescaled c c' := by
  obtain ⟨hs1, hs2⟩ := Prod.ext_iff.1 hs
  have hd := pairShape_denominator_pos hc
  have hd' := pairShape_denominator_pos hc'
  obtain ⟨ht, hr, hw, hp0, -, hor⟩ := hc
  obtain ⟨ht', hr', hw', hp0', -, hor'⟩ := hc'
  have hwn := norm_pos_iff.2 hw
  have hwn' := norm_pos_iff.2 hw'
  have hh := nearbyPairMap_fst_apply_zero c'
  rw [hp, nearbyPairMap_fst_apply_zero] at hh
  set μ : ℝ := ‖c'.2.2.2.2‖ / ‖c.2.2.2.2‖ with hμ
  have hμ0 : 0 < μ := by positivity
  have hwe : c'.2.2.2.2 = μ • c.2.2.2.2 := by
    rw [hμ, div_eq_mul_inv, mul_smul, ← show ‖c'.2.2.2.2‖⁻¹ • c'.2.2.2.2 =
      ‖c.2.2.2.2‖⁻¹ • c.2.2.2.2 from hs1, smul_inv_smul₀ hwn'.ne']
  have hcross : c.2.2.1 0 * (c'.2.2.2.1 * μ) = c'.2.2.1 0 * c.2.2.2.1 := by
    have h : c'.2.2.1 0 / (c'.2.2.1 0 + c'.2.2.2.1 * ‖c'.2.2.2.2‖) =
      c.2.2.1 0 / (c.2.2.1 0 + c.2.2.2.1 * ‖c.2.2.2.2‖) := hs2
    rw [div_eq_div_iff hd'.ne' hd.ne'] at h
    rw [hμ]
    field_simp
    linarith
  have hfoot : footPoint c' = footPoint c := by
    rw [← horizontalProj_nearbyPairMap, hp, horizontalProj_nearbyPairMap]
  rcases hp0.eq_or_lt with hz | hz
  · have hr1 : 0 < c.2.2.2.1 := hor.resolve_left hz.not_lt
    rw [← hz, zero_mul, eq_comm] at hcross
    have hz' : c'.2.2.1 0 = 0 := (mul_eq_zero.1 hcross).resolve_right hr1.ne'
    have hr1' : 0 < c'.2.2.2.1 := hor'.resolve_left hz'.not_gt
    refine ⟨hfoot, c'.2.2.2.1 * μ / c.2.2.2.1, μ, by positivity, hμ0, ?_, ?_, hwe, ?_⟩
    · rw [(mul_eq_zero.1 h0).resolve_right hr1.ne', (mul_eq_zero.1 h0').resolve_right hr1'.ne',
        mul_zero]
    · rw [hz', ← hz, mul_zero]
    · field_simp
  · have hz' : 0 < c'.2.2.1 0 := by
      refine lt_of_le_of_ne hp0' fun h => ?_
      rw [← h, zero_mul] at hcross
      have := (mul_eq_zero.1 ((mul_eq_zero.1 hcross).resolve_left hz.ne')).resolve_right hμ0.ne'
      exact (hor'.resolve_left h.not_lt).ne' this
    refine ⟨hfoot, c'.2.2.1 0 / c.2.2.1 0, μ, by positivity, hμ0, ?_, ?_, hwe, ?_⟩
    · field_simp
      linarith
    · field_simp
    · field_simp
      linarith

variable {P : PolarisedManifold n}

variable (P) in
/-- The coordinates of nearby pairs with positive scales. -/
def positiveDomain (x₀ : P.M) : Set (NearbyPair n) :=
  {c ∈ nearbyPairDomain P x₀ | 0 < c.2.1 ∧ 0 < c.2.2.2.1}

/-- Coordinates of nearby pairs in a chart, without the chart. -/
theorem nearbyPairDomain_subset (x₀ : P.M) : nearbyPairDomain P x₀ ⊆ nearbyScales n :=
  fun _ ⟨a, b, d, e, f, g, _, _⟩ => ⟨a, b, d, e, f, g⟩

/-- Coordinates of equal points have a vanishing scale. -/
theorem mul_eq_zero_of_nearbyPoints_eq {x₀ : P.M} {c : NearbyPair n}
    (hc : c ∈ nearbyPairDomain P x₀) (h : (nearbyPoints P x₀ c).1 = (nearbyPoints P x₀ c).2) :
    c.2.1 * c.2.2.2.1 = 0 := by
  by_contra h'
  exact nearbyPoints_fst_ne_snd hc (lt_of_le_of_ne hc.1 (left_ne_zero_of_mul h').symm)
    (lt_of_le_of_ne hc.2.1 (right_ne_zero_of_mul h').symm) h

/-- The shape of a pair of distinct points, read in a chart. -/
theorem pairShape_pairLift_nearbyPoints {x₀ : P.M} {c : NearbyPair n}
    (hc : c ∈ positiveDomain P x₀) :
    pairShape (pairLift (extChartAt (𝓡∂ (n + 1)) x₀ (nearbyPoints P x₀ c).1,
      extChartAt (𝓡∂ (n + 1)) x₀ (nearbyPoints P x₀ c).2)) = pairShape c := by
  have e : (extChartAt (𝓡∂ (n + 1)) x₀ (nearbyPoints P x₀ c).1,
      extChartAt (𝓡∂ (n + 1)) x₀ (nearbyPoints P x₀ c).2) = nearbyPairMap c :=
    Prod.ext ((extChartAt (𝓡∂ (n + 1)) x₀).right_inv hc.1.2.2.2.2.2.2.1)
      ((extChartAt (𝓡∂ (n + 1)) x₀).right_inv hc.1.2.2.2.2.2.2.2)
  rw [e]
  exact (isRescaled_of_nearbyPairMap_eq hc.2.1 hc.2.2 one_pos one_pos
    (nearbyPairMap_pairLift _)).pairShape_eq

namespace TwoPointPiece

/-- The points of a piece of the blow-ups in coordinates of nearby pairs. -/
theorem toNearby_mem_nearbyPairDomain {i : TwoPointPiece P.M n} (hi : i.IsBlowUp) {x₀ : P.M}
    (hx₀ : i.center = (x₀, x₀)) {x : TwoPointModel n} (hx : x ∈ i.domain) :
    i.toNearby (twoPointModel n x) ∈ nearbyPairDomain P x₀ ∧
      nearbyPoints P x₀ (i.toNearby (twoPointModel n x)) = i.pair x := by
  cases i with
  | apart x₁ y₁ s => exact hi.elim
  | boundary x₁ k ε s =>
    obtain rfl : x₁ = x₀ := congrArg Prod.fst hx₀
    exact cornerPair_mem hx
  | diagonal x₁ l ε s =>
    obtain rfl : x₁ = x₀ := congrArg Prod.fst hx₀
    exact diagonalPair_mem hx

/-- These coordinates are smooth. -/
theorem contDiff_toNearby {i : TwoPointPiece P.M n} (hi : i.IsBlowUp) :
    ContDiff ℝ ∞ i.toNearby := by
  cases i with
  | apart x₁ y₁ s => exact hi.elim
  | boundary x₁ k ε s => exact contDiff_cornerPair k ε s
  | diagonal x₁ l ε s => exact contDiff_diagonalPair l ε s

/-- Equal points are seen only by the pieces of the blow-ups. -/
theorem exists_center_of_pair_eq {i : TwoPointPiece P.M n} {x : TwoPointModel n}
    (hx : x ∈ i.domain) (h : (i.pair x).1 = (i.pair x).2) :
    i.IsBlowUp ∧ ∃ x₀, i.center = (x₀, x₀) := by
  cases i with
  | apart x₁ y₁ s => exact absurd h hx.2.2
  | boundary x₁ k ε s => exact ⟨trivial, x₁, rfl⟩
  | diagonal x₁ l ε s => exact ⟨trivial, x₁, rfl⟩

/-- Distinct points have positive scales. -/
theorem toNearby_mem_positiveDomain {i : TwoPointPiece P.M n} (hi : i.IsBlowUp) {x₀ : P.M}
    (hx₀ : i.center = (x₀, x₀)) {x : TwoPointModel n} (hx : x ∈ i.core) :
    i.toNearby (twoPointModel n x) ∈ positiveDomain P x₀ := by
  obtain ⟨h1, h2⟩ := toNearby_mem_nearbyPairDomain hi hx₀ hx.1
  exact ⟨h1, pos_of_nearbyPoints_ne h1 (by rw [h2]; exact hx.2)⟩

end TwoPointPiece

namespace TwoPointSpace

/-- **Coordinates of nearby pairs map smoothly to the pieces.**  If coordinates of nearby pairs with
a vanishing scale and a point of a piece are limits of the same pairs of distinct points, then
near the first there is a smooth map to the piece over the pairs of points. -/
theorem exists_transition {x₁ : P.M} {a : NearbyPair n} (ha : a ∈ nearbyPairDomain P x₁)
    (h0 : a.2.1 * a.2.2.2.1 = 0) {j : TwoPointPiece P.M n} {w : TwoPointModel n}
    (hw : w ∈ j.domain)
    (hlim : (map (nearbyPoints P x₁) (𝓝[positiveDomain P x₁] a) ⊓
      map j.pair (𝓝[j.core] w)).NeBot) :
    ∃ (ν : NearbyPair n → PairCoordinates n) (U : Set (NearbyPair n)),
      IsOpen U ∧ a ∈ U ∧ ContDiffOn ℝ ∞ ν U ∧ ν a = twoPointModel n w ∧
        ∀ b ∈ U ∩ nearbyPairDomain P x₁, ∃ y ∈ j.domain,
          twoPointModel n y = ν b ∧ j.pair y = nearbyPoints P x₁ b := by
  set F := map (nearbyPoints P x₁) (𝓝[positiveDomain P x₁] a) ⊓ map j.pair (𝓝[j.core] w) with hF
  have hFa : F ≤ map (nearbyPoints P x₁) (𝓝[positiveDomain P x₁] a) := inf_le_left
  have hFw : F ≤ map j.pair (𝓝[j.core] w) := inf_le_right
  -- the same pair of points
  have hpt : j.pair w = nearbyPoints P x₁ a := by
    refine tendsto_nhds_unique (f := id) (l := F) ?_ ?_
    · exact (tendsto_id.mono_left hFw).trans (((j.contMDiffOn_pair.continuousOn w hw).mono
        fun y hy => hy.1).tendsto)
    · exact (tendsto_id.mono_left hFa).trans (((continuousOn_nearbyPoints x₁ a ha).mono
        fun y hy => hy.1).tendsto)
  have heq : (nearbyPoints P x₁ a).1 = (nearbyPoints P x₁ a).2 := by
    show (extChartAt (𝓡∂ (n + 1)) x₁).symm (nearbyPairMap a).1 =
      (extChartAt (𝓡∂ (n + 1)) x₁).symm (nearbyPairMap a).2
    rw [nearbyPairMap_sub, h0, zero_smul, add_zero]
  obtain ⟨hj, x₀, hx₀⟩ := TwoPointPiece.exists_center_of_pair_eq hw (by rw [hpt, heq])
  obtain ⟨hw1, hw2⟩ := TwoPointPiece.toNearby_mem_nearbyPairDomain hj hx₀ hw
  set O : Set (P.M × P.M) := {z | z.1 ∈ (extChartAt (𝓡∂ (n + 1)) x₀).source ∧
    z.2 ∈ (extChartAt (𝓡∂ (n + 1)) x₀).source} with hO
  have hOo : IsOpen O := ((isOpen_extChartAt_source x₀).preimage continuous_fst).inter
    ((isOpen_extChartAt_source x₀).preimage continuous_snd)
  have haO : a ∈ regionDomain P O x₁ := by
    refine ⟨ha, ?_⟩
    rw [mem_preimage, ← hpt, ← hw2]
    exact ⟨(extChartAt (𝓡∂ (n + 1)) x₀).map_target hw1.2.2.2.2.2.2.1,
      (extChartAt (𝓡∂ (n + 1)) x₀).map_target hw1.2.2.2.2.2.2.2⟩
  obtain ⟨G, R, V, hV, haV, -, hR, hmap, hVR⟩ := exists_nearbyLift (fun z hz => hz) haO h0
  -- the lift lies over the same pairs
  have hover : ∀ b ∈ V ∩ regionDomain P O x₁, nearbyPoints P x₀ (R b) = nearbyPoints P x₁ b := by
    intro b hb
    obtain ⟨h1, h2⟩ := (hVR b hb).2.2.self_of_nhdsWithin
      (extChartAt_target_subset_range _ (nearbyPairMap_mem_target hb.2.1))
    rw [nearbyPoints, hmap b hb.1]
    exact Prod.ext ((congrArg _ h1).trans ((extChartAt (𝓡∂ (n + 1)) x₀).left_inv hb.2.2.1))
      ((congrArg _ h2).trans ((extChartAt (𝓡∂ (n + 1)) x₀).left_inv hb.2.2.2))
  obtain ⟨W, hW, hWeq⟩ := exists_isOpen_regionDomain_eq (P := P) hOo x₁
  have hsc : ∀ {x : P.M} {b}, b ∈ nearbyPairDomain P x → b ∈ nearbyScales n := fun {x} _ hb =>
    nearbyPairDomain_subset x hb
  have hRa := (hVR a ⟨haV, haO⟩).1.1
  have hRp : nearbyPoints P x₀ (R a) = nearbyPoints P x₀ (j.toNearby (twoPointModel n w)) := by
    rw [hover a ⟨haV, haO⟩, hw2, hpt]
  -- the shape of the pairs of distinct points has both limits
  set f : P.M × P.M → EuclideanSpace ℝ (Fin (n + 1)) × ℝ := fun q =>
    pairShape (pairLift (extChartAt (𝓡∂ (n + 1)) x₀ q.1, extChartAt (𝓡∂ (n + 1)) x₀ q.2)) with hf
  have hf1 : Tendsto f (map (nearbyPoints P x₁) (𝓝[positiveDomain P x₁] a))
      (𝓝 (pairShape (R a))) := by
    refine tendsto_map'_iff.2 ?_
    have hev : ∀ᶠ b in 𝓝[positiveDomain P x₁] a, b ∈ positiveDomain P x₁ ∧
        b ∈ V ∩ regionDomain P O x₁ := by
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds ((hV.inter hW).mem_nhds ⟨haV, (hWeq ▸ haO).2⟩)] with b hb hb'
      rw [hWeq]
      exact ⟨hb, hb'.1, hsc hb.1, hb'.2⟩
    have h1 : Tendsto R (𝓝[positiveDomain P x₁] a) (𝓝[nearbyScales n] (R a)) := by
      refine tendsto_nhdsWithin_iff.2
        ⟨(hR.continuous.tendsto a).mono_left nhdsWithin_le_nhds, hev.mono fun b hb => ?_⟩
      exact hsc (hVR b hb.2).1.1
    refine ((continuousOn_pairShape _ (hsc hRa)).tendsto.comp h1).congr' (hev.mono fun b hb => ?_)
    rw [Function.comp_apply, Function.comp_apply, hf, ← hover b hb.2]
    exact (pairShape_pairLift_nearbyPoints
      ⟨(hVR b hb.2).1.1, (hVR b hb.2).2.1 hb.1.2.1 hb.1.2.2⟩).symm
  have hf2 : Tendsto f (map j.pair (𝓝[j.core] w))
      (𝓝 (pairShape (j.toNearby (twoPointModel n w)))) := by
    refine tendsto_map'_iff.2 ?_
    have h1 : Tendsto (fun y : TwoPointModel n => j.toNearby (twoPointModel n y)) (𝓝[j.core] w)
        (𝓝[nearbyScales n] (j.toNearby (twoPointModel n w))) := by
      refine tendsto_nhdsWithin_iff.2 ⟨(((TwoPointPiece.contDiff_toNearby hj).continuous.comp
        (twoPointModel n).continuous).tendsto w).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact (TwoPointPiece.toNearby_mem hj hy.1).1
    refine ((continuousOn_pairShape _ (hsc hw1)).tendsto.comp h1).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [Function.comp_apply, Function.comp_apply, hf,
      ← (TwoPointPiece.toNearby_mem_nearbyPairDomain hj hx₀ hy.1).2]
    exact (pairShape_pairLift_nearbyPoints
      (TwoPointPiece.toNearby_mem_positiveDomain hj hx₀ hy)).symm
  have hres : IsRescaled (j.toNearby (twoPointModel n w)) (R a) := by
    refine isRescaled_of_pairShape_eq (hsc hw1) (hsc hRa) 
      (mul_eq_zero_of_nearbyPoints_eq hw1 (by rw [hw2, hpt, heq]))
      (mul_eq_zero_of_nearbyPoints_eq hRa (by rw [hover a ⟨haV, haO⟩, heq])) (Prod.ext ?_ ?_)
      (tendsto_nhds_unique (hf1.mono_left hFa) (hf2.mono_left hFw))
    · exact (extChartAt (𝓡∂ (n + 1)) x₀).symm.injOn hRa.2.2.2.2.2.2.1 hw1.2.2.2.2.2.2.1
        (congrArg Prod.fst hRp)
    · exact (extChartAt (𝓡∂ (n + 1)) x₀).symm.injOn hRa.2.2.2.2.2.2.2 hw1.2.2.2.2.2.2.2
        (congrArg Prod.snd hRp)
  obtain ⟨hRn, hRw⟩ := j.ofNearby_eq_of_isRescaled hres (TwoPointPiece.toNearby_mem hj hw).2
  refine ⟨j.ofNearby ∘ R, V ∩ W ∩ R ⁻¹' j.nearbySet,
    (hV.inter hW).inter (j.isOpen_nearbySet.preimage hR.continuous),
    ⟨⟨haV, (hWeq ▸ haO).2⟩, hRn⟩, (j.contDiffOn_ofNearby.comp hR.contDiffOn fun b hb => hb.2.1),
    hRw.trans (j.ofNearby_toNearby _), ?_⟩
  rintro b ⟨⟨⟨hbV, hbW⟩, hbR⟩, hb⟩
  have hbO : b ∈ regionDomain P O x₁ := by
    rw [hWeq]
    exact ⟨hsc hb, hbW⟩
  have hRb := (hVR b ⟨hbV, hbO⟩).1.1
  obtain ⟨y, hy, hye, hyp⟩ := j.exists_mem_domain hbR (hsc hRb)
    (by rw [hx₀]; exact nearbyPairMap_mem_target hRb) (Or.inl hj)
  refine ⟨y, hy, hye, hyp.trans ?_⟩
  rw [hx₀, extChartAt_prod_symm_nearbyPairMap, hover b ⟨hbV, hbO⟩]

/-- Coordinates of nearby pairs are limits of coordinates with positive scales. -/
theorem neBot_positiveDomain {x₀ : P.M} {a : NearbyPair n} (ha : a ∈ nearbyPairDomain P x₀) :
    (𝓝[positiveDomain P x₀] a).NeBot := by
  obtain ⟨h1, h2⟩ := eventually_scalesUp P x₀ ha
  refine (tendsto_nhdsWithin_iff.2 ⟨h1.mono_right nhdsWithin_le_nhds, ?_⟩ :
    Tendsto (scalesUp a) (𝓝[>] (0 : ℝ)) (𝓝[positiveDomain P x₀] a)).neBot
  filter_upwards [h1.eventually self_mem_nhdsWithin, h2] with ε h3 h4
  exact ⟨h3, h4⟩

/-- **The coordinates of nearby pairs map to the two-point space**, smoothly in its charts. -/
theorem exists_lift (x₀ : P.M) {a : NearbyPair n} (ha : a ∈ nearbyPairDomain P x₀)
    (h0 : a.2.1 * a.2.2.2.1 = 0) :
    ∃ (c : TwoPointSpace n P.M) (U : Set (NearbyPair n)) (ν : NearbyPair n → PairCoordinates n),
      IsOpen U ∧ a ∈ U ∧ ContDiffOn ℝ ∞ ν U ∧ ∀ b ∈ U ∩ nearbyPairDomain P x₀,
        ν b ∈ (extChartAt (twoPointModel n) c).target ∧
          blowDown n P.M ((extChartAt (twoPointModel n) c).symm (ν b)) = nearbyPoints P x₀ b := by
  have hsc := nearbyPairDomain_subset x₀
  obtain ⟨i, hi, hix, hai⟩ := TwoPointPiece.exists_mem_nearbySet x₀ (hsc ha)
  have hmem : ∀ b ∈ i.nearbySet ∩ nearbyPairDomain P x₀, ∃ x ∈ i.domain,
      twoPointModel n x = i.ofNearby b ∧ i.pair x = nearbyPoints P x₀ b := fun b hb => by
    have h := i.exists_mem_domain hb.1 (hsc hb.2)
      (by rw [hix]; exact nearbyPairMap_mem_target hb.2) (Or.inl hi)
    rwa [hix, extChartAt_prod_symm_nearbyPairMap] at h
  obtain ⟨z, hz, hza, hzp⟩ := hmem a ⟨hai, ha⟩
  set c : TwoPointSpace n P.M := (twoPointPieces n P.M).incl (twoPointModel n) i ⟨z, hz⟩ with hc
  set j : TwoPointPiece P.M n := (twoPointPieces n P.M).pieceAt (twoPointModel n) c with hj
  obtain ⟨w, hw⟩ : c ∈ range ((twoPointPieces n P.M).incl (twoPointModel n) j) :=
    Manifold.GluingPieces.mem_range_pieceAt c
  obtain ⟨g, -, hzg, hgz, -, -, hg⟩ :=
    Manifold.GluingPieces.incl_eq_incl_iff.1 (hc.symm.trans hw.symm)
  -- the pairs near the coordinates are those near the point of the chart
  have hlim : map (nearbyPoints P x₀) (𝓝[positiveDomain P x₀] a) ≤ map j.pair (𝓝[j.core] w) := by
    have hcont : Tendsto (fun b => (twoPointModel n).symm (i.ofNearby b)) (𝓝 a) (𝓝 z) := by
      have h := ((twoPointModel n).continuous_symm.tendsto _).comp
        (i.contDiffOn_ofNearby.continuousOn.continuousAt
          (i.isOpen_normalSet.mem_nhds hai.1)).tendsto
      rwa [← hza, (twoPointModel n).left_inv] at h
    have hev : ∀ᶠ b in 𝓝[positiveDomain P x₀] a,
        g ((twoPointModel n).symm (i.ofNearby b)) ∈ j.core ∧
          j.pair (g ((twoPointModel n).symm (i.ofNearby b))) = nearbyPoints P x₀ b := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (inter_mem (i.isOpen_nearbySet.mem_nhds hai) (hcont (g.open_source.mem_nhds hzg)))]
        with b hb hb'
      obtain ⟨x, hx, hxe, hxp⟩ := hmem b ⟨hb'.1, hb.1⟩
      have hbs : (twoPointModel n).symm (i.ofNearby b) ∈ g.source := hb'.2
      rw [← hxe, (twoPointModel n).left_inv] at hbs ⊢
      have hxc : x ∈ i.core := ⟨hx, by rw [hxp]; exact nearbyPoints_fst_ne_snd hb.1 hb.2.1 hb.2.2⟩
      obtain ⟨h1, h2⟩ := hg x hbs
      exact ⟨h1.1 hxc, (h2 hxc).trans hxp⟩
    refine le_trans (le_of_eq ?_) (map_mono (tendsto_nhdsWithin_iff.2
      ⟨(((g.continuousAt hzg).tendsto.comp hcont).mono_left nhdsWithin_le_nhds).trans
        (by rw [show g z = w from hgz]), hev.mono fun b hb => hb.1⟩))
    rw [map_map]
    exact map_congr (hev.mono fun b hb => hb.2.symm)
  obtain ⟨ν, U, hU, haU, hν, -, hνU⟩ := exists_transition ha h0 (j := j) w.2
    (by rw [inf_eq_left.2 hlim]; exact (neBot_positiveDomain ha).map _)
  refine ⟨c, U, ν, hU, haU, hν, fun b hb => ?_⟩
  obtain ⟨y, hy, hyν, hyp⟩ := hνU b hb
  have hyt : ν b ∈ (extChartAt (twoPointModel n) c).target := by
    rw [← hyν, extChartAt_target]
    refine ⟨?_, mem_range_self y⟩
    rw [mem_preimage, (twoPointModel n).left_inv]
    exact (Manifold.GluingPieces.chart_target (P := twoPointPieces n P.M) (I := twoPointModel n)
      j).symm.subset hy
  refine ⟨hyt, ?_⟩
  obtain ⟨y', hy', hyc⟩ := Manifold.GluingPieces.exists_extChartAt_symm_eq hyt
  rw [hyc]
  show j.pair y' = _
  rw [← hyp, (twoPointModel n).injective (hy'.trans hyν.symm)]

end TwoPointSpace

end BVBFV

/-
The feet of the handles on the sphere part of a squeezed hollow ball.
-/
import Canon.Bridge.Proofs.Kirby.Dotted.Exists.BoxColumns
import Canon.Bridge.Proofs.Kirby.Dotted.Exists.Region
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.CoreFinger

/-!
# General position of squeezed hollow balls

The orbits through the circles `{z = 0, |w - c i| = ε}` cross the lower level in finitely many
curves.  If the orbits through the sides of boxes at the saddles of index two cross it elsewhere,
they meet a sufficiently squeezed hollow ball only off the holes.

## Main results

* `Kirby.IsLowRegion.mem_levelReach`, `Kirby.IsLowRegion.congr`.
* `Kirby.IsLowRegion.exists_curves`, `Kirby.IsLowRegion.exists_squeeze`.
-/

open Set Filter Metric Topology Function Canon Canon.FlowHandle
open scoped Manifold ContDiff

noncomputable section

namespace Kirby

/-- Four-dimensional Euclidean space. -/
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The point of the circle `{z = 0, |w - a| = ε}` at the time `t`. -/
def holeCircle (a : ℂ) (ε t : ℝ) : E4 :=
  !₂[0, 0, (a + ε • unitPoint t).re, (a + ε • unitPoint t).im]

/-- The coordinates of a point of such a circle. -/
theorem secondCoord_holeCircle (a : ℂ) (ε t : ℝ) :
    secondCoord (holeCircle a ε t) = a + ε • unitPoint t ∧
      holeCircle a ε t 0 = 0 ∧ holeCircle a ε t 1 = 0 :=
  ⟨by apply Complex.ext <;> simp [secondCoord, holeCircle],
    by simp [holeCircle], by simp [holeCircle]⟩

/-- The circles are smooth curves. -/
theorem contDiff_holeCircle (a : ℂ) (ε : ℝ) : ContDiff ℝ ∞ (holeCircle a ε) := by
  have hu : ContDiff ℝ ∞ fun t : ℝ => a + ε • unitPoint t :=
    contDiff_const.add ((contDiff_unitPoint : ContDiff ℝ ∞ unitPoint).const_smul ε)
  refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℝ).symm.contDiff.comp
    (g := ⇑(PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℝ).symm)
    (f := fun t => ![0, 0, (a + ε • unitPoint t).re, (a + ε • unitPoint t).im])
    (contDiff_pi.2 fun l => ?_)
  fin_cases l
  · exact contDiff_const
  · exact contDiff_const
  · exact Complex.reCLM.contDiff.comp hu
  · exact Complex.imCLM.contDiff.comp hu

namespace IsLowRegion

variable {W : Type} [TopologicalSpace W] [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]
  {o : Manifold.Orientation (𝓡 4) W} {f : W → ℝ} {φ : ℝ → W → W} {a : ℝ} {k : ℕ}
  {c : Fin k → ℂ} {ε η : ℝ} {Φ : E4 → W} {U : Set E4} (hR : IsLowRegion o f φ a c ε Φ U)

include hR

/-- A flow that agrees with the first backwards from below the level has the same low region. -/
theorem congr {φ' : ℝ → W → W} (hf : Continuous f)
    (hc : Continuous fun q : ℝ × W => φ q.1 q.2)
    (h0 : ∀ x, φ 0 x = x) (h0' : ∀ x, φ' 0 x = x)
    (hadd : ∀ s t x, φ (s + t) x = φ s (φ t x))
    (hadd' : ∀ s t x, φ' (s + t) x = φ' s (φ' t x))
    (heq : ∀ x, f x ≤ a → ∀ t ≤ 0, φ' t x = φ t x) : IsLowRegion o f φ' a c ε Φ U := by
  have hnear : ∀ p ∈ U, ∀ᶠ t in 𝓝 (0 : ℝ), φ' t (Φ p) = φ t (Φ p) := by
    intro p hp
    have hlim : Tendsto (fun t : ℝ => f (φ t (Φ p))) (𝓝 0) (𝓝 (f (Φ p))) := by
      simpa [h0] using (show Continuous fun t : ℝ => f (φ t (Φ p)) from
        hf.comp (hc.comp (continuous_id.prodMk continuous_const))).tendsto 0
    filter_upwards [hlim.eventually (eventually_le_nhds (hR.below p hp))] with t ht
    rcases le_total t 0 with htn | htn
    · exact heq _ (hR.below p hp).le t htn
    · have e : φ' (-t) (φ t (Φ p)) = Φ p := by
        rw [heq _ ht (-t) (neg_nonpos.2 htn), ← hadd, neg_add_cancel, h0]
      rw [← congrArg (φ' t) e, ← hadd', add_neg_cancel, h0']
  refine { hR with outward := fun η hη p hp he => ?_, inward := fun p hp i he => ?_,
                   backward := fun η hη x hx => ?_ }
  · obtain ⟨d, hd, hder⟩ := hR.outward η hη p hp he
    refine ⟨d, hd, hder.congr_of_eventuallyEq ?_⟩
    filter_upwards [hnear p (hR.squeezed_subset hη hp)] with t ht
    rw [ht]
  · obtain ⟨d, hd, hder⟩ := hR.inward p hp i he
    refine ⟨d, hd, hder.congr_of_eventuallyEq ?_⟩
    filter_upwards [hnear p (hR.hollow_subset hp)] with t ht
    rw [ht]
  · obtain ⟨t, ht, hmem⟩ := hR.backward η hη x hx
    exact ⟨t, ht, by rwa [heq x hx t ht]⟩

/-- The images of the open squeezed hollow balls are open. -/
theorem isOpen_image_open (hη : η ∈ Ioc (0 : ℝ) 1) :
    IsOpen (Φ '' openSqueezedHollow c ε η) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨L, hL, he⟩ := hR.localDiffeo p
    (hR.squeezed_subset hη (openSqueezedHollow_subset hp))
  refine mem_of_superset ((L.toOpenPartialHomeomorph.isOpen_image_of_subset_source
    (L.open_source.inter isOpen_openSqueezedHollow) inter_subset_left).mem_nhds
      ⟨p, ⟨hL, hp⟩, (he hL).symm⟩) ?_
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨y, hy.2, he hy.1⟩

variable [T2Space W] [CompactSpace W] {X : W → E4} {b : ℝ} (h : IsHandleOrder f X φ a b)

include h

/-- The orbits through the boundary of a squeezed hollow ball cross the level. -/
theorem mem_levelReach (hη : η ∈ Ioc (0 : ℝ) 1) {p : E4} (hp : p ∈ squeezedHollow c ε η)
    (hp' : p ∉ openSqueezedHollow c ε η) : Φ p ∈ levelReach f φ a := by
  have hpU := hR.squeezed_subset hη hp
  rcases h.isGradientLike.mem_levelReach_or_tendsto_atTop h.isFlow h.isMorse.1
      h.injOn_criticalPoints (hR.below p hpU).le
      ((isClosed_Icc.preimage h.isMorse.1.continuous).isCompact) with hr | ⟨q, hq, hfq, hlim⟩
  · exact hr
  obtain ⟨t, -, ht⟩ := hR.backward η hη q hfq.2
  rw [h.isGradientLike.flow_eq_self h.isFlow hq] at ht
  obtain ⟨T, hT, hT0⟩ := ((hlim.eventually ((hR.isOpen_image_open hη).mem_nhds ht)).and
    (eventually_gt_atTop (0 : ℝ))).exists
  have hback := hR.flow_mem_open h.isFlow.continuous h.isFlow.map_zero h.isFlow.map_add hη
    (image_mono openSqueezedHollow_subset hT) (neg_neg_of_pos hT0)
  rw [← h.isFlow.map_add, neg_add_cancel, h.isFlow.map_zero] at hback
  obtain ⟨y, hy, hyp⟩ := hback
  exact absurd (hR.injOn (hR.squeezed_subset hη (openSqueezedHollow_subset hy)) hpU hyp ▸ hy) hp'

omit [T2Space W] [CompactSpace W] h in
/-- The circles lie on the boundary of every squeezed hollow ball. -/
theorem holeCircle_mem (i : Fin k) (t : ℝ) :
    holeCircle (c i) ε t ∈ squeezedHollow c ε η ∧
      holeCircle (c i) ε t ∉ openSqueezedHollow c ε η := by
  obtain ⟨hw, h0, h1⟩ := secondCoord_holeCircle (c i) ε t
  have hu : ‖ε • unitPoint t‖ = ε := by
    rw [norm_smul, norm_unitPoint, mul_one, Real.norm_of_nonneg hR.config.2.1.le]
  refine ⟨⟨?_, fun j => ?_⟩, fun hm => ?_⟩
  · have hle : ‖c i + ε • unitPoint t‖ ≤ 1 :=
      (norm_add_le _ _).trans (by rw [hu]; exact (hR.config.2.2.1 _ ⟨i, rfl⟩).le)
    rw [stretchSq, h0, h1, hw]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, zero_div,
      zero_add]
    exact pow_le_one₀ (norm_nonneg _) hle
  · rw [hw]
    rcases eq_or_ne i j with rfl | hij
    · rw [add_sub_cancel_left, hu]
    · have := hR.config.2.2.2 _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ (hR.injective.ne hij)
      have h2 := norm_sub_le_norm_add (c i - c j) (ε • unitPoint t)
      rw [hu, show c i - c j + ε • unitPoint t = c i + ε • unitPoint t - c j by ring] at h2
      linarith
  · have := hm.2 i
    rw [hw, add_sub_cancel_left, hu] at this
    exact lt_irrefl _ this

/-- The crossings of the level by the orbits through the circles are covered by finitely many
closed curves. -/
theorem exists_curves : ∃ A : Set W, IsClosed A ∧ CoveredByCurves (𝓡 4) A ∧ A ⊆ f ⁻¹' {a} ∧
    ∀ i t s, f (φ s (Φ (holeCircle (c i) ε t))) = a →
      φ s (Φ (holeCircle (c i) ε t)) ∈ A := by
  set γ : Fin k → ℝ → W := fun i t =>
    φ (levelTime f φ a (Φ (holeCircle (c i) ε t))) (Φ (holeCircle (c i) ε t))
  have hreach : ∀ i t, Φ (holeCircle (c i) ε t) ∈ levelReach f φ a := fun i t =>
    hR.mem_levelReach h (η := 1) ⟨one_pos, le_rfl⟩ (hR.holeCircle_mem i t).1
      (hR.holeCircle_mem i t).2
  have hne : ∀ p, IsCriticalPoint (𝓡 4) f p → f p ≠ a := fun p hp => h.ne_low hp
  have hγ : ∀ i, ContMDiff 𝓘(ℝ) (𝓡 4) ∞ (γ i) := by
    intro i t
    have hΦ : ContMDiffAt 𝓘(ℝ) (𝓡 4) ∞ (fun s => Φ (holeCircle (c i) ε s)) t :=
      (hR.localDiffeo _ (hR.hollow_subset (hR.holeCircle_mem (η := 1) i t).1)).contMDiffAt.comp t
        (contDiff_holeCircle (c i) ε).contMDiff.contMDiffAt
    have hL : ContMDiffAt (𝓡 4) 𝓘(ℝ) ∞ (levelTime f φ a) (Φ (holeCircle (c i) ε t)) :=
      (h.isGradientLike.contMDiffOn_levelTime h.isFlow h.isMorse.1 hne).contMDiffAt
        ((h.isGradientLike.isOpen_levelReach h.isFlow h.isMorse.1 hne).mem_nhds (hreach i t))
    have hT : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞
        (fun s => levelTime f φ a (Φ (holeCircle (c i) ε s))) t :=
      hL.comp (f := fun s => Φ (holeCircle (c i) ε s)) t hΦ
    exact h.isFlow.contMDiff.contMDiffAt.comp t (hT.prodMk hΦ)
  refine ⟨⋃ i, range (γ i), isClosed_iUnion_of_finite fun i => ?_,
    .iUnion fun i => coveredByCurves_range (hγ i), iUnion_subset fun i => ?_, fun i t s hs => ?_⟩
  · refine (Periodic.compact_of_continuous (c := 1) (fun t => ?_) one_ne_zero
      (hγ i).continuous).isClosed
    simp only [γ, holeCircle, unitPoint_add_one]
  · rintro _ ⟨t, rfl⟩
    exact apply_levelTime (hreach i t)
  · refine mem_iUnion.2 ⟨i, t, ?_⟩
    show φ (levelTime f φ a _) _ = _
    rw [h.isGradientLike.levelTime_eq h.isFlow h.isMorse.1 hne hs]

/-- If the sides of boxes are carried to the level off a set containing the crossings of the
circles, the orbits through the sides meet a sufficiently squeezed hollow ball off the holes. -/
theorem exists_squeeze {m : ℕ} {B : Fin m → ℂ × ℂ → W} (hB : IsBoxSystem f X φ a B) {A : Set W}
    (hA : ∀ i t s, f (φ s (Φ (holeCircle (c i) ε t))) = a →
      φ s (Φ (holeCircle (c i) ε t)) ∈ A)
    (hoff : ∀ j u w t, ‖u‖ = 1 → ‖w‖ ≤ 1 → f (φ t (B j (u, w))) = a → φ t (B j (u, w)) ∉ A) :
    ∃ η ∈ Ioc (0 : ℝ) 1, ∀ j u w t, ‖u‖ = 1 → ‖w‖ ≤ 1 → ∀ p ∈ squeezedHollow c ε η,
      Φ p = φ t (B j (u, w)) → ∀ i, ε < ‖secondCoord p - c i‖ := by
  have hne : ∀ p, IsCriticalPoint (𝓡 4) f p → f p ≠ a := fun p hp => h.ne_low hp
  set T := levelTime f φ a
  have hT : ContinuousOn (fun x => φ (T x) x) (levelReach f φ a) :=
    h.isFlow.continuous.comp_continuousOn
      ((h.isGradientLike.contMDiffOn_levelTime h.isFlow h.isMorse.1 hne).continuousOn.prodMk
        continuousOn_id)
  set S : Set (ℂ × ℂ) := sphere 0 1 ×ˢ closedBall 0 1
  have hS : ∀ {u w : ℂ}, ‖u‖ = 1 → ‖w‖ ≤ 1 → ((u, w) : ℂ × ℂ) ∈ S := fun hu hw =>
    ⟨mem_sphere_zero_iff_norm.2 hu, mem_closedBall_zero_iff.2 hw⟩
  have hSd : S ⊆ boxDomain := fun q hq =>
    ⟨(mem_sphere_zero_iff_norm.1 hq.1).le.trans_lt one_lt_two,
      (mem_closedBall_zero_iff.1 hq.2).trans_lt one_lt_two⟩
  have hreachS : ∀ j, MapsTo (B j) S (levelReach f φ a) := fun j q hq =>
    hB.side j q.1 q.2 (mem_sphere_zero_iff_norm.1 hq.1)
      ((mem_closedBall_zero_iff.1 hq.2).trans one_le_two)
  set K := ⋃ j, (fun x => φ (T x) x) '' (B j '' S)
  have hK : IsCompact K := isCompact_iUnion fun j =>
    (((isCompact_sphere _ _).prod (isCompact_closedBall _ _)).image_of_continuousOn
      fun q hq => ((hB.box j).isLocalDiffeomorphAt q
        (hSd hq)).contMDiffAt.continuousAt.continuousWithinAt).image_of_continuousOn
      (hT.mono (image_subset_iff.2 (hreachS j)))
  set C := {p | p ∈ squeezedHollow c ε 1 ∧ ∃ i, ‖secondCoord p - c i‖ = ε}
  have hCsub : ∀ p ∈ C, p ∈ squeezedHollow c ε 1 ∧ p ∉ openSqueezedHollow c ε 1 := fun p hp =>
    ⟨hp.1, fun ho => hp.2.elim fun i hi => (ho.2 i).ne' hi⟩
  have hC : IsCompact C := by
    refine (isCompact_squeezedHollow (c := c) (ε := ε) one_pos le_rfl).of_isClosed_subset ?_
      fun p hp => hp.1
    have : C = squeezedHollow c ε 1 ∩ ⋃ i, {p | ‖secondCoord p - c i‖ = ε} := by
      ext p
      simp [C]
    rw [this]
    exact (isCompact_squeezedHollow one_pos le_rfl).isClosed.inter (isClosed_iUnion_of_finite
      fun i => isClosed_eq (continuous_secondCoord.sub continuous_const).norm continuous_const)
  set Bad := C ∩ (fun p => φ (T (Φ p)) (Φ p)) ⁻¹' K
  have hBad : IsCompact Bad := hC.of_isClosed_subset (ContinuousOn.preimage_isClosed_of_isClosed
    (hT.comp (hR.continuousOn.mono fun p hp => hR.hollow_subset (hCsub p hp).1) fun p hp =>
      hR.mem_levelReach h ⟨one_pos, le_rfl⟩ (hCsub p hp).1 (hCsub p hp).2)
    hC.isClosed hK.isClosed) inter_subset_left
  have hpos : ∀ p ∈ Bad, 0 < p 0 ^ 2 + p 1 ^ 2 := by
    rintro p ⟨⟨hp, i, hi⟩, hpK⟩
    refine lt_of_le_of_ne (by positivity) fun he => ?_
    have h0 : p 0 = 0 := by nlinarith [sq_nonneg (p 1), sq_nonneg (p 0)]
    have h1 : p 1 = 0 := by nlinarith [sq_nonneg (p 1), sq_nonneg (p 0)]
    set z := ε⁻¹ • (secondCoord p - c i)
    have hz : ‖z‖ = 1 := by
      rw [norm_smul, hi, norm_inv, Real.norm_of_nonneg hR.config.2.1.le,
        inv_mul_cancel₀ hR.config.2.1.ne']
    obtain ⟨t, ht⟩ : ∃ t, unitPoint t = z := ⟨z.arg / (2 * Real.pi), by
      simpa [hz] using norm_mul_unitPoint_arg z⟩
    have hw : c i + ε • unitPoint t = secondCoord p := by
      rw [ht, smul_inv_smul₀ hR.config.2.1.ne', add_sub_cancel]
    have hpe : p = holeCircle (c i) ε t := by
      rw [holeCircle, hw]
      ext l
      fin_cases l <;> simp [h0, h1, secondCoord]
    obtain ⟨j, hj⟩ := mem_iUnion.1 hpK
    obtain ⟨_, ⟨q, hq, rfl⟩, hqe⟩ := hj
    refine hoff j q.1 q.2 (T (B j q)) (mem_sphere_zero_iff_norm.1 hq.1)
      (mem_closedBall_zero_iff.1 hq.2) (apply_levelTime (hreachS j hq)) ?_
    show φ (T (B j q)) (B j q) ∈ A
    rw [show φ (T (B j q)) (B j q) = φ (T (Φ p)) (Φ p) from hqe, hpe]
    exact hA i t _ (apply_levelTime (hpe ▸ hR.mem_levelReach h ⟨one_pos, le_rfl⟩
      (hCsub p ⟨hp, i, hi⟩).1 (hCsub p ⟨hp, i, hi⟩).2))
  obtain ⟨δ, hδ, hmin⟩ : ∃ δ > 0, ∀ p ∈ Bad, δ ≤ p 0 ^ 2 + p 1 ^ 2 := by
    rcases Bad.eq_empty_or_nonempty with he | hne'
    · exact ⟨1, one_pos, by simp [he]⟩
    obtain ⟨p₀, hp₀, hmin⟩ := hBad.exists_isMinOn hne'
      (f := fun p : E4 => p 0 ^ 2 + p 1 ^ 2) (by fun_prop : Continuous _).continuousOn
    exact ⟨_, hpos p₀ hp₀, fun p hp => hmin hp⟩
  have hη : min 1 (Real.sqrt δ / 2) ∈ Ioc (0 : ℝ) 1 :=
    ⟨lt_min one_pos (by positivity), min_le_left _ _⟩
  refine ⟨_, hη, fun j u w t hu hw p hp he i => (hp.2 i).lt_of_ne fun hi => ?_⟩
  set η := min 1 (Real.sqrt δ / 2)
  have hp1 : p ∈ C := ⟨squeezedHollow_mono hη.1 hη.2 hp, i, hi.symm⟩
  have hmem : p ∈ Bad := by
    refine ⟨hp1, mem_iUnion.2 ⟨j, _, ⟨(u, w), hS hu hw, rfl⟩, ?_⟩⟩
    show φ (T (B j (u, w))) (B j (u, w)) = φ (T (Φ p)) (Φ p)
    rw [he, show T (φ t (B j (u, w))) = T (B j (u, w)) - t from
      h.isGradientLike.levelTime_flow h.isFlow h.isMorse.1 hne (hreachS j (hS hu hw)) t,
      ← h.isFlow.map_add, sub_add_cancel]
  have hlow : (p 0 ^ 2 + p 1 ^ 2) / η ^ 2 ≤ 1 :=
    (le_add_of_nonneg_right (sq_nonneg _)).trans hp.1
  rw [div_le_one (pow_pos hη.1 2)] at hlow
  have h4 : η ^ 2 ≤ δ / 4 := by
    refine (pow_le_pow_left₀ hη.1.le (min_le_right _ _) 2).trans_eq ?_
    rw [div_pow, Real.sq_sqrt hδ.le]
    norm_num
  linarith [hmin p hmem]

end IsLowRegion

end Kirby

end

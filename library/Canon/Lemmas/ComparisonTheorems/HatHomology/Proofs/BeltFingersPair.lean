/-
A round pair whose upper circle has grown two fingers.
-/
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.BeltFingersRing
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.BeltFingersSides

/-!
# A round pair with two fingers

Let the upper circle of a round pair grow a finger in each of its two places.  At the common points
of the two circles nothing changes, so there the region of the new basepoint still lies opposite
that of the old one.

## Main definitions

* `ComparisonTheorems.HatHomology.IsFingered`: the upper circle has two fingers.

## Main results

* `ComparisonTheorems.HatHomology.IsFingered.quarters`: the common points of the two circles.
-/

open Set Metric Topology Filter Manifold3 HeegaardFloer
open scoped Manifold ContDiff Real

noncomputable section

namespace ComparisonTheorems.HatHomology

open FloerAnalysis FloerAnalysis.BP

/-- Near a common point of the two circles there are points of all four kinds. -/
theorem frequently_near_crossing {v : ℂ} (hre : v.re = 0) (him : v.im ^ 2 = 3 / 4) (j : ZMod 4) :
    ∃ᶠ z in 𝓝 v, 0 < (-1 : ℝ) ^ ((j.val + 1) / 2) * (1 - ‖z - 1 / 2‖) ∧
      0 < (-1 : ℝ) ^ (j.val / 2) * (‖z + 1 / 2‖ - 1) := by
  have eN : ∀ v : ℂ, ‖v + 1 / 2‖ ^ 2 = (v.re + 1 / 2) ^ 2 + v.im ^ 2 ∧
      ‖v - 1 / 2‖ ^ 2 = (v.re - 1 / 2) ^ 2 + v.im ^ 2 := fun v => by
    constructor <;> rw [Complex.sq_norm, Complex.normSq_apply] <;> norm_num <;> ring
  have key : ∀ α β : ℝ, (∀ δ ∈ Ioo (0 : ℝ) (1 / 2),
      0 < (-1 : ℝ) ^ ((j.val + 1) / 2) * (1 - ‖(⟨α * δ, v.im * (1 + β * δ)⟩ : ℂ) - 1 / 2‖) ∧
      0 < (-1 : ℝ) ^ (j.val / 2) * (‖(⟨α * δ, v.im * (1 + β * δ)⟩ : ℂ) + 1 / 2‖ - 1)) →
      ∃ᶠ z in 𝓝 v, 0 < (-1 : ℝ) ^ ((j.val + 1) / 2) * (1 - ‖z - 1 / 2‖) ∧
        0 < (-1 : ℝ) ^ (j.val / 2) * (‖z + 1 / 2‖ - 1) := by
    intro α β h
    have hW : Tendsto (fun δ : ℝ => (⟨α * δ, v.im * (1 + β * δ)⟩ : ℂ)) (𝓝[>] 0) (𝓝 v) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds ((Complex.equivRealProdCLM.symm.continuous.comp
        (by fun_prop : Continuous fun δ : ℝ => (α * δ, v.im * (1 + β * δ)))).tendsto' 0 v ?_)
      exact Complex.ext (by simp [hre]) (by simp)
    refine hW.frequently (Eventually.frequently ?_)
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with δ hδ using h δ hδ
  have hn : ∀ α β δ : ℝ,
      ‖(⟨α * δ, v.im * (1 + β * δ)⟩ : ℂ) + 1 / 2‖ ^ 2 - 1 =
          α * δ + (α * δ) ^ 2 + 3 / 4 * (2 * β * δ + (β * δ) ^ 2) ∧
        ‖(⟨α * δ, v.im * (1 + β * δ)⟩ : ℂ) - 1 / 2‖ ^ 2 - 1 =
          -(α * δ) + (α * δ) ^ 2 + 3 / 4 * (2 * β * δ + (β * δ) ^ 2) := fun α β δ => by
    obtain ⟨q1, q2⟩ := eN ⟨α * δ, v.im * (1 + β * δ)⟩
    rw [q1, q2, mul_pow, him]
    constructor <;> ring
  have hh : ∀ w : ℂ, (‖w‖ ^ 2 - 1 < 0 → 0 < 1 - ‖w‖ ∧ 0 < -1 * (‖w‖ - 1)) ∧
      (0 < ‖w‖ ^ 2 - 1 → 0 < -1 * (1 - ‖w‖) ∧ 0 < ‖w‖ - 1) := fun w =>
    ⟨fun e => ⟨by nlinarith [norm_nonneg w], by nlinarith [norm_nonneg w]⟩,
      fun e => ⟨by nlinarith [norm_nonneg w], by nlinarith [norm_nonneg w]⟩⟩
  rcases quarter_cases j with rfl | rfl | rfl | rfl
  · refine key 1 0 fun δ hδ => ?_
    obtain ⟨k1, k2⟩ := hn 1 0 δ
    simp only [ZMod.val_zero, Nat.reduceAdd, Nat.reduceDiv, pow_zero, one_mul] at k1 k2 ⊢
    refine ⟨((hh _).1 ?_).1, ((hh _).2 ?_).2⟩ <;> nlinarith [hδ.1, hδ.2]
  · refine key 0 1 fun δ hδ => ?_
    obtain ⟨k1, k2⟩ := hn 0 1 δ
    simp only [show (1 : ZMod 4).val = 1 from rfl, Nat.reduceAdd, Nat.reduceDiv, pow_one,
      pow_zero, one_mul] at k1 k2 ⊢
    refine ⟨((hh _).2 ?_).1, ((hh _).2 ?_).2⟩ <;> nlinarith [hδ.1, hδ.2]
  · refine key (-1) 0 fun δ hδ => ?_
    obtain ⟨k1, k2⟩ := hn (-1) 0 δ
    simp only [show (2 : ZMod 4).val = 2 from rfl, Nat.reduceAdd, Nat.reduceDiv, pow_one]
    refine ⟨((hh _).2 ?_).1, ((hh _).1 ?_).2⟩ <;> nlinarith [hδ.1, hδ.2]
  · refine key 0 (-1) fun δ hδ => ?_
    obtain ⟨k1, k2⟩ := hn 0 (-1) δ
    simp only [show (3 : ZMod 4).val = 3 from rfl, Nat.reduceAdd, Nat.reduceDiv, pow_one,
      show (-1 : ℝ) ^ 2 = 1 by norm_num, one_mul] at k1 k2 ⊢
    refine ⟨((hh _).1 ?_).1, ((hh _).1 ?_).2⟩ <;> nlinarith [hδ.1, hδ.2]

/-- The pair `P'` is the round pair `P` with two *fingers* of the upper circle, by the map `e`,
which moves only points of the two places and keeps each of them. -/
structure IsFingered {D : PointedDiagram} (P P' : PairData D) (φ : ℂ → D.Surface)
    (M : Set D.Surface) (e : D.Surface ≃ₜ D.Surface) : Prop where
  a_eq : P'.a = P.a
  b_eq : P'.b = e ∘ P.b
  p_eq : P'.p = P.p
  fix : ∀ x ∉ leftPlace P φ M ∪ rightPlace P φ M, e x = x
  left : ∀ x ∈ leftPlace P φ M, e x ∈ leftPlace P φ M
  right : ∀ x ∈ rightPlace P φ M, e x ∈ rightPlace P φ M

variable {D : PointedDiagram} {Z : Set D.Surface} {P P' : PairData D} {φ : ℂ → D.Surface}
  {M : Set D.Surface} {e : D.Surface ≃ₜ D.Surface}

namespace IsRoundPair

/-- The points of the upper circle of a round pair. -/
theorem b_apply (h : IsRoundPair Z P φ) (u : Circle) : P.b u = φ (1 / 2 + u) ∧
    (1 / 2 + u : ℂ) ∈ sphere (1 / 2 : ℂ) 1 ∧ (1 / 2 + u : ℂ) ∈ ball (0 : ℂ) 2 \ {0} := by
  have hs : (1 / 2 + u : ℂ) ∈ sphere (1 / 2 : ℂ) 1 := by simp [Circle.norm_coe]
  exact ⟨by rw [h.b_eq]; rfl, hs, sphere_subset_ring (by simp) hs⟩

/-- The upper circle of a round pair meets the two places only near its leftmost and its rightmost
point. -/
theorem re_of_b_mem (h : IsRoundPair Z P φ) (u : Circle) :
    (P.b u ∈ leftPlace P φ M → (u : ℂ).re < -(7 / 8)) ∧
      (P.b u ∈ rightPlace P φ M → 7 / 8 < (u : ℂ).re) := by
  obtain ⟨hb, hs, h2⟩ := h.b_apply u
  have hre : (1 / 2 + u : ℂ).re = 1 / 2 + (u : ℂ).re := by
    rw [Complex.add_re, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.ofReal_re]
  obtain ⟨h3, h4⟩ := mem_parts_of_mem_sphere.2 hs
  rw [hre] at h3 h4
  rw [hb]
  exact ⟨fun hn => by linarith [h3 ((h.mem_parts_of_mem_places h2).1 hn)],
    fun hn => by linarith [h4 ((h.mem_parts_of_mem_places h2).2 hn)]⟩

/-- Off its leftmost and its rightmost part the upper circle misses the two places. -/
theorem b_notMem_places (h : IsRoundPair Z P φ) {u : Circle} (hu : |(u : ℂ).re| < 7 / 8) :
    P.b u ∉ leftPlace P φ M ∪ rightPlace P φ M := fun hn => hn.elim
  (fun hn => by linarith [(h.re_of_b_mem u).1 hn, (abs_lt.1 hu).1])
  fun hn => by linarith [(h.re_of_b_mem u).2 hn, (abs_lt.1 hu).2]

end IsRoundPair

namespace IsFingered

/-- Off the two places the upper circle has not changed. -/
theorem apply_eq_iff (hf : IsFingered P P' φ M e) {x : D.Surface}
    (hx : x ∉ leftPlace P φ M ∪ rightPlace P φ M) (u : Circle) : P'.b u = x ↔ P.b u = x := by
  rw [hf.b_eq, Function.comp_apply]
  refine ⟨fun h => ?_, fun h => by rw [h, hf.fix _ hx]⟩
  by_cases hu : P.b u ∈ leftPlace P φ M ∪ rightPlace P φ M
  · exact absurd (h ▸ hu.imp (hf.left _) (hf.right _)) hx
  · rwa [hf.fix _ hu] at h

/-- The points of the upper circle in the two places come from the fingers. -/
theorem re_of_b_mem (h : IsRoundPair Z P φ) (hf : IsFingered P P' φ M e) (u : Circle) :
    (P'.b u ∈ leftPlace P φ M → (u : ℂ).re < -(7 / 8)) ∧
      (P'.b u ∈ rightPlace P φ M → 7 / 8 < (u : ℂ).re) := by
  have hd := disjoint_left.1 (h.disjoint_places M)
  rw [hf.b_eq, Function.comp_apply]
  have h1 := h.re_of_b_mem (M := M) u
  by_cases hu : P.b u ∈ leftPlace P φ M ∪ rightPlace P φ M
  · rcases hu with hu | hu
    · exact ⟨fun _ => h1.1 hu, fun hn => absurd hn (hd (hf.left _ hu))⟩
    · exact ⟨fun hn => absurd (hf.right _ hu) (hd hn), fun _ => h1.2 hu⟩
  · rw [hf.fix _ hu]
    exact h1

/-- The circles of the pair with fingers in the part of the ring off the two places. -/
theorem mem_circles_iff (h : IsRoundPair Z P φ) (hf : IsFingered P P' φ M e) {v : ℂ}
    (hv : v ∈ ball (0 : ℂ) 2 \ {0}) (hl : φ v ∉ leftPlace P φ M ∪ rightPlace P φ M) :
    (φ v ∈ circleSet P'.addPair.lower ↔ v ∈ sphere (-(1 / 2) : ℂ) 1) ∧
      (φ v ∈ circleSet P'.addPair.upper ↔ v ∈ sphere (1 / 2 : ℂ) 1) := by
  obtain ⟨ha, hb, hL, hU, -⟩ := h.mem_iff hv
  rw [P'.circleSet_lower, P'.circleSet_upper, mem_union, mem_union, hf.a_eq, ha, ← hb,
    or_iff_left (show φ v ∉ circleSet D.lower from hL),
    or_iff_left (show φ v ∉ circleSet D.upper from hU)]
  exact ⟨Iff.rfl, exists_congr fun u => hf.apply_eq_iff hl u⟩

/-- **The regions of the two basepoints** of the ring hold the tip and the half moon without the
boxes. -/
theorem image_tipCore_subset (h : IsRoundPair Z P φ) (hf : IsFingered P P' φ M e) :
    φ '' tipCore ⊆ connectedComponentIn
        (circleSet P'.addPair.lower ∪ circleSet P'.addPair.upper)ᶜ (φ 1) ∧
      φ '' (Neg.neg ⁻¹' tipCore) ⊆ connectedComponentIn
        (circleSet P'.addPair.lower ∪ circleSet P'.addPair.upper)ᶜ (φ (-1)) := by
  have h1 : (1 : ℂ) ∈ tipCore := mem_tipCore_iff.2 (by norm_num)
  have key : ∀ T : Set ℂ, IsPreconnected T → (∀ v ∈ T, v ∈ tipCore ∨ -v ∈ tipCore) → ∀ u ∈ T,
      φ '' T ⊆ connectedComponentIn
        (circleSet P'.addPair.lower ∪ circleSet P'.addPair.upper)ᶜ (φ u) := by
    intro T hT hTc u hu
    have hb : ∀ v ∈ T, v ∈ ball (0 : ℂ) 2 \ {0} ∧ v ∉ sphere (-(1 / 2) : ℂ) 1 ∧
        v ∉ sphere (1 / 2 : ℂ) 1 := fun v hv => by
      rw [mem_discs_iff.1.2.2, mem_discs_iff.2.2.2]
      have hv' := hTc v hv
      simp only [mem_tipCore_iff, Complex.neg_re, Complex.neg_im] at hv'
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · rw [mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg v) zero_le_two, Complex.sq_norm,
          Complex.normSq_apply]
        rcases hv' with ⟨⟨h1, h2⟩, -⟩ | ⟨⟨h1, h2⟩, -⟩ <;>
          nlinarith [sq_nonneg v.im, sq_nonneg (v.re - 1), sq_nonneg (v.re + 1)]
      · rintro rfl
        rcases hv' with ⟨⟨h1, h2⟩, -⟩ | ⟨⟨h1, h2⟩, -⟩ <;> norm_num at h2
      · rcases hv' with ⟨⟨h1, h2⟩, -⟩ | ⟨⟨h1, h2⟩, -⟩ <;> intro h3 <;> nlinarith
      · rcases hv' with ⟨⟨h1, h2⟩, -⟩ | ⟨⟨h1, h2⟩, -⟩ <;> intro h3 <;> nlinarith
    refine (hT.image φ (h.isRing.continuousOn.mono fun v hv =>
      ⟨ball_subset_closedBall (hb v hv).1.1, (hb v hv).1.2⟩)).subset_connectedComponentIn
      (mem_image_of_mem φ hu) ?_
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨hv2, hva, hvb⟩ := hb v hv
    obtain ⟨hp1, hp2⟩ := notMem_parts_of_tipCore (hTc v hv)
    obtain ⟨h3, h4⟩ := h.mem_parts_of_mem_places (M := M) hv2
    obtain ⟨h5, h6⟩ := mem_circles_iff h hf hv2 fun hn => hn.elim (fun hn => hp1 (h3 hn))
      fun hn => hp2 (h4 hn)
    exact fun hn => hn.elim (fun hn => hva (h5.1 hn)) fun hn => hvb (h6.1 hn)
  exact ⟨key _ isPreconnected_tipCore (fun v hv => Or.inl hv) 1 h1,
    key _ ((Homeomorph.neg ℂ).isPreconnected_preimage.2 isPreconnected_tipCore)
      (fun v hv => Or.inr hv) (-1) (show -(-1 : ℂ) ∈ tipCore by rwa [neg_neg])⟩

/-- The common points of the two circles in the ring. -/
theorem apply_eq_of_mem (hf : IsFingered P P' φ M e) (h : IsRoundPair Z P φ) {u : Circle}
    (hu : P'.b u ∈ range P'.a) : P'.b u = φ (1 / 2 + u) ∧ P.b u = φ (1 / 2 + u) ∧
      (1 / 2 + u : ℂ).re = 0 ∧ (1 / 2 + u : ℂ).im ^ 2 = 3 / 4 := by
  obtain ⟨θ, hθ⟩ := hu
  obtain ⟨v, hva, hv⟩ : ∃ v ∈ sphere (-(1 / 2) : ℂ) 1, φ v = P'.b u :=
    ⟨-(1 / 2) + θ, by simp [Circle.norm_coe], by rw [← hθ, hf.a_eq, h.a_eq]; rfl⟩
  have hv2 : v ∈ ball (0 : ℂ) 2 \ {0} := sphere_subset_ring (by simp) hva
  have hu' : P.b u = φ v := (hf.apply_eq_iff (h.notMem_places_of_mem_sphere hva) u).1 hv.symm
  obtain ⟨h1, h2, h3⟩ := h.b_apply u
  obtain rfl : (1 / 2 + u : ℂ) = v := h.isRing.injOn ⟨ball_subset_closedBall h3.1, h3.2⟩
    ⟨ball_subset_closedBall hv2.1, hv2.2⟩ (h1.symm.trans hu')
  have h4 := mem_discs_iff.1.2.2.1 h2
  have h5 := mem_discs_iff.2.2.2.1 hva
  have h6 : (1 / 2 + u : ℂ).re = 0 := by nlinarith
  exact ⟨hv.symm, hu', h6, by rw [h6] at h4; linarith⟩

/-- **The common points of the two circles.**  The region of the new basepoint lies opposite that of
the old basepoint of the ring. -/
theorem quarters (h : IsRoundPair Z P φ) (hf : IsFingered P P' φ M e) {x : D.Surface}
    (hx : x ∈ range P'.a ∩ range P'.b) : ∃ c,
    IsCrossingChart univ (circleSet P'.addPair.lower) (circleSet P'.addPair.upper) x c ∧
      cornerSet c 0 ⊆ connectedComponentIn
        (circleSet P'.addPair.lower ∪ circleSet P'.addPair.upper)ᶜ (φ 1) ∧
      cornerSet c 2 ⊆ connectedComponentIn
        (circleSet P'.addPair.lower ∪ circleSet P'.addPair.upper)ᶜ (φ (-1)) := by
  -- the common point in the ring
  obtain ⟨hxa, u₀, rfl⟩ := hx
  obtain ⟨hu₀, hu₀', hre, him⟩ := hf.apply_eq_of_mem h hxa
  set v : ℂ := 1 / 2 + u₀ with hv
  rw [hu₀] at hxa ⊢
  -- a small disc about it without the fingers
  have hring : closedBall v (1 / 5) ⊆ ball (0 : ℂ) 2 \ {0} := by
    intro w hw
    have hw' := mem_closedBall_iff_norm.1 hw
    have hn : ‖v‖ ^ 2 = 3 / 4 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hre, ← him]; ring
    have hn1 : ‖v‖ < 1 := by nlinarith [norm_nonneg v]
    have hn2 : 1 / 2 < ‖v‖ := by nlinarith [norm_nonneg v]
    have h1 : ‖w‖ ≤ ‖w - v‖ + ‖v‖ := by simpa using norm_add_le (w - v) v
    have h2 : ‖v‖ ≤ ‖w‖ + ‖w - v‖ := by simpa using norm_sub_le w (w - v)
    refine ⟨mem_ball_zero_iff.2 (by linarith), fun h0 => ?_⟩
    rw [mem_singleton_iff.1 h0, norm_zero] at h2
    rw [mem_singleton_iff.1 h0] at hw'
    linarith
  have hsub : closedBall v (1 / 5) ⊆ closedBall (0 : ℂ) 2 \ {0} :=
    hring.trans (sdiff_subset_sdiff_left ball_subset_closedBall)
  have hc5 := h.isRing.continuousOn.mono hsub
  have hi5 := h.isRing.injOn.mono hsub
  have hb5 : ball v (1 / 5) ⊆ closedBall v (1 / 5) := ball_subset_closedBall
  have hφv : ContinuousAt φ v := hc5.continuousAt (closedBall_mem_nhds v (by norm_num))
  set K : Set D.Surface := P'.b '' {u | 7 / 8 ≤ |(u : ℂ).re|} with hK
  have hKu : IsClosed {u : Circle | 7 / 8 ≤ |(u : ℂ).re|} :=
    isClosed_le continuous_const (Complex.continuous_re.comp continuous_subtype_val).abs
  have hKc : IsClosed K :=
    (hKu.isCompact.image P'.b_isSmoothEmbedding.contMDiff.continuous).isClosed
  have hb_re : ∀ (u : Circle) (w : ℂ), w ∈ closedBall v (1 / 5) → P.b u = φ w →
      w = 1 / 2 + u ∧ |(u : ℂ).re| < 7 / 8 := by
    intro u w hw huw
    obtain ⟨h1, -, h2⟩ := h.b_apply u
    have he : (1 / 2 + u : ℂ) = w := h.isRing.injOn
      ⟨ball_subset_closedBall h2.1, h2.2⟩ (hsub hw) (h1.symm.trans huw)
    have h3 := (Complex.abs_re_le_norm (w - v)).trans (mem_closedBall_iff_norm.1 hw)
    have h4 : (w - v).re = 1 / 2 + (u : ℂ).re := by
      rw [← he, Complex.sub_re, hre, sub_zero, Complex.add_re,
        show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.ofReal_re]
    rw [h4] at h3
    exact ⟨he.symm, abs_lt.2 ⟨by linarith [(abs_le.1 h3).1], by linarith [(abs_le.1 h3).2]⟩⟩
  set U : Set D.Surface := φ '' ball v (1 / 5) \ K with hU
  have hvK : φ v ∉ K := by
    rintro ⟨u, hu, hue⟩
    obtain rfl : u = u₀ := P'.b_isSmoothEmbedding.isEmbedding.injective (hue.trans hu₀.symm)
    exact (hb_re u v (mem_closedBall_self (by norm_num)) hu₀').2.not_ge hu
  have hUn : U ∈ 𝓝 (φ v) := inter_mem ((h.isRing.isOpen_image isOpen_ball (hb5.trans hsub)).mem_nhds
    ⟨v, mem_ball_self (by norm_num), rfl⟩) (hKc.isOpen_compl.mem_nhds hvK)
  set g := Function.invFunOn φ (closedBall v (1 / 5))
  have hg : ContinuousOn g U := (Jordan.continuousOn_invFunOn (isCompact_closedBall _ _) hc5
    hi5).mono (sdiff_subset.trans (image_mono hb5))
  have hgl : ∀ w ∈ closedBall v (1 / 5), g (φ w) = w := fun w hw => hi5.leftInvOn_invFunOn hw
  have hla : ∀ x ∈ U, x ∈ circleSet P'.addPair.lower ↔ ‖g x + 1 / 2‖ - 1 = 0 := by
    rintro _ ⟨⟨w, hw, rfl⟩, -⟩
    obtain ⟨h1, -, h2, -⟩ := h.mem_iff (hring (hb5 hw))
    rw [P'.circleSet_lower, mem_union, or_iff_left (show φ w ∉ circleSet D.lower from h2), hf.a_eq,
      h1, hgl w (hb5 hw), mem_sphere_iff_norm, sub_neg_eq_add, sub_eq_zero]
  have hlb : ∀ x ∈ U, x ∈ circleSet P'.addPair.upper ↔ 1 - ‖g x - 1 / 2‖ = 0 := by
    rintro _ ⟨⟨w, hw, rfl⟩, hwK⟩
    obtain ⟨-, h1, -, h2, -⟩ := h.mem_iff (hring (hb5 hw))
    rw [P'.circleSet_upper, mem_union, or_iff_left (show φ w ∉ circleSet D.upper from h2),
      hgl w (hb5 hw), sub_eq_zero, eq_comm (a := (1 : ℝ)), ← mem_sphere_iff_norm, ← h1]
    constructor
    · rintro ⟨u, hu⟩
      have hu' : |(u : ℂ).re| < 7 / 8 := not_le.1 fun hn => hwK ⟨u, hn, hu⟩
      exact ⟨u, by rw [← hu, hf.b_eq, Function.comp_apply, hf.fix _ (h.b_notMem_places hu')]⟩
    · rintro ⟨u, hu⟩
      have hu' := (hb_re u w (hb5 hw) hu).2
      exact ⟨u, by rw [hf.b_eq, Function.comp_apply, hf.fix _ (h.b_notMem_places hu'), hu]⟩
  obtain ⟨c, hc, hcs⟩ := exists_chart_of_signs P'.addPair (p := φ v) (U := U)
    (sa := fun x => ‖g x + 1 / 2‖ - 1) (sb := fun x => 1 - ‖g x - 1 / 2‖)
    ⟨by rw [P'.circleSet_lower]; exact Or.inl hxa,
      by rw [P'.circleSet_upper]; exact Or.inl ⟨u₀, hu₀⟩⟩
    hUn (by fun_prop) (by fun_prop) hla hlb fun j => by
      refine hφv.tendsto.frequently (((frequently_near_crossing hre him j).and_eventually
        (closedBall_mem_nhds v (by norm_num : (0 : ℝ) < 1 / 5))).mono fun z hz => ?_)
      rw [hgl z hz.2]
      exact hz.1
  have him' : ∀ w ∈ ball v (1 / 5), 1 / 8 < |w.im| := by
    intro w hw
    have h1 := (Complex.abs_im_le_norm (w - v)).trans_lt (mem_ball_iff_norm.1 hw)
    rw [Complex.sub_im] at h1
    have h2 : 4 / 5 < |v.im| := by
      rw [← sq_abs] at him
      nlinarith [abs_nonneg v.im]
    have h3 := abs_sub_abs_le_abs_sub v.im w.im
    rw [abs_sub_comm] at h3
    linarith
  obtain ⟨ht1, ht2⟩ := hf.image_tipCore_subset h
  refine ⟨c, hc, fun x hx => ht1 ?_, fun x hx => ht2 ?_⟩
  · obtain ⟨⟨⟨w, hw, rfl⟩, -⟩, hb, ha⟩ := hcs 0 hx
    simp only [ZMod.val_zero, Nat.reduceAdd, Nat.reduceDiv, pow_zero, one_mul, hgl w (hb5 hw)]
      at ha hb
    refine mem_image_of_mem φ ⟨⟨?_, ?_⟩, fun hn => absurd hn (him' w hw).not_ge⟩
    · rw [mem_ball_iff_norm]; linarith
    · rw [mem_closedBall_iff_norm, sub_neg_eq_add]; linarith
  · obtain ⟨⟨⟨w, hw, rfl⟩, -⟩, hb, ha⟩ := hcs 2 hx
    simp only [show (2 : ZMod 4).val = 2 from rfl, Nat.reduceAdd, Nat.reduceDiv, pow_one,
      hgl w (hb5 hw)] at ha hb
    refine mem_image_of_mem φ ⟨⟨?_, ?_⟩, fun hn => absurd hn (by
      rw [Complex.neg_im, abs_neg]; exact (him' w hw).not_ge)⟩
    · rw [mem_ball_iff_norm, show -w - 1 / 2 = -(w + 1 / 2) by ring, norm_neg]; linarith
    · rw [mem_closedBall_iff_norm, show -w - -(1 / 2) = -(w - 1 / 2) by ring, norm_neg]; linarith

end IsFingered

end ComparisonTheorems.HatHomology

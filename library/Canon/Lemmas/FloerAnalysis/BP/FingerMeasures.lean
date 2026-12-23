/-
The point and Euler measures of the three pieces of a finger disc.
-/
import Canon.Lemmas.FloerAnalysis.BP.FingerQuarters
import Canon.Lemmas.FloerAnalysis.NICE.CellsNiceDomain
import Canon.Lemmas.FloerAnalysis.NICE.ModelEmbedded
import Canon.Lemmas.FurtherNotions.BoundaryCrossing

/-!
# Measures of the pieces of a finger disc

At a common point of the new circles each piece has one of the four quarters.  At the other
crossings the half moon and the lens have measure zero and the tip zero or one half, the latter
where the new upper circle crosses old lower ones.  So a piece that is a region has Euler measure
one half.

## Main results

* `FloerAnalysis.BP.IsFingerDisc.pointMeasureAt_common`,
  `FloerAnalysis.BP.IsFingerDisc.pointMeasureAt_other`: the point measures.
* `FloerAnalysis.BP.eulerMeasure_bigonRegion`: the Euler measure of a bigon region.
* `FloerAnalysis.BP.IsFingerDisc.eulerMeasure_piece`: that of two of the pieces.
-/

open Set Metric Filter Topology Manifold3 HeegaardFloer

noncomputable section

namespace FloerAnalysis.BP

/-- An injective continuous map of a compact set is a homeomorphism of each part onto its
image. -/
theorem nonempty_homeomorph_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] [Nonempty X] {K s : Set X} (hK : IsCompact K) {e : X → Y}
    (he : ContinuousOn e K) (hi : InjOn e K) (hs : s ⊆ K) : Nonempty (↥(e '' s) ≃ₜ ↥s) := by
  have hg := Jordan.continuousOn_invFunOn hK he hi
  exact ⟨{
    toFun := fun y => ⟨Function.invFunOn e K y, by
      obtain ⟨_, x, hx, rfl⟩ := y
      rw [hi.leftInvOn_invFunOn (hs hx)]
      exact hx⟩
    invFun := fun x => ⟨e x, mem_image_of_mem e x.2⟩
    left_inv := fun ⟨y, x, hx, hy⟩ => Subtype.ext (by
      subst hy
      simp only [hi.leftInvOn_invFunOn (hs hx)])
    right_inv := fun ⟨x, hx⟩ => Subtype.ext (hi.leftInvOn_invFunOn (hs hx))
    continuous_toFun := continuous_induced_rng.2
      ((hg.mono (image_mono hs)).comp_continuous continuous_subtype_val fun y => y.2)
    continuous_invFun := continuous_induced_rng.2
      ((he.mono hs).comp_continuous continuous_subtype_val fun x => x.2) }⟩

variable (D : PointedDiagram)

/-- A function that vanishes near a crossing has point measure zero there. -/
theorem pointMeasureAt_eq_zero {f : D.Surface → ℤ}
    (hf : ∀ x ∉ circleSet D.lower ∪ circleSet D.upper, ∀ᶠ y in 𝓝 x, f y = f x) {p : D.Surface}
    (hp : p ∈ circleSet D.lower ∩ circleSet D.upper) (h0 : ∀ᶠ y in 𝓝 p, f y = 0) :
    pointMeasureAt (range ∘ D.lower) (range ∘ D.upper) f p = 0 := by
  obtain ⟨e, ht, hps, he0, hsub, hax⟩ := exists_crossing_chart D hp h0
  rw [pointMeasureAt_eq_of_chart (a := range ∘ D.lower) (b := range ∘ D.upper) (eq_on_regions hf)
    (CornerChart.isCrossingChart_onUniv ht hps he0 hax)]
  have hval : ∀ i, f (quadrantPoint (CornerChart.onUniv e) i) = 0 := fun i =>
    hsub (e.map_target (ht ▸ sector_subset_ball i (CornerChart.middle_mem_sector i)))
  simp only [hval, Int.cast_zero, Finset.sum_const_zero, zero_div]

/-- Across an upper circle a function that depends only on the side has the mean of its two
values as point measure. -/
theorem pointMeasureAt_side {f : D.Surface → ℤ}
    (hf : ∀ x ∉ circleSet D.lower ∪ circleSet D.upper, ∀ᶠ y in 𝓝 x, f y = f x) {p : D.Surface}
    (hp : p ∈ circleSet D.lower ∩ circleSet D.upper) {U : Set D.Surface} (hU : U ∈ 𝓝 p)
    {s : D.Surface → ℝ} (hs : ContinuousOn s U) (hzero : ∀ x ∈ U, x ∈ circleSet D.upper ↔ s x = 0)
    (hpos : ∃ᶠ x in 𝓝 p, 0 < s x) (hneg : ∃ᶠ x in 𝓝 p, s x < 0) {vp vm : ℤ}
    (hfp : ∀ x ∈ U, 0 < s x → f x = vp) (hfm : ∀ x ∈ U, s x < 0 → f x = vm) :
    pointMeasureAt (range ∘ D.lower) (range ∘ D.upper) f p = ((vp : ℚ) + vm) / 2 := by
  obtain ⟨e, ht, hps, he0, hsub, hax⟩ := exists_crossing_chart D hp hU
  rw [pointMeasureAt_eq_of_chart (a := range ∘ D.lower) (b := range ∘ D.upper) (eq_on_regions hf)
    (CornerChart.isCrossingChart_onUniv ht hps he0 hax)]
  have hsymm : MapsTo e.symm (ball 0 1) U := fun z hz => hsub (e.map_target (ht ▸ hz))
  have hz : ∀ z ∈ ball (0 : ℂ) 1, (s ∘ e.symm) z = 0 ↔ Complex.reCLM z = 0 := fun z hz => by
    have hzt : z ∈ e.target := ht ▸ hz
    have h := (hax _ (e.map_target hzt)).2
    rw [e.right_inv hzt] at h
    exact (hzero _ (hsymm hz)).symm.trans h
  have hsample : ∀ {P : ℝ → Prop}, (∃ᶠ x in 𝓝 p, P (s x)) →
      ∃ z ∈ ball (0 : ℂ) 1, P ((s ∘ e.symm) z) := by
    intro P hP
    obtain ⟨x, hx, hxs⟩ := (hP.and_eventually (e.open_source.mem_nhds hps)).exists
    exact ⟨e x, ht ▸ e.map_source hxs, by rwa [Function.comp_apply, e.left_inv hxs]⟩
  obtain ⟨ε, hε, hsign⟩ := exists_sign_across (hs.comp (ht ▸ e.continuousOn_symm) hsymm)
    Complex.reCLM hz (hsample (P := fun r => 0 < r) hpos) (hsample (P := fun r => r < 0) hneg)
  have hm : ∀ i : ZMod 4, (1 + Complex.I) / 2 * Complex.I ^ i.val ∈ sector i :=
    CornerChart.middle_mem_sector
  have hkey : ∀ i : ZMod 4, f (quadrantPoint (CornerChart.onUniv e) i) =
      if 0 < ε * (-1 : ℝ) ^ ((i.val + 1) / 2) then vp else vm := by
    intro i
    set z := (1 + Complex.I) / 2 * Complex.I ^ i.val
    have hzb := sector_subset_ball i (hm i)
    have h1 := hsign z hzb (re_ne_zero_of_mem_sector (hm i))
    obtain ⟨-, hre, -⟩ := (mem_sector_iff i z).1 (hm i)
    rw [Complex.reCLM_apply, Function.comp_apply] at h1
    show f (e.symm z) = _
    rcases neg_one_pow_eq_or ℝ ((i.val + 1) / 2) with h2 | h2 <;> rw [h2] at hre ⊢ <;>
      rcases hε with rfl | rfl <;> norm_num
    · exact hfp _ (hsymm hzb) (by nlinarith)
    · exact hfm _ (hsymm hzb) (by nlinarith)
    · exact hfm _ (hsymm hzb) (by nlinarith)
    · exact hfp _ (hsymm hzb) (by nlinarith)
  simp only [hkey]
  rw [show (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} from rfl]
  simp only [Finset.sum_insert (show (0 : ZMod 4) ∉ ({1, 2, 3} : Finset (ZMod 4)) by decide),
    Finset.sum_insert (show (1 : ZMod 4) ∉ ({2, 3} : Finset (ZMod 4)) by decide),
    Finset.sum_insert (show (2 : ZMod 4) ∉ ({3} : Finset (ZMod 4)) by decide),
    Finset.sum_singleton, ZMod.val_zero, show (1 : ZMod 4).val = 1 from rfl,
    show (2 : ZMod 4).val = 2 from rfl, show (3 : ZMod 4).val = 3 from rfl]
  rcases hε with rfl | rfl <;> norm_num <;> ring

/-- **A bigon region**: a region that is a disc and has point measure `1 / 4` at two crossings
and zero at the others has Euler measure one half. -/
theorem eulerMeasure_bigonRegion {G : Set D.Surface}
    (hG : G ∈ regions (range ∘ D.lower) (range ∘ D.upper))
    (hball : Nonempty (↥G ≃ₜ ball (0 : ℂ) 1)) {p₀ p₁ : D.Surface} (hne : p₀ ≠ p₁)
    (hT : ∀ p, p = p₀ ∨ p = p₁ → IsCrossing (range ∘ D.lower) (range ∘ D.upper) p ∧
      pointMeasureAt (range ∘ D.lower) (range ∘ D.upper) (G.indicator 1) p = 1 / 4)
    (h0 : ∀ p, IsCrossing (range ∘ D.lower) (range ∘ D.upper) p → p ≠ p₀ → p ≠ p₁ →
      pointMeasureAt (range ∘ D.lower) (range ∘ D.upper) (G.indicator 1) p = 0) :
    eulerMeasure (range ∘ D.lower) (range ∘ D.upper) (G.indicator 1) = 1 / 2 := by
  classical
  set a := range ∘ D.lower
  set b := range ∘ D.upper
  have hsum : ∀ {p : D.Surface} (hp : IsCrossing a b p),
      ((Finset.univ.filter fun j => quadrantPoint (crossingChart hp) j ∈ G).card : ℚ) =
        4 * pointMeasureAt a b (G.indicator 1) p := by
    intro p hp
    rw [pointMeasureAt, dif_pos hp, Finset.natCast_card_filter]
    simp only [indicator_apply, Pi.one_apply]
    rw [mul_div_cancel₀ _ (by norm_num)]
    exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
  have hone : ∀ p : {p // IsCrossing a b p}, (p : D.Surface) = p₀ ∨ (p : D.Surface) = p₁ →
      ∃! j, quadrantPoint (crossingChart p.2) j ∈ G := by
    intro p hp
    have h := hsum p.2
    rw [(hT p hp).2] at h
    norm_num at h
    obtain ⟨j, hj⟩ := Finset.card_eq_one.1 h
    exact ⟨j, (Finset.mem_filter.1 (hj.ge (Finset.mem_singleton_self j))).2, fun i hi =>
      Finset.mem_singleton.1 (hj.le (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩))⟩
  have hcount : cornerCount a b G = 2 := by
    obtain ⟨j₀, hj₀, hu₀⟩ := hone ⟨p₀, (hT p₀ (Or.inl rfl)).1⟩ (Or.inl rfl)
    obtain ⟨j₁, hj₁, hu₁⟩ := hone ⟨p₁, (hT p₁ (Or.inr rfl)).1⟩ (Or.inr rfl)
    rw [FurtherNotions.cornerCount_eq_ncard_crossings,
      ← Set.ncard_pair (a := ((⟨p₀, (hT p₀ (Or.inl rfl)).1⟩, j₀) :
        {p // IsCrossing a b p} × ZMod 4)) (b := (⟨p₁, (hT p₁ (Or.inr rfl)).1⟩, j₁))
      fun h => hne (congrArg (fun e => (e.1 : D.Surface)) h)]
    congr 1
    ext ⟨⟨p, hp⟩, i⟩
    constructor
    · intro hi
      by_cases e₀ : p = p₀
      · subst e₀
        exact Or.inl (by rw [hu₀ i hi])
      by_cases e₁ : p = p₁
      · subst e₁
        exact Or.inr (by rw [mem_singleton_iff, hu₁ i hi])
      have h := hsum hp
      rw [h0 p hp e₀ e₁, mul_zero, Nat.cast_eq_zero, Finset.card_eq_zero] at h
      exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩)
        (h ▸ Finset.notMem_empty i)
    · rintro (h | h)
      · cases h; exact hj₀
      · cases h; exact hj₁
  rw [eulerMeasure]
  refine Eq.trans (finsum_eq_single _ G fun R hR => ?_) ?_
  swap
  · rw [finsum_eq_if, if_pos hG, Cells.eulerCharacteristic_of_homeomorph_ball hball,
      hcount, regionValue]
    obtain ⟨x, hx, rfl⟩ := hG
    have hne' : (connectedComponentIn (offCurves a b) x).Nonempty :=
      ⟨x, mem_connectedComponentIn hx⟩
    rw [dif_pos hne', indicator_of_mem hne'.some_mem]
    norm_num
  · rw [finsum_eq_if]
    split_ifs with hRmem
    swap
    · rfl
    obtain ⟨x, hx, rfl⟩ := hRmem
    obtain ⟨y, hy, rfl⟩ := hG
    have hne' : (connectedComponentIn (offCurves a b) x).Nonempty :=
      ⟨x, mem_connectedComponentIn hx⟩
    rw [regionValue, dif_pos hne', indicator_of_notMem fun hm => hR
      ((connectedComponentIn_eq hne'.some_mem).trans (connectedComponentIn_eq hm).symm)]
    simp

namespace IsFingerDisc

variable {D} {R : Set D.Surface} {φ : ℂ → D.Surface} {O : Set ℂ}

/-- The closed piece of a disc is the closure of the piece off the circles. -/
theorem closure_level_piece (h : IsFingerDisc D R φ O) {E : ℂ → ℂ} {G K : Set ℂ}
    (hc : ContinuousOn E (closedBall 0 1)) (hop : E '' ball 0 1 = G)
    (hcl : E '' closedBall 0 1 = K) (hK2 : K ⊆ closedBall (0 : ℂ) 2) (hG : IsOpen G) :
    closure {q ∈ offCurves (range ∘ h.pairData.addPair.lower) (range ∘ h.pairData.addPair.upper) |
      ((φ '' G).indicator 1 q : ℤ) = 1} = φ '' K := by
  have hset : {q ∈ offCurves (range ∘ h.pairData.addPair.lower)
      (range ∘ h.pairData.addPair.upper) | ((φ '' G).indicator 1 q : ℤ) = 1} =
      φ '' G ∩ (Cells.cellPair h.pairData.addPair).off := by
    ext q
    show q ∈ (Cells.cellPair h.pairData.addPair).off ∧ _ ↔ _
    by_cases hq : q ∈ φ '' G <;> simp [hq]
  have hK : IsCompact K := hcl ▸ (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hc
  have hGK : G ⊆ K := hop ▸ hcl ▸ image_mono ball_subset_closedBall
  have hφ := h.isDisc.contMDiffOn.continuousOn.mono (hK2.trans h.subset)
  rw [hset]
  refine subset_antisymm (closure_minimal (inter_subset_left.trans (image_mono hGK))
    (hK.image_of_continuousOn hφ).isClosed) ?_
  have hopen := h.isDisc.isOpen_image hG (hGK.trans (hK2.trans h.subset))
  refine subset_trans ?_ (closure_minimal
    (Cells.CurvePair.dense_off (Cells.cellPair h.pairData.addPair)
      |>.open_subset_closure_inter hopen) isClosed_closure)
  rw [← hcl, ← image_comp, ← hop, ← image_comp, ← closure_ball (0 : ℂ) one_ne_zero]
  refine ContinuousOn.image_closure ?_
  rw [closure_ball (0 : ℂ) one_ne_zero]
  exact hφ.comp hc fun ξ hξ => hcl ▸ mem_image_of_mem E hξ

/-- The indicator of a piece is constant near the points off the circles. -/
theorem eventually_indicator_piece (h : IsFingerDisc D R φ O) {G K : Set ℂ} (hG : IsOpen G)
    (hK : IsCompact K) (hK2 : K ⊆ closedBall (0 : ℂ) 2) (hGK : G ⊆ K)
    (hdiff : K \ G ⊆ sphere (-(1 / 2)) 1 ∪ sphere (1 / 2) 1) {x : D.Surface}
    (hx : x ∉ circleSet h.pairData.addPair.lower ∪ circleSet h.pairData.addPair.upper) :
    ∀ᶠ y in 𝓝 x, ((φ '' G).indicator 1 y : ℤ) = (φ '' G).indicator 1 x := by
  have hop := h.isDisc.isOpen_image hG (hGK.trans (hK2.trans h.subset))
  by_cases hxG : x ∈ φ '' G
  · filter_upwards [hop.mem_nhds hxG] with y hy
    simp [hy, hxG]
  · obtain ⟨c1, c2⟩ := h.closure_piece hK hK2 hGK hdiff
    have hc : x ∉ closure (φ '' G) := fun hc => hx (by
      rw [h.pairData.circleSet_lower, h.pairData.circleSet_upper]
      exact (c2 ⟨c1 hc, hxG⟩).imp Or.inl Or.inl)
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hc] with y hy
    simp [hxG, show y ∉ φ '' G from fun hy' => hy (subset_closure hy')]

/-- The closed pieces are compact, lie in the disc of radius two and add to the open ones points
of the round circles. -/
theorem piece_closures :
    ∀ A ∈ ({(halfMoon, closedBall (-(1 / 2) : ℂ) 1 \ ball (1 / 2) 1),
        (fingerTip, closedBall (1 / 2 : ℂ) 1 \ ball (-(1 / 2)) 1),
        (lensSet, closedBall (-(1 / 2) : ℂ) 1 ∩ closedBall (1 / 2) 1)} : Set (Set ℂ × Set ℂ)),
      IsOpen A.1 ∧ IsCompact A.2 ∧ A.2 ⊆ closedBall (0 : ℂ) 2 ∧ A.1 ⊆ A.2 ∧
        A.2 \ A.1 ⊆ sphere (-(1 / 2)) 1 ∪ sphere (1 / 2) 1 := by
  obtain ⟨o1, o2, o3, -⟩ := pieces_open
  obtain ⟨⟨k1, k2⟩, d1, d2⟩ := closed_pieces
  have hl1 := (ball_half_subset (c := -(1 / 2)) (by simp)).2.2
  have hl2 := (ball_half_subset (c := 1 / 2) (by simp)).2.2
  rintro A (rfl | rfl | rfl)
  · exact ⟨o1, k1, sdiff_subset.trans hl1,
      fun w hw => ⟨ball_subset_closedBall hw.1, fun hb => hw.2 (ball_subset_closedBall hb)⟩, d1⟩
  · exact ⟨o2, k2, sdiff_subset.trans hl2,
      fun w hw => ⟨ball_subset_closedBall hw.1, fun hb => hw.2 (ball_subset_closedBall hb)⟩, d2⟩
  · refine ⟨o3, (isCompact_closedBall _ _).inter (isCompact_closedBall _ _),
      inter_subset_left.trans hl1,
      inter_subset_inter ball_subset_closedBall ball_subset_closedBall, ?_⟩
    rintro w ⟨⟨a, b⟩, hn⟩
    rcases (mem_closedBall.1 a).lt_or_eq with a' | a'
    · exact Or.inr (le_antisymm (mem_closedBall.1 b) (not_lt.1 fun b' => hn ⟨a', b'⟩))
    · exact Or.inl a'

/-- The indicators of the three pieces are constant near the points off the circles. -/
theorem eventually_indicator_pieces (h : IsFingerDisc D R φ O) {A : Set ℂ}
    (hA : A ∈ ({halfMoon, fingerTip, lensSet} : Set (Set ℂ))) :
    ∀ x ∉ circleSet h.pairData.addPair.lower ∪ circleSet h.pairData.addPair.upper,
      ∀ᶠ y in 𝓝 x, ((φ '' A).indicator 1 y : ℤ) = (φ '' A).indicator 1 x := by
  intro x hx
  obtain ⟨K, hK⟩ : ∃ K, IsOpen A ∧ IsCompact K ∧ K ⊆ closedBall (0 : ℂ) 2 ∧ A ⊆ K ∧
      K \ A ⊆ sphere (-(1 / 2)) 1 ∪ sphere (1 / 2) 1 := by
    rcases hA with rfl | rfl | rfl
    exacts [⟨_, piece_closures _ (Or.inl rfl)⟩, ⟨_, piece_closures _ (Or.inr (Or.inl rfl))⟩,
      ⟨_, piece_closures _ (Or.inr (Or.inr rfl))⟩]
  exact h.eventually_indicator_piece hK.1 hK.2.1 hK.2.2.1 hK.2.2.2.1 hK.2.2.2.2 hx

/-- **At a common point of the new circles** each piece has point measure `1 / 4`. -/
theorem pointMeasureAt_common (h : IsFingerDisc D R φ O) {j : Fin D.k}
    (hF : h.pairData.IsFinger (φ '' halfMoon) (φ '' fingerTip) j) {e : D.Surface}
    (he : e ∈ range h.pairData.a ∩ range h.pairData.b) {A : Set ℂ}
    (hA : A ∈ ({halfMoon, fingerTip, lensSet} : Set (Set ℂ))) :
    pointMeasureAt (range ∘ h.pairData.addPair.lower) (range ∘ h.pairData.addPair.upper)
      ((φ '' A).indicator 1) e = 1 / 4 := by
  classical
  obtain ⟨s1, s2, s3, -⟩ := pieces_subset
  have hinj := h.isDisc.injOn.mono h.subset
  obtain ⟨c, hc, h0, h1, h2, h3⟩ := hF.quarters e he
  have hreg := eq_on_regions (D := h.pairData.addPair) (h.eventually_indicator_pieces hA)
  rw [pointMeasureAt_eq_of_chart (a := range ∘ h.pairData.addPair.lower)
    (b := range ∘ h.pairData.addPair.upper) hreg hc]
  have hpt : ∀ i, quadrantPoint c i ∈ cornerSet c i := fun i =>
    ⟨_, CornerChart.middle_mem_sector i, rfl⟩
  have hA2 : A ⊆ closedBall (0 : ℂ) 2 := by
    rcases hA with rfl | rfl | rfl
    exacts [s1, s2, s3]
  have hp : h.pairData.p ∈ φ '' A ↔ A = lensSet := by
    have h0' : ∀ c : ℂ, ‖c‖ = 1 / 2 → (0 : ℂ) ∈ ball c 1 := fun c hc' => by
      rw [mem_ball_iff_norm, zero_sub, norm_neg, hc']; norm_num
    show φ 0 ∈ φ '' A ↔ _
    rw [hinj.mem_image_iff hA2 (mem_closedBall_self zero_le_two)]
    refine ⟨fun hm => ?_, fun hA' => hA' ▸ ⟨h0' _ (by simp), h0' _ (by simp)⟩⟩
    rcases hA with rfl | rfl | rfl
    · exact absurd (ball_subset_closedBall (h0' _ (by simp))) hm.2
    · exact absurd (ball_subset_closedBall (h0' _ (by simp))) hm.2
    · rfl
  have hw : D.w j ∉ φ '' A := fun hm =>
    disjoint_left.1 h.avoids (image_mono hA2 hm) (Or.inl (Or.inr ⟨j, rfl⟩))
  have v : ∀ (i : ZMod 4) (q : D.Surface), cornerSet c i ⊆ connectedComponentIn
      (circleSet h.pairData.addPair.lower ∪ circleSet h.pairData.addPair.upper)ᶜ q →
      (quadrantPoint c i ∈ φ '' A ↔ q ∈ φ '' A) := fun i q hi => by
    have e' := hreg q (connectedComponentIn_nonempty_iff.1 ⟨_, hi (hpt i)⟩) _ (hi (hpt i))
    by_cases a : quadrantPoint c i ∈ φ '' A <;> by_cases b : q ∈ φ '' A <;>
      simp [a, b] at e' ⊢
  have v0 := (v 0 _ h0).trans hp
  have v2 : quadrantPoint c 2 ∉ φ '' A := fun hm => hw ((v 2 _ h2).1 hm)
  obtain ⟨w₁, hw₁, e₁⟩ := h1 (hpt 1)
  obtain ⟨w₃, hw₃, e₃⟩ := h3 (hpt 3)
  have v1 : quadrantPoint c 1 ∈ φ '' A ↔ w₁ ∈ A := e₁ ▸ hinj.mem_image_iff hA2 (s1 hw₁)
  have v3 : quadrantPoint c 3 ∈ φ '' A ↔ w₃ ∈ A := e₃ ▸ hinj.mem_image_iff hA2 (s2 hw₃)
  have n1 : w₁ ∉ fingerTip ∧ w₁ ∉ lensSet := ⟨fun b => hw₁.2 (ball_subset_closedBall b.1),
    fun b => hw₁.2 (ball_subset_closedBall b.2)⟩
  have n3 : w₃ ∉ halfMoon ∧ w₃ ∉ lensSet := ⟨fun b => hw₃.2 (ball_subset_closedBall b.1),
    fun b => hw₃.2 (ball_subset_closedBall b.1)⟩
  have hne : halfMoon ≠ lensSet ∧ fingerTip ≠ lensSet :=
    ⟨fun hh => n1.2 (hh ▸ hw₁), fun hh => n3.2 (hh ▸ hw₃)⟩
  rw [show (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} from rfl,
    Finset.sum_insert (show (0 : ZMod 4) ∉ ({1, 2, 3} : Finset (ZMod 4)) by decide),
    Finset.sum_insert (show (1 : ZMod 4) ∉ ({2, 3} : Finset (ZMod 4)) by decide),
    Finset.sum_insert (show (2 : ZMod 4) ∉ ({3} : Finset (ZMod 4)) by decide),
    Finset.sum_singleton]
  rcases hA with rfl | rfl | rfl
  · simp [v0, v1, v2, v3, hw₁, n3.1, hne.1]
  · simp [v0, v1, v2, v3, hw₃, n1.1, hne.2]
  · simp [v0, v1, v2, v3, n1.2, n3.2]

/-- **At the other crossings** the half moon and the lens have point measure zero; so has the tip
at old ones, and it has one half where the right round circle crosses old lower circles. -/
theorem pointMeasureAt_other (h : IsFingerDisc D R φ O) {p : D.Surface}
    (hp : p ∈ circleSet h.pairData.addPair.lower ∩ circleSet h.pairData.addPair.upper)
    (hab : p ∉ range h.pairData.a ∩ range h.pairData.b) :
    (∀ A ∈ ({halfMoon, lensSet} : Set (Set ℂ)),
      pointMeasureAt (range ∘ h.pairData.addPair.lower) (range ∘ h.pairData.addPair.upper)
        ((φ '' A).indicator 1) p = 0) ∧
    (p ∉ φ '' closedBall (0 : ℂ) 2 →
      pointMeasureAt (range ∘ h.pairData.addPair.lower) (range ∘ h.pairData.addPair.upper)
        ((φ '' fingerTip).indicator 1) p = 0) ∧
    (p ∈ φ '' closedBall (0 : ℂ) 2 →
      pointMeasureAt (range ∘ h.pairData.addPair.lower) (range ∘ h.pairData.addPair.upper)
        ((φ '' fingerTip).indicator 1) p = 1 / 2) := by
  have hmemA : ∀ {A : Set ℂ}, A ∈ ({halfMoon, lensSet} : Set (Set ℂ)) →
      A ∈ ({halfMoon, fingerTip, lensSet} : Set (Set ℂ)) := fun hA =>
    hA.imp_right fun hA' => Or.inr hA'
  have hfar : ∀ {A K : Set ℂ}, A ∈ ({halfMoon, fingerTip, lensSet} : Set (Set ℂ)) → IsCompact K →
      K ⊆ closedBall (0 : ℂ) 2 → A ⊆ K → p ∉ φ '' K →
      pointMeasureAt (range ∘ h.pairData.addPair.lower) (range ∘ h.pairData.addPair.upper)
        ((φ '' A).indicator 1) p = 0 := by
    intro A K hA hK hK2 hAK hpK
    refine pointMeasureAt_eq_zero _ (h.eventually_indicator_pieces hA) hp ?_
    filter_upwards [(hK.image_of_continuousOn (h.isDisc.contMDiffOn.continuousOn.mono
      (hK2.trans h.subset))).isClosed.isOpen_compl.mem_nhds hpK] with y hy
    exact indicator_of_notMem (fun hy' => hy (image_mono hAK hy')) _
  by_cases h2 : p ∈ φ '' closedBall (0 : ℂ) 2
  swap
  · refine ⟨fun A hA => ?_, fun _ => hfar (Or.inr (Or.inl rfl)) (isCompact_closedBall _ _)
      subset_rfl pieces_subset.2.1 h2, fun e => absurd e h2⟩
    rcases hA with rfl | rfl
    · exact hfar (Or.inl rfl) (isCompact_closedBall _ _) subset_rfl pieces_subset.1 h2
    · exact hfar (Or.inr (Or.inr rfl)) (isCompact_closedBall _ _) subset_rfl
        pieces_subset.2.2.1 h2
  obtain ⟨w, hw, rfl⟩ := h2
  have hb : w ∈ sphere (1 / 2 : ℂ) 1 := (h.mem_upper_iff hw).1 hp.2
  have hna : w ∉ sphere (-(1 / 2) : ℂ) 1 := fun ha => hab
    ⟨(range_discCircle φ _).ge (mem_image_of_mem φ ha),
      (range_discCircle φ _).ge (mem_image_of_mem φ hb)⟩
  have hl : φ w ∈ circleSet D.lower := ((h.mem_lower_iff hw).1 hp.1).resolve_left hna
  have hleft : w ∉ closedBall (-(1 / 2) : ℂ) (7 / 5) := fun hc =>
    h.notMem_lower_of_left hc hl
  have hleft1 : ∀ A ∈ ({halfMoon, lensSet} : Set (Set ℂ)),
      A ⊆ closedBall (-(1 / 2) : ℂ) 1 := by
    rintro A (rfl | rfl) v hv <;> exact ball_subset_closedBall hv.1
  have hinj := h.isDisc.injOn.mono h.subset
  have hl1 := (ball_half_subset (c := -(1 / 2)) (by simp)).2.2
  refine ⟨fun A hA => hfar (hmemA hA) (isCompact_closedBall _ _) hl1 (hleft1 A hA) fun hm => ?_,
    fun e => absurd (mem_image_of_mem φ hw) e, fun _ => ?_⟩
  · exact hleft (closedBall_subset_closedBall (by norm_num) ((hinj.mem_image_iff hl1 hw).1 hm))
  have hball : ball w (1 / 5) ⊆ ball (1 / 2 : ℂ) (7 / 5) :=
    ball_subset_ball' (by rw [mem_sphere.1 hb]; norm_num)
  have hb2 : ball w (1 / 5) ⊆ closedBall (0 : ℂ) 2 :=
    hball.trans (ball_half_subset (c := 1 / 2) (by simp)).1
  have hout : ∀ v ∈ ball w (1 / 5), v ∉ closedBall (-(1 / 2) : ℂ) 1 := fun v hv hc => by
    refine hleft (mem_closedBall.2 ?_)
    have := dist_triangle w v (-(1 / 2) : ℂ)
    linarith [mem_ball.1 hv, mem_closedBall.1 hc, dist_comm w v]
  have hwb : w ∈ ball w (1 / 5) := mem_ball_self (by norm_num)
  set g := Function.invFunOn φ (closedBall (0 : ℂ) 2)
  have hgl : ∀ v ∈ closedBall (0 : ℂ) 2, g (φ v) = v := fun v hv => hinj.leftInvOn_invFunOn hv
  have hg : ContinuousOn g (φ '' ball w (1 / 5)) :=
    (Jordan.continuousOn_invFunOn (isCompact_closedBall _ _)
      (h.isDisc.contMDiffOn.continuousOn.mono h.subset) hinj).mono (image_mono hb2)
  have hU := (h.isDisc.isOpen_image isOpen_ball (hb2.trans h.subset)).mem_nhds
    (mem_image_of_mem φ hwb)
  have hfreq : ∀ {ε : ℝ}, |ε| = 1 → ∃ᶠ x in 𝓝 (φ w), 0 < ε * (1 - ‖g x - 1 / 2‖) := by
    intro ε hε
    have hcw : ‖w - 1 / 2‖ = 1 := mem_sphere_iff_norm.1 hb
    have hv : Tendsto (fun δ : ℝ => 1 / 2 + ((1 - ε * δ : ℝ) : ℂ) * (w - 1 / 2)) (𝓝[>] 0) (𝓝 w) :=
      tendsto_nhdsWithin_of_tendsto_nhds
        ((by fun_prop : Continuous fun δ : ℝ =>
          1 / 2 + ((1 - ε * δ : ℝ) : ℂ) * (w - 1 / 2)).tendsto' 0 w (by simp))
    refine ((h.isDisc.contMDiffOn.continuousOn.continuousAt (h.isDisc.isOpen.mem_nhds
      (h.subset (hb2 hwb)))).tendsto.comp hv).frequently (Eventually.frequently ?_)
    filter_upwards [hv.eventually (isOpen_ball.mem_nhds hwb),
      Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with δ hδ hδ'
    have habs : |ε * δ| < 1 := by
      rw [abs_mul, hε, one_mul, abs_of_pos hδ'.1]; exact hδ'.2
    simp only [Function.comp_apply, hgl _ (hb2 hδ)]
    rw [show (1 / 2 + ((1 - ε * δ : ℝ) : ℂ) * (w - 1 / 2) - 1 / 2 : ℂ) =
      ((1 - ε * δ : ℝ) : ℂ) * (w - 1 / 2) by ring, norm_mul, hcw, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by linarith [(abs_lt.1 habs).2] : (0 : ℝ) < 1 - ε * δ)]
    have : ε * ε = 1 := by rw [← abs_mul_abs_self, hε, one_mul]
    nlinarith [hδ'.1]
  rw [pointMeasureAt_side _ (h.eventually_indicator_pieces (Or.inr (Or.inl rfl))) hp hU
    (s := fun x => 1 - ‖g x - 1 / 2‖) (by fun_prop) ?_
    ((hfreq (ε := 1) (by norm_num)).mono fun x hx => by linarith)
    ((hfreq (ε := -1) (by norm_num)).mono fun x hx => by linarith) (vp := 1) (vm := 0) ?_ ?_]
  · norm_num
  · rintro _ ⟨v, hv, rfl⟩
    rw [h.mem_upper_iff (hb2 hv), hgl v (hb2 hv), mem_sphere_iff_norm, sub_eq_zero, eq_comm]
  · rintro _ ⟨v, hv, rfl⟩ hs
    rw [hgl v (hb2 hv), sub_pos, ← mem_ball_iff_norm] at hs
    exact indicator_of_mem (s := φ '' fingerTip) (mem_image_of_mem φ ⟨hs, hout v hv⟩) _
  · rintro _ ⟨v, hv, rfl⟩ hs
    rw [hgl v (hb2 hv), sub_neg, ← not_le, ← mem_closedBall_iff_norm] at hs
    exact indicator_of_notMem (fun hm => hs (ball_subset_closedBall
      ((hinj.mem_image_iff pieces_subset.2.1 (hb2 hv)).1 hm).1)) _

/-- A piece that meets no circle is a region. -/
theorem piece_mem_regions (h : IsFingerDisc D R φ O) {G K : Set ℂ} (hG : IsOpen G)
    (hK : IsCompact K) (hK2 : K ⊆ closedBall (0 : ℂ) 2) (hGK : G ⊆ K)
    (hdiff : K \ G ⊆ sphere (-(1 / 2)) 1 ∪ sphere (1 / 2) 1) (hconn : IsPreconnected G)
    (hne : G.Nonempty)
    (hoff : ∀ w ∈ G,
      φ w ∉ circleSet h.pairData.addPair.lower ∪ circleSet h.pairData.addPair.upper) :
    φ '' G ∈ regions (range ∘ h.pairData.addPair.lower) (range ∘ h.pairData.addPair.upper) := by
  obtain ⟨w, hw⟩ := hne
  refine ⟨φ w, hoff w hw, ?_⟩
  show connectedComponentIn
    (circleSet h.pairData.addPair.lower ∪ circleSet h.pairData.addPair.upper)ᶜ (φ w) = φ '' G
  set T := (circleSet h.pairData.addPair.lower ∪ circleSet h.pairData.addPair.upper)ᶜ
  have hGT : φ '' G ⊆ T := by
    rintro _ ⟨v, hv, rfl⟩
    exact hoff v hv
  have hGO := hGK.trans (hK2.trans h.subset)
  refine subset_antisymm ?_ ((hconn.image φ
    (h.isDisc.contMDiffOn.continuousOn.mono hGO)).subset_connectedComponentIn
      (mem_image_of_mem φ hw) hGT)
  obtain ⟨c1, c2⟩ := h.closure_piece hK hK2 hGK hdiff
  refine isPreconnected_connectedComponentIn.subset_left_of_subset_union
    (h.isDisc.isOpen_image hG hGO) (isClosed_closure (s := φ '' G)).isOpen_compl
    (disjoint_left.2 fun x hx hx' => hx' (subset_closure hx))
    (fun x hx => ?_) ⟨φ w, mem_connectedComponentIn (hGT (mem_image_of_mem φ hw)),
      mem_image_of_mem φ hw⟩
  by_contra hn
  rw [mem_union, not_or, mem_compl_iff, not_not] at hn
  apply connectedComponentIn_subset _ _ hx
  rw [h.pairData.circleSet_lower, h.pairData.circleSet_upper]
  exact (c2 ⟨c1 hn.2, hn.1⟩).imp Or.inl Or.inl

/-- **The Euler measure of a piece that meets no circle** is one half. -/
theorem eulerMeasure_piece (h : IsFingerDisc D R φ O) {j : Fin D.k}
    (hF : h.pairData.IsFinger (φ '' halfMoon) (φ '' fingerTip) j) {A : Set ℂ}
    (hA : A ∈ ({halfMoon, fingerTip, lensSet} : Set (Set ℂ)))
    (hoff : ∀ w ∈ A,
      φ w ∉ circleSet h.pairData.addPair.lower ∪ circleSet h.pairData.addPair.upper)
    (h0 : ∀ p ∈ circleSet h.pairData.addPair.lower ∩ circleSet h.pairData.addPair.upper,
      p ∉ range h.pairData.a ∩ range h.pairData.b →
        pointMeasureAt (range ∘ h.pairData.addPair.lower) (range ∘ h.pairData.addPair.upper)
          ((φ '' A).indicator 1) p = 0) :
    eulerMeasure (range ∘ h.pairData.addPair.lower) (range ∘ h.pairData.addPair.upper)
      ((φ '' A).indicator 1) = 1 / 2 := by
  obtain ⟨E, K, hcE, hiE, hop, hcl⟩ : ∃ (E : ℂ → ℂ) (K : Set ℂ),
      ContinuousOn E (closedBall 0 1) ∧ InjOn E (closedBall 0 1) ∧ E '' ball 0 1 = A ∧
        E '' closedBall 0 1 = K ∧ (A, K) ∈
          ({(halfMoon, closedBall (-(1 / 2) : ℂ) 1 \ ball (1 / 2) 1),
            (fingerTip, closedBall (1 / 2 : ℂ) 1 \ ball (-(1 / 2)) 1),
            (lensSet, closedBall (-(1 / 2) : ℂ) 1 ∩ closedBall (1 / 2) 1)} :
              Set (Set ℂ × Set ℂ)) := by
    rcases hA with rfl | rfl | rfl
    · obtain ⟨E, a, b, c, d, -⟩ := exists_halfMoon_disc
      exact ⟨E, _, a, b, c, d, Or.inl rfl⟩
    · obtain ⟨E, a, b, c, d, -⟩ := exists_fingerTip_disc
      exact ⟨E, _, a, b, c, d, Or.inr (Or.inl rfl)⟩
    · obtain ⟨E, a, b, c, d, -⟩ := exists_lens_disc
      exact ⟨E, _, a, b, c, d, Or.inr (Or.inr rfl)⟩
  obtain ⟨hcl, hmem⟩ := hcl
  obtain ⟨hG, hK, hK2, hGK, hdiff⟩ := piece_closures _ hmem
  obtain ⟨hinter, hne⟩ := h.range_inter_eq
  have hreg := h.piece_mem_regions hG hK hK2 hGK hdiff
    (hop ▸ (convex_ball (0 : ℂ) 1).isPreconnected.image E (hcE.mono ball_subset_closedBall))
    ⟨E 0, hop ▸ mem_image_of_mem E (mem_ball_self one_pos)⟩ hoff
  have hE2 : ∀ ξ ∈ closedBall (0 : ℂ) 1, E ξ ∈ closedBall (0 : ℂ) 2 := fun ξ hξ =>
    hK2 (hcl ▸ mem_image_of_mem E hξ)
  have hball : Nonempty (↥(φ '' A) ≃ₜ ball (0 : ℂ) 1) := by
    rw [← hop, ← image_comp]
    exact nonempty_homeomorph_image (isCompact_closedBall (0 : ℂ) 1)
      (h.isDisc.contMDiffOn.continuousOn.comp hcE fun ξ hξ => h.subset (hE2 ξ hξ))
      ((h.isDisc.injOn.mono h.subset).comp hiE hE2) ball_subset_closedBall
  have hcr : ∀ e ∈ range h.pairData.a ∩ range h.pairData.b,
      IsCrossing (range ∘ h.pairData.addPair.lower) (range ∘ h.pairData.addPair.upper) e :=
    fun e he => (isCrossing_iff h.pairData.addPair).2
      ⟨mem_iUnion.2 ⟨0, he.1⟩, mem_iUnion.2 ⟨0, he.2⟩⟩
  refine eulerMeasure_bigonRegion h.pairData.addPair hreg hball hne (fun p hp => ?_)
    fun p hp n0 n1 => h0 p ((isCrossing_iff h.pairData.addPair).1 hp) ?_
  · have hp' : p ∈ range h.pairData.a ∩ range h.pairData.b := hinter ▸ hp
    exact ⟨hcr p hp', h.pointMeasureAt_common hF hp' hA⟩
  · rw [hinter]
    rintro (e | e)
    exacts [n0 e, n1 e]

end IsFingerDisc

end FloerAnalysis.BP

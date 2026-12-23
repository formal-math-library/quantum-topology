/-
The three functions of a disc of a small free pair on the quadrant.
-/
import Canon.Lemmas.FloerAnalysis.LINK.FreeInnerPoint
import Canon.Lemmas.FloerAnalysis.LINK.FreeInnerValue
import Canon.Lemmas.FloerAnalysis.LINK.FreeIntertwining
import Canon.Lemmas.FloerAnalysis.LINK.FreeNearPairs
import Canon.Lemmas.FloerAnalysis.LINK.FreePairCurve
import Canon.Lemmas.FloerAnalysis.LINK.FreeQuadrant
import Canon.Lemmas.FloerAnalysis.LINK.FreeShape
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.Proofs.NeckBoundsStrip

/-!
# The functions of a disc on the quadrant

A tuple with one point inside `‖ζ‖ ≤ t ^ 26` and none other inside `‖ζ‖ < t ^ 6` is in the inner
region; if it has two points in the unit disc their product is `l` times the scaled inner value
times the other, and their sum is the other.  A tuple with two points in the unit disc, the
others off the disc of radius three and a product that is small is in the pair region.  Along a
disc read on the quadrant the inner value, the product and the sum are holomorphic.

## Main results

* `FloerAnalysis.Link.IsFreeNeckModel.pair_values`, `IsFreeNeckModel.mem_innerRegion_of_countP`,
  `IsFreeNeckModel.pair_values_of_innerRegion`, `IsFreeNeckModel.mem_pairRegion_of_countP`: the
  tuples.
* `FloerAnalysis.Link.IsFreeNeckModel.differentiableOn_quadrant_value`,
  `IsFreeNeckModel.differentiableOn_quadrant_prod`,
  `IsFreeNeckModel.differentiableOn_quadrant_pairSum`: the functions.
-/

open Set Filter Metric Topology SymmetricProductSpace HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link

variable {k : ℕ} {P : LinkPointed k} {A : AnalyticData P.D} {J : P.Path} {j₀ : Fin k}
  {S : FreeSetup P A J j₀} {τ η t : ℝ}
  {O O' : Set (SymmetricProductSpace P.D.Surface P.D.d)} {h : IsFreeScale τ (t ^ 40)}
  {χ : P.D.Surface → ℝ} {β : ℝ → ℝ}
  {A' : AnalyticData (freePairData S.target S.disjoint h).addPair}
  {J' : EndomorphismPath 𝓘(ℝ, Fin (P.D.d + 1) → ℂ)
    (SymmetricProductSpace P.D.Surface (P.D.d + 1))}
  (hM : IsFreeNeckModel S τ η O O' t h χ β A' J')
  {y : SymmetricProductSpace P.D.Surface (P.D.d + 1)}

include hM

open Classical

/-! ### Tuples -/

/-- **One point inside and two in the disc.** -/
theorem IsFreeNeckModel.pair_values
    (h1 : (points y).countP (· ∈ coordDisc S.coord (t ^ 6)) = 1)
    (hle : ∀ a ∈ points y, a ∈ coordDisc S.coord (t ^ 6) → ‖S.coord.coord 0 a‖ ≤ t ^ 26)
    (h2 : (points y).countP (· ∈ coordDisc S.coord 1) = 2) :
    ∃ a ∈ points y, a ∈ coordDisc S.coord 1 ∧ a ∉ coordDisc S.coord (t ^ 6) ∧
      S.coord.coord 0 a ≠ 0 ∧ pairSum β (discValues S.coord 1 y) = S.coord.coord 0 a ∧
      (discValues S.coord 1 y).prod / (t ^ 40 : ℝ) =
        scaledInnerValue S.coord t y * S.coord.coord 0 a := by
  have ht := hM.pos
  have ht1 : t < 1 := hM.lt_half.trans (by norm_num)
  obtain ⟨b, hb, hb7, hval, hiv, -⟩ := exists_inner_point S.target ht ht1 h1 hle
  have h76 : t ^ 7 ≤ t ^ 6 := pow_le_pow_of_le_one ht.le ht1.le (by norm_num)
  have hb6 : b ∈ coordDisc S.coord (t ^ 6) := coordDisc_mono S.coord h76 hb7
  have hbn := hle b hb hb6
  obtain ⟨p, rfl⟩ := mk_surjective y
  obtain ⟨i, j, hij, hi, hj, hout⟩ := exists_pair_mem h2
  obtain ⟨n, rfl⟩ := mem_points_mk.1 hb
  have hn : n = i ∨ n = j := by
    by_contra hne
    push Not at hne
    exact hout n hne.1 hne.2 (coordDisc_mono S.coord (pow_le_one₀ ht.le ht1.le) hb7)
  have key : ∀ i j : Fin (P.D.d + 1), i ≠ j → p i ∈ coordDisc S.coord (t ^ 6) →
      p j ∈ coordDisc S.coord 1 →
      (∀ m, m ≠ i → m ≠ j → p m ∉ coordDisc S.coord 1) →
      p i = p n →
      ∃ a ∈ points (SymmetricProductSpace.mk p), a ∈ coordDisc S.coord 1 ∧
        a ∉ coordDisc S.coord (t ^ 6) ∧
        S.coord.coord 0 a ≠ 0 ∧
        pairSum β (discValues S.coord 1 (SymmetricProductSpace.mk p)) = S.coord.coord 0 a ∧
        (discValues S.coord 1 (SymmetricProductSpace.mk p)).prod / (t ^ 40 : ℝ) =
          scaledInnerValue S.coord t (SymmetricProductSpace.mk p) * S.coord.coord 0 a := by
    intro i j hij hi hj hout hin
    have hj6 : p j ∉ coordDisc S.coord (t ^ 6) := fun hj6 => by
      rw [points_mk, ← Fin.univ_val_map, Multiset.countP_map] at h1
      exact hij (Finset.card_le_one.1 (le_of_eq (show
        (Finset.univ.filter fun m => p m ∈ coordDisc S.coord (t ^ 6)).card = 1 from h1))
        i (by simp [hi]) j (by simp [hj6]))
    have hjt : t ^ 6 ≤ ‖S.coord.coord 0 (p j)‖ :=
      le_of_not_gt fun hlt => hj6 ⟨hj.1, mem_ball_zero_iff.2 hlt⟩
    have hv := discValues_mk hij (coordDisc_mono S.coord (pow_le_one₀ ht.le ht1.le) hi) hj hout
    refine ⟨p j, mem_points_mk.2 ⟨j, rfl⟩, hj, hj6, fun h0 => ?_, ?_, ?_⟩
    · rw [h0, norm_zero] at hjt
      exact (pow_pos ht 6).not_ge hjt
    · rw [hv, pairSum_pair, hM.beta_one ‖S.coord.coord 0 (p i)‖ ?_,
        hM.beta_zero ‖S.coord.coord 0 (p j)‖ (hM.zone_lt.le.trans hjt)]
      · simp
      · rw [hin]
        exact hbn.trans (pow_le_pow_of_le_one ht.le ht1.le (by norm_num))
    · rw [hv, hiv, hin]
      simp
      ring
  rcases hn with rfl | rfl
  · exact key n j hij hb6 hj hout rfl
  · exact key n i hij.symm hb6 hi (fun m h1 h2 => hout m h2 h1) rfl

/-- **One point inside: the inner region.** -/
theorem IsFreeNeckModel.mem_innerRegion_of_countP
    (h1 : (points y).countP (· ∈ coordDisc S.coord (t ^ 6)) = 1)
    (hle : ∀ a ∈ points y, a ∈ coordDisc S.coord (t ^ 6) → ‖S.coord.coord 0 a‖ ≤ t ^ 26) :
    y ∈ innerRegion S.coord (t ^ 10) ∧
      ∀ w ∈ points y, w ∈ coordDisc S.coord (t ^ 10) →
        S.coord.coord 0 w = (t ^ 40 : ℝ) * scaledInnerValue S.coord t y := by
  have ht := hM.pos
  have ht1 : t < 1 := hM.lt_half.trans (by norm_num)
  obtain ⟨b, hb, hb7, hval, hiv, hfr⟩ := exists_inner_point S.target ht ht1 h1 hle
  have huniq : ∀ a ∈ points y, a ∈ coordDisc S.coord (t ^ 7) →
      S.coord.coord 0 a = S.coord.coord 0 b := fun a ha ha7 => by
    have hmem : S.coord.coord 0 a ∈ discValues S.coord (t ^ 7) y :=
      Multiset.mem_map.2 ⟨a, Multiset.mem_filter.2 ⟨ha, ha7⟩, rfl⟩
    rwa [hval, Multiset.mem_singleton] at hmem
  have h76 : t ^ 7 ≤ t ^ 6 := pow_le_pow_of_le_one ht.le ht1.le (by norm_num)
  have hb26 : ‖S.coord.coord 0 b‖ < t ^ 10 :=
    (hle b hb (coordDisc_mono S.coord h76 hb7)).trans_lt
      (pow_lt_pow_right_of_lt_one₀ ht ht1 (by norm_num))
  have h7 : (points y).countP (· ∈ coordDisc S.coord (t ^ 7)) = 1 := by
    have := congrArg Multiset.card hval
    simpa [discValues, Multiset.countP_eq_card_filter] using this
  have h107 : 2 * t ^ 10 ≤ t ^ 7 := by
    have : 2 * t ≤ 1 := by linarith [hM.lt_half]
    calc 2 * t ^ 10 = (2 * t) * t ^ 9 := by ring
      _ ≤ 1 * t ^ 7 := mul_le_mul this (pow_le_pow_of_le_one ht.le ht1.le (by norm_num))
          (pow_nonneg ht.le 9) zero_le_one
      _ = t ^ 7 := one_mul _
  have hT := mem_target_of_forall_norm_lt (S := S) h107 h7 hfr fun a ha ha7 => by
    rw [huniq a ha ha7]
    linarith [pow_pos ht 10]
  refine ⟨⟨hT, mem_prod.2 ⟨mem_univ _, ?_⟩⟩, fun w hw hw10 => ?_⟩
  · obtain ⟨hm, hW, -⟩ := Stab.snd_splitChart_symm_spec _ _ _ hT
    exact ⟨hW.1, mem_ball_zero_iff.2 (huniq _ hm (coordDisc_mono S.coord h107 hW) ▸ hb26)⟩
  · rw [huniq w hw (coordDisc_mono S.coord (by linarith [pow_pos ht 10]) hw10), hiv,
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (pow_ne_zero _ ht.ne'))]

/-- **Two points in the inner region.** -/
theorem IsFreeNeckModel.pair_values_of_innerRegion
    (hy : y ∈ innerRegion S.coord (t ^ 10))
    (h2 : (points y).countP (· ∈ coordDisc S.coord 1) = 2)
    {w : P.D.Surface} (hw : w ∈ points y) (hw10 : w ∈ coordDisc S.coord (t ^ 10)) :
    ∃ a, a ∈ (S.coord.coord 0).source ∧ a ∈ points (freeProjection S.coord β (t ^ 10) y) ∧
      S.coord.coord 0 a ≠ 0 ∧ pairSum β (discValues S.coord 1 y) = S.coord.coord 0 a ∧
      (discValues S.coord 1 y).prod = S.coord.coord 0 w * S.coord.coord 0 a := by
  obtain ⟨hρ, hρ1, -⟩ := hM.radius_facts
  set ρ := t ^ 10
  set Θ := Stab.splitChart (d := P.D.d) (coordOuter S.coord (2 * ρ))
    (isOpen_coordDisc S.coord (2 * ρ)) (disjoint_coordOuter_coordDisc S.coord _)
  obtain ⟨hx, -⟩ := (Stab.mem_splitChart_source _ _ _).1 (Θ.map_target hy.1)
  have hpts : points y = (Θ.symm y).2 ::ₘ points (Θ.symm y).1 := by
    conv_lhs => rw [← Θ.right_inv hy.1]
    rw [Stab.splitChart_apply, points_appendPoint, points_map]
    simp [coordOuter]
  have hw2 : w ∈ coordDisc S.coord (2 * ρ) := coordDisc_mono S.coord (by linarith) hw10
  have hwe := (Stab.snd_splitChart_symm_spec _ _ _ hy.1).2.2 w hw hw2
  rw [← hwe] at hpts
  have hw1 : w ∈ coordDisc S.coord 1 := coordDisc_mono S.coord hρ1 hw2
  rw [hpts, Multiset.countP_cons_of_pos _ hw1, Nat.succ_inj, Multiset.countP_eq_card_filter,
    Multiset.card_eq_one] at h2
  obtain ⟨a, ha⟩ := h2
  have haf := Multiset.mem_filter.1 (ha ▸ Multiset.mem_singleton_self a :
    a ∈ (points (Θ.symm y).1).filter (· ∈ coordDisc S.coord 1))
  have hna := le_norm_of_mem_coordOuter (hx a haf.1) haf.2.1
  have hval : discValues S.coord 1 y = {S.coord.coord 0 w, S.coord.coord 0 a} := by
    rw [discValues, hpts, Multiset.filter_cons_of_pos _ hw1, ha]
    simp
  refine ⟨a, haf.2.1, ?_, fun h0 => ?_, ?_, ?_⟩
  · rw [freeProjection_of_inner hρ1 hM.beta_one hM.beta_zero hy]
    exact haf.1
  · rw [h0, norm_zero] at hna
    linarith
  · rw [hval, pairSum_pair, hM.beta_one _ (mem_ball_zero_iff.1 hw10.2).le, hM.beta_zero _ hna]
    simp
  · rw [hval]
    simp

/-- **Two points with a small product: the pair region.** -/
theorem IsFreeNeckModel.mem_pairRegion_of_countP
    (hO' : ∀ x ∈ O', (points x).Nodup ∧ (points x).countP (· ∈ coordDisc S.coord 3) = 1)
    (hOO' : O ⊆ O') (h2 : (points y).countP (· ∈ coordDisc S.coord 1) = 2)
    (hO : ∀ x : SymmetricProductSpace P.D.Surface P.D.d,
      points x = S.coord.point 0 ::ₘ (points y).filter (· ∉ coordDisc S.coord 1) → x ∈ O)
    (hp : ‖(discValues S.coord 1 y).prod‖ < t ^ 20) :
    y ∈ pairRegion S.coord β (t ^ 10) := by
  set r := (points y).filter (· ∉ coordDisc S.coord 1) with hr
  have hcard : Multiset.card ((points y).filter (· ∈ coordDisc S.coord 1)) = 2 :=
    (Multiset.countP_eq_card_filter _ _).symm.trans h2
  have hsum := congrArg Multiset.card (Multiset.filter_add_not (· ∈ coordDisc S.coord 1) (points y))
  rw [Multiset.card_add, hcard, card_points, ← hr] at hsum
  have hrc : Multiset.card (S.coord.point 0 ::ₘ r) = P.D.d := by
    rw [Multiset.card_cons]; omega
  obtain ⟨hn, hc3⟩ := hO' _ (hOO' (hO ⟨_, hrc⟩ rfl))
  change (S.coord.point 0 ::ₘ r).countP (· ∈ coordDisc S.coord 3) = 1 at hc3
  have h0 : S.coord.point 0 ∈ coordDisc S.coord 3 :=
    ⟨S.coord.point_mem 0, by simp [S.coord.coord_point]⟩
  rw [Multiset.countP_cons_of_pos _ h0] at hc3
  have hr3 := Multiset.countP_eq_zero.1 (Nat.succ_injective hc3)
  obtain ⟨a, b, hab⟩ := Multiset.card_eq_two.1 hcard
  have habm : ∀ x ∈ ({a, b} : Multiset P.D.Surface), x ∈ coordDisc S.coord 1 := fun x hx =>
    (Multiset.mem_filter.1 (hab.symm ▸ hx :
      x ∈ (points y).filter (· ∈ coordDisc S.coord 1))).2
  have ha := habm a (by simp)
  have hb := habm b (by simp)
  have hval : discValues S.coord 1 y = {S.coord.coord 0 a, S.coord.coord 0 b} := by
    rw [discValues, hab]; simp
  refine ⟨⟨{a, b}, by simp⟩, r, ?_, fun x hx => ?_, habm, ?_, ?_⟩
  · show points y = {a, b} + r
    rw [← hab]
    exact (Multiset.filter_add_not _ _).symm
  · intro hcl
    refine hr3 x hx ?_
    have hsub : closedBall (0 : ℂ) 2 ⊆ (S.coord.coord 0).target :=
      S.target ▸ closedBall_subset_ball (by norm_num)
    obtain ⟨w, hw, rfl⟩ := closure_minimal
      (fun x hx => show x ∈ (S.coord.coord 0).symm '' closedBall 0 2 from
        ⟨_, ball_subset_closedBall hx.2, (S.coord.coord 0).left_inv hx.1⟩)
      ((isCompact_closedBall _ _).image_of_continuousOn
        ((S.coord.coord 0).continuousOn_symm.mono hsub)).isClosed hcl
    refine ⟨(S.coord.coord 0).map_target (hsub hw), ?_⟩
    rw [mem_preimage, (S.coord.coord 0).right_inv (hsub hw), mem_ball_zero_iff]
    exact (mem_closedBall_zero_iff.1 hw).trans_lt (by norm_num)
  · refine or_iff_not_imp_left.2 fun hnd x hx => ?_
    have heq : a = b := by
      by_contra hne
      exact hnd (show ({a, b} : Multiset P.D.Surface).Nodup by simp [hne])
    subst heq
    have hxa : x = a := by simpa using (show x ∈ ({a, a} : Multiset P.D.Surface) from hx)
    subst hxa
    refine ⟨ha.1, mem_ball_zero_iff.2 (lt_of_not_ge fun hge => ?_)⟩
    rw [hval] at hp
    simp only [Multiset.insert_eq_cons, Multiset.prod_cons, Multiset.prod_singleton,
      norm_mul] at hp
    nlinarith [pow_pos hM.pos 10]
  · show pairSum β (({a, b} : Multiset P.D.Surface).map (S.coord.coord 0)) ∈ _
    rw [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      ← Multiset.insert_eq_cons, pairSum_pair, S.target, mem_ball_zero_iff]
    have hb01 : ∀ r, ‖((β r : ℝ) : ℂ)‖ ≤ 1 := fun r => by
      rw [Complex.norm_real, Real.norm_of_nonneg (hM.beta_mem r).1]
      exact (hM.beta_mem r).2
    refine lt_of_le_of_lt (norm_add_le _ _) ?_
    rw [norm_mul, norm_mul]
    nlinarith [mul_le_mul_of_nonneg_right (hb01 ‖S.coord.coord 0 b‖) (norm_nonneg (S.coord.coord 0 a)),
      mul_le_mul_of_nonneg_right (hb01 ‖S.coord.coord 0 a‖) (norm_nonneg (S.coord.coord 0 b)),
      mem_ball_zero_iff.1 ha.2, mem_ball_zero_iff.1 hb.2]

/-! ### Discs read on the quadrant -/

variable {x y' : (freePairData S.target S.disjoint h).addPair.Generator}
  {φ : WhitneyClass (torus (range ∘ (freePairData S.target S.disjoint h).addPair.lower))
    (torus (range ∘ (freePairData S.target S.disjoint h).addPair.upper)) x.1 y'.1}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace P.D.Surface (P.D.d + 1))}
  (hu : u ∈ moduliSpace 𝓘(ℝ, Fin (P.D.d + 1) → ℂ) J'
    (torus (range ∘ (freePairData S.target S.disjoint h).addPair.lower))
    (torus (range ∘ (freePairData S.target S.disjoint h).addPair.upper)) x.1 y'.1 φ)

omit hM in
/-- Holomorphic in the strip is holomorphic on the quadrant. -/
theorem differentiableOn_comp_diskExtension {Ω : Set ℂ} (hΩ : Ω ⊆ quadrant)
    {f : SymmetricProductSpace P.D.Surface (P.D.d + 1) → ℂ}
    (hf : DifferentiableOn ℂ (fun w => f (stripForm u (Complex.equivRealProdCLM w)))
      {w | w.re ∈ Ioo (0 : ℝ) 1 ∧ quadrantTime (Complex.equivRealProdCLM w) ∈ Ω})
    (hΩo : IsOpen Ω) :
    DifferentiableOn ℂ (fun z => f (diskExtension u (quadrantDisc z))) Ω := by
  intro z hz
  have hzq := hΩ hz
  have h0 : z ≠ 0 := fun h => by simp [h, quadrant] at hzq
  set L : ℂ → ℂ := fun z => 1 + (2 / Real.pi : ℝ) * Complex.I * Complex.log z with hL
  have hLe : ∀ y, Complex.equivRealProdCLM (L y) = stripTime y := fun y => rfl
  have hWo : IsOpen {w : ℂ | w.re ∈ Ioo (0 : ℝ) 1 ∧
      quadrantTime (Complex.equivRealProdCLM w) ∈ Ω} :=
    (isOpen_Ioo.preimage Complex.continuous_re).inter
      (hΩo.preimage (continuous_quadrantTime.comp Complex.equivRealProdCLM.continuous))
  have hLW : L z ∈ {w : ℂ | w.re ∈ Ioo (0 : ℝ) 1 ∧
      quadrantTime (Complex.equivRealProdCLM w) ∈ Ω} := by
    refine ⟨?_, ?_⟩
    · have := stripTime_mem_interior hzq
      rw [strip, interior_prod_eq, interior_Icc, interior_univ] at this
      exact this.1
    · rw [hLe, (quadrantTime_stripTime ⟨hzq.1.le, hzq.2.le⟩ h0).2]
      exact hz
  have hLd : DifferentiableAt ℂ L z :=
    (Complex.differentiableAt_log (Complex.mem_slitPlane_iff.2 (Or.inl hzq.1))).const_mul _
      |>.const_add _
  refine (((hf.differentiableAt (hWo.mem_nhds hLW)).comp z hLd).congr_of_eventuallyEq
    ?_).differentiableWithinAt
  filter_upwards [isOpen_quadrant.mem_nhds hzq] with y hy
  rw [diskExtension_quadrantDisc_eq u ⟨hy.1.le, hy.2.le⟩ fun h => by simp [h, quadrant] at hy,
    ← hLe]
  rfl

include hu

/-- **The inner value is holomorphic.** -/
theorem IsFreeNeckModel.differentiableOn_quadrant_value {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hΩq : Ω ⊆ quadrant)
    (h1 : ∀ z ∈ Ω, (points (diskExtension u (quadrantDisc z))).countP
      (· ∈ coordDisc S.coord (t ^ 6)) = 1)
    (hle : ∀ z ∈ Ω, ∀ a ∈ points (diskExtension u (quadrantDisc z)),
      a ∈ coordDisc S.coord (t ^ 6) → ‖S.coord.coord 0 a‖ ≤ t ^ 26) :
    DifferentiableOn ℂ
      (fun z => scaledInnerValue S.coord t (diskExtension u (quadrantDisc z))) Ω := by
  obtain ⟨hv, ⟨E, hE, -, hEn⟩, heq⟩ := Stab.exists_strip_facts A' hM.isPath hu
  set e := Complex.equivRealProdCLM
  refine differentiableOn_comp_diskExtension hΩq ?_ hΩ
  have hmem : ∀ w : ℂ, w.re ∈ Ioo (0 : ℝ) 1 → quadrantTime (e w) ∈ Ω →
      diskExtension u (quadrantDisc (quadrantTime (e w))) = stripForm u (e w) := fun w hw hwΩ => by
    rw [quadrantDisc_quadrantTime]
    rfl
  refine hM.differentiableOn_scaledInnerValue hv
    ((isOpen_Ioo.preimage Complex.continuous_re).inter
      (hΩ.preimage (continuous_quadrantTime.comp e.continuous))) (fun w hw => hw.1) ?_ ?_
    (fun w hw => hmem w hw.1 hw.2 ▸ h1 _ hw.2) (fun w hw => hmem w hw.1 hw.2 ▸ hle _ hw.2)
  · refine (hE.image e.symm).subset fun w hw => ⟨e w, ?_, e.symm_apply_apply w⟩
    by_contra hwE
    exact hw.2 (hEn (e w) ⟨Ioo_subset_Icc_self hw.1.1, mem_univ _⟩ hwE)
  · intro w hw p a b hl
    exact heq (e w) ⟨hw.1, mem_univ _⟩ p a b (by rwa [e.symm_apply_apply])

omit hu in
/-- The hypotheses of the pair functions in the strip. -/
theorem IsFreeNeckModel.pair_strip_facts
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin (P.D.d + 1) → ℂ) J'
      (torus (range ∘ (freePairData S.target S.disjoint h).addPair.lower))
      (torus (range ∘ (freePairData S.target S.disjoint h).addPair.upper)) x.1 y'.1 φ)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) :
    let e := Complex.equivRealProdCLM
    let W := {w : ℂ | w.re ∈ Ioo (0 : ℝ) 1 ∧ quadrantTime (e w) ∈ Ω}
    IsOpen W ∧ ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (P.D.d + 1) → ℂ) ∞ (stripForm u ∘ e) W ∧
      {w ∈ W | ¬ (points (stripForm u (e w))).Nodup}.Finite ∧
      (∀ w ∈ W, diskExtension u (quadrantDisc (quadrantTime (e w))) = stripForm u (e w)) ∧
      ∀ w ∈ W, ∀ (p : Fin (P.D.d + 1) → P.D.Surface) (a b : Fin (P.D.d + 1) → ℂ),
        IsVectorLift (stripForm u ∘ e) w p a b →
        J' w.re (SymmetricProductSpace.mk p) (mkDeriv p a) = mkDeriv p b := by
  intro e W
  obtain ⟨hv, ⟨E, hE, -, hEn⟩, heq⟩ := Stab.exists_strip_facts A' hM.isPath hu
  refine ⟨(isOpen_Ioo.preimage Complex.continuous_re).inter
      (hΩ.preimage (continuous_quadrantTime.comp e.continuous)),
    hv.contMDiffOn.comp e.toContinuousLinearMap.contMDiff.contMDiffOn fun w hw =>
      ⟨mem_univ _, Ioo_subset_Icc_self hw.1, mem_univ _⟩, ?_, fun w _ => ?_, fun w hw p a b hl => ?_⟩
  · refine (hE.image e.symm).subset fun w hw => ⟨e w, ?_, e.symm_apply_apply w⟩
    by_contra hwE
    exact hw.2 (hEn (e w) ⟨Ioo_subset_Icc_self hw.1.1, mem_univ _⟩ hwE)
  · rw [quadrantDisc_quadrantTime]
    rfl
  · exact heq (e w) ⟨hw.1, mem_univ _⟩ p a b (by rwa [e.symm_apply_apply])

/-- **The product is holomorphic.** -/
theorem IsFreeNeckModel.differentiableOn_quadrant_prod {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hΩq : Ω ⊆ quadrant)
    (h2 : ∀ z ∈ Ω, (points (diskExtension u (quadrantDisc z))).countP
      (· ∈ coordDisc S.coord 1) = 2)
    (hfr : ∀ z ∈ Ω, ∀ a ∈ points (diskExtension u (quadrantDisc z)),
      a ∈ coordDisc S.coord 1 ∨ a ∉ closure (coordDisc S.coord 1)) :
    DifferentiableOn ℂ (fun z => (discValues S.coord 1 (diskExtension u (quadrantDisc z))).prod)
      Ω := by
  obtain ⟨hW, hs, hfin, hmem, heq⟩ := hM.pair_strip_facts hu hΩ
  refine differentiableOn_comp_diskExtension hΩq
    (f := fun y => (discValues S.coord 1 y).prod) ?_ hΩ
  exact hM.differentiableOn_discProd (pow_le_one₀ hM.pos.le (by linarith [hM.lt_half]))
    (by norm_num) hW hs hfin (fun w hw _ => by
      convert (hmem w hw ▸ h2 _ hw.2 : _) using 2)
    (fun w hw => hmem w hw ▸ hfr _ hw.2) (fun w hw => Ioo_subset_Icc_self hw.1) heq

/-- **The sum is holomorphic.** -/
theorem IsFreeNeckModel.differentiableOn_quadrant_pairSum {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hΩq : Ω ⊆ quadrant)
    (h2 : ∀ z ∈ Ω, (points (diskExtension u (quadrantDisc z))).countP
      (· ∈ coordDisc S.coord 1) = 2)
    (hfr : ∀ z ∈ Ω, ∀ a ∈ points (diskExtension u (quadrantDisc z)),
      a ∈ coordDisc S.coord 1 ∨ a ∉ closure (coordDisc S.coord 1))
    (hO : ∀ z ∈ Ω, ∀ x : SymmetricProductSpace P.D.Surface P.D.d,
      points x = S.coord.point 0 ::ₘ
        (points (diskExtension u (quadrantDisc z))).filter (· ∉ coordDisc S.coord 1) → x ∈ O)
    {C₁ C₂ : ℝ} (hC₁ : 2 * t ≤ C₁) (hC₂ : t * C₂ ≤ 1)
    (hlo : ∀ z ∈ Ω, C₁ * t ^ 40 ≤
      ‖(discValues S.coord 1 (diskExtension u (quadrantDisc z))).prod‖)
    (hhi : ∀ z ∈ Ω, ‖(discValues S.coord 1 (diskExtension u (quadrantDisc z))).prod‖ ≤
      C₂ * t ^ 40) :
    DifferentiableOn ℂ
      (fun z => pairSum β (discValues S.coord 1 (diskExtension u (quadrantDisc z)))) Ω := by
  obtain ⟨hW, hs, hfin, hmem, heq⟩ := hM.pair_strip_facts hu hΩ
  refine differentiableOn_comp_diskExtension hΩq
    (f := fun y => pairSum β (discValues S.coord 1 y)) ?_ hΩ
  exact hM.differentiableOn_discPairSum (pow_le_one₀ hM.pos.le (by linarith [hM.lt_half]))
    (by norm_num) hW hs hfin (fun w hw _ => by
      convert (hmem w hw ▸ h2 _ hw.2 : _) using 2)
    (fun w hw => hmem w hw ▸ hfr _ hw.2) (fun w hw => Ioo_subset_Icc_self hw.1) heq
    (fun w hw => hmem w hw ▸ hO _ hw.2) hC₁ hC₂ (fun w hw => hmem w hw ▸ hlo _ hw.2)
    (fun w hw => hmem w hw ▸ hhi _ hw.2)

end FloerAnalysis.Link

end

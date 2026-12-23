/-
The normal form of a plane sum, with the isotopies that carry the components off the plane.
-/
import Canon.Bridge.Proofs.Knot.PlaneSumSide
import Canon.Other.Proofs.Lemmas.Knot.PlaneSum.RoundLegs

/-!
# Round legs, carrying the other components

A plane sum of knots is brought to round legs by isotopies of its three knots which agree on given
closed sets of the two open half-spaces. Applied to the components that meet the plane, this
brings a plane sum of links to normal form.

## Main results

* `Canon.Knot.exists_normalForm_move`
-/

noncomputable section

open scoped ContDiff Topology
open Set Real Filter Function

namespace Canon.Knot

open CapMoves

/-- A knot in standard position at the plane: its summands and it are isotopic to a plane sum in
normal form, whose sum is the knot moved by an isotopy keeping the first coordinate and
reparametrised; the isotopies of the summands agree with it on given closed sets of their
sides. -/
theorem exists_normalForm_move_of_standard {M M₁ M₂ : Knot} {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 8)
    (hMx : ∀ t, |(|t| - 1 / 4)| ≤ δ → M.curve t 0 = unknot.curve t 0)
    (hpos : ∀ t, |t| < 1 / 4 → 0 < M.curve t 0)
    (hneg : ∀ t, 1 / 4 < |t| → |t| ≤ 1 / 2 → M.curve t 0 < 0)
    (hy : M.curve (-(1 / 4)) 1 < M.curve (1 / 4) 1)
    (h₁ : Link.IsPlanarClosure (-1) M₁.1 M.1) (h₂ : Link.IsPlanarClosure 1 M₂.1 M.1)
    {F₁ F₂ : Set (EuclideanSpace ℝ (Fin 3))} (hF₁ : IsClosed F₁) (hF₁' : ∀ x ∈ F₁, x 0 < 0)
    (hF₂ : IsClosed F₂) (hF₂' : ∀ x ∈ F₂, 0 < x 0) :
    ∃ (A B L : Knot) (δ' : ℝ) (ψ Φ₁ Φ₂ : AmbientIsotopy) (g g₁ g₂ : CircleReparam),
      (∀ t, Φ₁.toFun 1 (M₁.curve (g₁.toFun t)) = A.curve t) ∧
      (∀ t, Φ₂.toFun 1 (M₂.curve (g₂.toFun t)) = B.curve t) ∧
      (∀ p ∈ F₁, Φ₁.toFun 1 p = ψ.toFun 1 p) ∧ (∀ p ∈ F₂, Φ₂.toFun 1 p = ψ.toFun 1 p) ∧
      (∀ p, ψ.toFun 1 p 0 = p 0) ∧
      (∀ t, L.curve t = ψ.toFun 1 (M.curve (g.toFun t))) ∧ Tie.IsNormalForm A B L δ' := by
  have hq : |(1 / 4 : ℝ)| = 1 / 4 := abs_of_pos (by norm_num)
  -- the turned knot is in standard position too
  have hTx : ∀ t, |(|t| - 1 / 4)| ≤ δ → (turned M).curve t 0 = unknot.curve t 0 := fun t ht => by
    obtain ⟨s, hs, hs2, hK⟩ := exists_add_half (t := t) (by linarith [(abs_le.1 ht).2])
    have := congrArg (· 0) (unknot_add_half t)
    simp only [halfTurn_apply, PiLp.toLp_apply, Matrix.cons_val_zero, hK unknot] at this
    rw [turned_curve_zero, hK M, hMx s (by rwa [hs, show 1 / 2 - |t| - 1 / 4 = -(|t| - 1 / 4) by
      ring, abs_neg]), this]
  have hTpos : ∀ t, |t| < 1 / 4 → 0 < (turned M).curve t 0 := fun t ht => by
    obtain ⟨s, hs, hs2, hK⟩ := exists_add_half (t := t) (by linarith)
    rw [turned_curve_zero, hK M]
    linarith [hneg s (by linarith) hs2]
  have hTneg : ∀ t, 1 / 4 < |t| → |t| ≤ 1 / 2 → (turned M).curve t 0 < 0 := fun t ht ht' => by
    obtain ⟨s, hs, hs2, hK⟩ := exists_add_half ht'
    rw [turned_curve_zero, hK M]
    linarith [hpos s (by linarith)]
  have hTy : (turned M).curve (-(1 / 4)) 1 < (turned M).curve (1 / 4) 1 := by
    rw [turned_curve, turned_curve, halfTurn_apply, halfTurn_apply,
      show -(1 / 4) + 1 / 2 = (1 / 4 : ℝ) by ring,
      show M.curve (1 / 4 + 1 / 2) = M.curve (-(1 / 4)) by
        rw [← M.periodic_curve (-(1 / 4))]; congr 1; ring]
    simpa using hy
  have hT : Link.IsPlanarClosure (-1) (turned M₂).1 (turned M).1 := by
    have := isPlanarClosure_move halfTurn (e := -1) (by norm_num)
      (fun p => by rw [halfTurn_apply]; simp)
      (fun p hp => by rw [halfTurn_apply]; simpa using hp) h₂
    rw [one_mul] at this
    exact isPlanarClosure_reparam _ _ this
  have hFclosed : IsClosed (halfTurn.toFun 1 '' F₂) := by
    rw [image_eq_preimage_of_inverse (halfTurn.left_inv 1) (halfTurn.right_inv 1)]
    exact hF₂.preimage (halfTurn.smooth_inv_at 1).continuous
  have hFneg : ∀ x ∈ halfTurn.toFun 1 '' F₂, x 0 < 0 := by
    rintro _ ⟨p, hp, rfl⟩
    rw [halfTurn_apply]
    simpa using hF₂' p hp
  obtain ⟨η, hA, hB, hηM, hηT⟩ :=
    ((exists_leftSummand_move hδ hδ' hMx hpos hneg hy h₁ hF₁ hF₁').and
    ((exists_leftSummand_move hδ hδ' hTx hTpos hTneg hTy hT hFclosed hFneg).and
    ((eventually_isStraightenable M hy).and
    (eventually_isStraightenable (turned M) hTy)))).exists
  obtain ⟨ψ, hψ⟩ := exists_ambientIsotopy_straighten hηM
  obtain ⟨χ, hχ⟩ := exists_ambientIsotopy_straighten hηT
  obtain ⟨A, δA, g₁, Φ₁, hδA, hδA', hA1, hA2, hAC, hAneg, hAr⟩ := hA ψ hψ
  obtain ⟨C, δC, gC, ΦC, hδC, hδC', hC1, hC2, hCC, hCneg, hCr⟩ := hB χ hχ
  set B := turned C
  set d := min δA δC
  have hd : 0 < d := lt_min hδA hδC
  have fact : ∀ (t : ℝ), ∃ u, |u| ≤ 1 / 2 ∧ ‖(t : UnitAddCircle)‖ = |u| ∧
      ∀ K : Knot, K.curve t = K.curve u := fun t =>
    ⟨t - round t, abs_sub_round t, UnitAddCircle.norm_eq, fun K => by
      simpa using (K.periodic_curve.sub_int_mul_eq (x := t) (n := round t)).symm⟩
  have nA : ∀ t : ℝ, ‖(t : UnitAddCircle)‖ ≤ 1 / 4 + d → A.curve t = unknot.curve t :=
      fun t ht => by
    obtain ⟨u, -, hu, hK⟩ := fact t
    rw [hK A, hK unknot, hAC u (by linarith [min_le_left δA δC])]
  have nA' : ∀ t : ℝ, 1 / 4 < ‖(t : UnitAddCircle)‖ → A.curve t 0 < 0 := fun t ht => by
    obtain ⟨u, hu2, hu, hK⟩ := fact t
    rw [hK A]; exact hAneg u (hu ▸ ht) hu2
  have nB : ∀ t : ℝ, 1 / 4 - d ≤ ‖(t : UnitAddCircle)‖ → B.curve t = unknot.curve t :=
      fun t ht => by
    obtain ⟨u, hu2, hu, hK⟩ := fact t
    obtain ⟨s, hs, -, hs'⟩ := exists_add_half hu2
    rw [hK B, hK unknot, turned_curve, ← unknot_add_half, hs' C, hs' unknot,
      hCC s (by linarith [min_le_right δA δC])]
  have nB' : ∀ t : ℝ, ‖(t : UnitAddCircle)‖ < 1 / 4 → 0 < B.curve t 0 := fun t ht => by
    obtain ⟨u, hu2, hu, hK⟩ := fact t
    obtain ⟨s, hs, hs2, hs'⟩ := exists_add_half hu2
    rw [hK B, turned_curve_zero, hs' C]
    linarith [hCneg s (by linarith) hs2]
  obtain ⟨L, hLB, hLA⟩ := exists_glue hd nA nA' nB nB'
  set N := M.move ψ
  have hN0 : ∀ t, N.curve t 0 = M.curve t 0 := fun t => by
    rw [move_curve_apply, hψ, straightenMap_zero]
  -- the straightened knot and the glued one have the same points
  have hBr : range B.curve ∩ {p | 0 < p 0} = range N.curve ∩ {p | 0 < p 0} := by
    have e : ∀ K : Knot, range (turned K).curve ∩ {p | 0 < p 0} =
        halfTurn.toFun 1 '' (range K.curve ∩ {p | p 0 < 0}) := fun K => by
      rw [turned, range_reparam, range_move]
      ext p
      constructor
      · rintro ⟨⟨q, hq, rfl⟩, hp⟩
        rw [mem_ofPred_eq, halfTurn_apply] at hp
        exact ⟨q, ⟨hq, by simpa using hp⟩, rfl⟩
      · rintro ⟨q, ⟨hq, (hp : q 0 < 0)⟩, rfl⟩
        exact ⟨⟨q, hq, rfl⟩, by rw [mem_ofPred_eq, halfTurn_apply]; simpa using hp⟩
    rw [e, hCr, ← e ((turned M).move χ)]
    congr 1
    rw [turned, range_reparam, range_move, range_move, turned, range_reparam, range_move,
      range_move, ← image_comp, ← image_comp]
    refine image_congr fun q _ => ?_
    simp only [comp_apply]
    rw [hχ, straightenMap_turned hηM, halfTurn_halfTurn, hψ]
  have hN4 : ∀ s, |s| = 1 / 4 → N.curve s = unknot.curve s := fun s hs => by
    rw [move_curve_apply, hψ]
    refine straightenMap_eq_unknot hηM (by linarith) (hMx s (by rw [hs]; simpa using hδ.le)) ?_
    rw [hMx s (by rw [hs]; simpa using hδ.le)]
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 4)).1 hs with rfl | rfl
    · rw [unknot_quarter.1]; simp; linarith [hηM.1]
    · rw [unknot_quarter.2]; simp; linarith [hηM.1]
  have hL4 : ∀ s, |s| = 1 / 4 → L.curve s = unknot.curve s := fun s hs => by
    have hn := Tie.norm_coe_of_abs_le (s := s) (by linarith)
    rw [hLA s (by linarith), nA s (by linarith)]
  have hLr : range L.curve = range N.curve := by
    apply Subset.antisymm
    · rintro _ ⟨t, rfl⟩
      obtain ⟨u, hu2, hu, hK⟩ := fact t
      rcases lt_trichotomy |u| (1 / 4) with h | h | h
      · rw [hLB t (by linarith)]
        exact (hBr.le ⟨mem_range_self t, nB' t (hu.trans_lt h)⟩).1
      · rw [hK L, hL4 u h, ← hN4 u h]; exact mem_range_self u
      · rw [hLA t (by linarith)]
        exact (hAr.le ⟨mem_range_self t, nA' t (h.trans_eq hu.symm)⟩).1
    · rintro _ ⟨t, rfl⟩
      obtain ⟨u, hu2, hu, hK⟩ := fact t
      rw [hK N]
      rcases lt_trichotomy |u| (1 / 4) with h | h | h
      · obtain ⟨⟨s, hs⟩, (hp : 0 < N.curve u 0)⟩ :=
          hBr.symm.le ⟨mem_range_self u, by rw [mem_ofPred_eq, hN0]; exact hpos u h⟩
        refine ⟨s, (hLB s ?_).trans hs⟩
        by_contra hlt
        rw [← hs, nB s (by linarith)] at hp
        exact (circle_curve_zero_sign s).2 (not_le.1 hlt) |>.not_gt hp
      · exact ⟨u, (hL4 u h).trans (hN4 u h).symm⟩
      · obtain ⟨⟨s, hs⟩, (hp : N.curve u 0 < 0)⟩ :=
          hAr.symm.le ⟨mem_range_self u, by rw [mem_ofPred_eq, hN0]; exact hneg u h hu2⟩
        refine ⟨s, (hLA s ?_).trans hs⟩
        by_contra hlt
        rw [← hs, nA s (by linarith)] at hp
        exact (circle_curve_zero_sign s).1 (not_le.1 hlt) |>.not_gt hp
  have hray : SameRay ℝ (deriv N.curve (1 / 4)) (deriv L.curve (1 / 4)) := by
    have hh : ∀ J : Knot, (∀ᶠ t in 𝓝 (1 / 4 : ℝ), J.curve t = unknot.curve t) →
        deriv J.curve (1 / 4) = deriv unknot.curve (1 / 4) :=
      fun J h => Filter.EventuallyEq.deriv_eq h
    rw [hh N ?_, hh L ?_]
    · filter_upwards [Metric.ball_mem_nhds (1 / 4 : ℝ) hd] with t ht
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
      have := min_le_left δA δC
      have ht0 : 0 ≤ t := by linarith
      have hn := Tie.norm_coe_of_abs_le (s := t) (by rw [abs_of_nonneg ht0]; linarith)
      rw [abs_of_nonneg ht0] at hn
      rcases le_or_gt t (1 / 4) with h | h
      · rw [hLB t (by linarith), nB t (by linarith)]
      · rw [hLA t (by linarith), nA t (by linarith)]
    · have hx : ∀ᶠ t in 𝓝 (1 / 4 : ℝ), |M.curve t 0| < η / 2 :=
        (M.contDiff_curve_apply 0).continuous.abs.continuousAt.eventually_lt_const (by
          change |M.curve (1 / 4) 0| < η / 2
          rw [hMx _ (by rw [hq]; simpa using hδ.le), unknot_quarter.1]
          simp; linarith [hηM.1])
      filter_upwards [hx, Metric.ball_mem_nhds (1 / 4 : ℝ) hδ] with t h1 h2
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at h2
      have ht0 : 0 ≤ t := by linarith
      rw [move_curve_apply, hψ, straightenMap_eq_unknot hηM (by rw [abs_of_nonneg ht0]; linarith)
        (hMx t (by rw [abs_of_nonneg ht0]; exact abs_le.2 ⟨by linarith, by linarith⟩)) h1.le]
  obtain ⟨g, hg⟩ := exists_reparam_eq_of_range_eq hLr ((hL4 _ hq).trans (hN4 _ hq).symm) hray.symm
  refine ⟨A, B, L, d, ψ, Φ₁, (halfTurn.trans ΦC).trans halfTurn, g, g₁,
    ((CircleReparam.shift (1 / 2)).trans gC).trans (CircleReparam.shift (1 / 2)), hA1, fun t => ?_,
    hA2, fun p hp => ?_,
    fun p => by rw [hψ, straightenMap_zero], fun t => by rw [hg, move_curve_apply],
    hd, (min_le_left _ _).trans hδA', nA, nA', nB, nB', hLB, hLA⟩
  · change halfTurn.toFun 1 (ΦC.toFun 1 (halfTurn.toFun 1 _)) = (turned C).curve t
    rw [turned_curve, ← hC1, turned_curve]
    rfl
  · change halfTurn.toFun 1 (ΦC.toFun 1 (halfTurn.toFun 1 p)) = _
    rw [hC2 _ (mem_image_of_mem _ hp), hχ, straightenMap_turned hηM, halfTurn_halfTurn, hψ]

/-- A plane sum is moved to normal form by an isotopy keeping the first coordinate and a
reparametrisation, and the summands by isotopies that agree with it on given closed sets of
their sides. -/
theorem exists_normalForm_move {M₁ M₂ M : Knot} (h : Link.IsPlaneSum M₁.1 M₂.1 M.1)
    {F₁ F₂ : Set (EuclideanSpace ℝ (Fin 3))} (hF₁ : IsClosed F₁) (hF₁' : ∀ x ∈ F₁, x 0 < 0)
    (hF₂ : IsClosed F₂) (hF₂' : ∀ x ∈ F₂, 0 < x 0) :
    ∃ (A B L : Knot) (δ : ℝ) (χ Φ₁ Φ₂ : AmbientIsotopy) (g g₁ g₂ : CircleReparam),
      (∀ t, Φ₁.toFun 1 (M₁.curve (g₁.toFun t)) = A.curve t) ∧
      (∀ t, Φ₂.toFun 1 (M₂.curve (g₂.toFun t)) = B.curve t) ∧
      (∀ p ∈ F₁, Φ₁.toFun 1 p = χ.toFun 1 p) ∧ (∀ p ∈ F₂, Φ₂.toFun 1 p = χ.toFun 1 p) ∧
      (∀ p, χ.toFun 1 p 0 = p 0) ∧
      (∀ t, L.curve t = χ.toFun 1 (M.curve (g.toFun t))) ∧ Tie.IsNormalForm A B L δ := by
  obtain ⟨hn, ht, hc₁, hc₂⟩ := isPlaneSum_iff.1 h
  obtain ⟨a, b, hab, hba, ha, hb, ha', hb', hpos, hneg⟩ := exists_updown M hn ht
  obtain ⟨g, ga, gb, δ₀, hδ₀, hgx⟩ := M.exists_reparam_crossing hab hba ha hb ha' hb'
  set N := M.reparam g
  set δ := min δ₀ (1 / 8)
  have hδ : 0 < δ := lt_min hδ₀ (by norm_num)
  have hNx : ∀ t, |(|t| - 1 / 4)| ≤ δ → N.curve t 0 = unknot.curve t 0 := fun t ht =>
    hgx t (ht.trans (min_le_left _ _))
  have hNpos : ∀ t, |t| < 1 / 4 → 0 < N.curve t 0 := fun t ht =>
    hpos _ ⟨ga ▸ g.strictMono (abs_lt.1 ht).1, gb ▸ g.strictMono (abs_lt.1 ht).2⟩
  have hNneg : ∀ t, 1 / 4 < |t| → |t| ≤ 1 / 2 → N.curve t 0 < 0 := fun t ht ht' => by
    have key : ∀ u ∈ Ioo (1 / 4 : ℝ) (-(1 / 4) + 1), M.curve (g.toFun u) 0 < 0 := fun u hu =>
      hneg _ ⟨gb ▸ g.strictMono hu.1, by rw [← ga, ← g.map_add_one]; exact g.strictMono hu.2⟩
    rw [reparam_curve]
    rcases abs_choice t with e | e <;> rw [e] at ht ht'
    · exact key t ⟨ht, by linarith⟩
    · have := key (t + 1) ⟨by linarith, by linarith⟩
      rwa [g.map_add_one, M.periodic_curve] at this
  have N₁ := isPlanarClosure_reparam .id g hc₁
  have N₂ := isPlanarClosure_reparam .id g hc₂
  -- the crossings differ in `y` only
  obtain ⟨hr₁, -, hz₁, -⟩ := isPlanarClosure_iff.1 N₁
  have hz : ∀ s, |s| = 1 / 4 → N.curve s 2 = 0 := fun s hs => by
    have hs0 : N.curve s 0 = 0 := by
      rw [hNx s (by rw [hs]; simpa using hδ.le)]
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 4)).1 hs with rfl | rfl
      · rw [unknot_quarter.1]; simp
      · rw [unknot_quarter.2]; simp
    have hF : ∃ F : Filter ℝ, F.NeBot ∧ F ≤ 𝓝 s ∧ ∀ᶠ t in F, N.curve t 0 < 0 := by
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 4)).1 hs with rfl | rfl
      · refine ⟨𝓝[>] (1 / 4), inferInstance, nhdsWithin_le_nhds, ?_⟩
        filter_upwards [Ioo_mem_nhdsGT (show (1 / 4 : ℝ) < 1 / 2 by norm_num)] with t ht
        exact hNneg t (ht.1.trans_le (le_abs_self t))
          (abs_le.2 ⟨by linarith [ht.1], ht.2.le⟩)
      · refine ⟨𝓝[<] (-(1 / 4)), inferInstance, nhdsWithin_le_nhds, ?_⟩
        filter_upwards [Ioo_mem_nhdsLT (show -(1 / 2 : ℝ) < -(1 / 4) by norm_num)] with t ht
        exact hNneg t (lt_of_lt_of_le (by linarith [ht.2]) (neg_le_abs t))
          (abs_le.2 ⟨ht.1.le, by linarith [ht.2]⟩)
    obtain ⟨F, hFne, hF1, hF2⟩ := hF
    obtain ⟨u, c, -, hu, -⟩ := exists_param_at_crossing N₁ hF1 hF2
    rw [← hu]
    exact hz₁ u (by rw [hu, hs0]; simp)
  have hy : N.curve (-(1 / 4)) 1 ≠ N.curve (1 / 4) 1 := fun e => by
    have he : N.curve (-(1 / 4)) = N.curve (1 / 4) := by
      have hq : |(1 / 4 : ℝ)| = 1 / 4 := abs_of_pos (by norm_num)
      ext k; fin_cases k
      · change N.curve (-(1 / 4)) 0 = N.curve (1 / 4) 0
        rw [hNx _ (by rw [abs_neg, hq]; simpa using hδ.le), hNx _ (by rw [hq]; simpa using hδ.le),
          unknot_quarter.1, unknot_quarter.2]
        simp
      · exact e
      · exact (hz _ (by rw [abs_neg, hq])).trans (hz _ hq).symm
    obtain ⟨-, k, hk⟩ := N.1.eq_imp _ _ _ _ he
    have h1 : ((0 : ℤ) : ℝ) < k := by push_cast; linarith
    have h2 : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
    rw [Int.cast_lt] at h1 h2
    omega
  rcases hy.lt_or_gt with hy | hy
  · obtain ⟨A, B, L, d, ψ, Φ₁, Φ₂, k, k₁, k₂, a1, a2, b1, b2, hψ, a3, a4⟩ :=
      exists_normalForm_move_of_standard hδ (min_le_right _ _) hNx hNpos hNneg hy N₁ N₂
        hF₁ hF₁' hF₂ hF₂'
    exact ⟨A, B, L, d, ψ, Φ₁, Φ₂, k.trans g, k₁, k₂, a1, a2, b1, b2, hψ, a3, a4⟩
  · -- turn about the first axis
    have r0 : ∀ p, (rotate π).toFun 1 p = !₂[p 0, -p 1, -p 2] := fun p => by
      rw [rotate_apply]; ext k; fin_cases k <;> simp
    have r1 : ∀ p, (rotate π).toFun 1 p 0 = 1 * p 0 := fun p => by rw [r0]; simp
    have r2 : ∀ p, p 2 = 0 → (rotate π).toFun 1 p 2 = 0 := fun p hp => by rw [r0]; simp [hp]
    have h0 : ∀ t, (N.move (rotate π)).curve t 0 = N.curve t 0 := fun t => by
      rw [move_curve_apply, r1, one_mul]
    have hrot : ∀ F : Set (EuclideanSpace ℝ (Fin 3)), IsClosed F →
        IsClosed ((rotate π).toFun 1 '' F) := fun F hF => by
      rw [image_eq_preimage_of_inverse ((rotate π).left_inv 1) ((rotate π).right_inv 1)]
      exact hF.preimage ((rotate π).smooth_inv_at 1).continuous
    obtain ⟨A, B, L, d, ψ, Φ₁, Φ₂, k, k₁, k₂, a1, a2, b1, b2, hψ, a3, a4⟩ :=
      exists_normalForm_move_of_standard hδ (min_le_right _ _)
      (M := N.move (rotate π)) (fun t ht => by rw [h0]; exact hNx t ht)
      (fun t ht => by rw [h0]; exact hNpos t ht) (fun t h h' => by rw [h0]; exact hNneg t h h')
      (by rw [move_curve_apply, move_curve_apply, r0, r0]; simpa using hy)
      (by simpa using isPlanarClosure_move (rotate π) (one_mul 1) r1 r2 N₁)
      (by simpa using isPlanarClosure_move (rotate π) (one_mul 1) r1 r2 N₂)
      (hrot F₁ hF₁) (by rintro _ ⟨p, hp, rfl⟩; rw [r1, one_mul]; exact hF₁' p hp)
      (hrot F₂ hF₂) (by rintro _ ⟨p, hp, rfl⟩; rw [r1, one_mul]; exact hF₂' p hp)
    refine ⟨A, B, L, d, (rotate π).trans ψ, (rotate π).trans Φ₁, (rotate π).trans Φ₂, k.trans g,
      k₁, k₂, fun t => ?_, fun t => ?_, fun p hp => b1 _ (mem_image_of_mem _ hp),
      fun p hp => b2 _ (mem_image_of_mem _ hp), fun p => ?_, fun t => ?_, a4⟩
    · rw [← a1 t]; rfl
    · rw [← a2 t]; rfl
    · change ψ.toFun 1 ((rotate π).toFun 1 p) 0 = _
      rw [hψ, r1, one_mul]
    · rw [a3 t, move_curve_apply]; rfl

end Canon.Knot

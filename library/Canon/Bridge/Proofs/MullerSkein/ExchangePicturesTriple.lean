import Canon.Bridge.Proofs.MullerSkein.ExchangePictures
import Canon.Lemmas.Skein.MullerExchange.ReturnArc
import Canon.Lemmas.Skein.TanglePieceCount

/-!
# Resolving the crossed picture in an exchange box

A tangle which in an exchange box is the crossed picture is the first member of a skein triple.
One smoothing has a trivial arc at the marked point and so is `0`; the other is, in the box, the
straight picture with the end of slope `-1` above.  Hence the class of the tangle is `q⁻¹` times
the class of the tangle with that picture.

## Main results

* `Canon.MarkedSurface.ExchangeBox.exists_mk_crossPicture_eq`;
* `Canon.MarkedSurface.ExchangeBox.mk_picTangle_crossPicture`: for the tangles of the pictures.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.MarkedSurface.ExchangeBox

open ShiftBoxes (arcOf arcOf_isArc ArcIndex)
open _root_.Skein (crossModel standardBall crossStrands crossCap bandSystemSet)
open _root_.Skein.MullerExchange (pinch arcBox)
open _root_.Skein.HalfPlaneBand (pt pt_val_zero pt_val_one)

variable {S : MarkedSurface} {L : Link S} {h : Fin L.numCurves → ℝ → ℝ} {a b : L.ends}
  (B : ExchangeBox L h a b) {r : ℝ}

/-- A pinched point with small coordinates lies in the part of the box which the rest avoids. -/
lemma pinch_mem_box {p : EuclideanHalfSpace 2 × ℝ} (h0 : p.1.1 0 ≤ 7 / 4) (h1 : |p.1.1 1| ≤ 2)
    (h2 : |p.2| ≤ 3) : pinch B.chart 1 0 r p ∈
      B.boxMap r '' {p | p.1.1 0 < 3 ∧ |p.1.1 1| ≤ 8 ∧ |p.2| ≤ 3} := by
  refine ⟨(pt (p.1.1 0) (p.1.1 0 * p.1.1 1), p.2), ⟨?_, ?_, h2⟩, (B.pinch_eq_boxMap p).symm⟩
  · rw [pt_val_zero, max_eq_left p.1.2]
    linarith
  · rw [pt_val_one, abs_mul, abs_of_nonneg p.1.2]
    nlinarith [abs_nonneg (p.1.1 1)]

/-- The ball of the crossing lies in the middle of the box. -/
lemma crossModel_mem_middle {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ standardBall) :
    1 ≤ (crossModel p).1.1 0 ∧ (crossModel p).1.1 0 ≤ 7 / 4 ∧ |(crossModel p).1.1 1| ≤ 2 ∧
      |(crossModel p).2| ≤ 3 := by
  obtain ⟨e0, e1, e2⟩ := _root_.Skein.crossModel_val hp
  obtain ⟨h0, h0'⟩ := abs_le.1 (hp 0)
  obtain ⟨h1, h1'⟩ := abs_le.1 (hp 1)
  refine ⟨by rw [e0]; linarith, by rw [e0]; linarith, ?_, e2 ▸ hp 2⟩
  rw [e1]
  refine (_root_.Skein.abs_twistCoord_lt _ _).le.trans ?_
  rw [Real.sqrt_le_left (by norm_num)]
  norm_num

/-- The cap left by the crossing, up to `x = 3`, lies in a compact set away from the arc. -/
lemma crossCap_subset_compact :
    crossCap ∩ {p | p.1.1 0 ≤ 3} ⊆ (fun v : (ℝ × ℝ) × ℝ => (pt v.1.1 v.1.2, v.2)) ''
      ((Icc (23 / 16) 3 ×ˢ Icc (-2) 2) ×ˢ Icc (-1) 1) := by
  rintro p ⟨⟨s, h0, h1, h2⟩, h3⟩
  refine ⟨((p.1.1 0, p.1.1 1), p.2), ⟨⟨⟨?_, h3⟩, abs_le.1 ?_⟩, abs_le.1 (h2.trans ?_)⟩,
    Prod.ext (_root_.Skein.halfPlane_ext ?_ ?_) rfl⟩
  · linarith [_root_.Skein.one_le_smoothAbs s]
  · rw [h1]
    refine (_root_.Skein.abs_twistCoord_lt _ _).le.trans ?_
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  · norm_num
  · rw [pt_val_zero, max_eq_left p.1.2]
  · rw [pt_val_one]

/-- **The resolution of the crossed picture.**  A tangle with the points of a closed set off the
inner box and of the crossed picture, whose parametrisation runs affinely through both ribbons
near the crossing, has `q⁻¹` times the class of a tangle with the same points off the box and the
picture with the end of slope `-1` above. -/
theorem exists_mk_crossPicture_eq (hr : 0 < r) {W : Set (S.carrier × ℝ)} (hWc : IsClosed W)
    (hW : Disjoint W (B.boxMap r '' {p | p.1.1 0 < 3 ∧ |p.1.1 1| ≤ 8 ∧ |p.2| ≤ 3}))
    {T : _root_.Skein.MarkedTangle (𝓡∂ 2) (S.marked : Set S.carrier)} {n m : ℕ}
    {c : Fin n → ℝ × ℝ → S.carrier × ℝ} {a' : Fin m → ℝ × ℝ → S.carrier × ℝ}
    (hp : _root_.Skein.IsTangleParam (𝓡∂ 2) (S.marked : Set S.carrier) c a')
    (hT : T.1.1 = bandSystemSet c a')
    (hset : T.1.1 = W ∪ B.boxMap r '' crossPicture.ribbons)
    (hrun : ∀ k : Bool, ∃ (j : Fin m) (so co : ℝ), co ≠ 0 ∧ ∀ x ∈ Icc (1 : ℝ) (7 / 4),
      ∀ s ∈ Icc (-1 : ℝ) 1, so + co * x ∈ Icc (0 : ℝ) 1 ∧
        a' j (so + co * x, s) = B.boxMap r
          (pt x (x * crossPicture.slope k x), crossPicture.height k x + s / 4))
    (A : Type*) [CommRing A] (q : Aˣ) :
    ∃ T' : _root_.Skein.MarkedTangle (𝓡∂ 2) (S.marked : Set S.carrier),
      T'.1.1 = W ∪ B.boxMap r '' posPicture.ribbons ∧
      _root_.Skein.MullerSkein.mk (_root_.Manifold.Orientation.ofOther S.orientation)
          (S.marked : Set S.carrier) A q T =
        ((q⁻¹ : Aˣ) : A) •
          _root_.Skein.MullerSkein.mk (_root_.Manifold.Orientation.ofOther S.orientation)
            (S.marked : Set S.carrier) A q T' := by
  let M : Set (EuclideanHalfSpace 2 × ℝ) := crossModel '' standardBall
  have hdisc := B.isOrientedHalfDisc
  have hpos : ∀ p ∈ M, 0 < p.1.1 0 := by
    rintro _ ⟨p, hp, rfl⟩
    linarith [(crossModel_mem_middle hp).1]
  have hMK : M ⊆ {p | p.1.1 0 ≤ 3} := by
    rintro _ ⟨p, hp, rfl⟩
    exact (crossModel_mem_middle hp).2.1.trans (by norm_num)
  have hMW : ∀ p ∈ M, pinch B.chart 1 0 r p ∉ W := by
    rintro _ ⟨p, hp, rfl⟩ hmem
    obtain ⟨-, h0, h1, h2⟩ := crossModel_mem_middle hp
    exact disjoint_left.1 hW hmem (B.pinch_mem_box h0 h1 h2)
  rw [← B.pinch_crossStrands] at hset
  have hφimg : ∀ s : Set (EuclideanSpace ℝ (Fin 3)),
      (fun p => pinch B.chart 1 0 r (crossModel p)) '' s =
        pinch B.chart 1 0 r '' (crossModel '' s) :=
    fun s => (image_image _ _ _).symm
  -- in the ball: the standard crossing
  have hball : T.1.1 ∩ (fun p => pinch B.chart 1 0 r (crossModel p)) '' standardBall =
      (fun p => pinch B.chart 1 0 r (crossModel p)) ''
        (_root_.Skein.ribbonCrossing ∩ standardBall) := by
    rw [hφimg, hφimg, hset, ← _root_.Skein.crossStrands_inter_image_crossModel]
    ext y
    constructor
    · rintro ⟨hy | ⟨p, ⟨hp, -⟩, e⟩, x, hx, rfl⟩
      · exact absurd hy (hMW x hx)
      · exact ⟨x, ⟨B.eq_of_pinch_eq hr (hpos x hx) e ▸ hp, hx⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hxM⟩, rfl⟩
      exact ⟨Or.inr ⟨x, ⟨hx, hMK hxM⟩, rfl⟩, x, hxM, rfl⟩
  -- replacing the ball by a smoothing
  have hsurg : ∀ s ⊆ M, T.1.1 \ pinch B.chart 1 0 r '' M ∪ pinch B.chart 1 0 r '' s =
      W ∪ pinch B.chart 1 0 r '' ((crossStrands \ M ∪ s) ∩ {p | p.1.1 0 ≤ 3}) := by
    intro s hs
    rw [hset]
    ext y
    constructor
    · rintro (⟨hy | ⟨p, ⟨hp, hp3⟩, rfl⟩, hyM⟩ | ⟨p, hp, rfl⟩)
      · exact Or.inl hy
      · exact Or.inr ⟨p, ⟨Or.inl ⟨hp, fun hpM => hyM ⟨p, hpM, rfl⟩⟩, hp3⟩, rfl⟩
      · exact Or.inr ⟨p, ⟨Or.inr hp, hMK (hs hp)⟩, rfl⟩
    · rintro (hy | ⟨p, ⟨⟨hp, hpM⟩ | hp, hp3⟩, rfl⟩)
      · exact Or.inl ⟨Or.inl hy, fun ⟨x, hx, e⟩ => hMW x hx (e ▸ hy)⟩
      · refine Or.inl ⟨Or.inr ⟨p, ⟨hp, hp3⟩, rfl⟩, ?_⟩
        rintro ⟨x, hx, e⟩
        exact hpM (B.eq_of_pinch_eq hr (hpos x hx) e.symm ▸ hx)
      · exact Or.inr ⟨p, hp, rfl⟩
  -- the two strips
  obtain ⟨jo, so, co, hco, ho⟩ := hrun true
  obtain ⟨ju, su, cu, hcu, hu⟩ := hrun false
  obtain ⟨TA, TB, hA, hB, -, -, htriple⟩ :=
    _root_.Skein.StatedTangle.exists_isSkeinTriple_of_strips (c := c) (a := a') (Tp := T)
      (o := _root_.Manifold.Orientation.ofOther S.orientation) hp hT
      (_root_.Skein.MullerExchange.isOrientedBall_pinch (c := 0) hdisc one_pos le_rfl hr)
      (ko := Sum.inr jo) (ku := Sum.inr ju)
      (so := so + co * (11 / 8)) (co := co / 16) (su := su + cu * (11 / 8)) (cu := -cu / 16)
      (e := 1) (div_ne_zero hco (by norm_num)) (div_ne_zero (neg_ne_zero.2 hcu) (by norm_num))
      abs_one
      (fun x hx s hs => by
        have hx' : 11 / 8 + x / 16 ∈ Icc (1 : ℝ) (7 / 4) :=
          ⟨by linarith [hx.1], by linarith [hx.2]⟩
        obtain ⟨h1, h2⟩ := ho _ hx' s hs
        rw [show so + co * (11 / 8 + x / 16) = so + co * (11 / 8) + co / 16 * x by ring] at h1 h2
        refine ⟨h1, ?_⟩
        show a' jo (_, 1 * s) = _
        rw [one_mul, h2, B.boxMap_pt (le_trans zero_le_one hx'.1),
          _root_.Skein.crossModel_overRibbon (abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩) s]
        rfl)
      (fun y hy s hs => by
        have hy' : 11 / 8 - y / 16 ∈ Icc (1 : ℝ) (7 / 4) :=
          ⟨by linarith [hy.2], by linarith [hy.1]⟩
        obtain ⟨h1, h2⟩ := hu _ hy' s hs
        rw [show su + cu * (11 / 8 - y / 16) = su + cu * (11 / 8) + -cu / 16 * y by ring] at h1 h2
        refine ⟨h1, ?_⟩
        show a' ju (_, 1 * s) = _
        rw [one_mul, h2, B.boxMap_pt (le_trans zero_le_one hy'.1),
          _root_.Skein.crossModel_underRibbon
            (abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩) s]
        rfl)
      hball
  rw [hφimg, hφimg, hsurg _ (image_mono inter_subset_right),
    _root_.Skein.crossStrands_diff_union_bSmoothing, B.pinch_endStrands] at hB
  rw [hφimg, hφimg, hsurg _ (image_mono inter_subset_right),
    _root_.Skein.crossStrands_diff_union_aSmoothing] at hA
  refine ⟨TB, hB, ?_⟩
  rw [_root_.Skein.MullerSkein.mk_skein _ _ A q htriple]
  -- the other smoothing has a trivial arc
  have harc : _root_.Skein.crossArc ∩ {p | p.1.1 0 ≤ 3} = _root_.Skein.crossArc := by
    refine inter_eq_left.2 fun p ⟨s, h0, _⟩ => ?_
    show p.1.1 0 ≤ 3
    linarith [_root_.Skein.one_le_smoothAbs s]
  rw [union_inter_distrib_right, harc, image_union, ← union_assoc] at hA
  have hsep : Disjoint (pinch B.chart 1 0 r '' arcBox)
      (pinch B.chart 1 0 r '' ((fun v : (ℝ × ℝ) × ℝ => (pt v.1.1 v.1.2, v.2)) ''
        ((Icc (23 / 16) 3 ×ˢ Icc (-2) 2) ×ˢ Icc (-1) 1))) := by
    rw [disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨p', ⟨v, hv, rfl⟩, e⟩
    have h0 : v.1.1 ≤ p.1.1 0 := by
      rw [← B.val_zero_of_pinch_eq e, pt_val_zero]
      exact le_max_left _ _
    linarith [hp.1, hv.1.1.1]
  have hboxW : Disjoint (pinch B.chart 1 0 r '' arcBox) W := by
    rw [disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ hmem
    exact disjoint_left.1 hW hmem (B.pinch_mem_box (hp.1.trans (by norm_num))
      (hp.2.1.trans (by norm_num))
      (abs_le.2 ⟨by linarith [hp.2.2.1], by linarith [hp.2.2.2]⟩))
  set C : Set (S.carrier × ℝ) := W ∪ pinch B.chart 1 0 r '' (crossCap ∩ {p | p.1.1 0 ≤ 3})
  have hCsub := union_subset_union_right W
    (image_mono (f := pinch B.chart 1 0 r) crossCap_subset_compact)
  have hCcl : IsClosed C := by
    have hTA : IsClosed TA.1.1 := by
      obtain ⟨_, _, _, _, _, hpA, hBA, -⟩ := TA.2
      rw [hBA, _root_.Skein.bandSystemSet_eq_iUnion_tangleBand]
      exact isClosed_iUnion_of_finite hpA.isClosed_tangleBand
    have hbox : IsCompact ((fun v : (ℝ × ℝ) × ℝ => (pt v.1.1 v.1.2, v.2)) ''
        ((Icc (23 / 16) 3 ×ˢ Icc (-2) 2) ×ˢ Icc (-1) 1)) :=
      ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc).image
        ((((𝓡∂ 2).continuous_symm).comp (by fun_prop)).prodMk continuous_snd)
    have hclosed := hWc.union (hbox.image (B.continuous_pinch (r := r))).isClosed
    convert hTA.inter hclosed using 1
    rw [hA]
    refine Subset.antisymm (fun y hy => ⟨Or.inl hy, hCsub hy⟩) ?_
    rintro y ⟨hy | hy, hy'⟩
    · exact hy
    · rcases hy' with hy' | hy'
      · exact Or.inl hy'
      · exact absurd hy' (disjoint_left.1 hsep
          (_root_.Skein.MullerExchange.pinch_crossArc_subset _ _ _ _ hy))
  rw [_root_.Skein.MullerExchange.mk_eq_zero_of_pinch_crossArc A q hdisc one_pos le_rfl hr hCcl
    ((disjoint_union_right.2 ⟨hboxW, hsep⟩).mono_right hCsub) hA, smul_zero, zero_add]

/-- The tangle of the crossed picture has `q⁻¹` times the class of the tangle of the picture with
the end of slope `-1` above. -/
theorem mk_picTangle_crossPicture (hS : S.BoundaryMarked) (hab : a ≠ b) (H : IsLiftHeight L h r)
    (hr : r ≤ 1 / 4) (A : Type*) [CommRing A] (q : Aˣ) :
    _root_.Skein.MullerSkein.mk (_root_.Manifold.Orientation.ofOther S.orientation)
        (S.marked : Set S.carrier) A q (B.picTangle hS hab H hr crossPicture) =
      ((q⁻¹ : Aˣ) : A) •
        _root_.Skein.MullerSkein.mk (_root_.Manifold.Orientation.ofOther S.orientation)
          (S.marked : Set S.carrier) A q (B.picTangle hS hab H hr posPicture) := by
  refine Exists.elim (B.exists_mk_crossPicture_eq H.width_pos (B.isClosed_rest hab H)
    (B.disjoint_rest hab H hr) (B.isTangleParam_pic hS hab H hr crossPicture) rfl
    (B.picTangle_points hS hab H hr crossPicture) (fun k => ?_) A q) fun T' ⟨hT', he⟩ => ?_
  swap
  · rw [he, _root_.Skein.StatedTangle.ext_of_fst_eq
      (hT'.trans (B.picTangle_points hS hab H hr posPicture).symm)]
  refine ⟨Fintype.equivFin (ArcIndex L) ⟨B.idx k, B.isArc_idx k⟩,
    cond (B.side k) 1 0, cond (B.side k) (-(5 / 18 * B.len k)) (5 / 18 * B.len k), ?_,
    fun x hx s hs => ?_⟩
  · have := B.len_pos k
    cases B.side k <;> simp <;> positivity
  have hl := B.len_mem k
  have hτ0 : 0 ≤ 5 / 18 * B.len k * x := by
    have := hx.1
    nlinarith [hl.1]
  have hτ : 5 / 18 * B.len k * x ≤ 17 / 20 * B.len k := by nlinarith [hl.1, hx.2]
  have e : cond (B.side k) 1 0 + cond (B.side k) (-(5 / 18 * B.len k)) (5 / 18 * B.len k) * x =
      B.dist k (5 / 18 * B.len k * x) := by
    simp only [dist, _root_.Skein.KRel.fromEnd]
    cases B.side k <;> (simp; try ring)
  have hw : B.Win k (B.idx k) (B.dist k (5 / 18 * B.len k * x)) :=
    ⟨rfl, by rw [B.dist_dist]; exact ⟨hτ0, by linarith⟩⟩
  have hpace : B.pace k (5 / 18 * B.len k * x) = x := by
    rw [B.pace_eq_linear k hτ]
    field_simp [(B.len_pos k).ne']
  rw [e]
  refine ⟨B.win_mem_Icc hw, ?_⟩
  rw [show B.picArc r crossPicture (Fintype.equivFin (ArcIndex L) ⟨B.idx k, B.isArc_idx k⟩)
      (B.dist k (5 / 18 * B.len k * x), s) =
      (B.picCurve crossPicture (B.idx k) (B.dist k (5 / 18 * B.len k * x)),
        B.picHeight r crossPicture (B.idx k) (B.dist k (5 / 18 * B.len k * x)) + r * s) by
    simp [picArc, arcOf, _root_.Skein.verticalBand]]
  rw [B.picCurve_win hab _ hw, B.picHeight_win hab r _ hw, B.dist_dist, picPoint, picLevel, hpace,
    B.switch_eq_zero k (by linarith [hl.1]), boxMap]
  exact Prod.ext rfl (by ring)

end Canon.MarkedSurface.ExchangeBox

end

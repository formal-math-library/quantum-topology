import Canon.Lemmas.Braid.Homological.Conf.SegmentSplit

/-!
# The half twist on the classes of rays: at most one ray at the exchanged punctures

Let `F` be the lift of the half twist `σ_i` to the covering of configurations that fixes a point
above boundary points, let `G J` be the class of the rays below the punctures `J k` and `Q` the
covering transformation that adds one turn to the first logarithm.  Then

* `F^* G J = G J` if `J` avoids `i`, `i + 1`;
* `F^* G J = G J'` if `J` has `i + 1` only, `J'` having `i` instead;
* `F^* G J = G J - Q^* G J + Q^* G J'` if `J` has `i` only, `J'` having `i + 1` instead.

## Main results

* `Braid.Config.IsTwistLift`, `Braid.Config.rayClass`.
* `Braid.Config.lift_comp_rayClass_of_avoid`, `Braid.Config.lift_comp_rayClass_of_right`,
  `Braid.Config.lift_comp_rayClass_of_left`.
-/

open CategoryTheory Set Metric Function AlgebraicTopology UnorderedConfigurationSpace

namespace Braid

namespace Config

variable {n m : ℕ}

/-- A lift of the half twist to the covering of configurations that commutes with the covering
transformations and fixes a point above a configuration of boundary points. -/
structure IsTwistLift (i : Fin (n - 1))
    (F : C(LogCover.Total (funs (P := standardPunctures n) (n := m)),
      LogCover.Total (funs (P := standardPunctures n) (n := m)))) : Prop where
  /-- It covers the half twist. -/
  proj_eq : ∀ x, LogCover.proj (F x) = mapFun (halfTwist n i) (LogCover.proj x)
  /-- It commutes with the covering transformations. -/
  map_deck : ∀ a x, F (LogCover.deck a x) = LogCover.deck a (F x)
  /-- It fixes a point above boundary points. -/
  exists_fixed : ∃ (x₀ : LogCover.Total (funs (P := standardPunctures n) (n := m)))
    (w₀ : Tuples (standardPunctures n) m),
      (∀ k, ‖point w₀ k‖ = 1) ∧ LogCover.proj x₀ = mk w₀ ∧ F x₀ = x₀

variable (R : Type) [CommRing R]

/-- A map of the covering on its homology in the degree `m`. -/
noncomputable abbrev coverMap
    (F : C(LogCover.Total (funs (P := standardPunctures n) (n := m)),
      LogCover.Total (funs (P := standardPunctures n) (n := m)))) :=
  HomologicalComplex.homologyMap (singularChainMap R F) m

/-- The class of the rays below the punctures `J k`. -/
noncomputable abbrev rayClass (J : Fin m → Fin n) (hJ : Function.Injective J) :=
  (raySlots J hJ).toSlotData.chart.localClass R m

/-- Covering transformations compose by adding. -/
theorem coverMap_deckMap_add (a b : Fin 2 → ℤ) :
    coverMap R (LogCover.deckMap (g := funs (P := standardPunctures n) (n := m)) (a + b)) =
      coverMap R (LogCover.deckMap b) ≫ coverMap R (LogCover.deckMap a) := by
  rw [coverMap, coverMap, coverMap, ← HomologicalComplex.homologyMap_comp,
    ← singularChainMap_comp]
  congr 2
  exact ContinuousMap.ext (LogCover.deck_add a b)

/-- The trivial covering transformation. -/
theorem coverMap_deckMap_zero :
    coverMap R (LogCover.deckMap (g := funs (P := standardPunctures n) (n := m)) 0) = 𝟙 _ := by
  rw [coverMap, show LogCover.deckMap (g := funs (P := standardPunctures n) (n := m)) 0 =
    ContinuousMap.id _ from ContinuousMap.ext LogCover.deck_zero, singularChainMap_id,
    HomologicalComplex.homologyMap_id]

variable {R}

/-- Moving a covering transformation past the lift to the other side of a relation. -/
theorem IsTwistLift.comp_eq {i : Fin (n - 1)} {F} (hF : IsTwistLift (m := m) i F)
    {B : ModuleCat R} (a : Fin 2 → ℤ)
    (φ ψ : (singularChainComplexB R
      (LogCover.Total (funs (P := standardPunctures n) (n := m)))).homology m ⟶ B)
    (h : coverMap R F ≫ coverMap R (LogCover.deckMap (-a)) ≫ φ = ψ) :
    coverMap R F ≫ φ = coverMap R (LogCover.deckMap a) ≫ ψ := by
  rw [← h, ← Category.assoc, ← Category.assoc]
  congr 1
  rw [coverMap, coverMap, coverMap, ← HomologicalComplex.homologyMap_comp,
    ← singularChainMap_comp, ← HomologicalComplex.homologyMap_comp, ← singularChainMap_comp]
  congr 2
  ext x
  show F x = LogCover.deck (-a) (F (LogCover.deck a x))
  rw [hF.map_deck, ← LogCover.deck_add, neg_add_cancel, LogCover.deck_zero]

variable (R)

/-- The classes of slots all of whose pieces are strips are the classes of rays. -/
theorem TwistSetting.classOf_eq_rayClass (S : TwistSetting n m) (X : ActivePair S.left)
    (J : Fin m → Fin n) (hJ : Function.Injective J)
    (hp : ∀ k, S.pieces X k = stripPiece (J k)) (hs : X.sep = lowerSep) :
    S.classOf X R = rayClass R J hJ := by
  have e : ∀ (L L' : Fin m → Piece n) hd hd' (T T' : Fin m → Fin m → ℂ → ℂ → ℂ) hT hT',
      L = L' → T = T' → slotsOfPieces L hd T hT = slotsOfPieces L' hd' T' hT' := by
    rintro L L' hd hd' T T' hT hT' rfl rfl
    rfl
  rw [TwistSetting.classOf, TwistSetting.slots, rayClass, raySlots]
  refine congrArg (fun D : PlanarSlots (standardPunctures n) m => D.toSlotData.chart.localClass R m)
    (e _ _ _ _ _ _ _ _ (funext hp) (funext fun k => funext fun l => ?_))
  unfold TwistSetting.seps
  split_ifs
  exacts [hs, rfl]


/-- The strip below the left puncture is in the active strip. -/
theorem stripPiece_subset_activeStrip_left {i : Fin (n - 1)} {a : Fin n} (ha : (a : ℕ) = i) :
    (stripPiece a).region ⊆ activeStrip n i := by
  intro z hz
  have h := abs_lt.1 (show |(z.re - standardCoord n i) * ((n : ℝ) + 1)| < 1 / 2 by
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < (n : ℝ) + 1 by positivity), ← ha]
    exact hz.2)
  have e := twistCoord_re_sub i i z
  rw [twistCoord_left, Complex.neg_re, Complex.one_re] at e
  show |(twistCoord n i z).re| < 5 / 2
  rw [abs_lt]
  constructor <;> linarith

/-- The strip below the right puncture is in the active strip. -/
theorem stripPiece_subset_activeStrip_right {i : Fin (n - 1)} {b : Fin n}
    (hb : (b : ℕ) = i + 1) : (stripPiece b).region ⊆ activeStrip n i := by
  intro z hz
  have h := abs_lt.1 (show |(z.re - standardCoord n (i + 1)) * ((n : ℝ) + 1)| < 1 / 2 by
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < (n : ℝ) + 1 by positivity), ← hb]
    exact hz.2)
  have e := twistCoord_re_sub i (i + 1) z
  rw [twistCoord_right, Complex.one_re] at e
  show |(twistCoord n i z).re| < 5 / 2
  rw [abs_lt]
  constructor <;> linarith

/-- The half strips are in the active strip. -/
theorem leftHalfRegion_subset_activeStrip (i : Fin (n - 1)) :
    leftHalfRegion i ⊆ activeStrip n i :=
  fun _ h => abs_lt.2 ⟨h.2.1, by linarith [h.2.2]⟩

/-- The half strips are in the active strip. -/
theorem rightHalfRegion_subset_activeStrip (i : Fin (n - 1)) :
    rightHalfRegion i ⊆ activeStrip n i :=
  fun _ h => abs_lt.2 ⟨by linarith [h.2.1], h.2.2⟩

/-- A window of left rays is in the active strip. -/
theorem leftPiece_subset_activeStrip {i : Fin (n - 1)} {a b c : ℝ}
    (ha : -(Real.pi / 2) - angleTol n ≤ a) (hac : a < c) (hcb : c < b)
    (hb : b ≤ -(Real.pi / 2) + angleTol n) :
    (leftPiece i a b c ha hac hcb hb).region ⊆ activeStrip n i :=
  inter_subset_right

/-- A window of right rays is in the active strip. -/
theorem rightPiece_subset_activeStrip {i : Fin (n - 1)} {a b c : ℝ}
    (ha : -(Real.pi / 2) - angleTol n ≤ a) (hac : a < c) (hcb : c < b)
    (hb : b ≤ -(Real.pi / 2) + angleTol n) :
    (rightPiece i a b c ha hac hcb hb).region ⊆ activeStrip n i :=
  inter_subset_right

/-- A cut region is in the active strip. -/
theorem cutPiece_subset_activeStrip {i : Fin (n - 1)} (a b : ℝ) :
    (cutPiece i a b).region ⊆ activeStrip n i :=
  inter_subset_right

/-- The disc of the two punctures is in the active strip. -/
theorem discPiece_subset_activeStrip (i : Fin (n - 1)) :
    (discPiece i).region ⊆ activeStrip n i :=
  fun z hz => (Complex.abs_re_le_norm _).trans_lt
    ((hz : ‖twistCoord n i z‖ < 1).trans (by norm_num))

/-- **A window of left rays goes to the window of right rays.** -/
theorem pullback_window {i : Fin (n - 1)} {a b c : ℝ} (ha : -(Real.pi / 2) - angleTol n ≤ a)
    (hac : a < c) (hcb : c < b) (hb : b ≤ -(Real.pi / 2) + angleTol n) :
    (∀ z : UnmarkedPoint (standardPunctures n),
      (z.1 : ℂ) ∈ (leftPiece i a b c ha hac hcb hb).region →
        ((pointMap (halfTwist n i) z).1 : ℂ) ∈ (rightPiece i a b c ha hac hcb hb).region ∧
        (leftPiece i a b c ha hac hcb hb).height z.1 =
          (rightPiece i a b c ha hac hcb hb).height (pointMap (halfTwist n i) z).1 ∧
        ∑ p ∈ standardPunctures n, Complex.logChange (fun s =>
            twistPath n i s z.1 - markedImage (twistPath n i s) p) =
          rayLog n (pointMap (halfTwist n i) z).1 - rayLog n z.1) ∧
      ∀ z : UnmarkedPoint (standardPunctures n),
        ((pointMap (halfTwist n i) z).1 : ℂ) ∈ (rightPiece i a b c ha hac hcb hb).region →
          (z.1 : ℂ) ∈ (leftPiece i a b c ha hac hcb hb).region := by
  have := angleTol_lt n
  have hwin : ∀ z : UnmarkedPoint (standardPunctures n),
      twistCoord n i (pointMap (halfTwist n i) z).1 ∈ Ray.rightWindow a b ↔
        twistCoord n i z.1 ∈ Ray.leftWindow a b := fun z => by
    rw [show (pointMap (halfTwist n i) z).1 = (halfTwist n i).1 z.1 from rfl, twistCoord_halfTwist,
      Ray.halfTurn_mem_rightWindow_iff (by linarith) (by linarith) (by linarith) (by linarith)]
  refine ⟨fun z hz => ⟨⟨(hwin z).2 hz.1, mem_activeStrip_of_window i ha hb (hac.le.trans hcb.le)
    (mem_closedBall_zero_iff.1 (pointMap (halfTwist n i) z).1.2) (Or.inr ((hwin z).2 hz.1))⟩,
    ?_, ?_⟩, fun z hz => ⟨(hwin z).1 hz.1, mem_activeStrip_of_window i ha hb (hac.le.trans hcb.le)
      (mem_closedBall_zero_iff.1 z.1.2) (Or.inl ((hwin z).1 hz.1))⟩⟩
  · show leftSide n i c z.1 = rightSide n i c ((halfTwist n i).1 z.1)
    rw [rightSide, twistCoord_halfTwist, Ray.norm_halfTurn, Ray.side_rightGraph_halfTurn]
    rfl
  · refine logChange_twistPath_prod_of_im_neg i z.1 hz.1.1 ?_ hz.1.2.1
    have h := ((hwin z).2 hz.1).1
    rwa [show (pointMap (halfTwist n i) z).1 = (halfTwist n i).1 z.1 from rfl,
      twistCoord_halfTwist] at h

/-- **The disc of the two punctures goes to itself** and gains one turn. -/
theorem pullback_disc {i : Fin (n - 1)} :
    (∀ z : UnmarkedPoint (standardPunctures n), (z.1 : ℂ) ∈ (discPiece i).neg.region →
      ((pointMap (halfTwist n i) z).1 : ℂ) ∈ (discPiece i).region ∧
      (discPiece i).neg.height z.1 = (discPiece i).height (pointMap (halfTwist n i) z).1 ∧
      ∑ p ∈ standardPunctures n, Complex.logChange (fun s =>
          twistPath n i s z.1 - markedImage (twistPath n i s) p) =
        rayLog n (pointMap (halfTwist n i) z).1 - rayLog n z.1 +
          ((1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) ∧
      ∀ z : UnmarkedPoint (standardPunctures n),
        ((pointMap (halfTwist n i) z).1 : ℂ) ∈ (discPiece i).region →
          (z.1 : ℂ) ∈ (discPiece i).neg.region := by
  have hnorm : ∀ z : UnmarkedPoint (standardPunctures n),
      ‖twistCoord n i (pointMap (halfTwist n i) z).1‖ = ‖twistCoord n i z.1‖ := fun z => by
    rw [show (pointMap (halfTwist n i) z).1 = (halfTwist n i).1 z.1 from rfl, twistCoord_halfTwist,
      Ray.norm_halfTurn]
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · have hz' : ‖twistCoord n i z.1‖ < 1 := hz
    refine ⟨show ‖twistCoord n i (pointMap (halfTwist n i) z).1‖ < 1 by rw [hnorm]; exact hz',
      ?_, ?_⟩
    · show -(z.1 : ℂ).im = ((halfTwist n i).1 z.1 : ℂ).im
      have e := congrArg Complex.im (twistCoord_halfTwist i z.1)
      rw [Ray.halfTurn_of_norm_le_one hz'.le, Complex.neg_im, twistCoord_im, twistCoord_im,
        ← neg_mul] at e
      exact (mul_right_cancel₀ (by positivity) e).symm
    · rw [logChange_twistPath_prod_of_norm_lt_one i z.1 hz']
      show _ = rayLog n ((halfTwist n i).1 z.1) - _ + _
      rw [Int.cast_one, one_mul]
  · show ‖twistCoord n i z.1‖ < 1
    rw [← hnorm]
    exact hz

variable {i : Fin (n - 1)}
  {F : C(LogCover.Total (funs (P := standardPunctures n) (n := m)),
    LogCover.Total (funs (P := standardPunctures n) (n := m)))}

/-- **No ray at the exchanged punctures.** -/
theorem lift_comp_rayClass_of_avoid (hF : IsTwistLift i F) (J : Fin m → Fin n)
    (hJ : Function.Injective J) (hJi : ∀ k, (J k : ℕ) ≠ i ∧ (J k : ℕ) ≠ i + 1) :
    coverMap R F ≫ rayClass R J hJ = rayClass R J hJ := by
  obtain ⟨x₀, w₀, hw₀, hx₀, hFx⟩ := hF.exists_fixed
  set h := halfTwist n i with hh
  have hfar : ∀ k, ∀ z : UnmarkedPoint (standardPunctures n),
      (z.1 : ℂ) ∈ (stripPiece (J k)).region → 2 ≤ ‖twistCoord n i z.1‖ := fun k z hz =>
    (by linarith [five_halves_lt_of_mem_stripPiece (hJi k).1 (hJi k).2 hz] :
      (2 : ℝ) ≤ |(twistCoord n i z.1).re|).trans (Complex.abs_re_le_norm _)
  have hfix : ∀ k, ∀ z : UnmarkedPoint (standardPunctures n),
      (z.1 : ℂ) ∈ (stripPiece (J k)).region → h.1 z.1 = z.1 := fun k z hz =>
    halfTwist_eq_self i z.1 (hfar k z hz)
  have hmaps : ∀ k, MapsTo (pointMap h) ((raySlots J hJ).slot k) ((raySlots J hJ).slot k) :=
    fun k z hz => show (h.1 z.1 : ℂ) ∈ (stripPiece (J k)).region by rw [hfix k z hz]; exact hz
  have e := PlanarSlots.lift_comp_localClass R (h := h) (D := raySlots J hJ) (D' := raySlots J hJ)
    hF.proj_eq hF.map_deck hmaps 0 (fun w hw => ?_)
    (fun k z hz => show _ = (stripPiece (J k)).height (h.1 z.1 : ℂ) by rw [hfix k z hz]; rfl)
    (fun k z hz _ => ?_) m
  · refine (hF.comp_eq 0 _ _ e).trans ?_
    rw [coverMap_deckMap_zero, Category.id_comp]
  · have hAz : Complex.logChange (fun s => movedProd (twistPath n i s) (LogCover.proj x₀)) =
        ((0 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [hx₀, logChange_movedProd (continuous_twistPath i) (twistPath_injective i) w₀]
      simp only [Int.cast_zero, zero_mul]
      exact Finset.sum_eq_zero fun k _ => logChange_twistPath_prod_of_norm_eq_one i _ (hw₀ k)
    have hBz : Complex.logChange (fun s => movedSep (twistPath n i s) (LogCover.proj x₀)) =
        ((0 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [hx₀, logChange_movedSep_of_boundary
        (fun s z hz => twistPath_of_norm_eq_one i s z hz) w₀ hw₀]
      simp
    refine ((raySlots J hJ).lift_sheet (raySlots J hJ) (continuous_twistPath i)
      (twistPath_injective i) (twistPath_zero i) (twistPath_one i) F.continuous hF.proj_eq
      hF.map_deck hFx hmaps (fun _ => 0) (fun _ _ => 0) 0 0 (fun k z hz => ?_)
      (fun k l hkl z w' hz hw' => ?_) hAz hBz w hw).trans ?_
    · have him := (twistCoord_im_neg_iff n i z.1).2 (hz : (z.1 : ℂ) ∈ (stripPiece (J k)).region).1
      show rayLog n z.1 + _ = rayLog n (h.1 z.1) + _
      rw [logChange_twistPath_prod_of_im_neg i z.1 him
        (by rwa [Ray.halfTurn_of_two_le_norm (hfar k z hz)]) (by linarith [hfar k z hz])]
      rw [hh]
      simp
    · show lowerSep z.1 w'.1 + _ = lowerSep (h.1 z.1) (h.1 w'.1) + _
      have e : (fun s => twistPath n i s z.1 - twistPath n i s w'.1) =
          fun _ => (z.1 : ℂ) - w'.1 := by
        funext s
        have hf : ∀ {k' : Fin m} {u : UnmarkedPoint (standardPunctures n)},
            (u.1 : ℂ) ∈ (stripPiece (J k')).region → twistPath n i s u.1 = u.1 :=
          fun {k'} {u} hu => twistCoord_injective n i
            (by rw [twistCoord_twistPath, turn_of_two_le_norm s (hfar k' u hu)])
        rw [hf hz, hf hw']
      have hne : (z.1 : ℂ) - w'.1 ≠ 0 := sub_ne_zero.2 fun e' =>
        re_ne_of_mem_stripPiece (hJ.ne hkl.ne) hz hw' (congrArg Complex.re e').symm
      rw [e, Complex.logChange_const hne, hfix k z hz, hfix l w' hw']
      simp
    · rw [show (![(∑ _ : Fin m, (0 : ℤ)) - 0,
        (∑ k : Fin m, ∑ _ ∈ Finset.Ioi k, (0 : ℤ)) - 0] : Fin 2 → ℤ) = 0 by
        funext j; fin_cases j <;> simp]
  · have e' : h.1 z.1 = z.1 := h.1.injective (hfix k (pointMap h z) hz)
    change (h.1 z.1 : ℂ) ∈ (stripPiece (J k)).region at hz
    show (z.1 : ℂ) ∈ (stripPiece (J k)).region
    rwa [e'] at hz

/-- The data of a single ray at the exchanged punctures: its index. -/
noncomputable def TwistSetting.one (i : Fin (n - 1)) (J : Fin m → Fin n)
    (hJ : Function.Injective J) (k₀ : Fin m)
    (h : ∀ k, k ≠ k₀ → (J k : ℕ) ≠ i ∧ (J k : ℕ) ≠ i + 1) : TwistSetting n m :=
  ⟨J, hJ, i, k₀, k₀, le_rfl, fun k hk _ => h k hk⟩

/-- **A single left window is the ray below the left puncture.** -/
theorem TwistSetting.classOf_single_left (S : TwistSetting n m) (hone : S.sndIdx = S.fstIdx)
    (J : Fin m → Fin n) (hJ : Function.Injective J)
    (hJS : ∀ k, k ≠ S.fstIdx → J k = S.strand k) (hJa : (J S.fstIdx : ℕ) = S.left)
    {a b c : ℝ} (ha : -(Real.pi / 2) - angleTol n ≤ a) (hac : a < c) (hcb : c < b)
    (hb : b ≤ -(Real.pi / 2) + angleTol n) (hb0 : b ≤ -(Real.pi / 2)) :
    S.classOf (ActivePair.single (leftPiece S.left a b c ha hac hcb hb)
      (leftPiece_subset_activeStrip ha hac hcb hb)) R =
      rayClass R J hJ := by
  have hsingle : S.classOf (ActivePair.single (stripPiece (J S.fstIdx))
      (stripPiece_subset_activeStrip_left hJa)) R = rayClass R J hJ :=
    S.classOf_eq_rayClass R _ J hJ (fun k => by
      rcases eq_or_ne k S.fstIdx with rfl | h
      · exact S.pieces_fst _
      · rw [S.pieces_of_ne _ h (hone ▸ h), hJS k h]) rfl
  let H := ActivePair.single (leftHalfPiece S.left) (leftHalfRegion_subset_activeStrip S.left)
  let H' := ActivePair.single (leftHalfRayPiece S.left c (ha.trans hac.le) (hcb.trans_le hb0))
    (leftHalfRegion_subset_activeStrip S.left)
  refine (S.classOf_eq_of_shrinks R (X := H')
    (X' := ActivePair.single (leftPiece S.left a b c ha hac hcb hb)
      (leftPiece_subset_activeStrip ha hac hcb hb))
    (leftPiece_shrinks_leftHalfRayPiece S.left ha hac hcb hb hb0) (Piece.Shrinks.refl _)
    fun _ _ _ _ _ _ => rfl).trans ?_
  refine (S.classOf_eq_of_sameSign R (X := H) (X' := H') (leftHalfRayPiece_sameSign S.left
      (ha.trans hac.le) (hcb.trans_le hb0))
    (Piece.SameSign.refl _) fun _ _ _ _ _ _ => rfl).trans ?_
  rw [← hsingle]
  exact (S.classOf_eq_of_shrinks R (X := H)
    (X' := ActivePair.single _ (stripPiece_subset_activeStrip_left hJa))
    (stripPiece_shrinks_leftHalfPiece S.left hJa)
    (Piece.Shrinks.refl _) fun _ _ _ _ _ _ => rfl).symm

/-- **A single right window is the ray below the right puncture.** -/
theorem TwistSetting.classOf_single_right (S : TwistSetting n m) (hone : S.sndIdx = S.fstIdx)
    (J : Fin m → Fin n) (hJ : Function.Injective J)
    (hJS : ∀ k, k ≠ S.fstIdx → J k = S.strand k) (hJb : (J S.fstIdx : ℕ) = S.left + 1)
    {a b c : ℝ} (ha : -(Real.pi / 2) - angleTol n ≤ a) (hac : a < c) (hcb : c < b)
    (hb : b ≤ -(Real.pi / 2) + angleTol n) (ha0 : -(Real.pi / 2) ≤ a) :
    S.classOf (ActivePair.single (rightPiece S.left a b c ha hac hcb hb)
      (rightPiece_subset_activeStrip ha hac hcb hb)) R =
      rayClass R J hJ := by
  have hsingle : S.classOf (ActivePair.single (stripPiece (J S.fstIdx))
      (stripPiece_subset_activeStrip_right hJb)) R = rayClass R J hJ :=
    S.classOf_eq_rayClass R _ J hJ (fun k => by
      rcases eq_or_ne k S.fstIdx with rfl | h
      · exact S.pieces_fst _
      · rw [S.pieces_of_ne _ h (hone ▸ h), hJS k h]) rfl
  let H := ActivePair.single (rightHalfPiece S.left) (rightHalfRegion_subset_activeStrip S.left)
  let H' := ActivePair.single (rightHalfRayPiece S.left c (ha0.trans_lt hac) (hcb.le.trans hb))
    (rightHalfRegion_subset_activeStrip S.left)
  refine (S.classOf_eq_of_shrinks R (X := H')
    (X' := ActivePair.single (rightPiece S.left a b c ha hac hcb hb)
      (rightPiece_subset_activeStrip ha hac hcb hb))
    (rightPiece_shrinks_rightHalfRayPiece S.left ha hac hcb hb ha0) (Piece.Shrinks.refl _)
    fun _ _ _ _ _ _ => rfl).trans ?_
  refine (S.classOf_eq_of_sameSign R (X := H) (X' := H') (rightHalfRayPiece_sameSign S.left
      (ha0.trans_lt hac) (hcb.le.trans hb))
    (Piece.SameSign.refl _) fun _ _ _ _ _ _ => rfl).trans ?_
  rw [← hsingle]
  exact (S.classOf_eq_of_shrinks R (X := H)
    (X' := ActivePair.single _ (stripPiece_subset_activeStrip_right hJb))
    (stripPiece_shrinks_rightHalfPiece S.left hJb)
    (Piece.Shrinks.refl _) fun _ _ _ _ _ _ => rfl).symm

/-- **The right one of the exchanged punctures.** -/
theorem lift_comp_rayClass_of_right (hF : IsTwistLift i F) (J : Fin m → Fin n)
    (hJ : Function.Injective J) (k₀ : Fin m) (hb : (J k₀ : ℕ) = i + 1)
    (hJi : ∀ k, k ≠ k₀ → (J k : ℕ) ≠ i ∧ (J k : ℕ) ≠ i + 1) (J' : Fin m → Fin n)
    (hJ' : Function.Injective J') (ha : (J' k₀ : ℕ) = i) (hJJ' : ∀ k, k ≠ k₀ → J' k = J k) :
    coverMap R F ≫ rayClass R J hJ = rayClass R J' hJ' := by
  obtain ⟨x₀, w₀, hw₀, hx₀, hFx⟩ := hF.exists_fixed
  let S := TwistSetting.one i J hJ k₀ hJi
  have hmono := rayAngle_strictMono n
  have hB : ∀ k : ℝ, -8 ≤ k → k ≤ 8 → _ := fun k h h' => rayAngle_bounds n h h'
  let Wl := leftPiece i (rayAngle n 0) (rayAngle n 5) (rayAngle n 2)
    (hB 0 (by norm_num) (by norm_num)).1 (hmono (by norm_num)) (hmono (by norm_num))
    (hB 5 (by norm_num) (by norm_num)).2
  let Wr := rightPiece i (rayAngle n 0) (rayAngle n 5) (rayAngle n 2)
    (hB 0 (by norm_num) (by norm_num)).1 (hmono (by norm_num)) (hmono (by norm_num))
    (hB 5 (by norm_num) (by norm_num)).2
  obtain ⟨hpull, hpull'⟩ := pullback_window (i := i) (a := rayAngle n 0) (b := rayAngle n 5)
    (c := rayAngle n 2) (hB 0 (by norm_num) (by norm_num)).1 (hmono (by norm_num))
    (hmono (by norm_num)) (hB 5 (by norm_num) (by norm_num)).2
  have e := S.lift_comp_classOf R (X := ActivePair.single Wl (leftPiece_subset_activeStrip _ _ _ _))
    (X' := ActivePair.single Wr (rightPiece_subset_activeStrip _ _ _ _)) hF.proj_eq hF.map_deck hw₀
        hx₀ hFx 0
    (fun z hz => by
      obtain ⟨h1, h2, h3⟩ := hpull z hz
      exact ⟨h1, h2, h3.trans (by simp [S, TwistSetting.one])⟩)
    (fun z hz _ => hpull' z hz) (fun z hz => (hz : (z.1 : ℂ) ∈ (∅ : Set ℂ)).elim)
    (fun z hz => (hz : _ ∈ (∅ : Set ℂ)).elim) fun h => absurd rfl h
  rw [show (![0, 0] : Fin 2 → ℤ) = 0 by funext j; fin_cases j <;> rfl] at e
  have e1 := hF.comp_eq 0 _ _ e
  rw [coverMap_deckMap_zero, Category.id_comp] at e1
  rw [← S.classOf_single_right R rfl J hJ (fun _ _ => rfl) hb
      (hB 0 (by norm_num) (by norm_num)).1 (hmono (show (0 : ℝ) < 2 by norm_num))
      (hmono (show (2 : ℝ) < 5 by norm_num)) (hB 5 (by norm_num) (by norm_num)).2
      (rayAngle_zero n).ge]
  refine e1.trans ?_
  let W0 := leftPiece i (rayAngle n (-5)) (rayAngle n 5) (rayAngle n 2)
    (hB (-5) (by norm_num) (by norm_num)).1 (hmono (by norm_num)) (hmono (by norm_num))
    (hB 5 (by norm_num) (by norm_num)).2
  let W1 := leftPiece i (rayAngle n (-5)) (rayAngle n 5) (rayAngle n (-2))
    (hB (-5) (by norm_num) (by norm_num)).1 (hmono (by norm_num)) (hmono (by norm_num))
    (hB 5 (by norm_num) (by norm_num)).2
  let Xl := ActivePair.single Wl (leftPiece_subset_activeStrip _ _ _ _)
  let X0 := ActivePair.single W0 (leftPiece_subset_activeStrip _ _ _ _)
  let X1 := ActivePair.single W1 (leftPiece_subset_activeStrip _ _ _ _)
  let W2 := leftPiece i (rayAngle n (-5)) (rayAngle n 0) (rayAngle n (-2))
    (hB (-5) (by norm_num) (by norm_num)).1 (hmono (by norm_num)) (hmono (by norm_num))
    (hB 0 (by norm_num) (by norm_num)).2
  let X2 := ActivePair.single W2 (leftPiece_subset_activeStrip _ _ _ _)
  have s0 : S.classOf Xl R = S.classOf X0 R :=
    S.classOf_eq_of_shrinks R (leftPiece_shrinks i (hB (0) (by norm_num) (by norm_num)).1 (hmono
        (by norm_num)) (hmono (by norm_num))
      (hB (5) (by norm_num) (by norm_num)).2 (hB (-5) (by norm_num) (by norm_num)).1 (hB (5) (by
          norm_num) (by norm_num)).2
      (hmono (by norm_num)).le le_rfl)
      (Piece.Shrinks.refl _) fun _ _ _ _ _ _ => rfl
  have s1 : S.classOf X1 R = S.classOf X0 R :=
    S.classOf_eq_of_sameSign R (leftPiece_sameSign i (hB (-5) (by norm_num) (by norm_num)).1 (hmono
        (by norm_num)) (hmono (by norm_num))
      (hB (5) (by norm_num) (by norm_num)).2 (hmono (by norm_num)) (hmono (by norm_num)))
          (Piece.SameSign.refl _)
      fun _ _ _ _ _ _ => rfl
  have s2 : S.classOf X2 R = S.classOf X1 R :=
    S.classOf_eq_of_shrinks R (leftPiece_shrinks i (hB (-5) (by norm_num) (by norm_num)).1 (hmono
        (by norm_num)) (hmono (by norm_num))
      (hB (0) (by norm_num) (by norm_num)).2 (hB (-5) (by norm_num) (by norm_num)).1 (hB (5) (by
          norm_num) (by norm_num)).2
      le_rfl (hmono (by norm_num)).le)
      (Piece.Shrinks.refl _) fun _ _ _ _ _ _ => rfl
  show S.classOf Xl R = _
  rw [s0, ← s1, ← s2]
  exact S.classOf_single_left R rfl J' hJ' hJJ' ha _ _ _ _ (rayAngle_zero n).le

/-- **The left one of the exchanged punctures.** -/
theorem lift_comp_rayClass_of_left (hF : IsTwistLift i F) (J : Fin m → Fin n)
    (hJ : Function.Injective J) (k₀ : Fin m) (ha : (J k₀ : ℕ) = i)
    (hJi : ∀ k, k ≠ k₀ → (J k : ℕ) ≠ i ∧ (J k : ℕ) ≠ i + 1) (J' : Fin m → Fin n)
    (hJ' : Function.Injective J') (hb : (J' k₀ : ℕ) = i + 1) (hJJ' : ∀ k, k ≠ k₀ → J' k = J k) :
    coverMap R F ≫ rayClass R J hJ = rayClass R J hJ -
      coverMap R (LogCover.deckMap ![1, 0]) ≫ rayClass R J hJ +
      coverMap R (LogCover.deckMap ![1, 0]) ≫ rayClass R J' hJ' := by
  obtain ⟨x₀, w₀, hw₀, hx₀, hFx⟩ := hF.exists_fixed
  let S := TwistSetting.one i J hJ k₀ hJi
  have hmono := rayAngle_strictMono n
  have hB : ∀ k : ℝ, -8 ≤ k → k ≤ 8 → _ := fun k h h' => rayAngle_bounds n h h'
  let D := ActivePair.single (discPiece i) (discPiece_subset_activeStrip i)
  let C := ActivePair.single (cutPiece i (rayAngle n (-7)) (rayAngle n 7))
    (cutPiece_subset_activeStrip _ _)
  let Dn := ActivePair.single (discPiece i).neg (discPiece_subset_activeStrip i)
  obtain ⟨hpull, hpull'⟩ := pullback_disc (n := n) (i := i)
  have e := S.lift_comp_classOf R (X := Dn) (X' := D) hF.proj_eq hF.map_deck hw₀ hx₀ hFx 1
    hpull (fun z hz _ => hpull' z hz) (fun z hz => (hz : (z.1 : ℂ) ∈ (∅ : Set ℂ)).elim)
    (fun z hz => (hz : _ ∈ (∅ : Set ℂ)).elim) fun h => absurd rfl h
  rw [S.classOf_neg_fst R (X := D) (X' := Dn) rfl rfl (fun _ _ _ _ _ _ => rfl) fun _ _ => rfl] at e
  have hDC : S.classOf D R = S.classOf C R :=
    S.classOf_eq_of_shrinks R (discPiece_shrinks_cutPiece i _ _) (Piece.Shrinks.refl _)
      fun _ _ _ _ _ _ => rfl
  have hzero := rayAngle_zero n
  have := rayAngle_mem n (show (-8 : ℝ) ≤ -7 by norm_num) (by norm_num)
  have := rayAngle_mem n (show (-8 : ℝ) ≤ 7 by norm_num) (by norm_num)
  have hsplit := S.classOf_cutPiece R C rfl (hB (-7) (by norm_num) (by norm_num)).1
    (hmono (show (-7 : ℝ) < -6 by norm_num)) (hmono (show (-6 : ℝ) < 0 by norm_num))
    (hmono (show (0 : ℝ) < 6 by norm_num)) (hmono (show (6 : ℝ) < 7 by norm_num))
    (hB 7 (by norm_num) (by norm_num)).2
    (leftRegion_subset_cutDomain i (by linarith [Real.pi_pos]) (hmono (by norm_num)).le
      (by linarith))
    (rightRegion_subset_cutDomain i (by linarith) (hmono (by norm_num)).le
      (by linarith [Real.pi_pos]))
  have hL : S.classOf D R = rayClass R J hJ - rayClass R J' hJ' := by
    rw [hDC, hsplit]
    congr 1
    · exact S.classOf_single_left R rfl J hJ (fun _ _ => rfl) ha _ _ _ _ hzero.le
    · exact S.classOf_single_right R rfl J' hJ' hJJ' hb _ _ _ _ hzero.ge
  have e1 := hF.comp_eq ![1, 0] _ _ e
  rw [hL, Preadditive.comp_sub, Preadditive.comp_neg, Preadditive.comp_sub,
    lift_comp_rayClass_of_right R hF J' hJ' k₀ hb (fun k hk => hJJ' k hk ▸ hJi k hk) J hJ ha
      fun k hk => (hJJ' k hk).symm] at e1
  rw [eq_add_of_sub_eq e1]
  abel

end Config

end Braid

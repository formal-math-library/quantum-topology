import Canon.BraidRep.Homological.Bigelow
import Canon.Lemmas.Braid.Homological.Conf.EdgeExpansion
import Canon.Lemmas.Braid.Homological.Conf.PlatHandle
import Canon.Lemmas.Braid.Homological.Conf.RayFunctional

/-!
# Bigelow's ball in the covering space of the standard punctures

Let a continuous map of the covering spaces lie over the rescaling `Braid.PlatDisc.toStandard` of
the disc, commute with the covering transformations and send the end of the handles to the point
whose logarithms are the branches `rayLog` and `lowerSep` at the images of the middles.  Then it
carries the sheet of the tine edges to the sheet of the vertical strips between the standard
punctures `2k` and `2k + 1`, so the intersection pairing with the ball is the pairing with the
segments `Braid.Config.edgeSlots` after that map.

## Main definitions and results

* `Braid.Config.pairStripPiece`, `Braid.Config.localClass_pairStrips`: the strips of the pairs.
* `Braid.PlatDisc.coeff_standardBallPairing`, `Braid.PlatDisc.substitute_standardBallPairing`:
  the pairing with the ball in the cover of the standard punctures.
* `Braid.PlatDisc.substitute_standardBallPairing_toStandardCover`: the same for the homeomorphism
  `Braid.PlatDisc.toStandardCover`.
-/

open CategoryTheory Set Metric Function AlgebraicTopology UnorderedConfigurationSpace

open scoped Real

namespace Braid.Config

variable {m : ℕ}

/-- The vertical strip between the two punctures of a pair, with the coordinate `Im z`. -/
noncomputable def pairStripPiece (k : Fin m) : Piece (2 * m) where
  region := {z | |(twistCoord (2 * m) (pairLeft k) z).re| < 1}
  isOpen_region := isOpen_lt
    (Complex.continuous_re.comp (continuous_twistCoord (2 * m) (pairLeft k))).abs continuous_const
  region_subset := fun z hz p hp h => by
    have e := congrArg Complex.re (twistCoord_sub (pairLeft k : Fin (2 * m - 1)) z p)
    rw [Complex.re_mul_ofReal, Complex.sub_re, h.1, zero_mul, sub_eq_zero] at e
    have hre : |(twistCoord (2 * m) (pairLeft k) z).re| < 1 := hz
    rw [e] at hre
    rcases twistCoord_puncture (pairLeft k) hp with (h' | h') | ⟨h', -⟩
    · simp [h'] at hre
    · simp [h'] at hre
    · linarith
  height z := z.im
  continuous_height := Complex.continuous_im
  isClosed_zero := isClosed_zero_of
    (C := {z | z.im = 0 ∧ |(twistCoord (2 * m) (pairLeft k) z).re| ≤ 1})
    ((isClosed_eq Complex.continuous_im continuous_const).inter
      (isClosed_le (Complex.continuous_re.comp (continuous_twistCoord _ _)).abs continuous_const))
    (fun _ hz _ h0 => ⟨h0, hz.le⟩) fun z hz _ hp => by
      refine ⟨lt_of_le_of_ne hz.2 fun e => hp ?_, hz.1⟩
      have h0 : (twistCoord (2 * m) (pairLeft k) z).im = 0 := by
        rw [twistCoord_im, hz.1, zero_mul]
      exact mem_punctures_of_twistCoord (pairLeft k) (Ray.eq_or_eq_of_im_zero h0 e).symm

/-- The strips of different pairs are separated. -/
theorem reSeparated_pairStripPiece : ReSeparated (pairStripPiece (m := m)) := by
  intro k l hkl z hz w hw e
  have hz' : |(twistCoord (2 * m) (pairLeft k) z).re| < 1 := hz
  have hw' : |(twistCoord (2 * m) (pairLeft l) w).re| < 1 := hw
  have h1 := abs_lt.1 hz'
  have h2 := abs_lt.1 hw'
  have h3 := twistCoord_re_pairLeft k l w
  have h4 : (twistCoord (2 * m) (pairLeft k) w).re = (twistCoord (2 * m) (pairLeft k) z).re := by
    simp only [twistCoord_re, e]
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hkl) with h5 | h5
  · have h6 : ((k : ℕ) : ℝ) + 1 ≤ (l : ℕ) := by exact_mod_cast h5
    linarith
  · have h6 : ((l : ℕ) : ℝ) + 1 ≤ (k : ℕ) := by exact_mod_cast h5
    linarith

/-- The slots of the strips of the pairs, with the branches `lowerLog`. -/
noncomputable def pairStrips (m : ℕ) : PlanarSlots (standardPunctures (2 * m)) m :=
  reSeparatedSlots pairStripPiece reSeparated_pairStripPiece

/-- The class of the strips is the class of the segments. -/
theorem localClass_pairStrips (R : Type) [CommRing R] (m : ℕ) :
    (pairStrips m).toSlotData.chart.localClass R m =
      (edgeSlots m).toSlotData.chart.localClass R m := by
  refine (piecesClass_eq_of_shrinks R reSeparated_pairStripPiece
    (reSeparated_pairPiece fun _ => none) fun k => ?_).symm
  refine { subset := fun z _ _ hz => ⟨?_, rfl⟩, zero_mem := fun z _ hp hz h0 => ?_ }
  · exact (Complex.abs_re_le_norm _).trans_lt
      (hz : ‖twistCoord (2 * m) (pairLeft k) z‖ < 1)
  · show ‖twistCoord (2 * m) (pairLeft k) z‖ < 1
    have hi : (twistCoord (2 * m) (pairLeft k) z).im = 0 := by
      rw [twistCoord_im, show z.im = 0 from h0, zero_mul]
    rw [Ray.norm_eq_abs_re hi]
    exact hz

end Braid.Config

noncomputable section

namespace Braid.PlatDisc

variable {n : ℕ} (D : PlatDisc n)

/-- A point of a tine strip goes to the strip of the same pair of standard punctures. -/
theorem mapsTo_strip (i : Fin n) :
    MapsTo (Config.pointHomeo D.toStandard_mem_iff) (D.strip i) ((Config.pairStrips n).slot i) := by
  intro z hz
  have hl := D.point_mem (leftIdx i)
  have hr := D.point_mem (rightIdx i)
  have hzm := Complex.re_mem_Icc (mem_closedBall_zero_iff.1 z.1.2)
  have h1 := D.knots_spec.2.2.1 ⟨hl.1.le, hl.2.le⟩ hzm hz.1
  have h2 := D.knots_spec.2.2.1 hzm ⟨hr.1.le, hr.2.le⟩ hz.2
  rw [D.knots_spec.2.2.2] at h1 h2
  show |(twistCoord (2 * n) (Config.pairLeft i) (D.toStandard z.1 : ℂ)).re| < 1
  have hL := congrArg Complex.re (twistCoord_left (2 * n) (Config.pairLeft i))
  have hR := congrArg Complex.re (twistCoord_right (2 * n) (Config.pairLeft i))
  simp only [twistCoord_re, Complex.ofReal_re, Complex.neg_re, Complex.one_re] at hL hR ⊢
  have hN : (0 : ℝ) < ((2 * n : ℕ) : ℝ) + 1 := by positivity
  change standardCoord (2 * n) (Config.pairLeft i : ℕ) < (D.toStandard z.1 : ℂ).re at h1
  change (D.toStandard z.1 : ℂ).re < standardCoord (2 * n) ((Config.pairLeft i : ℕ) + 1) at h2
  rw [abs_lt]
  constructor <;> nlinarith

/-- In a tine strip the rescaling multiplies the imaginary part by a positive number. -/
theorem im_toStandard_eq (i : Fin n) (z : UnmarkedPoint D.marked) (hz : z ∈ D.strip i) :
    ∃ a : ℝ, 0 < a ∧ (D.toStandard z.1 : ℂ).im = (z.1 : ℂ).im * a := by
  have hl := D.point_mem (leftIdx i)
  have hr := D.point_mem (rightIdx i)
  have hzm := Complex.re_mem_Icc (mem_closedBall_zero_iff.1 z.1.2)
  have hx : (z.1 : ℂ).re ∈ Ioo (-1 : ℝ) 1 := ⟨hl.1.trans hz.1, hz.2.trans hr.2⟩
  have h0 := D.knots_spec.2.2.1 (left_mem_Icc.2 (by norm_num)) hzm hx.1
  have h1 := D.knots_spec.2.2.1 hzm (right_mem_Icc.2 (by norm_num)) hx.2
  rw [D.knots_spec.1] at h0
  rw [D.knots_spec.2.1] at h1
  exact ⟨_, div_pos (Real.sqrt_pos.2 (by nlinarith)) (Real.sqrt_pos.2 (by nlinarith [hx.1, hx.2])),
    rfl⟩

/-- The configurations with one point in each tine strip are joined to the middles by moving the
points straight. -/
theorem isPreconnected_slots_strip : PreconnectedSpace (slots D.strip) := by
  suffices PathConnectedSpace (slots D.strip) from inferInstance
  have key : ∀ x : slots D.strip, Joined D.middles x := by
    rintro ⟨_, w, hw, rfl⟩
    let p : unitInterval → Fin n → ℂ := fun s i =>
      ((1 - (s : ℝ) : ℝ) : ℂ) * (D.mid i : ℂ) + ((s : ℝ) : ℂ) * ((w.1 i).1 : ℂ)
    have hre : ∀ s i, (p s i).re ∈ Ioo (D.point (leftIdx i)) (D.point (rightIdx i)) := by
      intro s i
      have h1 : D.mid i ∈ Ioo (D.point (leftIdx i)) (D.point (rightIdx i)) := by
        simpa [handleTuple, handlePoint, strip, stripSlots, Config.PlanarSlots.slot] using
          D.handleTuple_one_mem i
      have h2 : ((w.1 i).1 : ℂ).re ∈ Ioo (D.point (leftIdx i)) (D.point (rightIdx i)) := hw i
      have h3 := (convex_Ioo _ _) h1 h2 (sub_nonneg.2 s.2.2) s.2.1 (by ring)
      simpa [p, smul_eq_mul] using h3
    have hball : ∀ s i, ‖p s i‖ ≤ 1 := fun s i => mem_closedBall_zero_iff.1 (by
      have h := (convex_closedBall (0 : ℂ) 1) (mem_closedBall_zero_iff.2
        (show ‖(D.mid i : ℂ)‖ ≤ 1 by
          rw [Complex.norm_real, Real.norm_eq_abs]; exact (D.abs_mid_lt i).le))
        (w.1 i).1.2 (sub_nonneg.2 s.2.2) s.2.1 (by ring)
      simpa [p, Complex.real_smul] using h)
    have hnot : ∀ s i, p s i ∉ punctures D.marked := fun s i h => by
      obtain ⟨j, hj⟩ := D.mem_punctures_marked.1 h
      have h1 := hre s i
      rw [← hj, Complex.ofReal_re] at h1
      rcases D.point_le_left_or_right_le i j with (h' | rfl) | (h' | rfl) <;>
        linarith [D.margin_pos, h1.1, h1.2]
    let q : unitInterval → Fin n → UnmarkedPoint D.marked := fun s i =>
      ⟨⟨p s i, mem_closedBall_zero_iff.2 (hball s i)⟩, hnot s i⟩
    have hinj : ∀ s, Injective (q s) := fun s i j e => by
      by_contra hne
      exact Set.disjoint_left.1 (D.disjoint_strip hne) (show q s i ∈ D.strip i from hre s i)
        (e ▸ show q s j ∈ D.strip j from hre s j)
    refine ⟨{ toFun := fun s => ⟨UnorderedConfigurationSpace.mk ⟨q s, hinj s⟩, mem_image_of_mem _
        fun i => hre s i⟩
              continuous_toFun := ?_
              source' := ?_
              target' := ?_ }⟩
    · exact Continuous.subtype_mk (continuous_mk.comp (continuous_tuple fun i =>
        Continuous.subtype_mk (Continuous.subtype_mk (by fun_prop) _) _)) _
    · refine Subtype.ext (congrArg UnorderedConfigurationSpace.mk (Subtype.ext (funext fun i =>
        Subtype.ext (Subtype.ext ?_))))
      show p 0 i = D.handlePoint 1 i
      simp [p, handlePoint]
    · refine Subtype.ext (congrArg UnorderedConfigurationSpace.mk (Subtype.ext (funext fun i =>
        Subtype.ext (Subtype.ext ?_))))
      show p 1 i = _
      simp [p]
  exact ⟨⟨D.middles⟩, fun x y => (key x).symm.trans (key y)⟩

variable (c : D.BaseLift)

/-- The sheet passes through the end of the handles. -/
theorem sheet_middles : D.sheet c D.middles = D.handleEnd c :=
  LogCover.ext (D.proj_handleEnd c).symm fun a => by
    show D.stripLog a D.middles + D.sheetShift c a = _
    rw [sheetShift, add_sub_cancel]

/-- A configuration in the tine strips, moved by the rescaling, is one in the strips of the
pairs. -/
def stripImage : C(slots D.strip, (Config.pairStrips n).toSlotData.Conf) :=
  ⟨fun x => ⟨Config.spaceHomeo D.toStandard_mem_iff n x.1, x.2.elim fun _ hw =>
      hw.2 ▸ mem_image_of_mem _ fun i => D.mapsTo_strip i (hw.1 i)⟩,
    Continuous.subtype_mk
      ((Config.spaceHomeo D.toStandard_mem_iff n).continuous.comp continuous_subtype_val) _⟩

variable {D c}
  {Φ : C(D.Cover, LogCover.Total (Config.funs (P := standardPunctures (2 * n)) (n := n)))}

/-- **The sheet of the tine edges goes to the sheet of the strips of the pairs.** -/
theorem apply_sheet
    (hp : ∀ x, LogCover.proj (Φ x) = Config.spaceHomeo D.toStandard_mem_iff n (LogCover.proj x))
    (h0 : LogCover.log (Φ (D.handleEnd c)) 0 =
      ∑ i, Config.rayLog (2 * n) (D.toStandard ((D.handleTuple 1).1 i).1))
    (h1 : LogCover.log (Φ (D.handleEnd c)) 1 =
      ∑ i, ∑ j ∈ Finset.Ioi i, Config.lowerSep (D.toStandard ((D.handleTuple 1).1 i).1)
        (D.toStandard ((D.handleTuple 1).1 j).1))
    (x : slots D.strip) :
    Φ (D.sheet c x) = (Config.pairStrips n).toSlotData.sheet (D.stripImage x) := by
  have := D.isPreconnected_slots_strip
  refine congrFun ((LogCover.isCoveringMap_proj Config.continuous_funs
    Config.funs_ne_zero).eq_of_comp_eq (Φ.continuous.comp (D.sheet c).continuous)
    ((Config.pairStrips n).toSlotData.sheet.continuous.comp D.stripImage.continuous)
    (funext fun y => ?_) D.middles ?_) x
  · exact hp (D.sheet c y)
  · show Φ (D.sheet c D.middles) = (Config.pairStrips n).toSlotData.sheet (D.stripImage D.middles)
    rw [D.sheet_middles c]
    let w : Config.Tuples (standardPunctures (2 * n)) n :=
      ⟨Config.pointHomeo D.toStandard_mem_iff ∘ (D.handleTuple 1).1,
        (Config.pointHomeo D.toStandard_mem_iff).injective.comp (D.handleTuple 1).2⟩
    have hw : ∀ i, w.1 i ∈ (Config.pairStrips n).slot i := fun i =>
      D.mapsTo_strip i (D.handleTuple_one_mem i)
    refine LogCover.ext ((hp _).trans (by rw [D.proj_handleEnd c]; rfl)) fun a => ?_
    fin_cases a
    · exact h0.trans ((Config.pairStrips n).branch_zero_mk w hw).symm
    · exact h1.trans ((Config.pairStrips n).branch_one_mk w hw).symm

variable (D c) in
/-- The data of the sheet with the coordinates moved by the rescaling. -/
def rescaledData : SlotData (Config.funs (P := D.marked) (n := n)) :=
  { D.sheetData c with
    coord := fun i => ⟨fun z => (D.toStandard z.1.1 : ℂ).im,
      Complex.continuous_im.comp (continuous_subtype_val.comp (D.toStandard.continuous.comp
        (continuous_subtype_val.comp continuous_subtype_val)))⟩
    isClosed_zero := fun i => by
      refine (congrArg IsClosed (congrArg (Subtype.val '' ·) ?_)).mpr
        ((D.sheetData c).isClosed_zero i)
      ext z
      obtain ⟨a, ha, e⟩ := D.im_toStandard_eq i z.1 z.2
      show (D.toStandard z.1.1 : ℂ).im = 0 ↔ (z.1.1 : ℂ).im = 0
      rw [e, mul_eq_zero, or_iff_left ha.ne'] }

variable (D c) in
/-- The rescaled coordinates give the intersection class of the ball. -/
theorem localClass_rescaledData (k : ℕ) :
    (D.rescaledData c).chart.localClass ℤ k = intersectionClass (D.normalCoord c)
      (D.isOpen_range_sheet c) (D.isClosed_zero_normalCoord c) k := by
  show _ = (D.sheetData c).chart.localClass ℤ k
  refine (D.sheetData c).localClass_eq_of_mul_pos ℤ (D.rescaledData c) rfl
    (fun _ _ _ _ => rfl) _ (D.sheetData c).isClosed_zero
    (fun i => Subtype.coe_image_subset _ _) (fun i z h h' hz => ?_) k
  obtain ⟨a, ha, e⟩ := D.im_toStandard_eq i z h
  have hne : (z.1 : ℂ).im ≠ 0 := fun h0 => hz ⟨⟨z, h⟩, h0, rfl⟩
  show 0 < (z.1 : ℂ).im * (D.toStandard z.1 : ℂ).im
  rw [e, ← mul_assoc]
  exact mul_pos (mul_self_pos.2 hne) ha

/-- **The class of the ball** is the class of the segments after the map. -/
theorem coverMap_comp_localClass_edgeSlots
    (hp : ∀ x, LogCover.proj (Φ x) = Config.spaceHomeo D.toStandard_mem_iff n (LogCover.proj x))
    (hd : ∀ a x, Φ (LogCover.deck a x) = LogCover.deck a (Φ x))
    (h0 : LogCover.log (Φ (D.handleEnd c)) 0 =
      ∑ i, Config.rayLog (2 * n) (D.toStandard ((D.handleTuple 1).1 i).1))
    (h1 : LogCover.log (Φ (D.handleEnd c)) 1 =
      ∑ i, ∑ j ∈ Finset.Ioi i, Config.lowerSep (D.toStandard ((D.handleTuple 1).1 i).1)
        (D.toStandard ((D.handleTuple 1).1 j).1)) :
    HomologicalComplex.homologyMap (singularChainMap ℤ Φ) n ≫
        (Config.edgeSlots n).toSlotData.chart.localClass ℤ n =
      intersectionClass (D.normalCoord c) (D.isOpen_range_sheet c)
        (D.isClosed_zero_normalCoord c) n := by
  rw [← Config.localClass_pairStrips, ← D.localClass_rescaledData c]
  let S := (Config.pairStrips n).toSlotData
  have hs := apply_sheet (Φ := Φ) hp h0 h1
  have hU : MapsTo Φ (D.rescaledData c).chart.nhd S.chart.nhd := by
    rintro _ ⟨x, rfl⟩
    exact ⟨D.stripImage x, (hs x).symm⟩
  refine S.chart.localClass_comp_map ℤ (D.rescaledData c).chart Φ hU ?_ ?_ n
  · rintro ⟨_, ⟨⟨_, w, hw, rfl⟩, rfl⟩⟩
    let w' : Config.Tuples (standardPunctures (2 * n)) n :=
      ⟨Config.pointHomeo D.toStandard_mem_iff ∘ w.1,
        (Config.pointHomeo D.toStandard_mem_iff).injective.comp w.2⟩
    funext i
    rw [(D.rescaledData c).chart_toMap_apply w hw i]
    refine (S.chart_toMap_apply w' (fun j => D.mapsTo_strip j (hw j)) i).symm.trans ?_
    exact congrArg (fun y => S.chart.toMap y i) (Subtype.ext (hs ⟨UnorderedConfigurationSpace.mk w,
        mem_image_of_mem _ hw⟩).symm)
  · intro y hy
    obtain ⟨w', hw', hz, he⟩ := S.mem_zeroSet_chart.1 hy
    let φ := Config.pointHomeo D.toStandard_mem_iff
    let w : Config.Tuples D.marked n := ⟨φ.symm ∘ w'.1, φ.symm.injective.comp w'.2⟩
    have hw : ∀ i, w.1 i ∈ D.strip i := by
      intro i
      have hφ : φ (w.1 i) = w'.1 i := φ.apply_symm_apply _
      have hm : |(twistCoord (2 * n) (Config.pairLeft i) (D.toStandard (w.1 i).1 : ℂ)).re| < 1 := by
        show |(twistCoord (2 * n) (Config.pairLeft i) ((φ (w.1 i)).1 : ℂ)).re| < 1
        rw [hφ]
        exact hw' i
      have hL := congrArg Complex.re (twistCoord_left (2 * n) (Config.pairLeft i))
      have hR := congrArg Complex.re (twistCoord_right (2 * n) (Config.pairLeft i))
      simp only [twistCoord_re, Complex.ofReal_re, Complex.neg_re, Complex.one_re] at hL hR hm
      have hN : (0 : ℝ) < ((2 * n : ℕ) : ℝ) + 1 := by positivity
      rw [abs_lt] at hm
      have hzm := Complex.re_mem_Icc (mem_closedBall_zero_iff.1 (w.1 i).1.2)
      constructor
      · by_contra hle
        have hml := D.point_mem (leftIdx i)
        have h := D.knots_spec.2.2.1.monotoneOn hzm ⟨hml.1.le, hml.2.le⟩ (not_lt.1 hle)
        rw [D.knots_spec.2.2.2] at h
        change (D.toStandard (w.1 i).1 : ℂ).re ≤ standardCoord (2 * n) (Config.pairLeft i : ℕ) at h
        nlinarith
      · by_contra hle
        have hmr := D.point_mem (rightIdx i)
        have h := D.knots_spec.2.2.1.monotoneOn ⟨hmr.1.le, hmr.2.le⟩ hzm (not_lt.1 hle)
        rw [D.knots_spec.2.2.2] at h
        change standardCoord (2 * n) ((Config.pairLeft i : ℕ) + 1) ≤
          (D.toStandard (w.1 i).1 : ℂ).re at h
        nlinarith
    have hproj : LogCover.proj y = UnorderedConfigurationSpace.mk w := by
      refine (Config.spaceHomeo D.toStandard_mem_iff n).injective ((hp y).symm.trans ?_)
      rw [← he, Config.spaceHomeo_mk]
      exact congrArg UnorderedConfigurationSpace.mk (Subtype.ext (funext fun i =>
          (φ.apply_symm_apply _).symm))
    obtain ⟨a, ha⟩ := LogCover.exists_deck_eq (x := D.sheet c ⟨UnorderedConfigurationSpace.mk w,
        mem_image_of_mem _ hw⟩)
      (y := y) hproj.symm
    refine ⟨⟨UnorderedConfigurationSpace.mk w, mem_image_of_mem _ hw⟩, ?_⟩
    have he' : Φ y = S.sheet (D.stripImage ⟨UnorderedConfigurationSpace.mk w, mem_image_of_mem _
        hw⟩) := by
      rw [← he]
      exact congrArg S.sheet (Subtype.ext (congrArg UnorderedConfigurationSpace.mk (Subtype.ext
        (funext fun i => (φ.apply_symm_apply _).symm))))
    rw [← ha, hd, hs] at he'
    rw [← ha, LogCover.eq_zero_of_deck_eq he', LogCover.deck_zero]
    rfl

/-- The exponents of a covering transformation as a homomorphism. -/
def exponentsHom : Multiplicative (ℤ × ℤ) →* Multiplicative (Fin 2 → ℤ) where
  toFun g := Multiplicative.ofAdd (exponents g)
  map_one' := congrArg Multiplicative.ofAdd (funext fun k => by fin_cases k <;> rfl)
  map_mul' g h := congrArg Multiplicative.ofAdd (exponents_mul g h)

/-- The monomial of the substitution is the character `q ↦ u`, `t ↦ -u⁻¹` at `u = x ^ 4`. -/
theorem substituteMonomial_eq (g : Multiplicative (ℤ × ℤ)) :
    substituteMonomial g =
      (((LaurentPolynomial.isUnit_T (R := ℤ) 4).unit ^ (exponentsHom g).toAdd 0 *
        (-(LaurentPolynomial.isUnit_T (R := ℤ) 4).unit⁻¹) ^ (exponentsHom g).toAdd 1 :
          (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) := by
  set u := (LaurentPolynomial.isUnit_T (R := ℤ) 4).unit with hu
  have hT : ∀ k : ℤ, ((u ^ k : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) =
      LaurentPolynomial.T (4 * k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [zpow_add_one, Units.val_mul, ih, hu, IsUnit.unit_spec,
        ← LaurentPolynomial.T_add]; ring_nf
    | pred k ih =>
      rw [zpow_sub_one, Units.val_mul, ih, Units.inv_eq_of_mul_eq_one_right
        (a := LaurentPolynomial.T (-4)) ?_, ← LaurentPolynomial.T_add]
      · ring_nf
      · rw [hu, IsUnit.unit_spec, ← LaurentPolynomial.T_add]
        simp
  show LaurentPolynomial.C _ * _ =
    ((u ^ (Multiplicative.toAdd g).1 * (-u⁻¹) ^ (Multiplicative.toAdd g).2 :
      (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ)
  generalize (Multiplicative.toAdd g).1 = i, (Multiplicative.toAdd g).2 = j
  rw [← neg_one_mul u⁻¹, mul_zpow, inv_zpow', mul_left_comm, ← zpow_add, Units.val_mul, hT,
    sub_eq_add_neg]
  congr 1
  rcases Int.even_or_odd j with hj | hj
  · simp [hj.neg_one_zpow]
  · simp [hj.neg_one_zpow]

section Pairing

variable
  (hp : ∀ x, LogCover.proj (Φ x) = Config.spaceHomeo D.toStandard_mem_iff n (LogCover.proj x))
  (hd : ∀ a x, Φ (LogCover.deck a x) = LogCover.deck a (Φ x))
  (h0 : LogCover.log (Φ (D.handleEnd c)) 0 =
    ∑ i, Config.rayLog (2 * n) (D.toStandard ((D.handleTuple 1).1 i).1))
  (h1 : LogCover.log (Φ (D.handleEnd c)) 1 =
    ∑ i, ∑ j ∈ Finset.Ioi i, Config.lowerSep (D.toStandard ((D.handleTuple 1).1 i).1)
      (D.toStandard ((D.handleTuple 1).1 j).1))

include hp hd h0 h1

/-- The intersection number with a translate of the ball, in the cover of the standard
punctures. -/
theorem coeff_standardBallPairing (g : Multiplicative (ℤ × ℤ)) (y : D.Homology) :
    (D.standardBallPairing c y).coeff g =
      ((Config.edgeSlots n).toSlotData.chart.pairing ℤ (orientationFunctional n)
        (Config.edgeSlots n).toSlotData.translatesLocallyFinite
        ((HomologicalComplex.homologyMap (singularChainMap ℤ Φ) n).hom y)).coeff
          (exponentsHom g) := by
  rw [ZeroSetChart.coeff_pairing]
  show orientationFunctional n _ = orientationFunctional n _
  rw [← coverMap_comp_localClass_edgeSlots hp hd h0 h1]
  refine congrArg (orientationFunctional n) ?_
  have e : Φ.comp (ZeroSetChart.smulMap g⁻¹ : C(D.Cover, D.Cover)) =
      (ZeroSetChart.smulMap (exponentsHom g)⁻¹).comp Φ := by
    refine ContinuousMap.ext fun x => ?_
    rw [← map_inv]
    exact hd (exponents g⁻¹) x
  have h := congrArg (fun f => HomologicalComplex.homologyMap (singularChainMap ℤ f) n ≫
    (Config.edgeSlots n).toSlotData.chart.localClass ℤ n) e
  simp only [singularChainMap_comp, HomologicalComplex.homologyMap_comp, Category.assoc] at h
  exact congrArg (fun f => f.hom y) h

/-- **The pairing with the ball** at `t = -q⁻¹` is the pairing with the segments between the
standard punctures, after the map. -/
theorem substitute_standardBallPairing (y : D.Homology) :
    substitute (D.standardBallPairing c y) =
      Config.specialise (LaurentPolynomial.isUnit_T 4).unit
        ((Config.edgeSlots n).toSlotData.chart.pairing ℤ (orientationFunctional n)
          (Config.edgeSlots n).toSlotData.translatesLocallyFinite
          ((HomologicalComplex.homologyMap (singularChainMap ℤ Φ) n).hom y)) := by
  have hinj : Injective exponentsHom := fun g h e => by
    have e' := congrArg Multiplicative.toAdd e
    exact Multiplicative.toAdd.injective (Prod.ext (congrFun e' 0) (congrFun e' 1))
  have hmap : MonoidAlgebra.mapDomainRingHom ℤ exponentsHom (D.standardBallPairing c y) =
      (Config.edgeSlots n).toSlotData.chart.pairing ℤ (orientationFunctional n)
        (Config.edgeSlots n).toSlotData.translatesLocallyFinite
        ((HomologicalComplex.homologyMap (singularChainMap ℤ Φ) n).hom y) := by
    refine MonoidAlgebra.ext (Finsupp.ext fun b => ?_)
    obtain ⟨g, rfl⟩ : ∃ g, exponentsHom g = b :=
      ⟨Multiplicative.ofAdd (b.toAdd 0, b.toAdd 1), Multiplicative.toAdd.injective
        (funext fun k => by fin_cases k <;> rfl)⟩
    rw [← coeff_standardBallPairing hp hd h0 h1 g y]
    simp [Finsupp.mapDomain_apply hinj]
  rw [← hmap]
  induction D.standardBallPairing c y using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, hx, hx']
  | single g k =>
    rw [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single, substitute,
      MonoidAlgebra.lift_single, Config.specialise_single, zsmul_eq_mul]
    exact congrArg _ (substituteMonomial_eq g)

end Pairing

variable (D c) in
/-- **The pairing with the ball** at `t = -q⁻¹`, transported by `toStandardCover`. -/
theorem substitute_standardBallPairing_toStandardCover (y : D.Homology) :
    substitute (D.standardBallPairing c y) =
      Config.specialise (LaurentPolynomial.isUnit_T 4).unit
        ((Config.edgeSlots n).toSlotData.chart.pairing ℤ (orientationFunctional n)
          (Config.edgeSlots n).toSlotData.translatesLocallyFinite
          ((HomologicalComplex.homologyMap
            (singularChainMap ℤ (D.toStandardCover c : C(_, _))) n).hom y)) :=
  substitute_standardBallPairing (fun x => D.proj_toStandardCover c x)
    (fun a x => D.toStandardCover_deck c a x) (D.log_toStandardCover_handleEnd c).1
    (D.log_toStandardCover_handleEnd c).2 y

end Braid.PlatDisc

end

/-
Coordinates of the glued cylinder near the identified discs.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CapQuotient.Extended
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CapQuotient.Glued
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CapQuotient.Model

/-!
# Coordinates of the glued cylinder near the identified discs

Next to the identified disc of a pair and round its rim the glued cylinder is the image of two
coordinate domains; both maps are injective, continuous and open.

## Main definitions

* `DefectTQFT.FRS.CapCharts.discMap`, `DefectTQFT.FRS.CapCharts.seamMap`: the points of the
  cylinder of a coordinate, read on one side.
* `DefectTQFT.FRS.CapCharts.discQ`, `DefectTQFT.FRS.CapCharts.seamQ`: the coordinate maps.
-/

open CategoryTheory DGGPR Set Manifold

noncomputable section

universe v u

namespace DefectTQFT.FRS

open CapModel HalfAngle

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S T : DecoratedSurface C} {P : ArcPairs S} {glue : S.surface.carrier → T.surface.carrier}

/-- The point of the segment at the depth `t` below the top. -/
def topHeight (t : ℝ) : Icc (0 : ℝ) 1 :=
  projIcc 0 1 zero_le_one (1 - t)

theorem coe_topHeight {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (topHeight t : ℝ) = 1 - t :=
  congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨by linarith [ht.2], by linarith [ht.1]⟩)

theorem topHeight_one_sub (s : Icc (0 : ℝ) 1) : topHeight (1 - s) = s := by
  rw [topHeight, sub_sub_cancel]
  exact projIcc_val zero_le_one s

theorem continuous_topHeight : Continuous topHeight :=
  continuous_projIcc.comp (continuous_const.sub continuous_id)

theorem exists_side_mul_nonneg (x : ℝ) : ∃ b, 0 ≤ side b * x := by
  rcases le_total 0 x with h | h
  · exact ⟨true, by simpa [side] using h⟩
  · exact ⟨false, by simpa [side] using h⟩

/-- The side of a real number. -/
def sideOf (x : ℝ) : Bool :=
  decide (0 ≤ x)

theorem side_sideOf_mul (x : ℝ) : 0 ≤ side (sideOf x) * x := by
  by_cases h : 0 ≤ x
  · simp [sideOf, h, side]
  · simpa [sideOf, h, side] using (not_le.1 h).le

theorem eq_zero_of_sides {x : ℝ} {b : Bool} (hb : 0 ≤ side b * x) (hb' : 0 ≤ side (!b) * x) :
    x = 0 := by
  rw [side_not] at hb'
  have h : side b * x = 0 := le_antisymm (by linarith) hb
  simpa [← mul_assoc, side_mul_self] using congrArg (side b * ·) h

namespace ArcPairs

/-- Off the rims every point of a cap is identified with its mirror point alone. -/
theorem identified_cap {i : Fin P.num} {b : Bool} {p : ℝ × ℝ × ℝ} (hp : p ∈ hemisphere b) :
    P.Identified (P.cap i b p) (P.cap i (!b) (flipZ p)) := by
  cases b
  · exact ⟨i, flipZ p, flipZ_mem_hemisphere hp, Or.inr ⟨rfl, by rw [flipZ_flipZ]⟩⟩
  · exact ⟨i, p, hp, Or.inl ⟨rfl, rfl⟩⟩

theorem Identified.eq_cap {i : Fin P.num} {b : Bool} {p : ℝ × ℝ × ℝ} {y : S.surface.carrier}
    (h : P.Identified (P.cap i b p) y) (hp : p ∈ hemisphere b) :
    y = P.cap i (!b) (flipZ p) :=
  h.right_unique (identified_cap hp)

theorem Identified.mem_closedCaps {x y : S.surface.carrier} (h : P.Identified x y) :
    x ∈ P.closedCaps := by
  obtain ⟨i, p, hp, ⟨rfl, -⟩ | ⟨-, rfl⟩⟩ := h
  · exact P.cap_mem_closedCaps i hp
  · exact P.cap_mem_closedCaps i (by simpa using flipZ_mem_hemisphere hp)

end ArcPairs

namespace CapCharts

variable (K : CapCharts P glue)

/-- The height of a point over the continued cap of the side `b`, positive inside the cap. -/
def height (i : Fin P.num) (b : Bool) (s : S.surface.carrier) : ℝ :=
  side b * (K.coord i b s).2.2

theorem width_le_half : K.width ≤ 1 / 2 :=
  K.width_mem.2.le

theorem mem_region_of_hemisphere {i : Fin P.num} {b : Bool} {p : ℝ × ℝ × ℝ}
    (hp : p ∈ hemisphere b) : P.cap i b p ∈ K.region i b ∧ K.coord i b (P.cap i b p) = p :=
  K.cap_mem i b p ⟨hp.1, (neg_neg_of_pos K.width_mem.1).trans_le hp.2⟩

/-- A point of a continued cap lies in a closed cap exactly when its height is not negative. -/
theorem mem_closedCaps_iff {i : Fin P.num} {b : Bool} {s : S.surface.carrier}
    (hs : s ∈ K.region i b) : s ∈ P.closedCaps ↔ 0 ≤ K.height i b s := by
  constructor
  · intro h
    obtain ⟨j, c, p, hp, rfl⟩ := P.exists_of_mem_closedCaps h
    obtain ⟨hm, he⟩ := K.mem_region_of_hemisphere (i := j) hp
    obtain ⟨rfl, rfl⟩ := K.disjoint _ _ _ _ _ hs hm
    rw [height, he]
    exact hp.2
  · intro h
    obtain ⟨h1, h2⟩ := K.coord_mem i b s hs
    rw [← h2]
    exact P.cap_mem_closedCaps i ⟨h1.1, h⟩

/-- The point of the cylinder of a disc coordinate, read on the side `b`. -/
def discMap (i : Fin P.num) (b : Bool) (x : Model) : Icc (0 : ℝ) 1 × S.surface.carrier :=
  (topHeight (side b * depth x), P.cap i b (discPoint b x.2))

/-- The point of the cylinder of a seam coordinate, read on the side `b`. -/
def seamMap (i : Fin P.num) (b : Bool) (x : Model) : Icc (0 : ℝ) 1 × S.surface.carrier :=
  (topHeight (side b * (seamHeight x).2), P.cap i b (seamPoint b x))

/-- The disc coordinate of a point over a continued cap. -/
def discInv (i : Fin P.num) (b : Bool) (a : Icc (0 : ℝ) 1 × S.surface.carrier) : Model :=
  (halfLineMk (2 + side b * (1 - a.1)), planePart (K.coord i b a.2))

/-- The seam coordinate of a point over a continued cap. -/
def seamInv (i : Fin P.num) (b : Bool) (a : Icc (0 : ℝ) 1 × S.surface.carrier) : Model :=
  seamCoord (halveAngle b (K.height i b a.2, 1 - a.1))
    (‖planePart (K.coord i b a.2)‖⁻¹ • planePart (K.coord i b a.2))

/-- The points over the continued cap that lie near the identified disc, off the rim. -/
def discZone (i : Fin P.num) (b : Bool) : Set (Icc (0 : ℝ) 1 × S.surface.carrier) :=
  {a | a.2 ∈ K.region i b ∧ 0 < K.height i b a.2 ∧ 1 - (a.1 : ℝ) < K.width}

/-- The points over the continued cap that lie near the rim. -/
def seamZone (i : Fin P.num) (b : Bool) : Set (Icc (0 : ℝ) 1 × S.surface.carrier) :=
  {a | a.2 ∈ K.region i b ∧ radius (K.height i b a.2, 1 - (a.1 : ℝ)) < K.width}

theorem continuousOn_height (i : Fin P.num) (b : Bool) :
    ContinuousOn (K.height i b) (K.region i b) := fun s hs =>
  (continuousAt_const.mul ((continuous_snd.comp continuous_snd).continuousAt.comp
    (K.contMDiffAt_coord i b s hs).continuousAt)).continuousWithinAt

theorem isOpen_discZone (i : Fin P.num) (b : Bool) : IsOpen (K.discZone i b) := by
  have h : IsOpen {a : Icc (0 : ℝ) 1 × S.surface.carrier | a.2 ∈ K.region i b} :=
    (K.region i b).2.preimage continuous_snd
  have hc : ContinuousOn (fun a : Icc (0 : ℝ) 1 × S.surface.carrier =>
      (K.height i b a.2, 1 - (a.1 : ℝ))) {a | a.2 ∈ K.region i b} :=
    ((K.continuousOn_height i b).comp continuousOn_snd fun a ha => ha).prodMk
      (by fun_prop : Continuous fun a : Icc (0 : ℝ) 1 × S.surface.carrier =>
        1 - (a.1 : ℝ)).continuousOn
  exact hc.isOpen_inter_preimage h (isOpen_Ioi.prod isOpen_Iio :
    IsOpen (Ioi (0 : ℝ) ×ˢ Iio K.width))

theorem isOpen_seamZone (i : Fin P.num) (b : Bool) : IsOpen (K.seamZone i b) := by
  have h : IsOpen {a : Icc (0 : ℝ) 1 × S.surface.carrier | a.2 ∈ K.region i b} :=
    (K.region i b).2.preimage continuous_snd
  have hc : ContinuousOn (fun a : Icc (0 : ℝ) 1 × S.surface.carrier =>
      (K.height i b a.2, 1 - (a.1 : ℝ))) {a | a.2 ∈ K.region i b} :=
    ((K.continuousOn_height i b).comp continuousOn_snd fun a ha => ha).prodMk
      (by fun_prop : Continuous fun a : Icc (0 : ℝ) 1 × S.surface.carrier =>
        1 - (a.1 : ℝ)).continuousOn
  exact hc.isOpen_inter_preimage h (isOpen_Iio.preimage continuous_radius :
    IsOpen (radius ⁻¹' Iio K.width))

theorem side_depth_mem {x : Model} (hx : x ∈ discDomain K.width) {b : Bool}
    (hb : 0 ≤ side b * depth x) :
    side b * depth x ∈ Icc (0 : ℝ) 1 ∧ side b * depth x < K.width := by
  have h : side b * depth x < K.width := by
    rw [← abs_of_nonneg hb, abs_side_mul]
    exact hx.1
  exact ⟨⟨hb, h.le.trans (K.width_le_half.trans (by norm_num))⟩, h⟩

theorem discMap_mem {i : Fin P.num} {b : Bool} {x : Model} (hx : x ∈ discDomain K.width)
    (hb : 0 ≤ side b * depth x) :
    discMap i b x ∈ K.discZone i b ∧ K.discInv i b (discMap i b x) = x := by
  obtain ⟨ht, htw⟩ := K.side_depth_mem hx hb
  have hv : ‖x.2‖ < 1 := hx.2
  obtain ⟨hp, hp0⟩ := discPoint_mem b hv.le
  obtain ⟨hm, he⟩ := K.mem_region_of_hemisphere (i := i) (b := b) ⟨hp, hp0⟩
  have h1 : 1 - ((discMap i b x).1 : ℝ) = side b * depth x := by
    show 1 - (topHeight (side b * depth x) : ℝ) = _
    rw [coe_topHeight ht, sub_sub_cancel]
  refine ⟨⟨hm, ?_, h1.trans_lt htw⟩, ?_⟩
  · show 0 < side b * (K.coord i b (P.cap i b (discPoint b x.2))).2.2
    rw [he, discPoint, side_mul_side_mul]
    exact Real.sqrt_pos.2 (by nlinarith [norm_nonneg x.2])
  · show (halfLineMk (2 + side b * (1 - ((discMap i b x).1 : ℝ))),
      planePart (K.coord i b (P.cap i b (discPoint b x.2)))) = x
    rw [h1, he, planePart_discPoint, side_mul_side_mul, depth, add_sub_cancel, halfLineMk_coord]

theorem discInv_mem {i : Fin P.num} {b : Bool} {a : Icc (0 : ℝ) 1 × S.surface.carrier}
    (ha : a ∈ K.discZone i b) :
    K.discInv i b a ∈ discDomain K.width ∧ 0 ≤ side b * depth (K.discInv i b a) ∧
      discMap i b (K.discInv i b a) = a := by
  obtain ⟨hm, hz, ht⟩ := ha
  obtain ⟨hp, he⟩ := K.coord_mem i b a.2 hm
  have ha1 := a.1.2
  have hd : depth (K.discInv i b a) = side b * (1 - (a.1 : ℝ)) := by
    show halfLineCoord (halfLineMk (2 + side b * (1 - (a.1 : ℝ)))) - 2 = _
    rw [halfLineCoord_mk_of_nonneg ?_, add_sub_cancel_left]
    cases b <;> simp [side] <;> linarith [ha1.1, ha1.2, K.width_le_half]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [hd, abs_side_mul, abs_of_nonneg (by linarith [ha1.2])]
    exact ht
  · show ‖planePart (K.coord i b a.2)‖ < 1
    have h2 := norm_planePart_sq hp.1
    have h3 : 0 < (K.coord i b a.2).2.2 ^ 2 := by
      have : (K.coord i b a.2).2.2 ^ 2 = K.height i b a.2 ^ 2 := by
        rw [height, mul_pow, sq (side b), side_mul_self, one_mul]
      rw [this]
      positivity
    nlinarith [norm_nonneg (planePart (K.coord i b a.2))]
  · rw [hd, side_mul_side_mul]
    linarith [ha1.2]
  · refine Prod.ext ?_ ?_
    · show topHeight (side b * depth (K.discInv i b a)) = a.1
      rw [hd, side_mul_side_mul, topHeight_one_sub]
    · show P.cap i b (discPoint b (planePart (K.coord i b a.2))) = a.2
      rw [discPoint_planePart hp.1 hz.le, he]

theorem seamMap_mem {i : Fin P.num} {b : Bool} {x : Model} (hx : x ∈ seamDomain K.width)
    (hb : 0 ≤ side b * (seamPair x).2) :
    seamMap i b x ∈ K.seamZone i b ∧ K.seamInv i b (seamMap i b x) = x ∧
      K.height i b (seamMap i b x).2 = (seamHeight x).1 ∧
      1 - ((seamMap i b x).1 : ℝ) = |(seamHeight x).2| := by
  have hw := K.width_le_half
  have hr : radius (seamPair x) < K.width := hx
  have hx0 := norm_pos_iff.1 (norm_snd_pos hw hx)
  have hb' := side_mul_seamHeight_nonneg x hb
  have hs : side b * (seamHeight x).2 = |(seamHeight x).2| := by
    rw [← abs_side_mul b, abs_of_nonneg hb']
  have ht : |(seamHeight x).2| ≤ 1 :=
    (abs_snd_le_radius _).trans ((radius_seamHeight x).trans_le (by linarith))
  have h1 : 1 - ((seamMap i b x).1 : ℝ) = |(seamHeight x).2| := by
    show 1 - (topHeight (side b * (seamHeight x).2) : ℝ) = _
    rw [hs, coe_topHeight ⟨abs_nonneg _, ht⟩, sub_sub_cancel]
  have hz : -K.width < side b * (seamPoint b x).2.2 := by
    show -K.width < side b * (side b * (seamHeight x).1)
    rw [side_mul_side_mul]
    linarith [(abs_lt.1 ((abs_fst_le_radius _).trans_lt
      ((radius_seamHeight x).trans_lt hr))).1]
  obtain ⟨hm, he⟩ := K.cap_mem i b _ ⟨seamPoint_mem b hw hx, hz⟩
  have h2 : K.height i b (seamMap i b x).2 = (seamHeight x).1 := by
    show side b * (K.coord i b (P.cap i b (seamPoint b x))).2.2 = _
    rw [he]
    exact side_mul_side_mul b _
  refine ⟨⟨hm, ?_⟩, ?_, h2, h1⟩
  · rw [h1, h2]
    exact (show radius ((seamHeight x).1, |(seamHeight x).2|) = radius (seamHeight x) by
      simp [radius]).trans_lt ((radius_seamHeight x).trans_lt hr)
  · rw [seamInv, h2, h1, seamPair_eq_halveAngle x hb]
    show seamCoord (seamPair x) (‖planePart (K.coord i b (P.cap i b (seamPoint b x)))‖⁻¹ •
      planePart (K.coord i b (P.cap i b (seamPoint b x)))) = x
    have hq : 0 < √(1 - (seamHeight x).1 ^ 2) :=
      Real.sqrt_pos.2 (by linarith [sq_seamHeight_lt hw hx])
    rw [he, seamPoint, planePart_rimPoint, norm_smul, norm_seamDir hx0, mul_one,
      Real.norm_eq_abs, abs_of_pos hq, smul_smul, inv_mul_cancel₀ hq.ne', one_smul,
      seamCoord_seamPair hx0]

theorem sq_height_lt_one {i : Fin P.num} {b : Bool} {a : Icc (0 : ℝ) 1 × S.surface.carrier}
    (ha : a ∈ K.seamZone i b) : (K.coord i b a.2).2.2 ^ 2 < 1 := by
  have h := (abs_fst_le_radius (K.height i b a.2, 1 - (a.1 : ℝ))).trans_lt
    (ha.2.trans_le K.width_le_half)
  simp only [height, abs_side_mul] at h
  rw [← sq_abs]
  nlinarith [abs_nonneg (K.coord i b a.2).2.2]

theorem seamInv_mem {i : Fin P.num} {b : Bool} {a : Icc (0 : ℝ) 1 × S.surface.carrier}
    (ha : a ∈ K.seamZone i b) :
    K.seamInv i b a ∈ seamDomain K.width ∧ 0 ≤ side b * (seamPair (K.seamInv i b a)).2 ∧
      seamMap i b (K.seamInv i b a) = a ∧
      seamPair (K.seamInv i b a) = halveAngle b (K.height i b a.2, 1 - a.1) := by
  have hlt := K.sq_height_lt_one ha
  obtain ⟨hm, hr⟩ := ha
  obtain ⟨hp, he⟩ := K.coord_mem i b a.2 hm
  have hn : planePart (K.coord i b a.2) ≠ 0 := fun h => by
    have := norm_planePart_sq hp.1
    rw [h, norm_zero] at this
    linarith
  have hr' : radius (halveAngle b (K.height i b a.2, 1 - (a.1 : ℝ))) < K.width := by
    rw [radius_halveAngle]
    exact hr
  obtain ⟨e1, e2⟩ := seamPair_seamCoord
    (u := ‖planePart (K.coord i b a.2)‖⁻¹ • planePart (K.coord i b a.2))
    (halveAngle_fst_nonneg b (K.height i b a.2, 1 - (a.1 : ℝ)))
    (by linarith [(abs_lt.1 ((abs_snd_le_radius _).trans_lt hr')).1, K.width_le_half])
    (norm_smul_inv_norm hn)
  have e3 : seamHeight (K.seamInv i b a) = (K.height i b a.2, side b * (1 - (a.1 : ℝ))) := by
    rw [seamHeight, seamInv, e1, doubleAngle_halveAngle b (by linarith [a.1.2.2])]
    rfl
  refine ⟨?_, ?_, ?_, e1⟩
  · show radius (seamPair (K.seamInv i b a)) < K.width
    rw [seamInv, e1]
    exact hr'
  · rw [seamInv, e1]
    exact quadrantSign_mul_halveAngle_nonneg b _
  · refine Prod.ext ?_ ?_
    · show topHeight (side b * (seamHeight (K.seamInv i b a)).2) = a.1
      rw [e3, side_mul_side_mul, topHeight_one_sub]
    · show P.cap i b (rimPoint b (seamHeight (K.seamInv i b a)).1
        (seamDir (K.seamInv i b a))) = a.2
      rw [e3, seamInv, e2, height, rimPoint_normalize b hp.1 hlt, he]

/-- The coordinate map of the disc of a pair. -/
def discQ (_ : CapCharts P glue) (i : Fin P.num) (x : Model) : P.Glued :=
  P.glued (discMap i (sideOf (depth x)) x)

/-- The coordinate map round the rim of a pair. -/
def seamQ (_ : CapCharts P glue) (i : Fin P.num) (x : Model) : P.Glued :=
  P.glued (seamMap i (sideOf (seamPair x).2) x)

theorem glued_discMap_not {i : Fin P.num} {b : Bool} {x : Model} (hx : x ∈ discDomain K.width)
    (h0 : depth x = 0) : P.glued (discMap i b x) = P.glued (discMap i (!b) x) := by
  refine P.glued_eq_iff.2 (Or.inr ?_)
  simp only [discMap, h0, mul_zero]
  refine ⟨?_, ?_, ?_⟩
  · rw [coe_topHeight ⟨le_rfl, zero_le_one⟩, sub_zero]
  · rw [coe_topHeight ⟨le_rfl, zero_le_one⟩, sub_zero]
  · obtain ⟨hp, hp0⟩ := discPoint_mem b (le_of_lt hx.2)
    simpa [flipZ_discPoint] using ArcPairs.identified_cap (P := P) (i := i) ⟨hp, hp0⟩

theorem discQ_eq {i : Fin P.num} {b : Bool} {x : Model} (hx : x ∈ discDomain K.width)
    (hb : 0 ≤ side b * depth x) : K.discQ i x = P.glued (discMap i b x) := by
  by_cases h : sideOf (depth x) = b
  · rw [discQ, h]
  · have h' : sideOf (depth x) = !b := by
      revert h; cases sideOf (depth x) <;> cases b <;> simp
    rw [discQ, h']
    exact (K.glued_discMap_not hx
      (eq_zero_of_sides hb (h' ▸ side_sideOf_mul (depth x)))).symm

theorem glued_seamMap_not {i : Fin P.num} {b : Bool} {x : Model}
    (hx : x ∈ seamDomain K.width) (h0 : (seamPair x).2 = 0) :
    P.glued (seamMap i b x) = P.glued (seamMap i (!b) x) := by
  have hs : (seamHeight x).2 = 0 := by simp [seamHeight, doubleAngle, h0]
  have hz : 0 ≤ (seamHeight x).1 := by
    simp only [seamHeight, doubleAngle, h0]
    exact div_nonneg (by nlinarith [sq_nonneg (seamPair x).1]) (radius_nonneg _)
  refine P.glued_eq_iff.2 (Or.inr ?_)
  simp only [seamMap, hs, mul_zero]
  refine ⟨?_, ?_, ?_⟩
  · rw [coe_topHeight ⟨le_rfl, zero_le_one⟩, sub_zero]
  · rw [coe_topHeight ⟨le_rfl, zero_le_one⟩, sub_zero]
  · have hp : seamPoint b x ∈ hemisphere b := ⟨seamPoint_mem b K.width_le_half hx,
      show 0 ≤ side b * (seamPoint b x).2.2 from (side_mul_side_mul b _).symm ▸ hz⟩
    simpa [seamPoint, flipZ_rimPoint] using ArcPairs.identified_cap (P := P) (i := i) hp

theorem seamQ_eq {i : Fin P.num} {b : Bool} {x : Model} (hx : x ∈ seamDomain K.width)
    (hb : 0 ≤ side b * (seamPair x).2) : K.seamQ i x = P.glued (seamMap i b x) := by
  by_cases h : sideOf (seamPair x).2 = b
  · rw [seamQ, h]
  · have h' : sideOf (seamPair x).2 = !b := by
      revert h; cases sideOf (seamPair x).2 <;> cases b <;> simp
    rw [seamQ, h']
    exact (K.glued_seamMap_not hx
      (eq_zero_of_sides hb (h' ▸ side_sideOf_mul (seamPair x).2))).symm

/-- The points of the cylinder over a point of a disc coordinate are its readings. -/
theorem exists_of_glued_eq_discQ {a : Icc (0 : ℝ) 1 × S.surface.carrier} {i : Fin P.num}
    {x : Model} (hx : x ∈ discDomain K.width) (h : P.glued a = K.discQ i x) :
    ∃ b, 0 ≤ side b * depth x ∧ a = discMap i b x := by
  obtain ⟨b, hb⟩ := exists_side_mul_nonneg (depth x)
  rw [K.discQ_eq hx hb] at h
  rcases P.glued_eq_iff.1 h with rfl | ⟨h1, h2, h3⟩
  · exact ⟨b, hb, rfl⟩
  · obtain ⟨ht, -⟩ := K.side_depth_mem hx hb
    have h0 : depth x = 0 := by
      have : (topHeight (side b * depth x) : ℝ) = 1 := h2
      rw [coe_topHeight ht] at this
      exact eq_zero_of_sides hb (by rw [side_not]; linarith)
    have hp := discPoint_mem b (le_of_lt hx.2)
    refine ⟨!b, by simp [h0], Prod.ext ?_ ?_⟩
    · refine Subtype.ext (h1.trans ?_)
      simp [discMap, h0, coe_topHeight]
    · rw [h3.symm.eq_cap (i := i) (b := b) (p := discPoint b x.2) hp, flipZ_discPoint]
      rfl

/-- The points of the cylinder over a point of a seam coordinate are its readings. -/
theorem exists_of_glued_eq_seamQ {a : Icc (0 : ℝ) 1 × S.surface.carrier} {i : Fin P.num}
    {x : Model} (hx : x ∈ seamDomain K.width) (h : P.glued a = K.seamQ i x) :
    ∃ b, 0 ≤ side b * (seamPair x).2 ∧ a = seamMap i b x := by
  obtain ⟨b, hb⟩ := exists_side_mul_nonneg (seamPair x).2
  rw [K.seamQ_eq hx hb] at h
  rcases P.glued_eq_iff.1 h with rfl | ⟨h1, h2, h3⟩
  · exact ⟨b, hb, rfl⟩
  · obtain ⟨hm, -, hz, ht⟩ := K.seamMap_mem (i := i) hx hb
    have hs : (seamHeight x).2 = 0 := abs_eq_zero.1 (by rw [← ht, h2, sub_self])
    have hz0 : 0 ≤ (seamHeight x).1 := hz ▸ (K.mem_closedCaps_iff hm.1).1 h3.symm.mem_closedCaps
    have hY : (seamPair x).2 = 0 := by
      have e := seamPair_eq_halveAngle x hb
      rw [hs, abs_zero] at e
      rw [← e]
      simp [halveAngle, radius, Real.sqrt_sq hz0]
    have hp : seamPoint b x ∈ hemisphere b := ⟨seamPoint_mem b K.width_le_half hx,
      show 0 ≤ side b * (seamPoint b x).2.2 from (side_mul_side_mul b _).symm ▸ hz0⟩
    refine ⟨!b, by simp [hY], Prod.ext ?_ ?_⟩
    · refine Subtype.ext (h1.trans ?_)
      simp [seamMap, hs, coe_topHeight]
    · rw [h3.symm.eq_cap (i := i) (b := b) (p := seamPoint b x) hp]
      simp [seamMap, seamPoint, flipZ_rimPoint]

theorem discQ_injective {i j : Fin P.num} {x y : Model} (hx : x ∈ discDomain K.width)
    (hy : y ∈ discDomain K.width) (h : K.discQ i x = K.discQ j y) : i = j ∧ x = y := by
  obtain ⟨b, hb⟩ := exists_side_mul_nonneg (depth x)
  rw [K.discQ_eq hx hb] at h
  obtain ⟨c, hc, e⟩ := K.exists_of_glued_eq_discQ hy h
  obtain ⟨hm, hi⟩ := K.discMap_mem (i := i) hx hb
  obtain ⟨hm', hi'⟩ := K.discMap_mem (i := j) hy hc
  obtain ⟨rfl, rfl⟩ := K.disjoint _ _ _ _ _ hm.1 (e ▸ hm'.1)
  exact ⟨rfl, by rw [← hi, e, hi']⟩

theorem seamQ_injective {i j : Fin P.num} {x y : Model} (hx : x ∈ seamDomain K.width)
    (hy : y ∈ seamDomain K.width) (h : K.seamQ i x = K.seamQ j y) : i = j ∧ x = y := by
  obtain ⟨b, hb⟩ := exists_side_mul_nonneg (seamPair x).2
  rw [K.seamQ_eq hx hb] at h
  obtain ⟨c, hc, e⟩ := K.exists_of_glued_eq_seamQ hy h
  obtain ⟨hm, hi, -⟩ := K.seamMap_mem (i := i) hx hb
  obtain ⟨hm', hi', -⟩ := K.seamMap_mem (i := j) hy hc
  obtain ⟨rfl, rfl⟩ := K.disjoint _ _ _ _ _ hm.1 (e ▸ hm'.1)
  exact ⟨rfl, by rw [← hi, e, hi']⟩

theorem continuousAt_cap {i : Fin P.num} {b : Bool} {p : ℝ × ℝ × ℝ}
    (hp : p ∈ sphereCap K.width b) : ContinuousAt (P.cap i b) p :=
  (K.contMDiffAt_cap i b p hp).continuousAt

theorem discPoint_mem_sphereCap {b : Bool} {x : Model} (hx : x ∈ discDomain K.width) :
    discPoint b x.2 ∈ sphereCap K.width b :=
  ⟨(discPoint_mem b (le_of_lt hx.2)).1,
    (neg_neg_of_pos K.width_mem.1).trans_le (discPoint_mem b (le_of_lt hx.2)).2⟩

theorem seamPoint_mem_sphereCap {b : Bool} {x : Model} (hx : x ∈ seamDomain K.width) :
    seamPoint b x ∈ sphereCap K.width b := by
  refine ⟨seamPoint_mem b K.width_le_half hx, ?_⟩
  show -K.width < side b * (side b * (seamHeight x).1)
  rw [side_mul_side_mul]
  exact (abs_lt.1 ((abs_fst_le_radius _).trans_lt ((radius_seamHeight x).trans_lt hx))).1

theorem continuousAt_discMap {i : Fin P.num} {b : Bool} {x : Model}
    (hx : x ∈ discDomain K.width) : ContinuousAt (discMap i b) x :=
  (continuous_topHeight.comp (continuous_const.mul continuous_depth)).continuousAt.prodMk
    (ContinuousAt.comp' (f := fun y : Model => discPoint b y.2)
      (K.continuousAt_cap (K.discPoint_mem_sphereCap hx))
      ((contMDiffAt_discPoint b hx.2).continuousAt.comp continuousAt_snd))

theorem continuousAt_seamMap {i : Fin P.num} {b : Bool} {x : Model}
    (hx : x ∈ seamDomain K.width) : ContinuousAt (seamMap i b) x := by
  have hh : Continuous seamHeight := continuous_doubleAngle.comp continuous_seamPair
  have hd : ContinuousAt seamDir x :=
    (contMDiffAt_seamDir (norm_pos_iff.1 (norm_snd_pos K.width_le_half hx))).continuousAt
  refine (continuous_topHeight.comp (continuous_const.mul hh.snd)).continuousAt.prodMk
    ((K.continuousAt_cap (K.seamPoint_mem_sphereCap hx)).comp ?_)
  have hs : ContinuousAt (fun y => √(1 - (seamHeight y).1 ^ 2)) x :=
    (Real.continuous_sqrt.comp (continuous_const.sub (hh.fst.pow 2))).continuousAt
  have hi : ∀ k : Fin 2, ContinuousAt (fun y => seamDir y k) x := fun k =>
    (PiLp.continuous_apply 2 _ k).continuousAt.comp hd
  exact (hs.mul (hi 0)).prodMk ((hs.mul (hi 1)).prodMk
    (continuous_const.mul hh.fst).continuousAt)

theorem continuousAt_discQ {i : Fin P.num} {x : Model} (hx : x ∈ discDomain K.width) :
    ContinuousAt (K.discQ i) x := by
  rcases eq_or_ne (depth x) 0 with h0 | h0
  · refine (continuousWithinAt_univ _ _).1 ?_
    have hu : (univ : Set Model) = {y | 0 ≤ side true * depth y} ∪ {y | 0 ≤ side false * depth y} :=
      eq_univ_of_forall (fun y => by
        rcases le_total 0 (depth y) with h | h
        · exact Or.inl (by simpa [side] using h)
        · exact Or.inr (by simpa [side] using h)) |>.symm
    rw [hu]
    have key : ∀ b, ContinuousWithinAt (K.discQ i) {y | 0 ≤ side b * depth y} x := fun b => by
      refine ((P.continuous_glued.continuousAt.comp
        (K.continuousAt_discMap (i := i) (b := b) hx)).continuousWithinAt).congr_of_eventuallyEq ?_
          (K.discQ_eq hx (by simp [h0]))
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds ((discDomain K.width).2.mem_nhds hx)] with y hy hyd
      exact K.discQ_eq hyd hy
    exact continuousWithinAt_union.2 ⟨key true, key false⟩
  · have hpos : 0 < side (sideOf (depth x)) * depth x :=
      lt_of_le_of_ne (side_sideOf_mul _)
        (mul_ne_zero (fun h => by simpa [h] using side_mul_self (sideOf (depth x))) h0).symm
    refine (P.continuous_glued.continuousAt.comp (K.continuousAt_discMap
      (i := i) (b := sideOf (depth x)) hx)).congr ?_
    filter_upwards [(discDomain K.width).2.mem_nhds hx,
      (isOpen_lt continuous_const (continuous_const.mul continuous_depth)).mem_nhds hpos]
      with y hyd hy
    exact (K.discQ_eq hyd (le_of_lt hy)).symm

theorem continuousAt_seamQ {i : Fin P.num} {x : Model} (hx : x ∈ seamDomain K.width) :
    ContinuousAt (K.seamQ i) x := by
  rcases eq_or_ne (seamPair x).2 0 with h0 | h0
  · refine (continuousWithinAt_univ _ _).1 ?_
    have hu : (univ : Set Model) =
        {y | 0 ≤ side true * (seamPair y).2} ∪ {y | 0 ≤ side false * (seamPair y).2} :=
      eq_univ_of_forall (fun y => by
        rcases le_total 0 (seamPair y).2 with h | h
        · exact Or.inl (by simpa [side] using h)
        · exact Or.inr (by simpa [side] using h)) |>.symm
    rw [hu]
    have key : ∀ b, ContinuousWithinAt (K.seamQ i) {y | 0 ≤ side b * (seamPair y).2} x := fun b => by
      refine ((P.continuous_glued.continuousAt.comp
        (K.continuousAt_seamMap (i := i) (b := b) hx)).continuousWithinAt).congr_of_eventuallyEq ?_
          (K.seamQ_eq hx (by simp [h0]))
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds ((seamDomain K.width).2.mem_nhds hx)] with y hy hyd
      exact K.seamQ_eq hyd hy
    exact continuousWithinAt_union.2 ⟨key true, key false⟩
  · have hpos : 0 < side (sideOf (seamPair x).2) * (seamPair x).2 :=
      lt_of_le_of_ne (side_sideOf_mul _)
        (mul_ne_zero (fun h => by simpa [h] using side_mul_self (sideOf (seamPair x).2)) h0).symm
    refine (P.continuous_glued.continuousAt.comp (K.continuousAt_seamMap
      (i := i) (b := sideOf (seamPair x).2) hx)).congr ?_
    filter_upwards [(seamDomain K.width).2.mem_nhds hx,
      (isOpen_lt continuous_const (continuous_const.mul continuous_seamPair.snd)).mem_nhds hpos]
      with y hyd hy
    exact (K.seamQ_eq hyd (le_of_lt hy)).symm

theorem continuousOn_discInv (i : Fin P.num) (b : Bool) :
    ContinuousOn (K.discInv i b) (K.discZone i b) := fun a ha =>
  ((continuous_halfLineMk.comp (continuous_const.add (continuous_const.mul
    (continuous_const.sub (continuous_subtype_val.comp continuous_fst))))).continuousAt.prodMk
    (contMDiff_planePart.continuous.continuousAt.comp
      ((K.contMDiffAt_coord i b a.2 ha.1).continuousAt.comp continuousAt_snd))).continuousWithinAt

theorem continuousOn_seamInv (i : Fin P.num) (b : Bool) :
    ContinuousOn (K.seamInv i b) (K.seamZone i b) := fun a ha => by
  have hv : ContinuousAt (fun a : Icc (0 : ℝ) 1 × S.surface.carrier =>
      planePart (K.coord i b a.2)) a :=
    contMDiff_planePart.continuous.continuousAt.comp
      ((K.contMDiffAt_coord i b a.2 ha.1).continuousAt.comp continuousAt_snd)
  have hn : ‖planePart (K.coord i b a.2)‖ ≠ 0 := fun h => by
    have := norm_planePart_sq (K.coord_mem i b a.2 ha.1).1.1
    rw [h] at this
    linarith [K.sq_height_lt_one ha]
  have hw : ContinuousAt (fun a : Icc (0 : ℝ) 1 × S.surface.carrier =>
      halveAngle b (K.height i b a.2, 1 - (a.1 : ℝ))) a :=
    (continuous_halveAngle b).continuousAt.comp
      ((((K.continuousOn_height i b).continuousAt ((K.region i b).2.mem_nhds ha.1)).comp
        continuousAt_snd).prodMk
      (by fun_prop : Continuous fun a : Icc (0 : ℝ) 1 × S.surface.carrier =>
        1 - (a.1 : ℝ)).continuousAt)
  refine ContinuousAt.continuousWithinAt ?_
  exact (continuous_halfLineMk.continuousAt.comp hw.fst).prodMk
    ((continuousAt_const.add hw.snd).smul ((hv.norm.inv₀ hn).smul hv))

/-- The disc coordinate map is open. -/
theorem isOpen_image_discQ (i : Fin P.num) {U : Set Model} (hU : IsOpen U)
    (hUd : U ⊆ discDomain K.width) : IsOpen (K.discQ i '' U) := by
  refine P.isOpen_image_glued ?_
  have e : P.glued ⁻¹' (K.discQ i '' U) =
      ⋃ b, K.discZone i b ∩ K.discInv i b ⁻¹' U := by
    ext a
    simp only [mem_preimage, mem_image, mem_iUnion, mem_inter_iff]
    constructor
    · rintro ⟨x, hx, h⟩
      obtain ⟨b, hb, rfl⟩ := K.exists_of_glued_eq_discQ (hUd hx) h.symm
      obtain ⟨h1, h2⟩ := K.discMap_mem (i := i) (hUd hx) hb
      exact ⟨b, h1, h2.symm ▸ hx⟩
    · rintro ⟨b, ha, hx⟩
      obtain ⟨h1, h2, h3⟩ := K.discInv_mem ha
      exact ⟨_, hx, by rw [K.discQ_eq h1 h2, h3]⟩
  rw [e]
  exact isOpen_iUnion fun b =>
    (K.continuousOn_discInv i b).isOpen_inter_preimage (K.isOpen_discZone i b) hU

/-- The seam coordinate map is open. -/
theorem isOpen_image_seamQ (i : Fin P.num) {U : Set Model} (hU : IsOpen U)
    (hUd : U ⊆ seamDomain K.width) : IsOpen (K.seamQ i '' U) := by
  refine P.isOpen_image_glued ?_
  have e : P.glued ⁻¹' (K.seamQ i '' U) =
      ⋃ b, K.seamZone i b ∩ K.seamInv i b ⁻¹' U := by
    ext a
    simp only [mem_preimage, mem_image, mem_iUnion, mem_inter_iff]
    constructor
    · rintro ⟨x, hx, h⟩
      obtain ⟨b, hb, rfl⟩ := K.exists_of_glued_eq_seamQ (hUd hx) h.symm
      obtain ⟨h1, h2, -⟩ := K.seamMap_mem (i := i) (hUd hx) hb
      exact ⟨b, h1, h2.symm ▸ hx⟩
    · rintro ⟨b, ha, hx⟩
      obtain ⟨h1, h2, h3, -⟩ := K.seamInv_mem ha
      exact ⟨_, hx, by rw [K.seamQ_eq h1 h2, h3]⟩
  rw [e]
  exact isOpen_iUnion fun b =>
    (K.continuousOn_seamInv i b).isOpen_inter_preimage (K.isOpen_seamZone i b) hU

end CapCharts

end DefectTQFT.FRS

end

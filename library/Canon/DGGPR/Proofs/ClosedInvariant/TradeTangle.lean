/-
The graph in the cube over the coupon of a trade.
-/
import Canon.DGGPR.Proofs.ClosedInvariant.TradeLegs
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.ReplaceInCube
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.SlabStrands
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Join
import Canon.Other.Proofs.Lemmas.Skein.PlaneGraphs.Associator
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationBraiding

/-!
# The graph in the cube over the coupon of a trade

The coupon figure of two points over two points, pulled back to space by the coordinates of the
column, is a flat coupon in the middle plane with two strands below it and two above, each the
graph of a function of the height and straight outside the cube.

## Main definitions

* `DGGPR.Spanning.tradeLegStrand`, `DGGPR.Spanning.tradeSquare`: the strands and the flat coupon.

## Main results

* `DGGPR.Spanning.exists_couponTangle`: the ribbon graph that they make up shows the diagram of
  one coupon in the cube and has the points of the coupon figure there.
-/

open scoped Manifold ContDiff Topology
open CategoryTheory MonoidalCategory RibbonGraphB Set Filter
open Canon (TangleEnd CouponColour CouponLabel SlicedTangle arcEnd_mem_Icc)
open Canon.Skein
open Canon.Skein.RibbonLevel (stepArrangement picture_stepArrangement isJoinable_stepArrangement)

noncomputable section

universe v u

namespace DGGPR.Spanning

open RibbonExamples (Space framedPoint)

/-- The height in the column over a second coordinate of space. -/
def columnHeight (z : ℝ) : ℝ := 1 / 2 + 3 / 2 * squash z

/-- Half the height of the flat coupon in space. -/
def tradeCouponHeight : ℝ := unsquash (1 / 9)

/-- The first coordinate of a leg in space. -/
def legAbscissa (top : Bool) (j : Fin 2) (z : ℝ) : ℝ :=
  unsquash ((tradeLegPlace top j (columnHeight z) - 1 / 2) / Real.sqrt (1 / 10)) / 2

/-- The places of the two strands on the middle line. -/
def strandPlaces (j : Fin 2) : ℝ := ![-strandPlace, strandPlace] j

theorem squash_tradeCouponHeight : squash tradeCouponHeight = 1 / 9 :=
  squash_unsquash (by norm_num)

theorem squash_apply_zero : squash 0 = 0 := by simp [squash]

theorem squash_pos {u : ℝ} (hu : 0 < u) : 0 < squash u := squash_apply_zero ▸ strictMono_squash hu

theorem tradeCouponHeight_pos : 0 < tradeCouponHeight :=
  strictMono_squash.lt_iff_lt.1 (by rw [squash_apply_zero, squash_tradeCouponHeight]; norm_num)

theorem tradeCouponHeight_lt : tradeCouponHeight < 1 / 2 := by
  refine strictMono_squash.lt_iff_lt.1 ?_
  rw [squash_tradeCouponHeight, squash, lt_div_iff₀ (Real.sqrt_pos.2 (by positivity))]
  have h : Real.sqrt (1 + (1 / 2 : ℝ) ^ 2) ≤ 2 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  linarith

theorem strandPlace_pos : 0 < strandPlace := by
  unfold strandPlace; positivity

theorem strandPlace_lt_one : strandPlace < 1 := by
  have h : Real.sqrt (5 / 3) < 2 := (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
  unfold strandPlace; linarith

/-- The value of `squash` at the ports of the coupon. -/
theorem sqrt_mul_squash_port : Real.sqrt (1 / 10) * squash (2 * (strandPlace / 3)) = 1 / 8 := by
  have hp := strandPlace_pos
  rw [← pow_left_inj₀ (mul_nonneg sqrt_tenth_pos.le (squash_pos (by positivity)).le)
      (by norm_num) two_ne_zero, mul_pow, sq_sqrt_tenth, squash, div_pow,
      Real.sq_sqrt (by positivity)]
  simp only [strandPlace, mul_pow, div_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 5 / 3 by norm_num)]
  norm_num

theorem contDiff_columnHeight : ContDiff ℝ ∞ columnHeight :=
  contDiff_const.add (contDiff_const.mul contDiff_squash)

theorem strictMono_columnHeight : StrictMono columnHeight := fun a b hab => by
  have := strictMono_squash hab
  simp only [columnHeight]
  linarith

theorem columnHeight_tradeCouponHeight :
    columnHeight tradeCouponHeight = 2 / 3 ∧ columnHeight (-tradeCouponHeight) = 1 / 3 := by
  simp only [columnHeight, squash_neg, squash_tradeCouponHeight]
  norm_num

theorem columnHeight_mem (z : ℝ) : columnHeight z ∈ Ioo (-1 : ℝ) 2 := by
  have h := abs_lt.1 (abs_squash_lt z)
  simp only [columnHeight]
  constructor <;> linarith [h.1, h.2]

theorem abs_tradeLegPlace_div_lt (top : Bool) (j : Fin 2) (h : ℝ) :
    |(tradeLegPlace top j h - 1 / 2) / Real.sqrt (1 / 10)| < 1 := by
  rw [abs_div, abs_of_pos sqrt_tenth_pos, div_lt_one sqrt_tenth_pos]
  exact abs_sub_half_lt (tradeLegPlace_mem top j h)

theorem contDiff_legAbscissa (top : Bool) (j : Fin 2) : ContDiff ℝ ∞ (legAbscissa top j) :=
  contDiff_iff_contDiffAt.2 fun z =>
    ((contDiffAt_unsquash (abs_tradeLegPlace_div_lt top j _)).comp z
      ((((contDiff_tradeLegPlace top j).comp contDiff_columnHeight).sub contDiff_const).div_const
        _).contDiffAt).div_const _

theorem sqrt_tenth_mul_squash_legAbscissa (top : Bool) (j : Fin 2) (z : ℝ) :
    1 / 2 + Real.sqrt (1 / 10) * squash (2 * legAbscissa top j z) =
      tradeLegPlace top j (columnHeight z) := by
  rw [legAbscissa, mul_div_cancel₀ _ (two_ne_zero' ℝ), squash_unsquash
      (abs_tradeLegPlace_div_lt _ _ _),
    mul_div_cancel₀ _ sqrt_tenth_pos.ne', add_sub_cancel]

theorem legAbscissa_eq {top : Bool} {j : Fin 2} {z a : ℝ}
    (h : tradeLegPlace top j (columnHeight z) = 1 / 2 + Real.sqrt (1 / 10) * squash (2 * a)) :
    legAbscissa top j z = a := by
  rw [legAbscissa, h, add_sub_cancel_left, mul_div_cancel_left₀ _ sqrt_tenth_pos.ne',
    unsquash_squash, mul_div_cancel_left₀ _ (two_ne_zero' ℝ)]

theorem legAbscissa_of_free {top : Bool} {z : ℝ}
    (h : if top then 8 / 9 ≤ columnHeight z else columnHeight z ≤ 1 / 9) (j : Fin 2) :
    legAbscissa top j z = strandPlaces j := by
  refine legAbscissa_eq ?_
  rw [tradeLegPlace_of_free h]
  fin_cases j <;>
    simp only [rowPlace, strandPlaces, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_neg, squash_neg] <;>
    linarith [sqrt_mul_squash_strandPlace]

theorem legAbscissa_of_attached {top : Bool} {z : ℝ}
    (h : if top then columnHeight z ≤ 7 / 9 else 2 / 9 ≤ columnHeight z) (j : Fin 2) :
    legAbscissa top j z = strandPlaces j / 3 := by
  refine legAbscissa_eq ?_
  rw [tradeLegPlace_of_attached h]
  fin_cases j <;>
    simp only [rowPlace, strandPlaces, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_neg, neg_div, squash_neg] <;>
    linarith [sqrt_mul_squash_port]

theorem abs_legAbscissa_le (top : Bool) (j : Fin 2) (z : ℝ) :
    |legAbscissa top j z| ≤ strandPlace := by
  have h := sqrt_tenth_mul_squash_legAbscissa top j z
  have hy := tradeLegPlace_mem top j (columnHeight z)
  refine (mul_le_mul_iff_of_pos_left (two_pos : (0 : ℝ) < 2)).1 ?_
  rw [← abs_two, ← abs_mul, abs_two]
  refine abs_le_of_squash (le_of_mul_le_mul_left ?_ sqrt_tenth_pos)
  rw [sqrt_mul_squash_strandPlace, ← abs_of_pos sqrt_tenth_pos, ← abs_mul, abs_le]
  constructor <;> linarith [hy.1, hy.2]

theorem legAbscissa_neg (top : Bool) (z : ℝ) : legAbscissa top 0 z < 0 := by
  have h := sqrt_tenth_mul_squash_legAbscissa top 0 z
  have hy := (tradeLegPlace_low top (columnHeight z)).2
  by_contra hn
  have := mul_nonneg sqrt_tenth_pos.le
    (squash_apply_zero ▸ strictMono_squash.monotone
      (show (0 : ℝ) ≤ 2 * legAbscissa top 0 z by linarith [not_lt.1 hn]))
  linarith

theorem legAbscissa_pos (top : Bool) (z : ℝ) : 0 < legAbscissa top 1 z := by
  have h := sqrt_tenth_mul_squash_legAbscissa top 1 z
  have hy := (tradeLegPlace_high top (columnHeight z)).1
  by_contra hn
  have h' := mul_nonpos_of_nonneg_of_nonpos sqrt_tenth_pos.le
    (squash_apply_zero ▸ strictMono_squash.monotone
      (show 2 * legAbscissa top 1 z ≤ (0 : ℝ) by linarith [not_lt.1 hn]))
  linarith

theorem legAbscissa_lt (top : Bool) (z : ℝ) : legAbscissa top 0 z < legAbscissa top 1 z :=
  (legAbscissa_neg top z).trans (legAbscissa_pos top z)

theorem deriv_legAbscissa_of_free {top : Bool} {z : ℝ}
    (h : if top then 8 / 9 < columnHeight z else columnHeight z < 1 / 9) (j : Fin 2) :
    deriv (legAbscissa top j) z = 0 := by
  have hc := contDiff_columnHeight.continuous.continuousAt (x := z)
  have e : legAbscissa top j =ᶠ[𝓝 z] fun _ => strandPlaces j := by
    cases top
    · exact (hc.eventually (eventually_lt_nhds h)).mono fun u hu =>
        legAbscissa_of_free (top := false) hu.le j
    · exact (hc.eventually (eventually_gt_nhds h)).mono fun u hu =>
        legAbscissa_of_free (top := true) hu.le j
  rw [e.deriv_eq, deriv_const]

theorem deriv_legAbscissa_of_attached {top : Bool} {z : ℝ}
    (h : if top then columnHeight z < 7 / 9 else 2 / 9 < columnHeight z) (j : Fin 2) :
    deriv (legAbscissa top j) z = 0 := by
  have hc := contDiff_columnHeight.continuous.continuousAt (x := z)
  have e : legAbscissa top j =ᶠ[𝓝 z] fun _ => strandPlaces j / 3 := by
    cases top
    · exact (hc.eventually (eventually_gt_nhds h)).mono fun u hu =>
        legAbscissa_of_attached (top := false) hu.le j
    · exact (hc.eventually (eventually_lt_nhds h)).mono fun u hu =>
        legAbscissa_of_attached (top := true) hu.le j
  rw [e.deriv_eq, deriv_const]

theorem columnHeight_free {z : ℝ} : (1 ≤ z → 8 / 9 < columnHeight z) ∧
    (z ≤ -1 → columnHeight z < 1 / 9) := by
  have hs : (1 / 3 : ℝ) < squash 1 := by
    rw [show squash 1 = 1 / Real.sqrt 2 by norm_num [squash],
      div_lt_div_iff₀ (by norm_num) (Real.sqrt_pos.2 (by norm_num))]
    have h : Real.sqrt 2 < 3 := (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
    linarith
  constructor <;> intro hz <;> have h := strictMono_squash.monotone hz <;>
    simp only [columnHeight, squash_neg] at h ⊢ <;> linarith

/-- The lowest height of a leg in space. -/
def legBottom (top : Bool) : ℝ := bif top then tradeCouponHeight else -2

/-- The highest height of a leg in space. -/
def legTop (top : Bool) : ℝ := bif top then 2 else -tradeCouponHeight

theorem columnHeight_face (top : Bool) :
    if top then columnHeight tradeCouponHeight < 7 / 9
      else 2 / 9 < columnHeight (-tradeCouponHeight) := by
  obtain ⟨h1, h2⟩ := columnHeight_tradeCouponHeight
  cases top <;> norm_num [h1, h2]

section Model

variable {C : Type u}

/-- A leg as a step strand in space. -/
def tradeLegStrand (e : Fin 2 → C × Bool) (i : Bool × Fin 2) : StepStrand C where
  colour := (e i.2).1
  up := (e i.2).2
  lo := legBottom i.1
  hi := legTop i.1
  width := 1
  x := legAbscissa i.1 i.2
  w _ := 0
  lo_lt_hi := by
    have := tradeCouponHeight_pos
    have := tradeCouponHeight_lt
    rcases i.1 <;> simp [legBottom, legTop] <;> linarith
  width_pos := one_pos
  smooth_x := contDiff_legAbscissa _ _
  smooth_w := contDiff_const
  flat_lo := by
    obtain ⟨_ | _, j⟩ := i <;> refine ⟨?_, deriv_const _ _⟩
    · exact deriv_legAbscissa_of_free (top := false) (z := legBottom false)
        (columnHeight_free.2 (by norm_num [legBottom])) j
    · exact deriv_legAbscissa_of_attached (columnHeight_face true) j
  flat_hi := by
    obtain ⟨_ | _, j⟩ := i <;> refine ⟨?_, deriv_const _ _⟩
    · exact deriv_legAbscissa_of_attached (columnHeight_face false) j
    · exact deriv_legAbscissa_of_free (top := true) (z := legTop true)
        (columnHeight_free.1 (by norm_num [legTop])) j

theorem columnCoords_point (e : Fin 2 → C × Bool) (i : Bool × Fin 2) (z : ℝ) :
    columnCoords ((tradeLegStrand e i).point z) =
      (1 / 2, tradeLegPlace i.1 i.2 (columnHeight z), columnHeight z) := by
  simp only [columnCoords, StepStrand.point_apply_zero, StepStrand.point_apply_one,
    StepStrand.point_apply_two, tradeLegStrand, squash_apply_zero, mul_zero, add_zero, columnHeight,
    sqrt_tenth_mul_squash_legAbscissa]

theorem columnHeight_mem_legHeights {top : Bool} {z : ℝ}
    (hz : z ∈ Icc (legBottom top) (legTop top)) : columnHeight z ∈ legHeights top := by
  obtain ⟨h1, h2⟩ := columnHeight_tradeCouponHeight
  cases top <;> simp [legBottom, legTop, legHeights] at hz ⊢
  · exact ⟨(columnHeight_mem z).1, (strictMono_columnHeight.monotone hz.2).trans
      (by rw [h2]; norm_num)⟩
  · exact ⟨le_trans (by rw [h1]) (strictMono_columnHeight.monotone hz.1), (columnHeight_mem z).2⟩

theorem mem_Icc_of_columnHeight_mem {top : Bool} {z : ℝ} (hz : |z| ≤ 1)
    (hh : columnHeight z ∈ legHeights top) : z ∈ Icc (legBottom top) (legTop top) := by
  obtain ⟨h1, h2⟩ := columnHeight_tradeCouponHeight
  obtain ⟨hl, hr⟩ := abs_le.1 hz
  cases top <;> simp [legBottom, legTop, legHeights] at hh ⊢
  · exact ⟨by linarith, strictMono_columnHeight.le_iff_le.1
      (by rw [h2]; norm_num at hh ⊢; linarith [hh.2])⟩
  · exact ⟨strictMono_columnHeight.le_iff_le.1 (by rw [h1]; exact hh.1), by linarith⟩

/-! ### The differential along a leg -/

theorem deriv_columnHeight (z : ℝ) : deriv columnHeight z = 3 / 2 * deriv squash z :=
  (((contDiff_squash.differentiable (by simp) z).hasDerivAt.const_mul (3 / 2 : ℝ)).const_add
    (1 / 2)).deriv

/-- The differential sends the velocity of a leg to a positive multiple of that of the figure. -/
theorem fderiv_columnCoords_slope (e : Fin 2 → C × Bool) (i : Bool × Fin 2) (z c : ℝ) :
    fderiv ℝ columnCoords ((tradeLegStrand e i).point z) (c • (tradeLegStrand e i).slope z) =
      (c * deriv columnHeight z) •
        ((0 : ℝ), deriv (tradeLegPlace i.1 i.2) (columnHeight z), (1 : ℝ)) := by
  have hh := (contDiff_columnHeight.differentiable (by simp) z).hasDerivAt
  have hD := ((contDiff_tradeLegPlace i.1 i.2).differentiable (by simp) _).hasDerivAt.comp z hh
  have key := (((contDiff_columnCoords.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt z
    ((tradeLegStrand e i).hasDerivAt_point z)).congr_of_eventuallyEq
      (Eventually.of_forall fun u => (columnCoords_point e i u).symm)).unique
    ((hasDerivAt_const z (1 / 2 : ℝ)).prodMk (hD.prodMk hh))
  rw [map_smul, key]
  simp [mul_comm, mul_assoc]

/-- The differential turns the framing of a leg to one across the middle line. -/
theorem fderiv_columnCoords_framing (e : Fin 2 → C × Bool) (i : Bool × Fin 2) (v : Space) :
    ∃ m : ℝ, 0 < m ∧ fderiv ℝ columnCoords v (tradeLegStrand e i).framing =
      (0, -(outward (e i.2).2 * m), 0) := by
  obtain ⟨a, -, b, hb, c, -, h⟩ := exists_fderiv_columnCoords v
  refine ⟨b, hb, ?_⟩
  rw [h]
  cases hu : (e i.2).2 <;> simp [StepStrand.framing, tradeLegStrand, outward, hu]

theorem outward_mul_rate_pos (e : Fin 2 → C × Bool) (i : Bool × Fin 2) :
    0 < outward (e i.2).2 * (tradeLegStrand e i).rate := by
  have h := (tradeLegStrand e i).rate_pos
  rw [show (tradeLegStrand e i).up = (e i.2).2 from rfl] at h
  cases hb : (e i.2).2 <;> rw [hb] at h <;> simp [outward] at h ⊢ <;> linarith

/-! ### The graph -/

variable {Coupon : List (TangleEnd C) → List (TangleEnd C) → Type v} (a a' : C × Bool)
  (box : Coupon [a, a'] [a, a'])

/-- The flat coupon over the square. -/
def tradeSquare : FlatSquare C Coupon where
  corner := !₂[-strandPlace, -tradeCouponHeight, 0]
  width := 2 * strandPlace
  height := 2 * tradeCouponHeight
  label := ⟨[a, a'], [a, a'], box⟩
  width_pos := by linarith [strandPlace_pos]
  height_pos := by linarith [tradeCouponHeight_pos]

theorem tradeSquare_map (q : ℝ × ℝ) : (tradeSquare a a' box).map q =
    !₂[-strandPlace + 2 * strandPlace * q.1, -tradeCouponHeight + 2 * tradeCouponHeight * q.2,
        0] := by
  ext k
  fin_cases k <;> simp [FlatSquare.map, tradeSquare, RibbonExamples.flatCoupon_apply]

theorem tradeSquare_map_mem {q : ℝ × ℝ} (hq : q ∈ Icc (0 : ℝ × ℝ) 1) :
    |(tradeSquare a a' box).map q 0| ≤ strandPlace ∧
      |(tradeSquare a a' box).map q 1| ≤ tradeCouponHeight ∧
          (tradeSquare a a' box).map q 2 = 0 := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hq
  simp at h1 h2 h3 h4
  have := strandPlace_pos
  have := tradeCouponHeight_pos
  simp [tradeSquare_map, abs_le]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith

/-- The picture of the legs and the square. -/
def couponPicture : SpacePicture C Coupon :=
  stepPicture (tradeLegStrand ![a, a']) fun _ : Fin 1 => tradeSquare a a' box

/-- A numbering of the legs. -/
def legIndex : Fin 4 ≃ Bool × Fin 2 := (Fintype.equivFinOfCardEq (by simp)).symm

/-- The arrangement of the legs and the square. -/
def couponArrangement : RibbonArrangement C Coupon (𝓡 3) Space :=
  stepArrangement (fun n => tradeLegStrand ![a, a'] (legIndex n))
    fun _ : Fin 1 => tradeSquare a a' box

theorem picture_couponArrangement :
    (couponArrangement a a' box).picture = couponPicture a a' box := by
  rw [couponArrangement, picture_stepArrangement]
  refine Prod.ext ?_ rfl
  exact legIndex.surjective.iUnion_comp fun i =>
    RibbonPicture.strandRibbon (tradeLegStrand ![a, a'] i).band (Icc 0 1) (tradeLegStrand ![a,
        a'] i).colour

theorem point_legFace (top : Bool) (j : Fin 2) :
    (tradeLegStrand ![a, a'] (top, j)).point
        (if top then tradeCouponHeight else -tradeCouponHeight) =
      (tradeSquare a a' box).map (CouponLabel.portPoint (tradeSquare a a' box).label
        (if top then .inr j else .inl j)) := by
  have h := columnHeight_face top
  rw [tradeSquare_map]
  cases top <;> simp [StepStrand.point, tradeLegStrand, CouponLabel.portPoint,
      tradeSquare] at h ⊢ <;>
    rw [legAbscissa_of_attached (by simpa using h.le)] <;> fin_cases j <;>
    simp [strandPlaces] <;> ring_nf <;> simp

theorem tradeLegStrand_ne {i k : Bool × Fin 2} (hik : i ≠ k) {y : ℝ}
    (hi : y ∈ Icc (legBottom i.1) (legTop i.1)) (hk : y ∈ Icc (legBottom k.1) (legTop k.1)) :
    (tradeLegStrand ![a, a'] i).point y ≠ (tradeLegStrand ![a, a'] k).point y := fun he => by
  have hx : legAbscissa i.1 i.2 y = legAbscissa k.1 k.2 y := congrArg (fun z : Space => z 0) he
  have := tradeCouponHeight_pos
  have := legAbscissa_lt
  obtain ⟨_ | _, j⟩ := i <;> obtain ⟨_ | _, j'⟩ := k <;>
    simp [legBottom, legTop] at hi hk hik hx <;>
    first
      | linarith [hi.1, hi.2, hk.1, hk.2]
      | (fin_cases j <;> fin_cases j' <;> simp at hik hx <;>
          linarith [this false y, this true y])

/-- The ends of the legs: at the square, at a place, or at the face of the column. -/
theorem endPoint_couponArrangement (n : Fin 4) (b : Fin 2) :
    (∃ p, (couponArrangement a a' box).endPoint (n, b) =
        (couponArrangement a a' box).portAt ⟨(0 : Fin 1), p⟩) ∨
      |(couponArrangement a a' box).endPoint (n, b) 1| = 2 := by
  obtain ⟨top, j, hn⟩ : ∃ top j, legIndex n = (top, j) := ⟨_, _, rfl⟩
  set S := tradeLegStrand ![a, a'] (top, j) with hS
  have he : (couponArrangement a a' box).endPoint (n, b) = S.point (S.height ((b : ℕ) : ℝ)) := by
    rw [hS, ← hn]; rfl
  have hh : S.height ((b : ℕ) : ℝ) = legBottom top ∨ S.height ((b : ℕ) : ℝ) = legTop top := by
    have hz := S.height_zero_one
    have : S.height ((b : ℕ) : ℝ) = S.lo ∨ S.height ((b : ℕ) : ℝ) = S.hi := by
      fin_cases b <;> cases hu : S.up <;> simp [hz.1, hz.2, hu]
    exact this
  rw [he]
  cases top <;> rcases hh with hh | hh <;> rw [hh]
  · exact .inr (by simp [legBottom])
  · exact .inl ⟨.inl j, point_legFace a a' box false j⟩
  · exact .inl ⟨.inr j, point_legFace a a' box true j⟩
  · exact .inr (by simp [legTop])

theorem isJoinable_couponArrangement : (couponArrangement a a' box).IsJoinable := by
  refine isJoinable_stepArrangement (fun i k hik y hy hy' => ?_) (fun c d => Subsingleton.elim c d)
    (fun n u hu c => ?_) (fun q hq c => ?_) (fun x => ?_) (fun n b c p he => ?_)
  · exact tradeLegStrand_ne a a' (fun h => hik (legIndex.injective h)) hy hy'
  · rintro ⟨q, hq, he⟩
    obtain ⟨top, j, hn⟩ : ∃ top j, legIndex n = (top, j) := ⟨_, _, rfl⟩
    rw [hn] at he
    obtain ⟨-, hz, -⟩ := tradeSquare_map_mem a a' box hq
    have e1 : (tradeSquare a a' box).map q 1 = (tradeLegStrand ![a, a'] (top, j)).height u :=
      congrArg (fun z : Space => z 1) he
    rw [e1, abs_le] at hz
    have := tradeCouponHeight_pos
    have := tradeCouponHeight_lt
    rw [StepStrand.height] at hz
    cases top <;> cases hb : (![a, a'] j).2 <;>
      simp [tradeLegStrand, legBottom, legTop, hb] at hz <;> nlinarith [hu.1, hu.2, hz.1, hz.2]
  · rintro ⟨r, hr, he⟩
    rcases endPoint_couponArrangement a a' box q.1 q.2 with ⟨p, hp⟩ | habs
    · exact hq ⟨_, hp⟩
    · obtain ⟨-, hz, -⟩ := tradeSquare_map_mem a a' box hr
      have := tradeCouponHeight_lt
      rw [show (couponArrangement a a' box).endPoint (q.1, q.2) = _ from he.symm] at habs
      linarith
  · obtain ⟨c, p⟩ := x
    obtain ⟨top, j, rfl⟩ : ∃ (top : Bool) (j : Fin 2),
        p = if top then .inr j else .inl j := by
      rcases p with j | j
      exacts [⟨false, j, rfl⟩, ⟨true, j, rfl⟩]
    obtain ⟨n, hn⟩ := legIndex.surjective (top, j)
    set S := tradeLegStrand ![a, a'] (top, j) with hS
    obtain ⟨b, hb⟩ : ∃ b : Fin 2,
        S.height ((b : ℕ) : ℝ) = if top then tradeCouponHeight else -tradeCouponHeight := by
      cases top <;> cases hu : S.up
      exacts [⟨0, by simp [S.height_zero_one, hu]; rfl⟩,
        ⟨1, by simp [S.height_zero_one, hu]; rfl⟩, ⟨1, by simp [S.height_zero_one, hu]; rfl⟩,
        ⟨0, by simp [S.height_zero_one, hu]; rfl⟩]
    refine ⟨(n, b), ?_⟩
    show (tradeLegStrand ![a, a'] (legIndex n)).point
      ((tradeLegStrand ![a, a'] (legIndex n)).height ((b : ℕ) : ℝ)) = _
    rw [hn, show (tradeLegStrand ![a, a'] (top, j)).height ((b : ℕ) : ℝ) = _ from hb]
    exact point_legFace a a' box top j
  · obtain ⟨top, j, hn⟩ : ∃ top j, legIndex n = (top, j) := ⟨_, _, rfl⟩
    show AttachesAt (tradeLegStrand ![a, a'] (legIndex n)).band _ b (tradeSquare a a' box).map _ p
    change (tradeLegStrand ![a, a'] (legIndex n)).point
      ((tradeLegStrand ![a, a'] (legIndex n)).height ((b : ℕ) : ℝ)) =
      (tradeSquare a a' box).map (CouponLabel.portPoint (tradeSquare a a' box).label p) at he
    rw [hn] at he ⊢
    set S := tradeLegStrand ![a, a'] (top, j) with hS
    have := tradeCouponHeight_pos
    have := tradeCouponHeight_lt
    have := strandPlace_pos
    rw [tradeSquare_map] at he
    have e1 : S.height ((b : ℕ) : ℝ) = -tradeCouponHeight + 2 * tradeCouponHeight *
        (CouponLabel.portPoint (tradeSquare a a' box).label p).2 :=
      congrArg (fun z : Space => z 1) he
    have e0 : legAbscissa top j (S.height ((b : ℕ) : ℝ)) = -strandPlace + 2 * strandPlace *
        (CouponLabel.portPoint (tradeSquare a a' box).label p).1 :=
      congrArg (fun z : Space => z 0) he
    have hh : S.height ((b : ℕ) : ℝ) = legBottom top ∨ S.height ((b : ℕ) : ℝ) = legTop top := by
      have hz := S.height_zero_one
      have : S.height ((b : ℕ) : ℝ) = S.lo ∨ S.height ((b : ℕ) : ℝ) = S.hi := by
        fin_cases b <;> cases hu : S.up <;> simp [hz.1, hz.2, hu]
      exact this
    obtain ⟨hy, k, hp⟩ : S.height ((b : ℕ) : ℝ) =
        (if top then tradeCouponHeight else -tradeCouponHeight) ∧
        ∃ k, p = if top then .inr k else .inl k := by
      rcases p with k | k <;> cases top <;> rcases hh with hh | hh <;> rw [hh] at e1 ⊢ <;>
        simp [legBottom, legTop, CouponLabel.portPoint] at e1 ⊢ <;>
        first
          | linarith
          | exact ⟨k, rfl⟩
    have hkj : k = j := by
      rw [hy, hp] at e0
      have hf := columnHeight_face top
      cases top <;> simp at hf e0
      · rw [legAbscissa_of_attached (top := false) hf.le] at e0
        fin_cases j <;> fin_cases k <;>
          simp [strandPlaces, CouponLabel.portPoint, tradeSquare] at e0 ⊢ <;> linarith
      · rw [legAbscissa_of_attached (top := true) hf.le] at e0
        fin_cases j <;> fin_cases k <;>
          simp [strandPlaces, CouponLabel.portPoint, tradeSquare] at e0 ⊢ <;> linarith
    obtain rfl := hkj
    have hb : decide (b = 1) = (if top then !(![a, a'] k).2 else (![a, a'] k).2) := by
      have hz := S.height_zero_one
      rw [show S.up = (![a, a'] k).2 from rfl, show S.lo = legBottom top from rfl,
        show S.hi = legTop top from rfl] at hz
      fin_cases b <;> cases top <;> cases hu : (![a, a'] k).2 <;>
        simp [hz.1, hz.2, hu, legBottom, legTop] at hy ⊢ <;> linarith
    subst hp
    have hslope : S.slope (S.height ((b : ℕ) : ℝ)) = !₂[0, 1, 0] := by
      rw [hy]
      cases top
      · simp [StepStrand.slope, hS, tradeLegStrand]
        exact deriv_legAbscissa_of_attached (top := false) (columnHeight_face false) k
      · simp [StepStrand.slope, hS, tradeLegStrand]
        exact deriv_legAbscissa_of_attached (top := true) (columnHeight_face true) k
    have hget : (tradeSquare a a' box).label.portEnd (if top then .inr k else .inl k) =
        ![a, a'] k := by
      cases top <;> fin_cases k <;> rfl
    refine ⟨(congrArg Prod.fst hget).symm, hb.trans ?_, S.rate / (2 * tradeCouponHeight),
      -(bif S.up then 1 else -1) / (2 * strandPlace), ?_, ?_, ?_, ?_⟩
    · cases top <;> fin_cases k <;> rfl
    · have h := S.rate_pos
      rw [hget, show (![a, a'] k).2 = S.up from rfl]
      cases hu : S.up <;> simp [hu] at h ⊢
      · exact div_neg_of_neg_of_pos h (by positivity)
      · positivity
    · have h := S.rate_pos
      cases hu : S.up <;> simp [hu] at h ⊢
      · exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos h (by positivity)) (by positivity)
      · exact mul_neg_of_pos_of_neg (by positivity) (by
          exact div_neg_of_neg_of_pos (by norm_num) (by positivity))
    · rw [velocityIn, S.velocity_band (arcEnd_mem_Icc b), hslope, FlatSquare.map,
        RibbonExamples.differential_flatCoupon]
      ext k
      fin_cases k <;> simp [tradeSquare]
      field_simp
    · rw [FlatSquare.map, RibbonExamples.differential_flatCoupon]
      show S.framing = _
      ext k
      cases hu : S.up <;> fin_cases k <;> simp [StepStrand.framing, hu, tradeSquare] <;>
        simp [hS, tradeLegStrand] <;> field_simp

theorem mem_ribbons_couponPicture {d : RibbonPoint C (𝓡 3) Space} :
    d ∈ (couponPicture a a' box).ribbons ↔ ∃ i : Bool × Fin 2, ∃ t ∈ Icc (0 : ℝ) 1, ∃ r : ℝ,
      0 < r ∧ d = ((tradeLegStrand ![a, a'] i).band t,
        framedPoint ((tradeLegStrand ![a, a'] i).point ((tradeLegStrand ![a, a'] i).height t))
          (r • (tradeLegStrand ![a, a'] i).rate •
            (tradeLegStrand ![a, a'] i).slope ((tradeLegStrand ![a, a'] i).height t)),
        (tradeLegStrand ![a, a'] i).colour) :=
  mem_ribbons_stepPicture _ _

theorem mem_points_couponPicture {z : Space} (hz : z ∈ (couponPicture a a' box).points) :
    |z 0| < 1 ∧ |z 1| ≤ 2 ∧ z 2 = 0 := by
  have := tradeCouponHeight_lt
  have := tradeCouponHeight_pos
  rcases (mem_points_stepPicture _ _).1 hz with ⟨⟨top, j⟩, y, hy, rfl⟩ | ⟨-, q, rfl⟩
  · refine ⟨(abs_legAbscissa_le top j y).trans_lt strandPlace_lt_one, ?_, rfl⟩
    rw [StepStrand.point_apply_one, abs_le]
    cases top <;> simp [tradeLegStrand, legBottom, legTop] at hy <;>
      constructor <;> linarith [hy.1, hy.2]
  · obtain ⟨h0, h1, h2⟩ := tradeSquare_map_mem a a' box q.2
    exact ⟨h0.trans_lt strandPlace_lt_one, h1.trans (by linarith), h2⟩

/-- Outside the cube the legs are vertical at their places. -/
theorem tradeLegStrand_outside {i : Bool × Fin 2} {y : ℝ}
    (hy : y ∈ Icc (legBottom i.1) (legTop i.1)) (h1 : 1 ≤ |y|) :
    legAbscissa i.1 i.2 y = strandPlaces i.2 ∧ deriv (legAbscissa i.1 i.2) y = 0 := by
  have := tradeCouponHeight_lt
  have := tradeCouponHeight_pos
  obtain ⟨_ | _, j⟩ := i <;> simp [legBottom, legTop] at hy
  · rw [abs_of_neg (by linarith [hy.2])] at h1
    have hf := columnHeight_free.2 (show y ≤ -1 by linarith)
    exact ⟨legAbscissa_of_free (top := false) hf.le j,
      deriv_legAbscissa_of_free (top := false) hf j⟩
  · rw [abs_of_pos (by linarith [hy.1])] at h1
    have hf := columnHeight_free.1 h1
    exact ⟨legAbscissa_of_free (top := true) hf.le j,
      deriv_legAbscissa_of_free (top := true) hf j⟩

theorem isStraightRow_couponPicture (top : Bool) {lo hi : ℝ}
    (hs : Icc lo hi ⊆ Icc (legBottom top) (legTop top)) (hout : ∀ y ∈ Icc lo hi, 1 ≤ |y|) :
    IsStraightRow (couponPicture a a' box) [a, a'] strandPlaces lo hi where
  strictMono := Fin.strictMono_iff_lt_succ.2 fun j => by
    fin_cases j
    simp [strandPlaces]
    linarith [strandPlace_pos]
  abs_lt j := by
    have := strandPlace_pos
    fin_cases j <;> simp [strandPlaces, abs_of_pos this, strandPlace_lt_one]
  coupons := eq_empty_iff_forall_notMem.2 fun c hc => by
    obtain ⟨⟨i, rfl⟩, q, hq⟩ := hc
    obtain ⟨-, h1, -⟩ := tradeSquare_map_mem a a' box q.2
    have h := hout _ hq.2.2
    have := tradeCouponHeight_lt
    linarith
  covered j y hy := by
    refine (mem_ribbonSet_stepPicture _ _).2 ⟨(top, j), y, hs hy, ?_⟩
    ext k
    fin_cases k <;>
      simp [tradeLegStrand, (tradeLegStrand_outside (i := (top, j)) (hs hy) (hout y hy)).1]
  straight d hd hm := by
    obtain ⟨⟨top', j⟩, t, ht, r, hr, rfl⟩ := (mem_ribbons_couponPicture a a' box).1 hd
    have h1 := hout _ hm.2.2
    obtain ⟨hx, hdx⟩ := tradeLegStrand_outside (i := (top', j))
      ((tradeLegStrand ![a, a'] (top', j)).bijOn_height.mapsTo ht) h1
    have hr' := (tradeLegStrand ![a, a'] (top', j)).rate_pos
    refine ⟨j, hx, rfl, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
    · simp [coord, StepStrand.band, StepStrand.framing, framedPoint]
    · cases hu : (![a, a'] j).2 <;>
        simp [coord, StepStrand.band, StepStrand.framing, StepStrand.slope, framedPoint,
          tradeLegStrand, hu] at hr' ⊢ <;> nlinarith
    · fin_cases j <;> rfl
    · rw [show ([a, a'].get j).2 = (![a, a'] j).2 by fin_cases j <;> rfl]
      cases hu : (![a, a'] j).2 <;>
        simp [coord, StepStrand.slope, framedPoint, tradeLegStrand, hu] at hr' ⊢ <;> nlinarith
    · show (r • (tradeLegStrand ![a, a'] (top', j)).rate • _ : Space) 0 = 0
      simp [StepStrand.slope, tradeLegStrand] at hdx ⊢
      simp [hdx]
    · show (r • (tradeLegStrand ![a, a'] (top', j)).rate • _ : Space) 2 = 0
      simp [StepStrand.slope, tradeLegStrand]

theorem restrict_closedBox_couponPicture :
    (couponPicture a a' box).restrict closedBox =
      (couponPicture a a' box).restrict {z | z 1 ∈ Icc (-1 : ℝ) 1} := by
  have key : ∀ z ∈ (couponPicture a a' box).points,
      z ∈ closedBox ↔ z ∈ {z : Space | z 1 ∈ Icc (-1 : ℝ) 1} := fun z hz => by
    obtain ⟨h0, -, h2⟩ := mem_points_couponPicture a a' box hz
    refine ⟨fun h => abs_le.1 (h 1), fun h k => ?_⟩
    fin_cases k
    exacts [h0.le, abs_le.2 h, by simp [h2]]
  refine Prod.ext ?_ ?_ <;> ext d <;> simp only [RibbonPicture.restrict, mem_ofPred_eq]
  · exact and_congr_right fun hd => key _ (.inl ⟨d, hd, rfl⟩)
  · exact and_congr_right fun hd =>
      exists_congr fun q => key _ (.inr (mem_iUnion₂.2 ⟨d, hd, q, rfl⟩))

theorem isDrawing_couponPicture :
    IsDrawing ((couponPicture a a' box).restrict closedBox)
      (SlicedTangle.couponDiagram box) := by
  rw [restrict_closedBox_couponPicture]
  have := tradeCouponHeight_lt
  have := tradeCouponHeight_pos
  have hsp := strandPlace_lt_one
  have hx : ∀ top j y, |legAbscissa top j y| < 1 :=
    fun top j y => (abs_legAbscissa_le top j y).trans_lt hsp
  refine isDrawing_restrict (fun z hz => ?_) ?_
    (isOfArcs_restrict_stepPicture (by norm_num) (fun i h1 h2 => ?_)
      fun i k hik y hy hy' => tradeLegStrand_ne a a' hik hy hy')
  · obtain ⟨h0, -, h2⟩ := mem_points_couponPicture a a' box
      (RibbonPicture.points_restrict_subset _ _ hz)
    refine ⟨h0, ?_, by simp [h2]⟩
    rcases hz with ⟨d, ⟨-, hd⟩, rfl⟩ | hz
    · exact abs_le.2 hd
    · obtain ⟨c, ⟨⟨-, rfl⟩, -⟩, q, rfl⟩ := mem_iUnion₂.1 hz
      exact (tradeSquare_map_mem a a' box q.2).2.1.trans (by linarith)
  · rw [show (SlicedTangle.couponDiagram box).slices = [⟨[], .coupon box, []⟩] by
      simp [SlicedTangle.ofGenerator]]
    have hrow : ∀ (top : Bool) (lo hi : ℝ), legBottom top ≤ lo → hi ≤ legTop top →
        IsRow (tradeLegStrand ![a, a']) [a, a'].get (fun j : Fin 2 => (top, j)) lo hi :=
      fun top lo hi h1 h2 => ⟨fun j => ⟨by fin_cases j <;> rfl, h1, h2⟩, fun j k hjk y _ => by
        fin_cases j <;> fin_cases k <;> simp at hjk ⊢
        exact legAbscissa_lt top y⟩
    refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, isSlice_coupon_stepPicture (p := fun _ => -1)
      (q := fun _ => 1) continuousOn_const continuousOn_const (0 : Fin 1) Fin.elim0 Fin.elim0
      (fun j => (false, j)) (fun j => (true, j)) rfl ⟨?_, ?_⟩ ⟨fun j => j.elim0, fun j => j.elim0⟩
      ⟨fun j => j.elim0, fun j => j.elim0⟩ (hrow _ _ _ ?_ ?_) (hrow _ _ _ ?_ ?_)
      (fun j => ⟨?_, ?_⟩) (fun j => ⟨?_, ?_⟩) (fun j => j.elim0) (fun j => j.elim0)
      (fun j y _ => abs_lt.1 (hx _ _ y)) (fun j y _ => abs_lt.1 (hx _ _ y))
      (fun y _ => ⟨?_, ?_⟩) (fun y _ => by norm_num) (fun i _ _ => ?_)
      (fun c hc => absurd (Subsingleton.elim c 0) hc),
      isWordPicture_nil_stepPicture (fun j => (true, j)) (hrow _ _ _ ?_ ?_)
        (fun i h1 h2 => ?_) (fun c => .inl ?_)⟩
    · show -1 < -tradeCouponHeight
      linarith
    · show -tradeCouponHeight + 2 * tradeCouponHeight < 1 / 2
      linarith
    · show -2 ≤ (-1 : ℝ)
      norm_num
    · exact le_rfl
    · show tradeCouponHeight ≤ -tradeCouponHeight + 2 * tradeCouponHeight
      linarith
    · show (1 / 2 : ℝ) ≤ 2
      norm_num
    · rfl
    · exact point_legFace a a' box false j
    · show tradeCouponHeight = -tradeCouponHeight + 2 * tradeCouponHeight
      ring
    · show (tradeLegStrand ![a, a'] (true, j)).point
          (-tradeCouponHeight + 2 * tradeCouponHeight) = _
      rw [show -tradeCouponHeight + 2 * tradeCouponHeight = tradeCouponHeight by ring]
      exact point_legFace a a' box true j
    · show -1 < -strandPlace
      linarith
    · show -strandPlace + 2 * strandPlace < 1
      linarith
    · obtain ⟨_ | _, j⟩ := i
      exacts [.inr (.inr (.inl ⟨j, rfl⟩)), .inr (.inr (.inr ⟨j, rfl⟩))]
    · show tradeCouponHeight ≤ 1 / 2
      linarith
    · show (1 : ℝ) ≤ 2
      norm_num
    · obtain ⟨_ | _, j⟩ := i
      · simp [tradeLegStrand, legBottom, legTop] at h2
        linarith
      · exact ⟨j, rfl⟩
    · show -tradeCouponHeight + 2 * tradeCouponHeight < 1 / 2
      linarith
  · obtain ⟨_ | _, j⟩ := i <;> simp [tradeLegStrand, legBottom, legTop] at h1 h2 ⊢ <;>
      constructor <;> linarith

/-- A change of parameter of the unit interval by `squash`. -/
def squashReparam (s κ q : ℝ) : ℝ := 1 / 2 + κ * squash (s * (2 * q - 1))

theorem squashReparam_zero {s κ : ℝ} (h : κ * squash s = 1 / 2) :
    squashReparam s κ 0 = 0 ∧ squashReparam s κ 1 = 1 := by
  simp [squashReparam, squash_neg, h]
  norm_num [h]

theorem strictMono_squashReparam {s κ : ℝ} (hs : 0 < s) (hκ : 0 < κ) : StrictMono
    (squashReparam s κ) :=
  fun x y hxy => by
    have : squash (s * (2 * x - 1)) < squash (s * (2 * y - 1)) :=
      strictMono_squash (mul_lt_mul_of_pos_left (by linarith) hs)
    simp only [squashReparam]
    linarith [mul_lt_mul_of_pos_left this hκ]

theorem continuous_squashReparam (s κ : ℝ) : Continuous (squashReparam s κ) :=
  continuous_const.add (continuous_const.mul (contDiff_squash.continuous.comp (by fun_prop)))

theorem bijOn_squashReparam {s κ : ℝ} (hs : 0 < s) (hκ : 0 < κ) (h : κ * squash s = 1 / 2) :
    BijOn (squashReparam s κ) (Icc 0 1) (Icc 0 1) := by
  obtain ⟨h0, h1⟩ := squashReparam_zero h
  have hm := strictMono_squashReparam hs hκ
  refine ⟨fun q hq => ⟨h0 ▸ hm.monotone hq.1, h1 ▸ hm.monotone hq.2⟩, hm.injective.injOn, ?_⟩
  intro y hy
  exact intermediate_value_Icc zero_le_one (continuous_squashReparam s κ).continuousOn (by rwa [h0,
      h1])

theorem isSameCoupon_tradeSquare :
    IsSameCoupon (fun q : unitSquare => RibbonDiagramB.square q)
      fun q : unitSquare => columnCoords ((tradeSquare a a' box).map q) := by
  have hs : 0 < 2 * strandPlace := by linarith [strandPlace_pos]
  have hκ : 0 < 2 * Real.sqrt (1 / 10) := by linarith [sqrt_tenth_pos]
  have h1 : 2 * Real.sqrt (1 / 10) * squash (2 * strandPlace) = 1 / 2 := by
    rw [mul_assoc, sqrt_mul_squash_strandPlace]; norm_num
  have h2 : (9 / 2 : ℝ) * squash tradeCouponHeight = 1 / 2 := by
    rw [squash_tradeCouponHeight]; norm_num
  set f := squashReparam (2 * strandPlace) (2 * Real.sqrt (1 / 10))
  set g := squashReparam tradeCouponHeight (9 / 2)
  have hf := bijOn_squashReparam hs hκ h1
  have hg := bijOn_squashReparam tradeCouponHeight_pos (by norm_num) h2
  have hb : BijOn (Prod.map f g) unitSquare unitSquare :=
    ⟨fun q hq => ⟨hf.mapsTo hq.1, hg.mapsTo hq.2⟩,
      fun q hq r hr h => Prod.ext (hf.injOn hq.1 hr.1 (congrArg Prod.fst h))
        (hg.injOn hq.2 hr.2 (congrArg Prod.snd h)),
      fun q hq => by
        obtain ⟨x, hx, hxq⟩ := hf.surjOn hq.1
        obtain ⟨y, hy, hyq⟩ := hg.surjOn hq.2
        exact ⟨(x, y), ⟨hx, hy⟩, Prod.ext hxq hyq⟩⟩
  have : CompactSpace unitSquare :=
    isCompact_iff_compactSpace.1 (isCompact_Icc.prod isCompact_Icc)
  have hc : Continuous fun q : unitSquare => (hb.equiv _) q := by
    exact (((continuous_squashReparam _ _).prodMap (continuous_squashReparam _ _)).comp
      continuous_subtype_val).subtype_mk _
  refine ⟨hc.homeoOfEquivCompactToT2, fun q => ?_, fun q => ⟨?_, ?_⟩, fun q r hqr _ hle => ?_⟩
  · show columnCoords _ = RibbonDiagramB.square (f (q : ℝ × ℝ).1, g (q : ℝ × ℝ).2)
    rw [tradeSquare_map]
    simp [columnCoords, RibbonDiagramB.square, squash_apply_zero, f, g, squashReparam]
    constructor <;> ring_nf
  · show g (q : ℝ × ℝ).2 = 0 ↔ _
    conv_lhs => rw [← (squashReparam_zero h2).1]
    exact (strictMono_squashReparam tradeCouponHeight_pos (by norm_num)).injective.eq_iff
  · show g (q : ℝ × ℝ).2 = 1 ↔ _
    conv_lhs => rw [← (squashReparam_zero h2).2]
    exact (strictMono_squashReparam tradeCouponHeight_pos (by norm_num)).injective.eq_iff
  · exact (strictMono_squashReparam hs hκ).monotone hle

end Model

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- **The graph in the cube over the coupon figure**: it shows the diagram of one coupon, is
straight outside the cube, and in the cube has the ribbon points and the coupon of the figure. -/
theorem exists_couponTangle (G : C) (p : TangleEnd C)
    (box : CouponColour C [(G, true), p] [(G, true), p])
    (f₀ : RibbonDiagramB.obj (FreeMonoidalCategory.tensor (.of (G, true)) (.of p)) ⟶
      RibbonDiagramB.obj (FreeMonoidalCategory.tensor (.of (G, true)) (.of p))) :
    let F := columnFigure (RibbonDiagramB.coupon
      (FreeMonoidalCategory.tensor (.of (G, true)) (.of p))
      (FreeMonoidalCategory.tensor (.of (G, true)) (.of p)) f₀)
    let l : List (TangleEnd C) := [(G, true), p]
    let x : Fin l.length → ℝ := ![-strandPlace, strandPlace]
    ∃ S₀ : RibbonTangle.Tangle C (CouponColour C),
      ShowsInCube id S₀ (SlicedTangle.couponDiagram box) 1 x x (RibbonPicture.ofGraph S₀) ∧
      (∀ i b k, S₀.endpoint (i, b) = Sum.inr k →
        |(S₀.edge i ((b : ℕ) : ℝ)).proj 1| = 1 + 1) ∧
      (∀ j, ∀ w, w ∈ Icc (-(1 + 1) : ℝ) (-1) ∪ Icc (1 : ℝ) (1 + 1) →
        ∀ q ∈ (RibbonPicture.ofGraph S₀).ribbons, q.framed.proj = !₂[x j, w, 0] →
          q.framed.2 = !₂[-rowSign (l.get j), 0, 0]) ∧
      (∀ q ∈ (RibbonPicture.ofGraph S₀).ribbons, q.framed.proj ∈ closedBox →
        ∃ z ∈ F.1, z.1 = columnCoords q.framed.proj) ∧
      (∀ z ∈ F.1, ∀ v ∈ closedBox, z.1 = columnCoords v →
        ∃ q ∈ (RibbonPicture.ofGraph S₀).ribbons, q.framed.proj = v ∧ q.colour = z.2.2.2 ∧
          (∃ r : ℝ, 0 < r ∧ fderiv ℝ columnCoords v q.direction.2 = r • z.2.1) ∧
          0 < det3 (fderiv ℝ columnCoords v q.direction.2) (fderiv ℝ columnCoords v q.framed.2)
            z.2.2.1) ∧
      (∀ c, S₀.label c = ⟨[(G, true), p], [(G, true), p], box⟩ ∧
        (∀ q ∈ Icc (0 : ℝ × ℝ) 1, S₀.coupon c q ∈ closedBox) ∧
        IsSameCoupon (fun q : unitSquare => RibbonDiagramB.square q)
          fun q : unitSquare => columnCoords (S₀.coupon c q)) ∧
      0 < S₀.numCoupons := by
  intro F l x
  have hpair : (couponArrangement (G, true) p box).IsPairedIn
      {z : Space | z 1 ∈ Ioo (-2 : ℝ) 2} := by
    refine fun n => ⟨fun hn hm => ?_, fun hn hm => ?_⟩ <;> refine absurd ?_ (abs_lt.2 hm).ne
    · exact (endPoint_couponArrangement (G, true) p box n 1).resolve_left fun ⟨q, hq⟩ => hn ⟨_, hq⟩
    · exact (endPoint_couponArrangement (G, true) p box n 0).resolve_left fun ⟨q, hq⟩ => hn ⟨_, hq⟩
  obtain ⟨T, hT, hfree⟩ := (isJoinable_couponArrangement (G, true) p box).exists_graph hpair
  rw [picture_couponArrangement] at hT
  have := tradeCouponHeight_lt
  have := tradeCouponHeight_pos
  have hcoup : ∀ c, T.label c = (tradeSquare (G, true) p box).label ∧
      ∀ q ∈ Icc (0 : ℝ × ℝ) 1, T.coupon c q = (tradeSquare (G, true) p box).map q := fun c => by
    obtain ⟨j, h⟩ : ((fun q : Icc (0 : ℝ × ℝ) 1 => T.coupon c q), T.label c) ∈
        (couponPicture (G, true) p box).coupons := hT ▸ ⟨c, rfl⟩
    exact ⟨(congrArg Prod.snd h).symm, fun q hq => (congrFun (congrArg Prod.fst h) ⟨q, hq⟩).symm⟩
  refine ⟨T, ?_, fun i b k hk => ?_, ?_, ?_, ?_, fun c => ⟨(hcoup c).1, fun q hq => ?_, ?_⟩, ?_⟩
  · rw [hT]
    refine ⟨?_, isDrawing_couponPicture (G, true) p box,
      isStraightRow_couponPicture (G, true) p box false (fun y hy => ?_) (fun y hy => ?_),
      isStraightRow_couponPicture (G, true) p box true (fun y hy => ?_) (fun y hy => ?_)⟩
    · rw [image_id, RibbonPicture.map_id_self, hT]
      have key : ∀ z ∈ (couponPicture (G, true) p box).points, z ∈ columnBox (-(1 + 1)) (1 + 1) :=
        fun z hz => by
          obtain ⟨h0, h1, h2⟩ := mem_points_couponPicture (G, true) p box hz
          exact ⟨h0.le, by simp [h2], by linarith [(abs_le.1 h1).1],
            by linarith [(abs_le.1 h1).2]⟩
      refine Prod.ext ?_ ?_ <;> ext d <;> simp only [RibbonPicture.restrict, mem_ofPred_eq]
      · exact ⟨And.left, fun hd => ⟨hd, key _ (.inl ⟨d, hd, rfl⟩)⟩⟩
      · exact ⟨And.left, fun hd => ⟨hd, ⟨0, by simp⟩,
          key _ (.inr (mem_iUnion₂.2 ⟨d, hd, ⟨0, by simp⟩, rfl⟩))⟩⟩
    · exact ⟨by simpa [legBottom] using by linarith [hy.1], by
        simpa [legTop] using by linarith [hy.2]⟩
    · exact le_abs.2 (.inr (by linarith [hy.2]))
    · exact ⟨by simpa [legBottom] using by linarith [hy.1], by
        simpa [legTop] using by linarith [hy.2]⟩
    · exact le_abs.2 (.inl hy.1)
  · have hm : (T.edge i ((b : ℕ) : ℝ)).proj ∈ (couponPicture (G, true) p box).points := hT ▸
      .inl ⟨_, ⟨Sum.inr i, _, arcEnd_mem_Icc b, 1, one_pos, rfl⟩, rfl⟩
    obtain ⟨-, h1, -⟩ := mem_points_couponPicture (G, true) p box hm
    refine le_antisymm (by linarith) (le_of_not_gt fun h => hfree i b k hk ?_)
    exact abs_lt.1 (h.trans_eq (by norm_num))
  · intro j w hw q hq he
    rw [hT, mem_ribbons_couponPicture] at hq
    obtain ⟨⟨top, k⟩, t, ht, r, hr, rfl⟩ := hq
    set S := tradeLegStrand ![(G, true), p] (top, k) with hS
    have e1 : S.height t = w := congrArg (fun z : Space => z 1) he
    have e0 : legAbscissa top k (S.height t) = x j := congrArg (fun z : Space => z 0) he
    obtain ⟨hx, -⟩ := tradeLegStrand_outside (i := (top, k)) (S.bijOn_height.mapsTo ht) (e1 ▸ by
      rcases hw with hw | hw
      exacts [le_abs.2 (.inr (by linarith [hw.2])), le_abs.2 (.inl hw.1)])
    have hjk : k = j := by
      have := strandPlace_pos
      rw [hx] at e0
      fin_cases j <;> fin_cases k <;> simp [strandPlaces, x] at e0 ⊢ <;> linarith
    subst hjk
    show S.framing = _
    ext m
    fin_cases k <;> cases hu : S.up <;> simp [hS, tradeLegStrand] at hu <;>
      fin_cases m <;> simp [StepStrand.framing, hS, tradeLegStrand, rowSign, l, hu]
  · intro q hq hv
    rw [hT, mem_ribbons_couponPicture] at hq
    obtain ⟨i, t, ht, r, hr, rfl⟩ := hq
    refine ⟨legPoint i.1 i.2 (![(G, true), p] i.2) (columnHeight
      ((tradeLegStrand ![(G, true), p] i).height t)) 1 1 0,
      (columnFigure_coupon_fst (G, true) p f₀).2 ⟨i.1, i.2, _,
        columnHeight_mem_legHeights ((tradeLegStrand ![(G, true), p] i).bijOn_height.mapsTo ht), 1,
        one_pos, 1, one_pos, 0, rfl⟩, ?_⟩
    exact (columnCoords_point _ i _).symm
  · intro z hz v hv he
    obtain ⟨top, j, h, hh, c, hc, b, hb, w, rfl⟩ := (columnFigure_coupon_fst (G, true) p f₀).1 hz
    set S := tradeLegStrand ![(G, true), p] (top, j) with hS
    have hv1 : columnHeight (v 1) = h := (congrArg (fun z => z.2.2) he).symm
    subst hv1
    have hvS : v = S.point (v 1) := columnCoords_injective
      (he.symm.trans (columnCoords_point ![(G, true), p] (top, j) (v 1)).symm)
    obtain ⟨t, ht, htv⟩ := S.bijOn_height.surjOn (mem_Icc_of_columnHeight_mem (hv 1) hh)
    refine ⟨_, hT ▸ (mem_ribbons_couponPicture (G, true) p box).2
      ⟨(top, j), t, ht, 1, one_pos, rfl⟩,
      ?_, rfl, ?_⟩
    · show S.point (S.height t) = v
      rw [htv, ← hvS]
    show (∃ r : ℝ, 0 < r ∧ fderiv ℝ columnCoords v ((1 : ℝ) • S.rate • S.slope (S.height t)) = _)
      ∧ 0 < det3 (fderiv ℝ columnCoords v ((1 : ℝ) • S.rate • S.slope (S.height t)))
        (fderiv ℝ columnCoords v S.framing) _
    obtain ⟨m, hm, hframe⟩ := fderiv_columnCoords_framing ![(G, true), p] (top, j) v
    have hk : 0 < deriv columnHeight (v 1) := by
      rw [deriv_columnHeight]
      linarith [deriv_squash_pos (v 1)]
    have hpos := outward_mul_rate_pos ![(G, true), p] (top, j)
    have hvel := fderiv_columnCoords_slope ![(G, true), p] (top, j) (v 1) S.rate
    rw [← hS, ← hvS] at hvel
    rw [one_smul, htv, hframe, hvel]
    set o := outward (![(G, true), p] j).2
    have ho : o ≠ 0 := fun h => by simp [h] at hpos
    refine ⟨⟨S.rate * deriv columnHeight (v 1) / (c * o), ?_, ?_⟩, ?_⟩
    · rw [← mul_div_mul_left _ _ ho, show o * (c * o) = c * (o * o) by ring,
        show o * (S.rate * deriv columnHeight (v 1)) = o * S.rate * deriv columnHeight (v 1) by
          ring]
      exact div_pos (mul_pos hpos hk) (mul_pos hc (mul_self_pos.2 ho))
    · simp only [legPoint, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq, mul_zero, true_and]
      constructor <;> field_simp <;> rfl
    · simp only [legPoint, det3, Prod.smul_mk, smul_eq_mul]
      nlinarith [mul_pos (mul_pos hpos hk) (mul_pos hm hb)]
  · obtain ⟨h0, h1, h2⟩ := tradeSquare_map_mem (G, true) p box hq
    rw [(hcoup c).2 q hq]
    intro k
    fin_cases k
    exacts [h0.trans strandPlace_lt_one.le, h1.trans (by linarith), by simp [h2]]
  · rw [show (fun q : unitSquare => columnCoords (T.coupon c q)) =
        fun q : unitSquare => columnCoords ((tradeSquare (G, true) p box).map q) from
      funext fun q => congrArg columnCoords ((hcoup c).2 q ⟨⟨q.2.1.1, q.2.2.1⟩, q.2.1.2, q.2.2.2⟩)]
    exact isSameCoupon_tradeSquare (G, true) p box
  · obtain ⟨c, -⟩ : ((fun q : Icc (0 : ℝ × ℝ) 1 => (tradeSquare (G, true) p box).map q),
        (tradeSquare (G, true) p box).label) ∈ (RibbonPicture.ofGraph T).coupons := hT ▸ ⟨0, rfl⟩
    exact c.pos

end DGGPR.Spanning

end

/-
The legs of the two drawings of a modification and their match under the model map.
-/
import Canon.Bridge.Proofs.CGP.State.ValueModification.Model
import Canon.Other.Proofs.Lemmas.Knot.Tangle.RealisationBranches

/-!
# The legs of the model of a modification

At the height `z` of the box the legs drawn by the other part of the library are at `centre z + s * halfWidth z`
for `s = 0, -1, 1`; the model map carries them to the legs `1 / 2 + s * bigonWidth (z / 2)` of the
bigon, with their velocities.

## Main results

* `CGP.ModelBox.drawnStrands_twoCoupons`: what the two coupons draw.
* `CGP.ModelBox.map_leg`, `CGP.ModelBox.fderiv_map_leg`: the match.
* `CGP.ModelBox.map_couponBox`: the squares.
-/

open Set Canon Canon.SlicedTangle
open scoped ContDiff Real

noncomputable section

namespace CGP.ModelBox

/-- The space of the two drawings. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The six legs of the two coupons: which side of the axis each is on. -/
def legSide : Fin 6 → ℝ := ![0, -1, 1, -1, 1, 0]

/-- The six legs of the two coupons: the lowest height of each. -/
def legBase : Fin 6 → ℝ := ![0, 2 / 3, 2 / 3, 1, 1, 5 / 3]

/-- The horizontal coordinate of a leg at the height `z` of the box. -/
def legX (s z : ℝ) : ℝ :=
  centre z + s * halfWidth z

/-- The point of a leg at the height `z` of the box. -/
def legPoint (s z : ℝ) : E3 :=
  !₂[legX s z, 0, z]

/-- The vector along a leg at the height `z` of the box. -/
def legVelocity (s z : ℝ) : E3 :=
  !₂[deriv (legX s) z, 0, 1]

/-- The heights of a leg lie in the box. -/
theorem leg_height_mem {i : Fin 6} {z : ℝ} (hz : z ∈ Icc (legBase i) (legBase i + 1 / 3)) :
    z ∈ Icc (0 : ℝ) 2 := by
  obtain ⟨h1, h2⟩ := hz
  fin_cases i <;> simp [legBase] at h1 h2 <;> constructor <;> linarith

/-- The horizontal coordinate of a leg is smooth. -/
theorem contDiff_legX (s : ℝ) : ContDiff ℝ ∞ (legX s) :=
  contDiff_centre.add (contDiff_const.mul contDiff_halfWidth)

/-- A vector scaled by a positive number has the same direction. -/
theorem directionOf_smul {a : ℝ} (ha : 0 < a) (v : E3) : directionOf (a • v) = directionOf v := by
  rw [directionOf, directionOf, norm_smul, Real.norm_eq_abs, abs_of_pos ha, smul_smul, mul_inv]
  congr 1
  field_simp

/-- A leg of a coupon, as drawn, follows the leg of the model. -/
private theorem leg_eq {a c : ℝ} (s b : ℝ)
    (h : ∀ u ∈ Icc (0 : ℝ) 1, a + c * swell u = legX s (b + u / 3)) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) :
    (!₂[a + c * swell u, 0, b + u / 3] : E3) = legPoint s (b + u / 3) ∧
      directionOf (deriv (fun u => (!₂[a + c * swell u, 0, b + u / 3] : E3)) u) =
        directionOf (legVelocity s (b + u / 3)) := by
  refine ⟨by rw [h u hu, legPoint], ?_⟩
  have h1 : HasDerivAt (fun u => a + c * swell u) (c * deriv swell u) u :=
    ((hasDerivAt_swell u).const_mul c).const_add a
  have h2 : HasDerivAt (fun u : ℝ => b + u / 3) (1 / 3) u :=
    ((hasDerivAt_id u).div_const 3).const_add b
  have h3 : HasDerivAt (fun u => legX s (b + u / 3)) (deriv (legX s) (b + u / 3) * (1 / 3)) u :=
    HasDerivAt.comp (h₂ := legX s) u
      ((contDiff_legX s).differentiable (by simp) _).hasDerivAt h2
  have he : c * deriv swell u = deriv (legX s) (b + u / 3) * (1 / 3) :=
    ((uniqueDiffOn_Icc (zero_lt_one' ℝ)) u hu).eq_deriv _ h1.hasDerivWithinAt
      (h3.hasDerivWithinAt.congr h (h u hu))
  rw [RibbonGraphExamples.deriv_vec h1 (hasDerivAt_const u (0 : ℝ)) h2, he,
    show (!₂[deriv (legX s) (b + u / 3) * (1 / 3), (0 : ℝ), (1 / 3 : ℝ)] : E3) =
      (1 / 3 : ℝ) • legVelocity s (b + u / 3) by
        ext i
        fin_cases i <;> simp [legVelocity, mul_comm],
    directionOf_smul (by norm_num)]

/-- Before its third, the axis swings from `1` to `1 / 2`. -/
private theorem legX_bottom {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    1 + (1 / 2 - 1) * swell u = legX 0 (0 + u / 3) := by
  rw [legX, zero_mul, add_zero, centre, spread, ← swellStep_of_mem hu,
    swellStep_of_nonpos (u := 3 * (0 + u / 3) - 2) (by linarith [hu.2]),
    swellStep_of_nonpos (u := 3 * (0 + u / 3) - 3) (by linarith [hu.2]),
    swellStep_of_nonpos (u := 3 * (0 + u / 3) - 5) (by linarith [hu.2]),
    show 3 * (0 + u / 3) = u by ring]
  ring

/-- After its last third, the axis swings from `1 / 2` to `1`. -/
private theorem legX_top {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    1 / 2 + (1 - 1 / 2) * swell u = legX 0 (5 / 3 + u / 3) := by
  rw [legX, zero_mul, add_zero, centre, spread, ← swellStep_of_mem hu,
    swellStep_of_one_le (u := 3 * (5 / 3 + u / 3)) (by linarith [hu.1]),
    swellStep_of_one_le (u := 3 * (5 / 3 + u / 3) - 2) (by linarith [hu.1]),
    swellStep_of_one_le (u := 3 * (5 / 3 + u / 3) - 3) (by linarith [hu.1]),
    show 3 * (5 / 3 + u / 3) - 5 = u by ring]
  ring

/-- Above the lower coupon the legs swing out. -/
private theorem legX_out (s : ℝ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    1 / 2 + s / 12 + (1 + s * (5 / 12)) * swell u = legX s (2 / 3 + u / 3) := by
  rw [legX, centre, halfWidth, spread, ← swellStep_of_mem hu,
    swellStep_of_one_le (u := 3 * (2 / 3 + u / 3)) (by linarith [hu.1]),
    swellStep_of_nonpos (u := 3 * (2 / 3 + u / 3) - 3) (by linarith [hu.2]),
    swellStep_of_nonpos (u := 3 * (2 / 3 + u / 3) - 5) (by linarith [hu.2]),
    show 3 * (2 / 3 + u / 3) - 2 = u by ring]
  ring

/-- Below the upper coupon the legs swing in. -/
private theorem legX_in (s : ℝ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    3 / 2 + s / 2 + -(1 + s * (5 / 12)) * swell u = legX s (1 + u / 3) := by
  rw [legX, centre, halfWidth, spread, ← swellStep_of_mem hu,
    swellStep_of_one_le (u := 3 * (1 + u / 3)) (by linarith [hu.1]),
    swellStep_of_one_le (u := 3 * (1 + u / 3) - 2) (by linarith [hu.1]),
    swellStep_of_nonpos (u := 3 * (1 + u / 3) - 5) (by linarith [hu.2]),
    show 3 * (1 + u / 3) - 3 = u by ring]
  ring

section Drawn

variable {κ : Type*} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type*} {P V W : κ}

/-- What the two coupons draw: the six legs. -/
theorem drawnStrands_twoCoupons (f : Coupon [(P, true)] [(V, true), (W, true)])
    (g : Coupon [(V, true), (W, true)] [(P, true)]) :
    (⟨[⟨[], .coupon f, []⟩, ⟨[], .coupon g, []⟩], rfl, rfl, rfl⟩ :
        SlicedTangle κ Coupon [(P, true)] [(P, true)]).drawnStrands =
      {q | ∃ i : Fin 6, ∃ z ∈ Icc (legBase i) (legBase i + 1 / 3),
        q = (![P, V, W, V, W, P] i, legPoint (legSide i) z,
          directionOf (legVelocity (legSide i) z))} := by
  have key : ∀ (col : κ) (a c s b : ℝ),
      (∀ u ∈ Icc (0 : ℝ) 1, a + c * swell u = legX s (b + u / 3)) →
      ∀ q : κ × E3 × E3, (∃ u ∈ Icc (0 : ℝ) 1, q = (col, !₂[a + c * swell u, 0, b + u / 3],
          directionOf (deriv (fun u => (!₂[a + c * swell u, 0, b + u / 3] : E3)) u))) ↔
        ∃ z ∈ Icc b (b + 1 / 3), q = (col, legPoint s z, directionOf (legVelocity s z)) := by
    intro col a c s b h q
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨b + u / 3, ⟨by linarith [hu.1], by linarith [hu.2]⟩,
        by rw [(leg_eq s b h hu).1, (leg_eq s b h hu).2]⟩
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨u, hu, rfl⟩ : ∃ u ∈ Icc (0 : ℝ) 1, z = b + u / 3 :=
        ⟨3 * (z - b), ⟨by linarith [hz.1], by linarith [hz.2]⟩, by ring⟩
      exact ⟨u, hu, by rw [(leg_eq s b h hu).1, (leg_eq s b h hu).2]⟩
  ext q
  simp only [drawnStrands, pieces, List.isEmpty_cons, Bool.false_eq_true, if_false,
    List.mapIdx_cons, List.mapIdx_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.nil_append, List.cons_append, Slice.pieces, Generator.pieces, List.length_nil,
    List.length_cons, orientPiece, if_true, List.mem_cons, List.not_mem_nil, or_false,
    exists_eq_or_imp, exists_eq_left, mem_ofPred_eq, Fin.exists_fin_succ, IsEmpty.exists_iff,
    legBase, legSide, Matrix.cons_val_zero, Matrix.cons_val_succ]
  rw [← key P 1 (1 / 2 - 1) 0 0 (fun u => legX_bottom) q,
    ← key V _ _ (-1) (2 / 3) (fun u => legX_out (-1)) q,
    ← key W _ _ 1 (2 / 3) (fun u => legX_out 1) q,
    ← key V _ _ (-1) 1 (fun u => legX_in (-1)) q,
    ← key W _ _ 1 1 (fun u => legX_in 1) q,
    ← key P _ _ 0 (5 / 3) (fun u => legX_top) q]
  norm_num

end Drawn

/-! ### The match -/

variable {ε s z : ℝ}

/-- A leg goes to the leg of the bigon. -/
theorem map_leg (hε : 0 < ε) (hs : s = 0 ∨ s = -1 ∨ s = 1) (hz : z ∈ Icc (0 : ℝ) 2) :
    map ε (legPoint s z) = (1 / 2, 1 / 2 + s * bigonWidth (z / 2), z / 2) := by
  have hst : stretch (s / 12) = s / 8 := by
    rcases hs with rfl | rfl | rfl
    · simp [stretch_zero]
    · rw [neg_div, stretch_neg, stretch_twelfth, neg_div]
    · exact stretch_twelfth
  have hw := bigonWidth_mem (z / 2)
  have hb : 1 / 2 + s * bigonWidth (z / 2) ∈ Icc (1 / 4 : ℝ) (3 / 4) := by
    rcases hs with rfl | rfl | rfl <;> constructor <;> linarith [hw.1, hw.2]
  have hsh : sheared (legX s z) z = 1 / 2 + s * bigonWidth (z / 2) := by
    rw [sheared, legX, show (centre z + s * halfWidth z - centre z) / (12 * halfWidth z) = s / 12 by
      field_simp [(halfWidth_pos z).ne']
      ring, hst]
    ring
  simp only [map, legPoint, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [horizontal_eq_sheared (by rwa [hsh]), hsh, zero_div, sub_zero,
    squash_of_mem hε (u := 1 / 2) ⟨by norm_num, by norm_num⟩,
    squash_of_mem hε ⟨by linarith [hb.1], by linarith [hb.2]⟩,
    squash_of_mem hε ⟨by linarith [hz.1], by linarith [hz.2]⟩]

/-- The derivative of the map takes the vector along a leg to the vector along the leg of the
bigon. -/
theorem fderiv_map_leg (hε : 0 < ε) (hs : s = 0 ∨ s = -1 ∨ s = 1) (hz : z ∈ Icc (0 : ℝ) 2) :
    fderiv ℝ (map ε) (legPoint s z) (legVelocity s z) =
      (1 / 2 : ℝ) • ((0 : ℝ), s * bigonSlope (z / 2), (1 : ℝ)) := by
  have hγ : HasDerivAt (legPoint s) (legVelocity s z) z := by
    have h : HasDerivAt (fun z => ![legX s z, 0, z]) ![deriv (legX s) z, 0, 1] z :=
      hasDerivAt_pi.2 fun i => by
        fin_cases i
        · simpa using ((contDiff_legX s).differentiable (by simp) z).hasDerivAt
        · simpa using hasDerivAt_const z (0 : ℝ)
        · simpa using hasDerivAt_id' z
    exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
      z h
  have h1 : HasDerivWithinAt (map ε ∘ legPoint s)
      (fderiv ℝ (map ε) (legPoint s z) (legVelocity s z)) (Icc 0 2) z :=
    (((contDiff_map ε).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt z
      hγ).hasDerivWithinAt
  have hh : HasDerivAt (fun z : ℝ => z / 2) (1 / 2) z := (hasDerivAt_id z).div_const 2
  have h2 : HasDerivWithinAt (map ε ∘ legPoint s)
      ((0 : ℝ), s * (bigonSlope (z / 2) * (1 / 2)), (1 / 2 : ℝ)) (Icc 0 2) z :=
    ((hasDerivAt_const z (1 / 2 : ℝ)).prodMk
      ((((hasDerivAt_bigonWidth (z / 2)).comp z hh).const_mul s |>.const_add (1 / 2)).prodMk
        hh)).hasDerivWithinAt.congr (fun y hy => map_leg hε hs hy) (map_leg hε hs hz)
  rw [((uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 2)) z hz).eq_deriv _ h1 h2]
  simp only [Prod.smul_mk, smul_eq_mul, mul_zero, mul_one, Prod.mk.injEq, true_and]
  exact ⟨by ring, trivial⟩

/-- The squares of the coupons go to the squares of the bigon, with the first coordinate
stretched. -/
theorem map_couponBox (hε : 0 < ε) {k : ℕ} (hk : k ≤ 1) {p : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ × ℝ) 1) :
    map ε (couponBox k 0 p) =
      (1 / 2, 1 / 2 + stretch (p.1 / 2 - 1 / 4), ((k : ℝ) + (1 / 3 + p.2 / 3)) / 2) := by
  obtain ⟨⟨a, b⟩, c, d⟩ := hp
  simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one] at a b c d
  set Z := (k : ℝ) + 1 / 3 + p.2 / 3 with hZ
  have hk' : (k : ℝ) = 0 ∨ (k : ℝ) = 1 := by
    interval_cases k <;> simp
  have hspread : spread Z = 0 := by
    rcases hk' with h | h <;> rw [spread]
    · rw [swellStep_of_nonpos (u := 3 * Z - 2) (by linarith),
        swellStep_of_nonpos (u := 3 * Z - 3) (by linarith), sub_zero]
    · rw [swellStep_of_one_le (u := 3 * Z - 2) (by linarith),
        swellStep_of_one_le (u := 3 * Z - 3) (by linarith), sub_self]
  have hc : centre Z = 1 / 2 := by
    rw [centre, hspread, swellStep_of_one_le (u := 3 * Z) (by rcases hk' with h | h <;> linarith),
      swellStep_of_nonpos (u := 3 * Z - 5) (by rcases hk' with h | h <;> linarith)]
    ring
  have hw : bigonWidth (Z / 2) = 1 / 8 := by
    unfold bigonWidth
    rcases hk' with h | h
    · rw [RibbonGraphB.smoothStep_of_le (a := 1 / 3) (t := 6 * (Z / 2) - 2) (by norm_num)
        (by linarith), RibbonGraphB.smoothStep_of_le (a := 1 / 3) (t := 6 * (Z / 2) - 3)
        (by norm_num) (by linarith)]
      ring
    · rw [RibbonGraphB.smoothStep_of_ge (b := 2 / 3) (t := 6 * (Z / 2) - 2) (by norm_num)
        (by linarith), RibbonGraphB.smoothStep_of_ge (b := 2 / 3) (t := 6 * (Z / 2) - 3)
        (by norm_num) (by linarith)]
      ring
  have hsh : sheared (1 / 4 + p.1 / 2) Z = 1 / 2 + stretch (p.1 / 2 - 1 / 4) := by
    rw [sheared, hc, hw, halfWidth, hspread,
      show (1 / 4 + p.1 / 2 - 1 / 2) / (12 * (1 / 12 + 5 * 0 / 12)) = p.1 / 2 - 1 / 4 by ring]
    ring
  have hm : stretch (p.1 / 2 - 1 / 4) ∈ Icc (-(1 / 4) : ℝ) (1 / 4) := by
    have h1 := strictMono_stretch.monotone (show -(1 / 4 : ℝ) ≤ p.1 / 2 - 1 / 4 by linarith)
    have h2 := strictMono_stretch.monotone (show p.1 / 2 - 1 / 4 ≤ (1 / 4 : ℝ) by linarith)
    rw [stretch_neg, stretch_quarter] at h1
    rw [stretch_quarter] at h2
    exact ⟨h1, h2⟩
  have hb : 1 / 2 + stretch (p.1 / 2 - 1 / 4) ∈ Icc (1 / 4 : ℝ) (3 / 4) :=
    ⟨by linarith [hm.1], by linarith [hm.2]⟩
  simp only [map, couponBox, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_add]
  rw [horizontal_eq_sheared (by rwa [hsh]), hsh, zero_div, sub_zero,
    squash_of_mem hε (u := 1 / 2) ⟨by norm_num, by norm_num⟩,
    squash_of_mem hε ⟨by linarith [hb.1], by linarith [hb.2]⟩,
    squash_of_mem hε (u := Z / 2) ⟨by rcases hk' with h | h <;> linarith,
      by rcases hk' with h | h <;> linarith⟩]
  rw [hZ]
  ring_nf

end CGP.ModelBox

end

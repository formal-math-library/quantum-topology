/-
A turn with its two strands, pushed off the turn and the strands of one other slot of the same
node and shrunk to the middle of its band.
-/
import Canon.Manifold3.TrivalentGraphLink
import Canon.Lemmas.Clasper.CoreArrangement

/-!
# Shrinking a slot of a node away from another slot

At a node the component along an edge consists of a turn `Clasper.stdTurn` and two strands.  With
respect to any one of the two other slots the turn is on one side, above or below, wherever the
two pass over the same point.  So it can first be lifted to a height beyond the other turn and
then be shrunk to the middle point `(0, 13/5)` of the band, without meeting the other slot.
The points over the middle of the band move straight to the middle point, as seen from either
end of the band.

At a mirrored vertex the sides are exchanged; the statements for a vertex of either hand follow
by reflecting the model in the plane of the disc.

## Main definitions

* `Clasper.mirrorHeight b`, `Clasper.vertexTurn b`: the reflection in the plane of the disc and
  the turn that it gives.
* `Clasper.heightSign b`: the sign by which `Clasper.mirrorHeight b` multiplies heights.
* `Clasper.turnSide d`: the side of the turn at slot `0` with respect to the turn at slot `d`.
* `Clasper.shrinkSlot s t p`: the position at time `t` of the point `p`, lifted to the side `s`.

## Main results

* `Clasper.shrinkSlot_mem`: the motion stays in the domain of the node.
* `Clasper.shrinkSlot_ne`: it does not meet the other slot.
* `Clasper.vertexSlot_mem`, `Clasper.vertexSlot_ne`: the same at a vertex of either hand.
* `Clasper.stdFlip_shrinkSlot`: over the middle of the band it commutes with the two symmetries.
-/

open Set

noncomputable section

namespace Clasper

/-- The side on which the turn at slot `0` passes the turn at slot `d`: `1` for above and `-1` for
below. -/
def turnSide (d : Fin 3) : ℝ :=
  if d = 1 then 1 else -1

/-- The function of the position along a band that is `1` up to the chord of the disc and falls
to `0` at the middle of the band. -/
def bandFade (x : ℝ) : ℝ :=
  max 0 (min 1 ((13 / 5 - x) * (5 / 3)))

/-- The point `p` at time `t`: in the first half of the time it is lifted towards the height
`s * 9 / 10`, except over the middle of the band, and in the second half it moves straight to the
middle point of the band over the plane. -/
def shrinkSlot (s t : ℝ) (p : ℝ × ℂ) : ℝ × ℂ :=
  let u := min 1 (2 * t)
  let v := max 0 (2 * t - 1)
  ((1 - v) * (p.1 * (1 - u * bandFade p.2.re)) +
      u * (s * (9 / 10)) * bandFade ((1 - v) * p.2.re + v * (13 / 5)),
    ⟨(1 - v) * p.2.re + v * (13 / 5), (1 - v) * p.2.im⟩)

/-- The fading function takes values between `0` and `1`. -/
theorem bandFade_mem (x : ℝ) : 0 ≤ bandFade x ∧ bandFade x ≤ 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- The fading function is antitone. -/
theorem bandFade_le {x y : ℝ} (h : x ≤ y) : bandFade y ≤ bandFade x :=
  max_le_max le_rfl (min_le_min le_rfl (by linarith))

/-- The fading function is `1` on the disc. -/
theorem bandFade_of_le {x : ℝ} (h : x ≤ 2) : bandFade x = 1 := by
  rw [bandFade, min_eq_left (by linarith), max_eq_right zero_le_one]

/-- The motion is continuous in the time and the point. -/
theorem continuous_shrinkSlot (s : ℝ) :
    Continuous fun x : ℝ × ℝ × ℂ => shrinkSlot s x.1 x.2 := by
  unfold shrinkSlot bandFade
  refine Continuous.prodMk (by fun_prop) ?_
  refine (Complex.equivRealProdCLM.symm.continuous.comp
    (Continuous.prodMk (f := fun x : ℝ × ℝ × ℂ =>
      (1 - max 0 (2 * x.1 - 1)) * x.2.2.re + max 0 (2 * x.1 - 1) * (13 / 5))
      (g := fun x : ℝ × ℝ × ℂ => (1 - max 0 (2 * x.1 - 1)) * x.2.2.im)
      (by fun_prop) (by fun_prop))).congr fun x => ?_
  apply Complex.ext <;> simp [Complex.equivRealProdCLM_symm_apply]

/-- At time `0` nothing has moved. -/
theorem shrinkSlot_zero (s : ℝ) (p : ℝ × ℂ) : shrinkSlot s 0 p = p := by
  simp [shrinkSlot]

/-- At time `1` everything is at the middle point of the band. -/
theorem shrinkSlot_one (s : ℝ) (p : ℝ × ℂ) : shrinkSlot s 1 p = (0, ⟨13 / 5, 0⟩) := by
  norm_num [shrinkSlot, bandFade, Prod.ext_iff, Complex.ext_iff]

/-- Over the middle of the band the motion is the straight one to the middle point, whatever the
side, and commutes with the two symmetries of the band. -/
theorem stdFlip_shrinkSlot (b : Bool) (s s' t : ℝ) {p : ℝ × ℂ} (hp : p.2.re = 13 / 5) :
    stdFlip b (shrinkSlot s t p) = shrinkSlot s' t (stdFlip b p) := by
  have h : ∀ v : ℝ, (1 - v) * (13 / 5) + v * (13 / 5) = 13 / 5 := fun v => by ring
  cases b <;> simp [shrinkSlot, stdFlip, hp, bandFade, Prod.ext_iff, Complex.ext_iff, h] <;>
    norm_num [h]

/-! ### The points that move -/

/-- A point of a turn: its height is at most `1/4` in absolute value, and it lies over the part
`Re ζ ≤ 2` of the circle of radius `2` about `1`. -/
theorem stdTurn_bounds {p : ℝ × ℂ} (hp : p ∈ stdTurn) :
    |p.1| ≤ 1 / 4 ∧ p.2.re ≤ 2 ∧ (p.2.re - 1) ^ 2 + p.2.im ^ 2 = 4 := by
  obtain ⟨t, ⟨ht1, ht2⟩, rfl⟩ := hp
  obtain ⟨a1, a2, a3⟩ := stdTube_coords t 0
  have hc : Real.cos t ≤ 1 / 2 := by
    rw [← Real.cos_pi_div_three]
    rcases le_or_gt t Real.pi with h | h
    · exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) h ht1
    · rw [← Real.cos_two_pi_sub]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · have := abs_le.1 (Real.abs_sin_le_one (3 * t))
    rw [abs_le]
    simp [a1] <;> constructor <;> linarith
  · rw [a2]
    simp
    linarith
  · rw [a2, a3]
    simp
    linear_combination 4 * Real.sin_sq_add_cos_sq t

/-- A point of a strand pair lies in the thickened half band. -/
theorem IsStrandPair.bounds {S : Set (ℝ × ℂ)} (h : IsStrandPair S) {p : ℝ × ℂ} (hp : p ∈ S) :
    |p.1| < 1 ∧ 2 ≤ p.2.re ∧ p.2.re ≤ 13 / 5 ∧ |p.2.im| < 11 / 5 := by
  obtain ⟨f, g, -, -, hf, hg, rfl⟩ := h
  simp only [mem_iUnion, mem_image] at hp
  obtain ⟨b, s, hs, rfl⟩ := hp
  obtain ⟨⟨g1, g2⟩, g3, g4⟩ := hg s hs
  refine ⟨hf b s hs, hs.1, hs.2, ?_⟩
  rw [abs_lt]
  cases b <;> constructor <;> dsimp only <;> linarith

/-- A turn is compact. -/
theorem isCompact_stdTurn : IsCompact stdTurn := by
  refine isCompact_Icc.image ?_
  simp only [stdTube]
  fun_prop

/-- A strand pair is compact. -/
theorem IsStrandPair.isCompact {S : Set (ℝ × ℂ)} (h : IsStrandPair S) : IsCompact S := by
  obtain ⟨f, g, hc, -, -, -, rfl⟩ := h
  refine isCompact_iUnion fun b => isCompact_Icc.image_of_continuousOn
    ((hc b).1.prodMk ?_)
  refine (Complex.equivRealProdCLM.symm.continuous.comp_continuousOn
    (continuousOn_id.prodMk (hc b).2)).congr fun s _ => ?_
  apply Complex.ext <;> simp [Complex.equivRealProdCLM_symm_apply]

/-- The bounds on the points of a turn with its strands. -/
theorem slot_bounds {S : Set (ℝ × ℂ)} (hS : IsStrandPair S) {p : ℝ × ℂ}
    (hp : p ∈ stdTurn ∪ S) :
    |p.1| < 1 ∧ -1 ≤ p.2.re ∧ p.2.re ≤ 13 / 5 ∧ |p.2.im| < 11 / 5 ∧
      (p.2.re < 2 → p ∈ stdTurn) := by
  rcases hp with hp | hp
  · obtain ⟨h1, h2, h3⟩ := stdTurn_bounds hp
    refine ⟨by linarith, ?_, by linarith, ?_, fun _ => hp⟩
    · nlinarith [sq_nonneg p.2.im]
    · rw [abs_lt]
      constructor <;> nlinarith [sq_nonneg (p.2.re - 1)]
  · obtain ⟨h1, h2, h3, h4⟩ := hS.bounds hp
    exact ⟨h1, by linarith, h3, h4, fun h => absurd h (by linarith)⟩

/-- Seen from another slot, the disc of radius `2` about `1` lies in `Re ≤ 3/2`. -/
theorem re_le_of_slotRot_disc {d : Fin 3} (hd : d ≠ 0) {p q : ℝ × ℂ} (h : p = slotRot d q)
    (hp : (p.2.re - 1) ^ 2 + p.2.im ^ 2 ≤ 4) : q.2.re ≤ 3 / 2 := by
  have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  subst h
  simp only [slotRot, slotDir_eq_cases d] at hp
  fin_cases d
  · exact absurd rfl hd
  · simp at hp
    have : (q.2.re + 1 / 2) ^ 2 + (q.2.im + Real.sqrt 3 / 2) ^ 2 ≤ 4 := by
      refine le_of_eq_of_le ?_ hp
      linear_combination -((q.2.re ^ 2 + q.2.im ^ 2 - 1) / 4) * hs
    nlinarith [sq_nonneg (q.2.im + Real.sqrt 3 / 2)]
  · simp at hp
    have : (q.2.re + 1 / 2) ^ 2 + (q.2.im - Real.sqrt 3 / 2) ^ 2 ≤ 4 := by
      refine le_of_eq_of_le ?_ hp
      linear_combination -((q.2.re ^ 2 + q.2.im ^ 2 - 1) / 4) * hs
    nlinarith [sq_nonneg (q.2.im - Real.sqrt 3 / 2)]

/-- A point over the band lies, seen from another slot, on the side of the disc of the chord. -/
theorem slotRot_re_lt_two {d : Fin 3} (hd : d ≠ 0) {q : ℝ × ℂ} (hx : 17 / 10 < q.2.re)
    (hy : |q.2.im| < 11 / 5) : (slotRot d q).2.re < 2 := by
  have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hs0 := Real.sqrt_nonneg 3
  have hs' : Real.sqrt 3 ≤ 7 / 4 := by nlinarith
  obtain ⟨h1, h2⟩ := abs_lt.1 hy
  simp only [slotRot, slotDir_eq_cases d]
  fin_cases d
  · exact absurd rfl hd
  · simp
    nlinarith
  · simp
    nlinarith

/-- Where the cores at two consecutive slots of a node pass over the same point, the first is
above the second. -/
theorem slotRot_core_over (k : Fin 3) {t s : ℝ}
    (h : (slotRot k (stdTube (t, 0))).2 = (slotRot (k + 1) (stdTube (s, 0))).2) :
    (slotRot (k + 1) (stdTube (s, 0))).1 < (slotRot k (stdTube (t, 0))).1 := by
  have hP := (wallLevel_false_eq_zero_iff k _).2 ⟨t, rfl⟩
  have hQ := (wallLevel_false_eq_zero_iff (k + 1) _).2 ⟨s, rfl⟩
  have hre : (wallLevel (k + 1, false) (slotRot k (stdTube (t, 0)))).re = 0 := by
    rw [re_wallLevel_false, h, ← re_wallLevel_false, hQ, Complex.zero_re]
  have hlt := im_wallLevel_lt_of_re_eq_zero (by rw [hP, Complex.zero_re]) hre
  have hQ' := congrArg Complex.im hQ
  rw [hP] at hlt
  simp only [wallLevel_false, coreLevel, slotRot, Complex.zero_im] at hlt hQ' h ⊢
  rw [h] at hlt
  linarith

/-- The turn at slot `0` is on the side `Clasper.turnSide` of the turn at slot `d` wherever they
pass over the same point. -/
theorem turnSide_mul_lt {d : Fin 3} (hd : d ≠ 0) {p q : ℝ × ℂ} (hp : p ∈ stdTurn)
    (hq : q ∈ stdTurn) (h : p.2 = slotDir d * q.2) :
    turnSide d * q.1 < turnSide d * p.1 := by
  obtain ⟨t, -, rfl⟩ := hp
  obtain ⟨u, -, rfl⟩ := hq
  have h0 : ∀ r : ℝ × ℂ, slotRot 0 r = r := fun r => by simp [slotRot, slotDir]
  fin_cases d
  · exact absurd rfl hd
  · have := slotRot_core_over 0 (t := t) (s := u) (by simpa [slotRot, slotDir] using h)
    simpa [turnSide, slotRot, h0] using this
  · have := slotRot_core_over 2 (t := u) (s := t) (by
      rw [show (2 : Fin 3) + 1 = 0 from rfl, h0]
      simpa [slotRot] using h.symm)
    rw [show (2 : Fin 3) + 1 = 0 from rfl] at this
    simpa [turnSide, slotRot, h0] using this

/-! ### The motion -/

/-- The bounds on the moving points. -/
theorem shrinkSlot_bounds {S : Set (ℝ × ℂ)} (hS : IsStrandPair S) {s t : ℝ}
    (hs : |s| ≤ 1) (ht : t ∈ Icc (0 : ℝ) 1) {p : ℝ × ℂ} (hp : p ∈ stdTurn ∪ S) :
    |(shrinkSlot s t p).1| < 1 ∧ -1 ≤ (shrinkSlot s t p).2.re ∧
      (shrinkSlot s t p).2.re ≤ 13 / 5 ∧ |(shrinkSlot s t p).2.im| < 11 / 5 ∧
      ((shrinkSlot s t p).2.re < 2 →
        ((shrinkSlot s t p).2.re - 1) ^ 2 + (shrinkSlot s t p).2.im ^ 2 ≤ 4 ∧
          p ∈ stdTurn) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := slot_bounds hS hp
  set u := min 1 (2 * t)
  set v := max 0 (2 * t - 1)
  have hu : 0 ≤ u ∧ u ≤ 1 := ⟨le_min zero_le_one (by linarith [ht.1]), min_le_left _ _⟩
  have hv : 0 ≤ v ∧ v ≤ 1 := ⟨le_max_left _ _, max_le zero_le_one (by linarith [ht.2])⟩
  have hcur : p.2.re ≤ (1 - v) * p.2.re + v * (13 / 5) := by nlinarith
  obtain ⟨hφ0, hφ1⟩ := bandFade_mem p.2.re
  obtain ⟨hψ0, -⟩ := bandFade_mem ((1 - v) * p.2.re + v * (13 / 5))
  have hψ := bandFade_le hcur
  refine ⟨?_, ?_, ?_, ?_, fun hlt => ?_⟩
  · show |(1 - v) * (p.1 * (1 - u * bandFade p.2.re)) +
      u * (s * (9 / 10)) * bandFade ((1 - v) * p.2.re + v * (13 / 5))| < 1
    set φ := bandFade p.2.re
    set ψ := bandFade ((1 - v) * p.2.re + v * (13 / 5))
    have hA : 0 ≤ 1 - u * φ := by nlinarith
    calc |(1 - v) * (p.1 * (1 - u * φ)) + u * (s * (9 / 10)) * ψ|
        ≤ |(1 - v) * (p.1 * (1 - u * φ))| + |u * (s * (9 / 10)) * ψ| := abs_add_le _ _
      _ = (1 - v) * (|p.1| * (1 - u * φ)) + u * (|s| * (9 / 10)) * ψ := by
          simp [abs_mul, abs_of_nonneg hA, abs_of_nonneg hu.1, abs_of_nonneg hψ0,
            abs_of_nonneg (sub_nonneg.2 hv.2), abs_of_nonneg (show (0 : ℝ) ≤ 9 / 10 by norm_num)]
      _ ≤ 1 * (|p.1| * (1 - u * φ)) + u * (1 * (9 / 10)) * φ := by
          gcongr <;> linarith [hu.1, hv.1]
      _ < 1 := by
          rcases hA.eq_or_lt with hA | hA
          · nlinarith
          · nlinarith [mul_lt_mul_of_pos_right h1 hA, mul_nonneg hu.1 hφ0]
  · show -1 ≤ (1 - v) * p.2.re + v * (13 / 5)
    linarith
  · show (1 - v) * p.2.re + v * (13 / 5) ≤ 13 / 5
    nlinarith
  · show |(1 - v) * p.2.im| < 11 / 5
    rw [abs_mul, abs_of_nonneg (sub_nonneg.2 hv.2)]
    nlinarith [abs_nonneg p.2.im]
  · replace hlt : (1 - v) * p.2.re + v * (13 / 5) < 2 := hlt
    have hturn := h5 (by linarith)
    obtain ⟨-, -, h6⟩ := stdTurn_bounds hturn
    refine ⟨?_, hturn⟩
    show ((1 - v) * p.2.re + v * (13 / 5) - 1) ^ 2 + ((1 - v) * p.2.im) ^ 2 ≤ 4
    nlinarith [sq_nonneg (p.2.re - 13 / 5), sq_nonneg p.2.im, mul_nonneg hv.1 (sub_nonneg.2 hv.2)]

/-- The moving points stay in the domain of the node, rotated to any slot. -/
theorem shrinkSlot_mem {S : Set (ℝ × ℂ)} (hS : IsStrandPair S) {s t : ℝ}
    (hs : |s| ≤ 1) (ht : t ∈ Icc (0 : ℝ) 1) {p : ℝ × ℂ} (hp : p ∈ stdTurn ∪ S) (k : Fin 3) :
    slotRot k (shrinkSlot s t p) ∈ nodeDomain := by
  obtain ⟨h1, h2, h3, h4, -⟩ := shrinkSlot_bounds hS hs ht hp
  rcases le_or_gt (shrinkSlot s t p).2.re 0 with h | h
  · refine Or.inl ⟨h1, ?_⟩
    show ‖slotDir k * (shrinkSlot s t p).2‖ < 3
    rw [norm_mul, show ‖slotDir k‖ = 1 from Complex.norm_exp_ofReal_mul_I _, one_mul]
    refine (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).1 ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith [abs_mul_abs_self (shrinkSlot s t p).2.im, abs_nonneg (shrinkSlot s t p).2.im]
  · exact Or.inr (mem_iUnion.2 ⟨k, mem_image_of_mem _ ⟨h1, h, by linarith, h4⟩⟩)

/-- The moving points do not meet the thickened band of another slot. -/
theorem shrinkSlot_ne_band {S : Set (ℝ × ℂ)} (hS : IsStrandPair S) {s t : ℝ}
    (hs : |s| ≤ 1) (ht : t ∈ Icc (0 : ℝ) 1) {p q : ℝ × ℂ} (hp : p ∈ stdTurn ∪ S) {d : Fin 3}
    (hd : d ≠ 0) (hx : 17 / 10 < q.2.re) (hy : |q.2.im| < 11 / 5) :
    shrinkSlot s t p ≠ slotRot d q := by
  intro h
  obtain ⟨-, -, -, -, h5⟩ := shrinkSlot_bounds hS hs ht hp
  have := re_le_of_slotRot_disc hd h (h5 (h ▸ slotRot_re_lt_two hd hx hy)).1
  linarith

/-- At time `0`: a turn with its strands does not meet the thickened band of another slot. -/
theorem slot_ne_band {S : Set (ℝ × ℂ)} (hS : IsStrandPair S) {p q : ℝ × ℂ}
    (hp : p ∈ stdTurn ∪ S) {d : Fin 3} (hd : d ≠ 0) (hx : 17 / 10 < q.2.re)
    (hy : |q.2.im| < 11 / 5) : p ≠ slotRot d q := by
  simpa [shrinkSlot_zero] using
    shrinkSlot_ne_band hS (s := 0) (t := 0) (by simp) (by simp) hp hd hx hy

/-- The points lifted to the side of the turn with respect to the slot `d` and shrunk do not meet
the turn and the strands at that slot. -/
theorem shrinkSlot_ne {S S' : Set (ℝ × ℂ)} (hS : IsStrandPair S)
    (hS' : IsStrandPair S') {d : Fin 3} (hd : d ≠ 0) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {p q : ℝ × ℂ} (hp : p ∈ stdTurn ∪ S) (hq : q ∈ stdTurn ∪ S') :
    shrinkSlot (turnSide d) t p ≠ slotRot d q := by
  have habs : |turnSide d| = 1 := by
    unfold turnSide
    split_ifs <;> norm_num
  rcases hq with hq | hq
  swap
  · obtain ⟨-, h2, -, h4⟩ := hS'.bounds hq
    exact shrinkSlot_ne_band hS habs.le ht hp hd (by linarith) h4
  intro h
  obtain ⟨q1, q2, q3⟩ := stdTurn_bounds hq
  obtain ⟨-, -, -, -, h5⟩ := shrinkSlot_bounds hS habs.le ht hp
  -- seen from slot `0`, the other turn stays on the side of the disc of the chord
  have hqre : (slotRot d q).2.re < 2 := by
    have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    simp only [slotRot, slotDir_eq_cases d]
    fin_cases d
    · exact absurd rfl hd
    · simp
      nlinarith [sq_nonneg (Real.sqrt 3 * (q.2.re - 1) - q.2.im),
        sq_nonneg (q.2.im + Real.sqrt 3), sq_nonneg (q.2.re - 1 - 1)]
    · simp
      nlinarith [sq_nonneg (Real.sqrt 3 * (q.2.re - 1) + q.2.im),
        sq_nonneg (q.2.im - Real.sqrt 3), sq_nonneg (q.2.re - 1 - 1)]
  obtain ⟨-, hturn⟩ := h5 (h ▸ hqre)
  have hre := congrArg (fun r : ℝ × ℂ => r.2.re) h
  have hcur : (1 - max 0 (2 * t - 1)) * p.2.re + max 0 (2 * t - 1) * (13 / 5) < 2 :=
    lt_of_eq_of_lt hre hqre
  have hh := congrArg Prod.fst h
  simp only [shrinkSlot, slotRot] at hh
  rw [bandFade_of_le (stdTurn_bounds hturn).2.1, bandFade_of_le hcur.le] at hh
  rcases le_or_gt t (1 / 2) with ht2 | ht2
  · have hv : max 0 (2 * t - 1) = 0 := max_eq_left (by linarith)
    have hside := turnSide_mul_lt hd hturn hq (by
      have := congrArg Prod.snd h
      simp only [shrinkSlot, hv, slotRot, sub_zero, one_mul, zero_mul, add_zero] at this
      exact this)
    rw [hv, min_eq_right (by linarith)] at hh
    have := mul_le_mul_of_nonneg_left q1 (abs_nonneg (turnSide d))
    rw [← abs_mul, habs] at this
    have hb := (abs_le.1 this).2
    have hsq : turnSide d * turnSide d = 1 := by rw [← abs_mul_abs_self, habs, one_mul]
    have hh' : (1 - 2 * t) * (turnSide d * p.1) + 2 * t * (9 / 10) = turnSide d * q.1 := by
      linear_combination turnSide d * hh - (2 * t * (9 / 10)) * hsq
    rcases ht.1.eq_or_lt with rfl | ht0
    · linarith
    · nlinarith [mul_le_mul_of_nonneg_left hside.le (show (0 : ℝ) ≤ 1 - 2 * t by linarith)]
  · rw [min_eq_left (by linarith)] at hh
    have : |q.1| = 9 / 10 := by
      rw [← hh]
      simp [abs_mul, habs]
      norm_num
    linarith

/-- Turns with strands at two different slots are disjoint. -/
theorem slot_ne {S S' : Set (ℝ × ℂ)} (hS : IsStrandPair S) (hS' : IsStrandPair S')
    {d : Fin 3} (hd : d ≠ 0) {p q : ℝ × ℂ} (hp : p ∈ stdTurn ∪ S) (hq : q ∈ stdTurn ∪ S') :
    p ≠ slotRot d q := by
  simpa [shrinkSlot_zero] using shrinkSlot_ne hS hS' hd (t := 0) (by simp) hp hq

/-! ### Vertices of either hand -/

/-- The reflection `(h, ζ) ↦ (-h, ζ)` of the standard model in the plane of the disc if `b` is
true, the identity otherwise. -/
def mirrorHeight (b : Bool) (p : ℝ × ℂ) : ℝ × ℂ := (if b then -p.1 else p.1, p.2)

/-- The turn at slot `0`, or for `b = true` its mirror image in the plane of the disc, which
passes under where that one passes over. -/
def vertexTurn (b : Bool) : Set (ℝ × ℂ) :=
  mirrorHeight b '' stdTurn

/-- The reflection by the sign `false` leaves the turn as it is. -/
theorem vertexTurn_false : vertexTurn false = stdTurn :=
  image_id _

/-- The sign by which the reflection `mirrorHeight b` multiplies heights. -/
def heightSign (b : Bool) : ℝ :=
  if b then -1 else 1

/-- The sign of a reflection has absolute value `1`. -/
theorem abs_heightSign_mul (b : Bool) (s : ℝ) : |heightSign b * s| = |s| := by
  cases b <;> simp [heightSign]

/-- Reflecting twice in the plane of the disc gives the point back. -/
theorem mirrorHeight_mirrorHeight (b : Bool) (p : ℝ × ℂ) :
    mirrorHeight b (mirrorHeight b p) = p := by
  cases b <;> simp [mirrorHeight]

/-- The reflection in the plane of the disc keeps the absolute value of the height and the point
of the plane. -/
theorem abs_mirrorHeight_fst (b : Bool) (p : ℝ × ℂ) :
    |(mirrorHeight b p).1| = |p.1| ∧ (mirrorHeight b p).2 = p.2 := by
  cases b <;> simp [mirrorHeight]

/-- The reflection in the plane of the disc commutes with the rotations to the slots. -/
theorem mirrorHeight_slotRot (b : Bool) (k : Fin 3) (p : ℝ × ℂ) :
    mirrorHeight b (slotRot k p) = slotRot k (mirrorHeight b p) :=
  rfl

/-- The reflection in the plane of the disc is continuous. -/
theorem continuous_mirrorHeight (b : Bool) : Continuous (mirrorHeight b) := by
  refine Continuous.prodMk ?_ continuous_snd
  cases b
  · exact continuous_fst
  · exact continuous_fst.neg

/-- The turn of a vertex of either hand is compact. -/
theorem isCompact_vertexTurn (b : Bool) : IsCompact (vertexTurn b) :=
  isCompact_stdTurn.image (continuous_mirrorHeight b)

/-- A strand pair reflected in the plane of the disc is a strand pair. -/
theorem IsStrandPair.mirror {S : Set (ℝ × ℂ)} (h : IsStrandPair S) (b : Bool) :
    IsStrandPair (mirrorHeight b '' S) := by
  cases b
  · rwa [show mirrorHeight false = id from funext fun p => rfl, image_id]
  obtain ⟨f, g, hc, h2, hf, hg, rfl⟩ := h
  refine ⟨fun b s => -f b s, g, fun b => ⟨(hc b).1.neg, (hc b).2⟩,
    fun b => ⟨by simp [(h2 b).1], (h2 b).2⟩, fun b s hs => by simpa using hf b s hs, hg, ?_⟩
  rw [image_iUnion]
  exact iUnion_congr fun b => by rw [image_image]; rfl

/-- The reflection in the plane of the disc maps the domain of a node into itself. -/
theorem mirrorHeight_mem_nodeDomain (b : Bool) {p : ℝ × ℂ} (hp : p ∈ nodeDomain) :
    mirrorHeight b p ∈ nodeDomain := by
  rcases hp with ⟨h1, h2⟩ | hp
  · exact Or.inl ⟨(abs_mirrorHeight_fst b p).1.trans_lt h1, h2⟩
  · obtain ⟨k, q, ⟨q1, q2, q3, q4⟩, rfl⟩ := mem_iUnion.1 hp
    exact Or.inr (mem_iUnion.2 ⟨k, mirrorHeight b q,
      ⟨(abs_mirrorHeight_fst b q).1.trans_lt q1, q2, q3, q4⟩,
      (mirrorHeight_slotRot b k q).symm⟩)

/-- The motion commutes with the reflection in the plane of the disc, the side being changed. -/
theorem mirrorHeight_shrinkSlot (b : Bool) (s t : ℝ) (p : ℝ × ℂ) :
    mirrorHeight b (shrinkSlot s t p) = shrinkSlot (heightSign b * s) t (mirrorHeight b p) := by
  cases b
  · simp [mirrorHeight, heightSign]
  · refine Prod.ext ?_ rfl
    simp only [mirrorHeight, heightSign, shrinkSlot, if_true]
    ring

/-- The reflection carries a turn with strands at a vertex of either hand to a turn with strands
of the figure. -/
theorem mirrorHeight_mem_slot (b : Bool) {S : Set (ℝ × ℂ)} {p : ℝ × ℂ}
    (hp : p ∈ vertexTurn b ∪ S) : mirrorHeight b p ∈ stdTurn ∪ mirrorHeight b '' S := by
  rcases hp with ⟨q, hq, rfl⟩ | hp
  · rw [mirrorHeight_mirrorHeight]
    exact Or.inl hq
  · exact Or.inr (mem_image_of_mem _ hp)

/-- At a vertex of either hand the moving points stay in the domain of the node. -/
theorem vertexSlot_mem {S : Set (ℝ × ℂ)} (hS : IsStrandPair S) (b : Bool) {s t : ℝ}
    (hs : |s| ≤ 1) (ht : t ∈ Icc (0 : ℝ) 1) {p : ℝ × ℂ} (hp : p ∈ vertexTurn b ∪ S)
    (k : Fin 3) : slotRot k (shrinkSlot s t p) ∈ nodeDomain := by
  have h := mirrorHeight_mem_nodeDomain b (shrinkSlot_mem (hS.mirror b)
    (s := heightSign b * s) (by rwa [abs_heightSign_mul]) ht (mirrorHeight_mem_slot b hp) k)
  rwa [← mirrorHeight_shrinkSlot, mirrorHeight_slotRot, mirrorHeight_mirrorHeight] at h

/-- The bounds on the moving points at a vertex of either hand. -/
theorem vertexSlot_bounds {S : Set (ℝ × ℂ)} (hS : IsStrandPair S) (b : Bool) {s t : ℝ}
    (hs : |s| ≤ 1) (ht : t ∈ Icc (0 : ℝ) 1) {p : ℝ × ℂ} (hp : p ∈ vertexTurn b ∪ S) :
    |(shrinkSlot s t p).1| < 1 ∧ (shrinkSlot s t p).2.re ≤ 13 / 5 ∧
      |(shrinkSlot s t p).2.im| < 11 / 5 := by
  obtain ⟨h1, -, h3, h4, -⟩ := shrinkSlot_bounds (hS.mirror b) (s := heightSign b * s)
    (by rwa [abs_heightSign_mul]) ht (mirrorHeight_mem_slot b hp)
  rw [← mirrorHeight_shrinkSlot] at h1 h3 h4
  exact ⟨(abs_mirrorHeight_fst b _).1 ▸ h1, h3, h4⟩

/-- At a vertex of either hand the moving points do not meet the thickened band of another
slot. -/
theorem vertexSlot_ne_band {S : Set (ℝ × ℂ)} (hS : IsStrandPair S) (b : Bool) {s t : ℝ}
    (hs : |s| ≤ 1) (ht : t ∈ Icc (0 : ℝ) 1) {p q : ℝ × ℂ} (hp : p ∈ vertexTurn b ∪ S)
    {d : Fin 3} (hd : d ≠ 0) (hx : 17 / 10 < q.2.re) (hy : |q.2.im| < 11 / 5) :
    shrinkSlot s t p ≠ slotRot d q := by
  intro h
  have h' := congrArg (mirrorHeight b) h
  rw [mirrorHeight_shrinkSlot, mirrorHeight_slotRot] at h'
  exact shrinkSlot_ne_band (hS.mirror b) (by rwa [abs_heightSign_mul]) ht
    (mirrorHeight_mem_slot b hp) (q := mirrorHeight b q) hd hx hy h'

/-- At a vertex of either hand the points lifted to their side of another slot and shrunk do not
meet the turn and the strands at that slot. -/
theorem vertexSlot_ne {S S' : Set (ℝ × ℂ)} (hS : IsStrandPair S) (hS' : IsStrandPair S')
    (b : Bool) {d : Fin 3} (hd : d ≠ 0) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {p q : ℝ × ℂ}
    (hp : p ∈ vertexTurn b ∪ S) (hq : q ∈ vertexTurn b ∪ S') :
    shrinkSlot (heightSign b * turnSide d) t p ≠ slotRot d q := by
  intro h
  have h' := congrArg (mirrorHeight b) h
  rw [mirrorHeight_shrinkSlot, mirrorHeight_slotRot] at h'
  refine shrinkSlot_ne (hS.mirror b) (hS'.mirror b) hd ht (mirrorHeight_mem_slot b hp)
    (mirrorHeight_mem_slot b hq) ?_
  cases b <;> simpa [heightSign] using h'

/-- At a vertex of either hand a turn with its strands does not meet the thickened band of another
slot. -/
theorem vertexSlot_ne_band_zero {S : Set (ℝ × ℂ)} (hS : IsStrandPair S) (b : Bool)
    {p q : ℝ × ℂ} (hp : p ∈ vertexTurn b ∪ S) {d : Fin 3} (hd : d ≠ 0)
    (hx : 17 / 10 < q.2.re) (hy : |q.2.im| < 11 / 5) : p ≠ slotRot d q := by
  simpa [shrinkSlot_zero] using
    vertexSlot_ne_band hS b (s := 0) (t := 0) (by simp) (by simp) hp hd hx hy

/-- At a vertex of either hand turns with strands at two different slots are disjoint. -/
theorem vertexSlot_ne_zero {S S' : Set (ℝ × ℂ)} (hS : IsStrandPair S) (hS' : IsStrandPair S')
    (b : Bool) {d : Fin 3} (hd : d ≠ 0) {p q : ℝ × ℂ} (hp : p ∈ vertexTurn b ∪ S)
    (hq : q ∈ vertexTurn b ∪ S') : p ≠ slotRot d q := by
  simpa [shrinkSlot_zero] using vertexSlot_ne hS hS' b hd (t := 0) (by simp) hp hq

end Clasper

end

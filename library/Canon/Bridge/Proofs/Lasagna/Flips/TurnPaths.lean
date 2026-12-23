/-
The paths from the places of a cable to those after turning a copy.
-/
import Canon.Lasagna.SphereProduct.Proofs.Shapes.BornPictures
import Canon.Lasagna.SphereProduct.Proofs.Shapes.LayerDiagrams
import Canon.Lemmas.Lasagna.CabledHomology.Periodicity.FlipStrand
import Canon.Lemmas.Lasagna.CableBraid.Reduction.BraidMaps
import Canon.Lemmas.Lasagna.CableBraid.Reduction.BraidStack
import Canon.Lemmas.Lasagna.CableBraid.Reduction.ComponentLoops

/-!
# The paths of a turn

Turning the first copy of a component keeps the order of the places on the axis, so the straight
paths from the places before turning to those after make a motion, for all directions.  A further
pair moves along with them, and the straight family between the two arcs of its annulus makes a
born motion with them.

## Main definitions and results

* `Lasagna.Strand.turnPath`: the straight path of a strand.
* `Lasagna.Strand.turnArc`: the straight family between the two arcs.
* `Lasagna.Strand.isMotion_turnPath`, `Lasagna.Strand.isBornMotion_turnPath`.
-/

open scoped ContDiff
open Set

noncomputable section

namespace Lasagna

variable {m : ℕ} {i j : Fin m} {k : (Fin m → ℕ) × (Fin m → ℕ)}

namespace Strand

/-- The place on the axis of a code. -/
def codePlace (c : Fin m × Bool × ℕ) : ℝ :=
  bif c.2.1 then copyRadius c.2.2 else -copyRadius c.2.2

theorem point_re_eq (a : Strand k) : a.point.re = codePlace a.code := by
  obtain ⟨l, x | x⟩ := a <;> simp [point, code, codePlace]

/-- Turning keeps the order of the places on a component. -/
theorem codePlace_flipCode_lt (i : Fin m) {c c' : Fin m × Bool × ℕ} (hc : c.1 = c'.1)
    (h : codePlace c < codePlace c') : codePlace (flipCode i c) < codePlace (flipCode i c') := by
  obtain ⟨l, b, x⟩ := c
  obtain ⟨_, b', x'⟩ := c'
  obtain rfl : l = _ := hc
  by_cases hl : l = i
  · have hpos := fun n => copyRadius_pos n
    have hmono : StrictMono copyRadius := fun _ _ e => copyRadius_lt e
    subst hl
    cases b <;> cases b' <;> simp only [codePlace, cond_true, cond_false] at h
    · have hx : x' < x := hmono.lt_iff_lt.1 (neg_lt_neg_iff.1 h)
      simp only [flipCode, if_true, cond_false, codePlace, neg_lt_neg_iff]
      exact hmono (Nat.succ_lt_succ hx)
    · rcases x' with _ | x'
      · simp only [flipCode, if_true, cond_true, cond_false, codePlace, neg_lt_neg_iff]
        exact hmono (Nat.succ_pos x)
      · simp only [flipCode, if_true, cond_true, cond_false, codePlace,
          Nat.succ_ne_zero, if_false]
        linarith [hpos (x + 1), hpos (x' + 1 - 1)]
    · linarith [hpos x, hpos x']
    · have hx : x < x' := hmono.lt_iff_lt.1 h
      rcases x' with _ | x'
      · exact absurd hx (Nat.not_lt_zero _)
      rcases x with _ | x
      · simp only [flipCode, if_true, cond_true, cond_false, codePlace,
          Nat.succ_ne_zero, if_false]
        linarith [hpos 0, hpos (x' + 1 - 1)]
      · simp only [flipCode, if_true, cond_true, codePlace, Nat.succ_ne_zero, if_false,
          Nat.add_sub_cancel]
        exact hmono (Nat.lt_of_succ_lt_succ hx)
  · simpa [flipCode, hl] using h

theorem flip_fst (h : 1 ≤ k.1 i) (a : Strand k) : (flip h a).1 = a.1 := by
  refine (congrArg Prod.fst (code_flip h a) : _).trans ?_
  show (flipCode i a.code).1 = a.code.1
  generalize a.code = c
  obtain ⟨l, b, x⟩ := c
  cases b <;> simp only [flipCode, cond_true, cond_false] <;> split_ifs <;> rfl

/-- Only the first copy turns. -/
theorem direction_flip_of_ne (h : 1 ≤ k.1 i) {a : Strand k} (ha : a ≠ first h) :
    (flip h a).direction = a.direction := by
  have hd : ∀ {l} (b : Strand (m := m) l), b.direction = bif b.code.2.1 then 1 else -1 :=
    fun b => by
    obtain ⟨_, x | x⟩ := b <;> rfl
  have hne : a.code ≠ (i, true, 0) := fun e => ha (code_injective (e.trans (by
    simp [code, first])))
  rw [hd, hd, code_flip]
  revert hne
  generalize a.code = c
  obtain ⟨l, b, x⟩ := c
  intro hne
  by_cases hl : l = i
  · subst hl
    cases b
    · simp [flipCode]
    · rcases x with _ | x
      · exact absurd rfl hne
      · simp [flipCode]
  · simp [flipCode, hl]

/-- A permutation that keeps the first copy keeps the directions after turning. -/
theorem direction_flip_onStrands (h : 1 ≤ k.1 i) {σ : CablePerm k}
    (hσ : σ.onStrands (first h) = first h) (a : Strand k) :
    (flip h (σ.onStrands a)).direction = (flip h a).direction := by
  rcases eq_or_ne a (first h) with rfl | ha
  · rw [hσ]
  · have hσa : σ.onStrands a ≠ first h := fun e => ha (σ.onStrands.injective (e.trans hσ.symm))
    rw [direction_flip_of_ne h hσa, direction_flip_of_ne h ha, CablePerm.direction_onStrands]

theorem flip_dir_sq (h : 1 ≤ k.1 i) (a : Strand k) :
    (flip h a).direction * (flip h a).direction = 1 := by
  rcases (flip h a).direction_eq with e | e <;> rw [e] <;> norm_num

/-- The straight path of a strand to the place after turning. -/
def turnPath (h : 1 ≤ k.1 i) (a : Strand k) (s : ℝ) : ℂ :=
  (1 - s) • a.point + s • (flip h a).point

theorem turnPath_zero (h : 1 ≤ k.1 i) (a : Strand k) : turnPath h a 0 = a.point := by
  simp [turnPath]

theorem turnPath_one (h : 1 ≤ k.1 i) (a : Strand k) : turnPath h a 1 = (flip h a).point := by
  simp [turnPath]

theorem turnPath_im (h : 1 ≤ k.1 i) (a : Strand k) (s : ℝ) : (turnPath h a s).im = 0 := by
  simp [turnPath, Shape.point_im]

theorem norm_turnPath_lt (h : 1 ≤ k.1 i) (a : Strand k) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖turnPath h a s‖ < 1 := by
  refine mem_ball_zero_iff.1 (convex_ball (0 : ℂ) 1 (mem_ball_zero_iff.2 (norm_point_lt_one a))
    (mem_ball_zero_iff.2 (norm_point_lt_one (flip h a))) (by linarith [hs.2]) hs.1 (by ring))

/-- **The straight paths of a turn make a motion**, for all directions. -/
theorem isMotion_turnPath (h : 1 ≤ k.1 i) {dir : Strand k → ℝ} (hd : ∀ a, dir a * dir a = 1) :
    Shape.IsMotion (fun a : Strand k => a.1) dir (turnPath h) := by
  refine ⟨fun a => ((contDiff_const.sub contDiff_id).smul contDiff_const).add
    (contDiff_id.smul contDiff_const), hd, fun a b s hs hc e => ?_⟩
  by_contra hab
  have hne : codePlace a.code ≠ codePlace b.code := fun e' => hab (point_injective hc (by
    apply Complex.ext
    · rw [point_re_eq, point_re_eq, e']
    · rw [Shape.point_im, Shape.point_im]))
  have key : ∀ a b : Strand k, a.1 = b.1 → codePlace a.code < codePlace b.code →
      (turnPath h a s).re < (turnPath h b s).re := fun a b hc hlt => by
    have hlt' := codePlace_flipCode_lt i (c := a.code) (c' := b.code) hc hlt
    rw [← code_flip h, ← code_flip h, ← point_re_eq, ← point_re_eq] at hlt'
    rw [← point_re_eq, ← point_re_eq] at hlt
    simp only [turnPath, Complex.add_re, Complex.smul_re, smul_eq_mul]
    rcases eq_or_lt_of_le hs.1 with rfl | h0
    · linarith
    · nlinarith [mul_pos h0 (sub_pos.2 hlt'),
        mul_nonneg (sub_nonneg.2 hs.2) (sub_pos.2 hlt).le]
  rcases hne.lt_or_gt with hlt | hlt
  · exact (key a b hc hlt).ne (congrArg Complex.re e)
  · exact (key b a hc.symm hlt).ne (congrArg Complex.re e).symm

variable (j) in
/-- Turning, then a further pair, on the old strands. -/
theorem flip_old_spec (h : 1 ≤ k.1 i) (a : Strand k) :
    (flip (le_addPair_fst (j := j) h) (old j a)).point = (flip h a).point ∧
      (flip (le_addPair_fst (j := j) h) (old j a)).direction = (flip h a).direction := by
  constructor
  · refine (congrArg (fun q : Σ l, Strand (m := m) l => q.2.point) (flip_old h j a)).trans ?_
    exact point_old _
  · refine (congrArg (fun q : Σ l, Strand (m := m) l => q.2.direction) (flip_old h j a)).trans ?_
    exact direction_old _

variable (j) in
/-- Turning, then a further pair, on the new strands. -/
theorem flip_born_spec (h : 1 ≤ k.1 i) (b : Bool) :
    (flip (le_addPair_fst (j := j) h) (born k j b)).point =
        bornArc (flipIndex i k) j (if b then 0 else 1) ∧
      (flip (le_addPair_fst (j := j) h) (born k j b)).direction = if b then 1 else -1 := by
  constructor
  · refine (congrArg (fun q : Σ l, Strand (m := m) l => q.2.point) (flip_born h j b)).trans ?_
    exact point_born b
  · refine (congrArg (fun q : Σ l, Strand (m := m) l => q.2.direction) (flip_born h j b)).trans ?_
    exact direction_born b

/-- The straight family between the arcs before and after turning. -/
def turnArc (i j : Fin m) (k : (Fin m → ℕ) × (Fin m → ℕ)) (s t : ℝ) : ℂ :=
  (1 - s) • bornArc k j t + s • bornArc (flipIndex i k) j t

theorem turnArc_zero : turnArc i j k 0 = bornArc k j := funext fun t => by simp [turnArc]

theorem turnArc_one : turnArc i j k 1 = bornArc (flipIndex i k) j :=
  funext fun t => by simp [turnArc]

/-- The places of a further pair move along the straight paths. -/
theorem pairPath_turnPath (h : 1 ≤ k.1 i) (q : Strand k ⊕ Bool) (s : ℝ) :
    Shape.pairPath (turnPath h) (turnArc i j k) q s =
      turnPath (le_addPair_fst (j := j) h) (Sum.elim (old j) (born k j) q) s := by
  rcases q with a | b
  · simp only [Shape.pairPath, Sum.elim_inl, turnPath, point_old, (flip_old_spec j h a).1]
  · simp only [Shape.pairPath, Sum.elim_inr, turnPath, turnArc, point_born,
      (flip_born_spec j h b).1]

theorem norm_bornArc_lt (k : (Fin m → ℕ) × (Fin m → ℕ)) (j : Fin m) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : ‖bornArc k j t‖ < 1 := by
  rw [bornArc, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (arcRadius_pos k j ht).le]
  have hlt : ∀ n, copyRadius n < 1 := fun n => by
    rw [copyRadius, div_lt_one (by positivity)]
    linarith
  exact convex_Iio (1 : ℝ) (hlt (k.1 j)) (hlt (k.2 j)) (by linarith [ht.2]) ht.1 (by ring)

theorem norm_turnArc_lt (i : Fin m) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖turnArc i j k s t‖ < 1 :=
  mem_ball_zero_iff.1 (convex_ball (0 : ℂ) 1 (mem_ball_zero_iff.2 (norm_bornArc_lt k j ht))
    (mem_ball_zero_iff.2 (norm_bornArc_lt _ j ht)) (by linarith [hs.2]) hs.1 (by ring))

/-- The velocity in the middle of the straight family has a negative real part. -/
theorem deriv_turnArc_half_re (i : Fin m) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (deriv (turnArc i j k s) (1 / 2)).re < 0 := by
  have hd : ∀ l, HasDerivAt (bornArc l j) (deriv (bornArc l j) (1 / 2)) (1 / 2) := fun l =>
    ((contDiff_bornArc l j).differentiable (by simp) _).hasDerivAt
  have e : HasDerivAt (turnArc i j k s) _ (1 / 2) :=
    ((hd k).const_smul (1 - s)).add ((hd (flipIndex i k)).const_smul s)
  rw [e.deriv]
  simp only [Complex.add_re, Complex.smul_re, smul_eq_mul]
  rcases eq_or_lt_of_le hs.1 with rfl | h0
  · simpa using deriv_bornArc_half_re k j
  · nlinarith [mul_pos h0 (neg_pos.2 (deriv_bornArc_half_re (flipIndex i k) j)),
      mul_nonneg (sub_nonneg.2 hs.2) (neg_pos.2 (deriv_bornArc_half_re k j)).le]

/-- **The straight paths and the straight family make a born motion.** -/
theorem isBornMotion_turnPath (h : 1 ≤ k.1 i) {dir : Strand k → ℝ}
    (hd : ∀ a, dir a * dir a = 1) :
    Shape.IsBornMotion (fun a : Strand k => a.1) dir (turnPath h) j (turnArc i j k) 0 := by
  refine ⟨isMotion_turnPath h hd, ?_, fun a ha s hs t ht e => ?_, fun s hs t ht e => ?_,
    fun s hs e => ?_⟩
  · exact ((contDiff_const.sub contDiff_fst).smul ((contDiff_bornArc k j).comp contDiff_snd)).add
      (contDiff_fst.smul ((contDiff_bornArc (flipIndex i k) j).comp contDiff_snd))
  · have ends : t = 0 ∨ t = 1 := by
      rcases eq_or_lt_of_le ht.1 with rfl | h0
      · exact .inl rfl
      rcases eq_or_lt_of_le ht.2 with rfl | h1
      · exact .inr rfl
      have him : ∀ l : (Fin m → ℕ) × (Fin m → ℕ), 0 < (bornArc l j t).im := fun l => by
        rw [show (bornArc l j t).im = ((1 - t) * copyRadius (l.1 j) + t * copyRadius (l.2 j)) *
          Real.sin (Real.pi * t) by simp [bornArc, Complex.exp_im]]
        exact mul_pos (arcRadius_pos l j ht) (Real.sin_pos_of_pos_of_lt_pi
          (mul_pos Real.pi_pos h0) (mul_lt_of_lt_one_right Real.pi_pos h1))
      have := congrArg Complex.im e
      rw [turnPath_im] at this
      simp only [turnArc, Complex.add_im, Complex.smul_im, smul_eq_mul] at this
      rcases eq_or_lt_of_le hs.1 with rfl | hs0
      · linarith [him k]
      · nlinarith [mul_pos hs0 (him (flipIndex i k)), mul_nonneg (sub_nonneg.2 hs.2) (him k).le]
    have hb : ∀ b : Bool, turnArc i j k s (if b then 0 else 1) =
        turnPath (le_addPair_fst (j := j) h) (born k j b) s := fun b =>
      pairPath_turnPath h (.inr b) s
    have hne : ∀ b : Bool, turnArc i j k s (if b then 0 else 1) ≠ turnPath h a s := fun b e' => by
      refine old_ne_born (i := j) a b ?_
      refine ((isMotion_turnPath (le_addPair_fst (j := j) h) (dir := direction)
        fun c => ?_).injective _ _ s hs ?_ ?_).symm
      · rcases c.direction_eq with e | e <;> rw [e] <;> norm_num
      · rw [fst_born, fst_old, ha]
      · rw [← hb, e']
        exact (pairPath_turnPath h (.inl a) s)
    rcases ends with rfl | rfl
    exacts [hne true e, hne false e]
  · have hre : ∀ l : (Fin m → ℕ) × (Fin m → ℕ),
        0 < (bornArc l j t).re ∧ (bornArc l j (1 - t)).re < 0 := fun l =>
      ⟨(bornArc_re l j ⟨ht.1, by linarith [ht.2]⟩).1 ht.2,
        (bornArc_re l j ⟨by linarith [ht.2], by linarith [ht.1]⟩).2 (by linarith [ht.2])⟩
    have := congrArg Complex.re e
    simp only [turnArc, Complex.add_re, Complex.smul_re, smul_eq_mul] at this
    rcases eq_or_lt_of_le hs.1 with rfl | hs0
    · linarith [hre k]
    · nlinarith [mul_pos hs0 (sub_pos.2 ((hre (flipIndex i k)).2.trans (hre (flipIndex i k)).1)),
        mul_nonneg (sub_nonneg.2 hs.2) (sub_pos.2 ((hre k).2.trans (hre k).1)).le]
  · exact (deriv_turnArc_half_re (j := j) (k := k) i hs).ne (by rw [e]; simp)

end Strand

end Lasagna

end

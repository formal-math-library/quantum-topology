/-
The planar squeeze of the standard model of a star chart.
-/
import Canon.Lemmas.Clasper.AtlasSqueeze.Profile
import Canon.Lemmas.Clasper.ClaspSupport
import Canon.Lemmas.Clasper.SurgeryTube
import Canon.Lemmas.Clasper.EdgeTree
import Canon.Lemmas.Clasper.HopfClasp.Calculus

/-!
# Squeezing a chart domain onto its planar pieces

`Clasper.squeezePlane η inner band` is a map of `ℝ × ℂ` which keeps the height, is the identity
on the standard disc (for `inner`, the standard annulus) and on the bands at the slots marked by
`band`, is injective and smooth with positive Jacobian on the chart domain, commutes with the
symmetries of a band where charts overlap, and carries the domain to within `4 η` of these pieces
and of the pieces of the constituents at the other ends of the bands.

At each slot it caps the distance from the axis of the band by the side bound and, at a slot
without band, the abscissa by the chord; away from the slots it caps the distance from the
centre.
-/

open Set
open scoped ContDiff Topology

noncomputable section

namespace Clasper

/-! ### The slots -/

/-- The plane coordinate in the frame of a slot has the same distance from the centre. -/
theorem norm_slotRotInv_snd (k : Fin 3) (p : ℝ × ℂ) : ‖(slotRotInv k p).2‖ = ‖p.2‖ := by
  show ‖(starRingEnd ℂ) (slotDir k) * p.2‖ = ‖p.2‖
  rw [norm_mul, RCLike.norm_conj, norm_slotDir, one_mul]

/-- The abscissa in the frame of another slot. -/
theorem re_slotRotInv_le {j k : Fin 3} (h : j ≠ k) (p : ℝ × ℂ) :
    (slotRotInv j p).2.re ≤
      -(slotRotInv k p).2.re / 2 + Real.sqrt 3 / 2 * |(slotRotInv k p).2.im| := by
  have h2 : slotDir j * (slotRotInv j p).2 = slotDir k * (slotRotInv k p).2 :=
    (congrArg Prod.snd (slotRot_slotRotInv j p)).trans
      (congrArg Prod.snd (slotRot_slotRotInv k p)).symm
  have hs := Real.sqrt_nonneg 3
  have h5 := le_abs_self (slotRotInv k p).2.im
  have h6 := neg_abs_le (slotRotInv k p).2.im
  rcases slotDir_eq_mul_of_ne h with hd | hd
  · rw [hd, mul_assoc] at h2
    rw [mul_left_cancel₀ (Complex.exp_ne_zero _) h2, Complex.mul_re]
    nlinarith
  · rw [hd, mul_assoc] at h2
    rw [mul_left_cancel₀ (Complex.exp_ne_zero _) h2, Complex.mul_re]
    nlinarith

/-- A point of the open disc of radius `3` with `x > 3/2` at one slot has `√3 |y| < 9/2`. -/
theorem sqrt_three_mul_lt {z : ℂ} (hz : ‖z‖ < 3) (hx : 3 / 2 ≤ z.re) :
    Real.sqrt 3 * |z.im| < 9 / 2 := by
  have h1 : z.re ^ 2 + z.im ^ 2 < 9 := by
    have h2 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    nlinarith [norm_nonneg z]
  nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3,
    abs_nonneg z.im, sq_abs z.im]

/-- A point in the domain of a node, with abscissa beyond `3/2` at a slot, lies over the open disc
of radius `3` or in the box of that slot. -/
theorem mem_disc_or_strip_of_lt_re {p : ℝ × ℂ} (hp : p ∈ nodeDomain) {k : Fin 3}
    (hx : 3 / 2 < (slotRotInv k p).2.re) : ‖p.2‖ < 3 ∨ slotRotInv k p ∈ stdStrip := by
  rcases hp with h | h
  · exact Or.inl h.2
  · obtain ⟨i, hi⟩ := mem_iUnion.1 h
    rw [mem_slotRot_image] at hi
    rcases eq_or_ne k i with rfl | hne
    · exact Or.inr hi
    · left
      obtain ⟨-, h0, -, him⟩ := hi
      have h1 := re_slotRotInv_le hne p
      have h3 : Real.sqrt 3 ≤ 7 / 4 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have hre : (slotRotInv i p).2.re < 9 / 10 := by nlinarith [abs_nonneg (slotRotInv i p).2.im]
      have h2 : ‖(slotRotInv i p).2‖ ^ 2 < 9 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        nlinarith [abs_nonneg (slotRotInv i p).2.im, sq_abs (slotRotInv i p).2.im]
      rw [norm_slotRotInv_snd] at h2
      nlinarith [norm_nonneg p.2]

/-- The zones beyond the abscissa `3/2` of two slots are disjoint in the domain of a node. -/
theorem re_slotRotInv_le_of_ne {p : ℝ × ℂ} (hp : p ∈ nodeDomain) {j k : Fin 3} (hne : j ≠ k)
    (hx : 3 / 2 < (slotRotInv k p).2.re) : (slotRotInv j p).2.re ≤ 3 / 2 := by
  have h1 := re_slotRotInv_le hne p
  rcases mem_disc_or_strip_of_lt_re hp hx with h | ⟨-, -, -, h⟩
  · have := sqrt_three_mul_lt (by rwa [norm_slotRotInv_snd] : ‖(slotRotInv k p).2‖ < 3) hx.le
    linarith
  · have h3 : Real.sqrt 3 ≤ 7 / 4 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    nlinarith [abs_nonneg (slotRotInv k p).2.im, Real.sqrt_nonneg 3]

/-! ### The move at a slot -/

/-- The weight of the move at a slot: `0` up to the abscissa `3/2`, `1` from `31/20`. -/
def zoneWeight (x : ℝ) : ℝ := Real.smoothTransition ((x - 3 / 2) * 20)

/-- The weight vanishes up to `3/2`. -/
theorem zoneWeight_of_le {x : ℝ} (hx : x ≤ 3 / 2) : zoneWeight x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The weight is `1` from `31/20`. -/
theorem zoneWeight_of_ge {x : ℝ} (hx : 31 / 20 ≤ x) : zoneWeight x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The ordinate after the move at a slot. -/
def sideMove (η x y : ℝ) : ℝ := y + zoneWeight x * (capBetween (sideBound η x) η y - y)

/-- The move at a slot: the ordinate is capped by the side bound. -/
def bandMove (η : ℝ) : ℝ × ℂ → ℝ × ℂ := updIm fun p => sideMove η p.2.re p.2.im

/-- The move at a slot without band, after the first: the abscissa is capped by the chord. -/
def chordMove (η : ℝ) : ℝ × ℂ → ℝ × ℂ := updRe fun p => capAbove 2 η p.2.re

/-- The move at a slot, with or without band, in the frame of the slot. -/
def slotMove (η : ℝ) (banded : Bool) (q : ℝ × ℂ) : ℝ × ℂ :=
  if banded then bandMove η q else chordMove η (bandMove η q)

variable {η : ℝ}

/-- The move does not enlarge the ordinate. -/
theorem abs_sideMove_le (hη : 0 < η) (hη' : η ≤ 1 / 200) (x y : ℝ) : |sideMove η x y| ≤ |y| := by
  obtain ⟨-, h⟩ := abs_capBetween_le (x := y) (sideBound_pos hη hη' x).le hη
  have w0 : 0 ≤ zoneWeight x := Real.smoothTransition.nonneg _
  have w1 : zoneWeight x ≤ 1 := Real.smoothTransition.le_one _
  have e : sideMove η x y =
      (1 - zoneWeight x) * y + zoneWeight x * capBetween (sideBound η x) η y := by
    unfold sideMove
    ring
  rw [e]
  calc |(1 - zoneWeight x) * y + zoneWeight x * capBetween (sideBound η x) η y|
      ≤ (1 - zoneWeight x) * |y| + zoneWeight x * |capBetween (sideBound η x) η y| := by
        refine (abs_add_le _ _).trans (le_of_eq ?_)
        rw [abs_mul, abs_mul, abs_of_nonneg w0, abs_of_nonneg (by linarith : 0 ≤ 1 - zoneWeight x)]
    _ ≤ (1 - zoneWeight x) * |y| + zoneWeight x * |y| := by gcongr
    _ = |y| := by ring

/-- The move fixes an ordinate within the side bound. -/
theorem sideMove_of_abs_le (hη : 0 < η) {x y : ℝ} (h : |y| ≤ sideBound η x) :
    sideMove η x y = y := by
  rw [sideMove, capBetween_of_abs_le hη h, sub_self, mul_zero, add_zero]

/-- From the abscissa `31/20` the ordinate after the move is at most the side bound plus `η`. -/
theorem abs_sideMove_le_bound (hη : 0 < η) (hη' : η ≤ 1 / 200) {x : ℝ} (hx : 31 / 20 ≤ x) (y : ℝ) :
    |sideMove η x y| ≤ sideBound η x + η := by
  have e : sideMove η x y = capBetween (sideBound η x) η y := by
    rw [sideMove, zoneWeight_of_ge hx]
    ring
  rw [e]
  exact (abs_capBetween_le (sideBound_pos hη hη' x).le hη).1

/-- The ordinate after the move increases with the ordinate. -/
theorem exists_hasDerivAt_sideMove (hη : 0 < η) (hη' : η ≤ 1 / 200) (x y : ℝ) :
    ∃ d, 0 < d ∧ HasDerivAt (sideMove η x) d y := by
  obtain ⟨d, hd0, hd⟩ := exists_hasDerivAt_capBetween (sideBound_pos hη hη' x).le hη y
  refine ⟨1 + zoneWeight x * (d - 1), ?_,
    (hasDerivAt_id y).add ((hd.sub (hasDerivAt_id y)).const_mul _)⟩
  have w0 : 0 ≤ zoneWeight x := Real.smoothTransition.nonneg _
  have w1 : zoneWeight x ≤ 1 := Real.smoothTransition.le_one _
  rcases eq_or_lt_of_le w0 with h | h
  · rw [← h]
    norm_num
  · nlinarith [mul_pos h hd0]

/-- The move at a slot is smooth with positive Jacobian. -/
theorem smoothPosAt_bandMove (hη : 0 < η) (hη' : η ≤ 1 / 200) (p : ℝ × ℂ) :
    SmoothPosAt (bandMove η) p := by
  have hre : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => q.2.re) p :=
    contDiff_complex_re.contDiffAt.comp p contDiffAt_snd
  have him : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => q.2.im) p :=
    contDiff_complex_im.contDiffAt.comp p contDiffAt_snd
  have hg : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => sideBound η q.2.re) p :=
    (contDiff_sideBound hη hη').contDiffAt.comp p hre
  have hG : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => sideMove η q.2.re q.2.im) p :=
    him.add ((Real.smoothTransition.contDiff.contDiffAt.comp p
      ((hre.sub contDiffAt_const).mul contDiffAt_const)).mul
        ((((contDiffAt_capAbove η hg him).sub (contDiffAt_capAbove η hg him.neg)).sub him).sub
          him))
  refine ⟨contDiffAt_updIm hG, ?_⟩
  have hd : DifferentiableAt ℝ (fun q : ℝ × ℂ => sideMove η q.2.re q.2.im) p :=
    hG.differentiableAt (by simp)
  rw [bandMove, det_fderiv_updIm hd]
  obtain ⟨d, hd0, hd1⟩ := exists_hasDerivAt_sideMove hη hη' p.2.re p.2.im
  have hγ : HasDerivAt (fun t : ℝ => ((p.1, (p.2.re : ℂ) + (t : ℂ) * Complex.I) : ℝ × ℂ))
      (0, Complex.I) p.2.im := by
    have h := (((hasDerivAt_id p.2.im).ofReal_comp).mul_const Complex.I).const_add (p.2.re : ℂ)
    refine (HasDerivAt.prodMk (hasDerivAt_const p.2.im p.1) h).congr_deriv ?_
    simp
  have hF : HasFDerivAt (fun q : ℝ × ℂ => sideMove η q.2.re q.2.im)
      (fderiv ℝ (fun q : ℝ × ℂ => sideMove η q.2.re q.2.im) p)
      ((fun t : ℝ => ((p.1, (p.2.re : ℂ) + (t : ℂ) * Complex.I) : ℝ × ℂ)) p.2.im) := by
    show HasFDerivAt _ _ (p.1, (p.2.re : ℂ) + (p.2.im : ℂ) * Complex.I)
    rw [Complex.re_add_im]
    exact hd.hasFDerivAt
  have h2 := hF.comp_hasDerivAt p.2.im hγ
  have e : ((fun q : ℝ × ℂ => sideMove η q.2.re q.2.im) ∘
      fun t : ℝ => ((p.1, (p.2.re : ℂ) + (t : ℂ) * Complex.I) : ℝ × ℂ)) =
      sideMove η p.2.re := funext fun t => by simp
  rw [e] at h2
  rw [h2.unique hd1]
  exact hd0

/-- The chord move is smooth with positive Jacobian. -/
theorem smoothPosAt_chordMove (hη : 0 < η) (p : ℝ × ℂ) : SmoothPosAt (chordMove η) p := by
  have hre : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => q.2.re) p :=
    contDiff_complex_re.contDiffAt.comp p contDiffAt_snd
  have hG : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => capAbove 2 η q.2.re) p :=
    contDiffAt_capAbove η contDiffAt_const hre
  refine ⟨contDiffAt_updRe hG, ?_⟩
  rw [chordMove, det_fderiv_updRe (hG.differentiableAt (by simp))]
  obtain ⟨d, hd0, -, hd1⟩ := exists_hasDerivAt_capAbove (a := 2) hη p.2.re
  have h2 : HasFDerivAt (fun q : ℝ × ℂ => capAbove 2 η q.2.re)
      (d • Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) p :=
    HasDerivAt.comp_hasFDerivAt (h₂ := capAbove 2 η) (f := fun q : ℝ × ℂ => q.2.re) p hd1
      (Complex.reCLM.hasFDerivAt.comp p hasFDerivAt_snd)
  rw [h2.fderiv]
  simpa using hd0

/-- The move at a slot is injective. -/
theorem slotMove_injective (hη : 0 < η) (hη' : η ≤ 1 / 200) (b : Bool) :
    Function.Injective (slotMove η b) := by
  have hband : Function.Injective (bandMove η) := fun p q h => by
    have h1 : p.1 = q.1 := by simpa [bandMove] using congrArg (fun z : ℝ × ℂ => z.1) h
    have h2 : p.2.re = q.2.re := by
      simpa [bandMove] using congrArg (fun z : ℝ × ℂ => z.2.re) h
    have h3 : sideMove η p.2.re p.2.im = sideMove η q.2.re q.2.im := by
      simpa [bandMove] using congrArg (fun z : ℝ × ℂ => z.2.im) h
    rw [← h2] at h3
    have hmono : StrictMono (sideMove η p.2.re) := by
      refine strictMono_of_hasDerivAt_pos
        (f' := fun y => (exists_hasDerivAt_sideMove hη hη' p.2.re y).choose) (fun y => ?_)
        fun y => (exists_hasDerivAt_sideMove hη hη' p.2.re y).choose_spec.1
      exact (exists_hasDerivAt_sideMove hη hη' p.2.re y).choose_spec.2
    exact prod_complex_ext h1 h2 (hmono.injective h3)
  have hchord : Function.Injective (chordMove η) := fun p q h =>
    prod_complex_ext (by simpa [chordMove] using congrArg Prod.fst h)
      ((strictMono_capAbove (a := 2) hη).injective (by
        simpa [chordMove] using congrArg (fun z : ℝ × ℂ => z.2.re) h))
      (by simpa [chordMove] using congrArg (fun z : ℝ × ℂ => z.2.im) h)
  cases b
  · exact fun p q h => hband (hchord (by simpa [slotMove] using h))
  · exact fun p q h => hband (by simpa [slotMove] using h)

/-- The coordinates after the move at a slot: the height and the ordinate of the side move, and
the abscissa, capped at a slot without band. -/
theorem slotMove_coords (b : Bool) (q : ℝ × ℂ) :
    (slotMove η b q).1 = q.1 ∧ (slotMove η b q).2.im = sideMove η q.2.re q.2.im ∧
      (slotMove η b q).2.re = if b then q.2.re else capAbove 2 η q.2.re := by
  cases b <;> simp [slotMove, bandMove, chordMove]

/-- The move at a slot is the identity up to the abscissa `3/2`. -/
theorem slotMove_of_re_le (hη : 0 < η) (b : Bool) {q : ℝ × ℂ} (h : q.2.re ≤ 3 / 2) :
    slotMove η b q = q := by
  obtain ⟨h1, h2, h3⟩ := slotMove_coords (η := η) b q
  refine prod_complex_ext h1 ?_ ?_
  · rw [h3, capAbove_of_le hη (by linarith)]
    simp
  · rw [h2, sideMove, zoneWeight_of_le h]
    ring

/-- The move at a slot keeps an abscissa on its side of every threshold up to `2`. -/
theorem lt_re_slotMove_iff (hη : 0 < η) (b : Bool) (q : ℝ × ℂ) {c : ℝ} (hc : c ≤ 2) :
    c < (slotMove η b q).2.re ↔ c < q.2.re := by
  rw [(slotMove_coords (η := η) b q).2.2]
  cases b
  · simp only [Bool.false_eq_true, if_false]
    rcases le_or_gt q.2.re 2 with h | h
    · rw [capAbove_of_le hη h]
    · exact iff_of_true (hc.trans_lt (lt_capAbove hη h)) (hc.trans_lt h)
  · rfl

/-- The move at a slot does not enlarge the distance from the centre, and keeps the box of the
slot. -/
theorem slotMove_shrink (hη : 0 < η) (hη' : η ≤ 1 / 200) (b : Bool) (q : ℝ × ℂ) :
    ‖(slotMove η b q).2‖ ≤ ‖q.2‖ ∧ (q ∈ stdStrip → slotMove η b q ∈ stdStrip) := by
  obtain ⟨h1, h2, h3⟩ := slotMove_coords (η := η) b q
  have him : |(slotMove η b q).2.im| ≤ |q.2.im| := by
    rw [h2]
    exact abs_sideMove_le hη hη' _ _
  have hre : (slotMove η b q).2.re ≤ q.2.re ∧ (0 < q.2.re → 0 < (slotMove η b q).2.re) ∧
      |(slotMove η b q).2.re| ≤ |q.2.re| := by
    rw [h3]
    cases b
    · simp only [Bool.false_eq_true, if_false]
      rcases le_or_gt q.2.re 2 with h | h
      · rw [capAbove_of_le hη h]
        exact ⟨le_rfl, id, le_rfl⟩
      · have h4 := lt_capAbove hη h
        refine ⟨capAbove_le_self hη, fun _ => by linarith, ?_⟩
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        exact capAbove_le_self hη
    · exact ⟨le_rfl, id, le_rfl⟩
  refine ⟨?_, fun ⟨s1, s2, s3, s4⟩ =>
    ⟨by rwa [h1], hre.2.1 s2, hre.1.trans_lt s3, him.trans_lt s4⟩⟩
  rw [← abs_of_nonneg (norm_nonneg (slotMove η b q).2), ← abs_of_nonneg (norm_nonneg q.2),
    ← sq_le_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.normSq_apply, ← pow_two, ← pow_two, ← pow_two, ← pow_two]
  exact add_le_add (sq_le_sq.2 hre.2.2) (sq_le_sq.2 him)

/-- The move at the slot `k`. -/
def squeezeAt (η : ℝ) (band : Fin 3 → Bool) (k : Fin 3) (p : ℝ × ℂ) : ℝ × ℂ :=
  slotRot k (slotMove η (band k) (slotRotInv k p))

/-- The moves at the three slots. -/
def squeezeSlots (η : ℝ) (band : Fin 3 → Bool) (p : ℝ × ℂ) : ℝ × ℂ :=
  squeezeAt η band 0 (squeezeAt η band 1 (squeezeAt η band 2 p))

variable {band : Fin 3 → Bool}

/-- The move at the slot `k` in the frame of that slot. -/
theorem slotRotInv_squeezeAt (k : Fin 3) (p : ℝ × ℂ) :
    slotRotInv k (squeezeAt η band k p) = slotMove η (band k) (slotRotInv k p) :=
  slotRotInv_slotRot _ _

/-- The move at a slot is the identity up to the abscissa `3/2` there. -/
theorem squeezeAt_of_re_le (hη : 0 < η) {k : Fin 3} {p : ℝ × ℂ}
    (h : (slotRotInv k p).2.re ≤ 3 / 2) : squeezeAt η band k p = p := by
  rw [squeezeAt, slotMove_of_re_le hη _ h, slotRot_slotRotInv]

/-- The move at a slot preserves the domain of a node, and points over the disc of radius `3`. -/
theorem squeezeAt_mem (hη : 0 < η) (hη' : η ≤ 1 / 200) {k : Fin 3} {p : ℝ × ℂ}
    (hp : p ∈ nodeDomain) :
    squeezeAt η band k p ∈ nodeDomain ∧ ‖(squeezeAt η band k p).2‖ ≤ ‖p.2‖ := by
  obtain ⟨hn, hs⟩ := slotMove_shrink hη hη' (band k) (slotRotInv k p)
  have hn' : ‖(squeezeAt η band k p).2‖ ≤ ‖p.2‖ := by
    rw [← norm_slotRotInv_snd k (squeezeAt η band k p), slotRotInv_squeezeAt,
      ← norm_slotRotInv_snd k p]
    exact hn
  refine ⟨?_, hn'⟩
  rcases le_or_gt (slotRotInv k p).2.re (3 / 2) with h | h
  · rwa [squeezeAt_of_re_le hη h]
  rcases mem_disc_or_strip_of_lt_re hp h with h3 | h3
  · refine Or.inl ⟨?_, hn'.trans_lt h3⟩
    show |(slotMove η (band k) (slotRotInv k p)).1| < 1
    rw [(slotMove_coords _ _).1]
    rcases hp with hp | hp
    · exact hp.1
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hp
      exact ((mem_slotRot_image i).1 hi).1
  · exact Or.inr (mem_iUnion.2 ⟨k, _, hs h3, rfl⟩)

/-- Beyond the abscissa `3/2` of a slot the three moves are the move at that slot. -/
theorem squeezeSlots_eq (hη : 0 < η) (hη' : η ≤ 1 / 200) {p : ℝ × ℂ} (hp : p ∈ nodeDomain)
    {k : Fin 3} (hx : 3 / 2 < (slotRotInv k p).2.re) :
    squeezeSlots η band p = squeezeAt η band k p := by
  have hother : ∀ j, j ≠ k → squeezeAt η band j p = p := fun j hj =>
    squeezeAt_of_re_le hη (re_slotRotInv_le_of_ne hp hj hx)
  have hafter : ∀ j, j ≠ k →
      squeezeAt η band j (squeezeAt η band k p) = squeezeAt η band k p := fun j hj =>
    squeezeAt_of_re_le hη (re_slotRotInv_le_of_ne (squeezeAt_mem hη hη' hp).1 hj (by
      rw [slotRotInv_squeezeAt]
      exact (lt_re_slotMove_iff hη _ _ (by norm_num)).2 hx))
  unfold squeezeSlots
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk with rfl | rfl | rfl
  · rw [hother 2 (by decide), hother 1 (by decide)]
  · rw [hother 2 (by decide), hafter 0 (by decide)]
  · rw [hafter 1 (by decide), hafter 0 (by decide)]

/-- Where all abscissas are at most `3/2` the three moves are the identity. -/
theorem squeezeSlots_of_re_le (hη : 0 < η) {p : ℝ × ℂ}
    (h : ∀ k, (slotRotInv k p).2.re ≤ 3 / 2) : squeezeSlots η band p = p := by
  rw [squeezeSlots, squeezeAt_of_re_le hη (h 2), squeezeAt_of_re_le hη (h 1),
    squeezeAt_of_re_le hη (h 0)]

/-- After the moves an abscissa is beyond a threshold in `[3/2, 2]` only if it was. -/
theorem re_squeezeSlots_le (hη : 0 < η) (hη' : η ≤ 1 / 200) {p : ℝ × ℂ} (hp : p ∈ nodeDomain)
    {c : ℝ} (hc : 3 / 2 ≤ c) (hc' : c ≤ 2) (h : ∀ k, (slotRotInv k p).2.re ≤ c) (k : Fin 3) :
    (slotRotInv k (squeezeSlots η band p)).2.re ≤ c := by
  by_cases hz : ∃ j, 3 / 2 < (slotRotInv j p).2.re
  · obtain ⟨j, hj⟩ := hz
    rw [squeezeSlots_eq hη hη' hp hj]
    rcases eq_or_ne k j with rfl | hne
    · rw [slotRotInv_squeezeAt, ← not_lt, lt_re_slotMove_iff hη _ _ hc', not_lt]
      exact h k
    · refine (re_slotRotInv_le_of_ne (squeezeAt_mem hη hη' hp).1 hne ?_).trans hc
      rw [slotRotInv_squeezeAt]
      exact (lt_re_slotMove_iff hη _ _ (by norm_num)).2 hj
  · simp only [not_exists, not_lt] at hz
    rw [squeezeSlots_of_re_le hη hz]
    exact h k

/-- The moves are injective. -/
theorem squeezeSlots_injective (hη : 0 < η) (hη' : η ≤ 1 / 200) :
    Function.Injective (squeezeSlots η band) := by
  have h : ∀ k, Function.Injective (squeezeAt η band k) := fun k p q e => by
    have := slotMove_injective hη hη' (band k) (slotRot_injective k e)
    simpa [slotRot_slotRotInv] using congrArg (slotRot k) this
  exact fun p q e => h 2 (h 1 (h 0 e))

/-- The moves are smooth with positive Jacobian. -/
theorem smoothPosAt_squeezeSlots (hη : 0 < η) (hη' : η ≤ 1 / 200) (p : ℝ × ℂ) :
    SmoothPosAt (squeezeSlots η band) p := by
  have h : ∀ k q, SmoothPosAt (squeezeAt η band k) q := fun k q => by
    refine SmoothPosAt.comp (G := slotRot k) (smoothPosAt_slotRot k _)
      (SmoothPosAt.comp (G := slotMove η (band k)) ?_ (smoothPosAt_slotRotInv k q))
    cases band k
    · show SmoothPosAt (chordMove η ∘ bandMove η) _
      exact SmoothPosAt.comp (smoothPosAt_chordMove hη _) (smoothPosAt_bandMove hη hη' _)
    · exact smoothPosAt_bandMove hη hη' _
  exact SmoothPosAt.comp (G := squeezeAt η band 0) (h 0 _)
    (SmoothPosAt.comp (G := squeezeAt η band 1) (h 1 _) (h 2 p))

end Clasper

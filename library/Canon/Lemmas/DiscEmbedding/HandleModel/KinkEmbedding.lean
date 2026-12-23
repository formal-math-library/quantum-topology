/-
The handle less the twisted child inside a self-plumbed disc.
-/
import Canon.Lemmas.DiscEmbedding.HandleModel.KinkStage
import Canon.Lemmas.DiscEmbedding.Grope.Basic
import Canon.Lemmas.Port.Topology.InverseOn

/-!
# A kinky handle in a self-plumbed disc

A standard self-plumbed disc is a map of the thickened disc of radius `6` which identifies the
boxes about `-4` and `4` by the swap and has no other coincidences.  The box and the band put the
handle less the twisted child into it.

## Main definitions

* `DiscEmbedding.StageHandle.IsPlumbed`: standard self-plumbed discs.
* `DiscEmbedding.StageHandle.kinkPlace`: the places of the points of the model.

## Main results

* `DiscEmbedding.StageHandle.continuousOn_comp_kinkPlace`,
  `DiscEmbedding.StageHandle.injOn_comp_kinkPlace`: the model is embedded.
-/

open Set Metric ComplexConjugate

namespace DiscEmbedding

namespace StageHandle

open SaddleBlock

noncomputable section

/-- The point at the second preimage plumbed with a point at the first. -/
def plumbMate (n : ℤ) (a : ℂ × ℂ) : ℂ × ℂ :=
  (4 + sheetFlip (decide (n = -1)) a.2, sheetFlip (decide (n = -1)) a.1)

/-- A standard self-plumbed disc. -/
structure IsPlumbed {X : Type*} [TopologicalSpace X] (n : ℤ) (K : ℂ × ℂ → X) : Prop where
  /-- It is continuous. -/
  continuousOn : ContinuousOn K (closedBall 0 6 ×ˢ closedBall 0 1)
  /-- The two boxes are plumbed. -/
  plumbed : ∀ a : ℂ × ℂ, ‖a.1‖ ≤ 1 → ‖a.2‖ ≤ 1 → K (-4 + a.1, a.2) = K (plumbMate n a)
  /-- There are no other coincidences. -/
  eq_imp : ∀ z ∈ closedBall (0 : ℂ) 6 ×ˢ closedBall (0 : ℂ) 1,
    ∀ w ∈ closedBall (0 : ℂ) 6 ×ˢ closedBall (0 : ℂ) 1, K z = K w → z = w ∨
      ∃ a : ℂ × ℂ, ‖a.1‖ ≤ 1 ∧ ‖a.2‖ ≤ 1 ∧
        (z = (-4 + a.1, a.2) ∧ w = plumbMate n a ∨ w = (-4 + a.1, a.2) ∧ z = plumbMate n a)

/-- A point of the box at the first preimage. -/
def boxPlace (a : ℂ × ℂ) : ℂ × ℂ := (-4 + a.1, a.2)

open Classical in
/-- The place of a point of the thickened stage. -/
def stagePlace (n : ℤ) (z : (ℝ × ℝ × ℝ) × ℂ) : ℂ × ℂ :=
  if z.1 ∈ stripA then boxPlace (boxStage n z) else bandMap n (bandCoord z.1, z.2)

open Classical in
/-- The place of a point of the handle less the twisted child. -/
def kinkPlace (n : ℤ) (w : ℂ × ℂ) : ℂ × ℂ :=
  if w ∈ childCore false '' (closedBall 0 1 ×ˢ closedBall 0 1) then
    boxPlace (boxBase n (Function.invFunOn (childCore false) (closedBall 0 1 ×ˢ closedBall 0 1) w))
  else stagePlace n (Function.invFunOn (twistedStage n) (surface ×ˢ closedBall 0 1) w)

/-- The handle less the open twisted child. -/
def kinkBody (n : ℤ) : Set (ℂ × ℂ) :=
  twistedStage n '' (surface ×ˢ closedBall 0 1) ∪
    childCore false '' (closedBall 0 1 ×ˢ closedBall 0 1)

theorem boxPlace_injective : Function.Injective boxPlace := fun a b h => by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  exact Prod.ext (add_left_cancel h1) h2

theorem orbitSq_boxOrbit_le {Y : ℝ} (hY : |Y| ≤ 1) {v : ℝ × ℝ} (hv : ‖v‖ ≤ 1) :
    orbitSq (boxOrbit Y v) ≤ 1 ∧ orbitSq (boxOrbit Y v) - (boxOrbit Y v).1 ≤ 1 := by
  have hW := norm_sq_boxFibre_lt hv
  obtain ⟨y1, y2⟩ := abs_le.1 hY
  simp only [orbitSq, boxOrbit]
  set W := ‖boxFibre v‖ ^ 2
  have hr : Real.sqrt ((Y * (1 - W)) ^ 2 + 4 * W) ≤ 1 + W := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right (show Y ^ 2 ≤ 1 by nlinarith) (sq_nonneg (1 - W))]
  constructor <;> nlinarith

theorem norm_le_one_of_orbit {v : ℂ × ℂ} {Y : ℝ} (hY : |Y| ≤ 1) {u : ℝ × ℝ} (hu : ‖u‖ ≤ 1)
    (h : orbit v = boxOrbit Y u) : ‖v.1‖ ≤ 1 ∧ ‖v.2‖ ≤ 1 := by
  obtain ⟨h1, h2⟩ := orbitSq_boxOrbit_le hY hu
  rw [← h, orbitSq_orbit] at h1 h2
  simp only [orbit, sub_sub_cancel] at h2
  exact ⟨(sq_le_one_iff₀ (norm_nonneg _)).1 h1, (sq_le_one_iff₀ (norm_nonneg _)).1 h2⟩

theorem norm_boxStage_le {n : ℤ} (hn : n = 1 ∨ n = -1) {p : ℝ × ℝ × ℝ} (hp : p ∈ stripA) {e : ℂ}
    (he : ‖e‖ ≤ 1) : ‖(boxStage n (p, e)).1‖ ≤ 1 ∧ ‖(boxStage n (p, e)).2‖ ≤ 1 := by
  obtain ⟨hl, hv⟩ := stage_bounds hn hp he
  obtain ⟨h1, h2⟩ := norm_le_one_of_orbit (abs_boxHeight_le hp.1) hv
    (orbit_boxPoint hv (ne_zero_of_faceLevel_le hl))
  simp only [boxStage]
  rw [(norm_boxTurn n _).1, (norm_boxTurn n _).2, norm_mul, norm_mul, norm_stripPhase hp, one_mul,
    one_mul]
  exact ⟨h1, h2⟩

theorem norm_boxBase_le (n : ℤ) {z : ℂ × ℂ} (hz : ‖z‖ ≤ 1) :
    ‖(boxBase n z).1‖ ≤ 1 ∧ ‖(boxBase n z).2‖ ≤ 1 := by
  rw [boxBase, (norm_boxTurn n _).1, (norm_boxTurn n _).2]
  set p := childSpin n z
  have hp : ‖p‖ ≤ 1 := (norm_childSpin n z).trans_le hz
  have hdiv : ∀ {a b : ℂ}, ‖a‖ ≤ ‖b‖ → ‖a / b‖ ≤ 1 := fun h => by
    rw [norm_div]; exact div_le_one_of_le₀ h (norm_nonneg _)
  rw [boxChild]
  split_ifs with h
  · obtain ⟨h1, h2, hv⟩ := face_bounds (hdiv h)
    obtain ⟨g1, g2⟩ := norm_le_one_of_orbit (abs_boxHeight_le h1) hv (orbit_facePoint (hdiv h))
    rw [norm_mul, norm_mul]
    exact ⟨mul_le_one₀ ((norm_fst_le p).trans hp) (norm_nonneg _) g1,
      mul_le_one₀ ((norm_fst_le p).trans hp) (norm_nonneg _) g2⟩
  · have h' := hdiv (not_le.1 h).le
    obtain ⟨h1, h2⟩ := side_bounds h'
    obtain ⟨g1, g2⟩ := norm_le_one_of_orbit (abs_boxHeight_le h1)
      (sideSquare_spec (abs_boxHeight_le h1) h2).1.le (orbit_sidePoint h')
    rw [norm_mul, norm_mul]
    exact ⟨mul_le_one₀ ((norm_snd_le p).trans hp) (norm_nonneg _) g1,
      mul_le_one₀ ((norm_snd_le p).trans hp) (norm_nonneg _) g2⟩

theorem norm_bandPoint_le {l φ : ℝ} (hl : l ∈ Icc (-3 : ℝ) 3) (hφ : 0 ≤ Real.cos φ) :
    ‖bandPoint l φ‖ ≤ 6 := by
  have key : ∀ {s : ℝ}, -3 ≤ s → s ≤ 0 → |bandPlace s φ| ≤ 4 ∧ 0 ≤ bandGrowth s ∧
      bandGrowth s ≤ 2 := by
    intro s hs hs'
    obtain ⟨hg, hg2⟩ := bandGrowth_mem hs hs'
    have hg0 : 0 ≤ bandGrowth s := by linarith [one_le_bandRadius hs]
    refine ⟨abs_le.2 ?_, hg0, hg2⟩
    have := mul_le_mul hg2 (Real.cos_le_one φ) hφ zero_le_two
    obtain ⟨h0, h1⟩ := bandShift_mem s
    simp only [bandPlace]
    constructor <;> nlinarith [mul_nonneg hg0 hφ]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  obtain ⟨-, hg, hg2⟩ := key (s := -|l|) (by linarith [abs_le.2 ⟨hl.1, hl.2⟩]) (by simp)
  have him : |(bandPoint l φ).im| ≤ 2 := by
    show |-(bandGrowth (-|l|) * Real.sin φ)| ≤ 2
    rw [abs_neg, abs_mul, abs_of_nonneg hg]
    exact (mul_le_of_le_one_right hg (Real.abs_sin_le_one φ)).trans hg2
  have hre : |(bandPoint l φ).re| ≤ 4 := by
    rcases le_or_gt l 0 with h | h
    · simp only [bandPoint, if_pos h]
      exact (key hl.1 h).1
    · simp only [bandPoint, if_neg (not_le.2 h), abs_neg]
      exact (key (by linarith [hl.2]) (by linarith)).1
  linarith

theorem mem_domain_boxPlace {a : ℂ × ℂ} (h1 : ‖a.1‖ ≤ 1) (h2 : ‖a.2‖ ≤ 1) :
    boxPlace a ∈ closedBall (0 : ℂ) 6 ×ˢ closedBall (0 : ℂ) 1 := by
  refine ⟨mem_closedBall_zero_iff.2 ((norm_add_le _ _).trans ?_), mem_closedBall_zero_iff.2 h2⟩
  rw [norm_neg, Complex.norm_ofNat]
  linarith

theorem mem_domain_bandMap (n : ℤ) {p : ℝ × ℝ × ℝ} (hp : swap p ∈ outerA) {e : ℂ}
    (he : ‖e‖ ≤ 1) :
    bandMap n (bandCoord p, e) ∈ closedBall (0 : ℂ) 6 ×ˢ closedBall (0 : ℂ) 1 := by
  have hm := bandCoord_mem hp
  refine ⟨mem_closedBall_zero_iff.2
    (norm_bandPoint_le hm.1 (Real.cos_pos_of_mem_Ioo hm.2).le), mem_closedBall_zero_iff.2 ?_⟩
  exact (norm_bandMap_snd_le hm.1 he).trans (by norm_num [boxWidth])

/-! ### The ends of the band -/

theorem surface_cases {p : ℝ × ℝ × ℝ} (hp : p ∈ surface) (h : p ∉ stripA) :
    swap p ∈ outerA := by
  have hs : swap p ∈ stripA := hp.resolve_left h
  refine ⟨hs, not_lt.1 fun hlt => h ?_⟩
  rcases stripA_cases hs with e | e
  · have hy : |p.2.1| ≤ 1 := by
      by_contra hy
      rw [not_le] at hy
      have := sub_one_le_tail (swap p).1
      simp only [SaddleBlock.swap] at e hlt this
      linarith
    have hx : |p.1| ≤ 1 := hs.1
    rw [show (swap p).1 = p.2.1 from rfl, tail_eq_zero hy, add_zero] at e
    simp only [SaddleBlock.swap] at e
    exact ⟨hy, by rw [depth, tail_eq_zero hx, add_zero, show p.2.2 = 0 by linarith]; norm_num⟩
  · have := abs_nonneg (swap p).1
    linarith

theorem square_ends {p : ℝ × ℝ × ℝ} (hp : p ∈ stripA) (hb : swap p ∈ outerA) :
    p = (p.1, p.2.1, 0) ∧ |p.1| ≤ 1 ∧ |p.2.1| = 1 := by
  have h1 := z_mem_of_stripA hp
  have h2 := z_mem_of_stripA hb.1
  simp only [SaddleBlock.swap] at h2
  have hz : p.2.2 = 0 := le_antisymm h1.2 (by linarith [h2.2])
  refine ⟨Prod.ext rfl (Prod.ext rfl hz), hb.1.1, le_antisymm hp.1 ?_⟩
  rcases outerA_cases hb with h | h
  · exact h
  · simp only [SaddleBlock.swap] at h
    linarith

theorem stripPhase_eq_exp {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    stripPhase (x, y, 0) = Complex.exp ((-Real.arctan (4 * x) : ℝ) * Complex.I) := by
  have hA : ((x, y, 0) : ℝ × ℝ × ℝ) ∈ stripA :=
    ⟨hy, by rw [depth, tail_eq_zero hx]; norm_num⟩
  rw [← (stripPhase_square (y := y) hx).2]
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (stripPhase (x, y, 0)), norm_stripPhase hA,
    Complex.ofReal_one, one_mul]

theorem bandCoord_end {x y : ℝ} (hy : |y| = 1) :
    bandCoord (x, y, 0) = (-3 * y, -Real.arctan (4 * x)) := by
  have hs : swap ((x, y, 0) : ℝ × ℝ × ℝ) = (y, x, 0) := by simp [SaddleBlock.swap]
  have hd : Real.pi - Real.arctan 4 ≠ 0 := by
    linarith [Real.arctan_lt_pi_div_two 4, Real.pi_pos]
  have ha := (stripPhase_square (y := x) hy.le).2
  refine Prod.ext ?_ rfl
  simp only [bandCoord, hs]
  rcases (abs_eq zero_le_one).1 hy with rfl | rfl
  · rw [mul_one] at ha
    have him : (stripPhase ((1 : ℝ), x, (0 : ℝ))).im < 0 :=
      Complex.arg_neg_iff.1 (by linarith [arctan_four_pos])
    rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg him, ha]
    field_simp
    ring
  · rw [mul_neg_one, Real.arctan_neg, neg_neg] at ha
    have him : 0 < (stripPhase ((-1 : ℝ), x, (0 : ℝ))).im := by
      by_contra hle
      rcases (not_lt.1 hle).eq_or_lt with e | e
      · rcases Complex.arg_eq_zero_iff.not.1 (by linarith [arctan_four_pos]) with h'
        exact h' ⟨(stripPhase_square (y := x) hy.le).1.le, e⟩
      · linarith [Complex.arg_neg_iff.2 e, arctan_four_pos]
    rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos him, ha]
    field_simp
    ring

theorem boxPoint_one {v : ℝ × ℝ} : boxPoint 1 v = (1, conj (boxFibre v)) := by
  have ho : boxOrbit 1 v = orbit (1, conj (boxFibre v)) := by
    simp [boxOrbit, orbit]
  rw [boxPoint, boxWeight_one, sub_self, ho, orbitLift_orbit]
  simp

theorem boxPoint_neg_one {v : ℝ × ℝ} : boxPoint (-1) v = (boxFibre v, 1) := by
  have ho : boxOrbit (-1) v = orbit (boxFibre v, 1) := by
    simp [boxOrbit, orbit]
  rw [boxPoint, boxWeight_neg_one, sub_zero, ho, orbitLift_orbit]
  simp

theorem stageLevel_end {Y : ℝ} (hY : |Y| = 1) (t : ℝ) : stageLevel Y t = t := by
  rw [stageLevel, faceLevel_eq_neg_one hY]
  ring

theorem boxFibre_square {n : ℤ} (hn : n = 1 ∨ n = -1) (e : ℂ) :
    boxFibre ((square e).1, n * (square e).2) = boxWidth • (-Complex.I * fibreSign n e) := by
  rw [boxFibre, ← fibreSign_round hn, Prod.mk.eta, round_square]

/-- At the first end the band continues the box, at the second end its plumbed copy. -/
theorem bandMap_end {n : ℤ} (hn : n = 1 ∨ n = -1) {p : ℝ × ℝ × ℝ} (hp : p ∈ stripA)
    (hb : swap p ∈ outerA) (e : ℂ) :
    bandMap n (bandCoord p, e) = boxPlace (boxStage n (p, e)) ∨
      bandMap n (bandCoord p, e) = plumbMate n (boxStage n (p, e)) := by
  obtain ⟨hpe, hx, hy⟩ := square_ends hp hb
  rw [hpe, bandCoord_end hy]
  set φ := -Real.arctan (4 * p.1)
  have hα : stripPhase (p.1, p.2.1, 0) = Complex.exp ((φ : ℝ) * Complex.I) :=
    stripPhase_eq_exp hx hy.le
  have hconj : ∀ t : ℝ, conj (Complex.exp (t * Complex.I)) = Complex.exp ((-t : ℝ) * Complex.I) :=
    fun t => by
      rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
      push_cast
      ring_nf
  rcases (abs_eq zero_le_one).1 hy with h1 | h1
  · left
    rw [h1] at hα ⊢
    rw [mul_one, bandMap_neg_three, boxStage]
    simp only [boxHeight_one, stageLevel_end abs_one, boxPoint_one, boxFibre_square hn, hα,
      boxPlace, boxTurn, mul_one]
    rcases hn with rfl | rfl
    · simp only [fibreSign, if_true, map_mul, Complex.conj_conj, hconj, Int.cast_one, one_mul,
        Complex.real_smul, map_neg, Complex.conj_ofReal, Complex.conj_I]
      exact Prod.ext rfl (by ring)
    · simp only [fibreSign, show ((-1 : ℤ) = 1) = False by norm_num, if_false, map_mul, map_neg,
        Complex.conj_conj, hconj, Complex.real_smul, Complex.conj_ofReal, Complex.conj_I,
        Int.cast_neg, Int.cast_one, neg_mul, one_mul, neg_neg]
      exact Prod.ext rfl (by ring)
  · right
    rw [h1] at hα ⊢
    rw [mul_neg_one, neg_neg, bandMap_three, boxStage]
    simp only [boxHeight_neg, boxHeight_one, stageLevel_end (show |(-1 : ℝ)| = 1 by norm_num),
      boxPoint_neg_one, boxFibre_square hn, hα, plumbMate, boxTurn, mul_one]
    rcases hn with rfl | rfl
    · simp only [fibreSign, if_true, sheetFlip, show decide ((1 : ℤ) = -1) = false from rfl,
        Bool.false_eq_true, if_false, map_neg, Complex.conj_conj, Int.cast_one, one_mul,
        Complex.real_smul]
      exact Prod.ext (by ring) (by ring)
    · simp only [fibreSign, show ((-1 : ℤ) = 1) = False by norm_num, if_false, sheetFlip,
        decide_true, if_true, map_mul, map_neg, hconj,
        Complex.conj_conj, Complex.real_smul, Complex.conj_ofReal, Complex.conj_I,
        Int.cast_neg, Int.cast_one, neg_mul, one_mul, neg_neg]
      exact Prod.ext (by ring) (by ring)

/-- Off the box the band stays clear of both boxes. -/
theorem one_lt_norm_bandPoint {p : ℝ × ℝ × ℝ} (hp : p ∈ surface) (h : p ∉ stripA) :
    1 < ‖bandPoint (bandCoord p).1 (bandCoord p).2 + 4‖ ∧
      1 < ‖4 - bandPoint (bandCoord p).1 (bandCoord p).2‖ := by
  have hb := surface_cases hp h
  have hm := bandCoord_mem hb
  have hcos := (Real.cos_pos_of_mem_Ioo hm.2).le
  have hne : ∀ y : ℝ, |y| = 1 → (bandCoord p).1 ≠ -3 * y := fun y hy hl => by
    have hx : |p.1| ≤ 1 := hb.1.1
    have hA : ((p.1, y, 0) : ℝ × ℝ × ℝ) ∈ stripA :=
      ⟨hy.le, by rw [depth, tail_eq_zero hx]; norm_num⟩
    have hB : swap ((p.1, y, 0) : ℝ × ℝ × ℝ) ∈ outerA := by
      refine ⟨⟨hx, ?_⟩, ?_⟩
      · rw [depth, show (swap ((p.1, y, 0) : ℝ × ℝ × ℝ)).1 = y from rfl, tail_eq_zero hy.le]
        simp [SaddleBlock.swap]
      · simp [SaddleBlock.swap, hy]
    have he : bandCoord p = bandCoord (p.1, y, 0) := by
      rw [bandCoord_end hy]
      exact Prod.ext hl rfl
    exact h (injOn_bandCoord hb hB he ▸ hA)
  obtain ⟨a1, a2⟩ := one_le_norm_bandPoint hm.1 hcos
  obtain ⟨b1, b2⟩ := norm_four_sub_bandPoint hm.1 hcos
  refine ⟨lt_of_le_of_ne a1 fun e => hne 1 abs_one (by rw [a2 e.symm]; norm_num),
    lt_of_le_of_ne b1 fun e => hne (-1) (by norm_num) (by rw [b2 e.symm]; norm_num)⟩

/-! ### Places -/

theorem kinkPlace_childCore (n : ℤ) {z : ℂ × ℂ} (hc : ‖z.1‖ ≤ 1) (hb : ‖z.2‖ ≤ 1) :
    kinkPlace n (childCore false z) = boxPlace (boxBase n z) := by
  have hz : z ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1 :=
    ⟨mem_closedBall_zero_iff.2 hc, mem_closedBall_zero_iff.2 hb⟩
  rw [kinkPlace, if_pos (mem_image_of_mem _ hz), (injOn_childCore false).leftInvOn_invFunOn hz]

theorem kinkPlace_twistedStage {n : ℤ} (hn : n = 1 ∨ n = -1) {p : ℝ × ℝ × ℝ} (hp : p ∈ surface)
    {e : ℂ} (he : ‖e‖ ≤ 1) : kinkPlace n (twistedStage n (p, e)) = stagePlace n (p, e) := by
  by_cases h : twistedStage n (p, e) ∈ childCore false '' (closedBall 0 1 ×ˢ closedBall 0 1)
  · obtain ⟨z, hz, hze⟩ := h
    obtain ⟨hc, hb⟩ := mem_handle_fibre hz
    obtain ⟨-, hA, heq⟩ := boxBase_eq_boxStage hn hc hb hp he hze
    rw [← hze, kinkPlace_childCore n hc hb, heq, stagePlace, if_pos hA]
  · have hz : (p, e) ∈ surface ×ˢ closedBall (0 : ℂ) 1 := ⟨hp, mem_closedBall_zero_iff.2 he⟩
    rw [kinkPlace, if_neg h, (injOn_twistedStage n).leftInvOn_invFunOn hz]

theorem norm_pair_of_mem {z : ℂ × ℂ} (hc : ‖z.1‖ ≤ 1) (hb : ‖z.2‖ ≤ 1) : ‖z‖ ≤ 1 := max_le hc hb

theorem mem_kinkBody_cases {n : ℤ} (hn : n = 1 ∨ n = -1) {w : ℂ × ℂ} (hw : w ∈ kinkBody n) :
    (∃ a : ℂ × ℂ, ‖a.1‖ ≤ 1 ∧ ‖a.2‖ ≤ 1 ∧ kinkPlace n w = boxPlace a ∧
      ((∃ p ∈ stripA, ∃ e, ‖e‖ ≤ 1 ∧ w = twistedStage n (p, e) ∧ a = boxStage n (p, e)) ∨
        ∃ z : ℂ × ℂ, ‖z.1‖ ≤ 1 ∧ ‖z.2‖ ≤ 1 ∧ w = childCore false z ∧ a = boxBase n z)) ∨
    ∃ p ∈ surface, p ∉ stripA ∧ ∃ e, ‖e‖ ≤ 1 ∧ w = twistedStage n (p, e) ∧
      kinkPlace n w = bandMap n (bandCoord p, e) := by
  rcases hw with ⟨⟨p, e⟩, ⟨hp, he⟩, rfl⟩ | ⟨z, hz, rfl⟩
  · rw [mem_closedBall_zero_iff] at he
    rw [kinkPlace_twistedStage hn hp he, stagePlace]
    by_cases hA : p ∈ stripA
    · left
      obtain ⟨h1, h2⟩ := norm_boxStage_le hn hA he
      exact ⟨_, h1, h2, by rw [if_pos hA], Or.inl ⟨p, hA, e, he, rfl, rfl⟩⟩
    · exact Or.inr ⟨p, hp, hA, e, he, rfl, by rw [if_neg hA]⟩
  · obtain ⟨hc, hb⟩ := mem_handle_fibre hz
    left
    obtain ⟨h1, h2⟩ := norm_boxBase_le n (norm_pair_of_mem hc hb)
    exact ⟨_, h1, h2, kinkPlace_childCore n hc hb, Or.inr ⟨z, hc, hb, rfl, rfl⟩⟩

theorem mapsTo_kinkPlace {n : ℤ} (hn : n = 1 ∨ n = -1) :
    MapsTo (kinkPlace n) (kinkBody n) (closedBall 0 6 ×ˢ closedBall 0 1) := fun w hw => by
  rcases mem_kinkBody_cases hn hw with ⟨a, h1, h2, he, -⟩ | ⟨p, hp, hA, e, he, -, h⟩
  · exact he ▸ mem_domain_boxPlace h1 h2
  · exact h ▸ mem_domain_bandMap n (surface_cases hp hA) he

theorem boxPlace_ne_plumbMate {n : ℤ} {a b : ℂ × ℂ} (ha : ‖a.1‖ ≤ 1) (hb : ‖b.2‖ ≤ 1) :
    boxPlace a ≠ plumbMate n b := fun h => by
  have h1 := congrArg Prod.fst h
  simp only [boxPlace, plumbMate] at h1
  set f := sheetFlip (decide (n = -1)) b.2
  have hf : ‖f‖ ≤ 1 := by
    simp only [f, sheetFlip]
    split_ifs <;> simpa using hb
  have h8 : a.1 - f = 8 := by linear_combination h1
  have := (norm_sub_le a.1 f).trans (add_le_add ha hf)
  rw [h8, Complex.norm_ofNat] at this
  norm_num at this

theorem band_clear {n : ℤ} {p : ℝ × ℝ × ℝ} (hp : p ∈ surface) (h : p ∉ stripA) (e : ℂ)
    {a : ℂ × ℂ} (h1 : ‖a.1‖ ≤ 1) (h2 : ‖a.2‖ ≤ 1) :
    bandMap n (bandCoord p, e) ≠ boxPlace a ∧ bandMap n (bandCoord p, e) ≠ plumbMate n a := by
  obtain ⟨g1, g2⟩ := one_lt_norm_bandPoint hp h
  constructor <;> intro he <;> have h' := congrArg Prod.fst he <;>
    simp only [bandMap, boxPlace, plumbMate] at h'
  · rw [h', add_comm (-4 : ℂ), neg_add_cancel_right] at g1
    exact not_lt.2 h1 g1
  · rw [h', sub_add_cancel_left, norm_neg] at g2
    refine not_lt.2 ?_ g2
    simp only [sheetFlip]
    split_ifs <;> simpa using h2

/-- **The handle less the twisted child is embedded in the self-plumbed disc.** -/
theorem injOn_comp_kinkPlace {X : Type*} [TopologicalSpace X] {n : ℤ} (hn : n = 1 ∨ n = -1)
    {K : ℂ × ℂ → X} (hK : IsPlumbed n K) : InjOn (fun w => K (kinkPlace n w)) (kinkBody n) := by
  intro w hw w' hw' h
  have he : kinkPlace n w = kinkPlace n w' := by
    rcases hK.eq_imp _ (mapsTo_kinkPlace hn hw) _ (mapsTo_kinkPlace hn hw') h with
      e | ⟨a, ha1, ha2, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩
    · exact e
    · rcases mem_kinkBody_cases hn hw' with ⟨b, h1, h2, hb, -⟩ | ⟨p, hp, hA, e, -, -, hb⟩
      · exact absurd (hb ▸ e2) (boxPlace_ne_plumbMate h1 ha2)
      · exact absurd (hb ▸ e2) (band_clear hp hA e ha1 ha2).2
    · rcases mem_kinkBody_cases hn hw with ⟨b, h1, h2, hb, -⟩ | ⟨p, hp, hA, e, -, -, hb⟩
      · exact absurd (hb ▸ e2) (boxPlace_ne_plumbMate h1 ha2)
      · exact absurd (hb ▸ e2) (band_clear hp hA e ha1 ha2).2
  have hmix : ∀ {p : ℝ × ℝ × ℝ} {e : ℂ} {z : ℂ × ℂ}, p ∈ stripA → ‖e‖ ≤ 1 → ‖z.1‖ ≤ 1 →
      ‖z.2‖ ≤ 1 → boxStage n (p, e) = boxBase n z →
      twistedStage n (p, e) = childCore false z := by
    intro p e z hp he hc hb heq
    obtain ⟨q, hq, f, hf, hqf⟩ := exists_twistedStage_eq_childCore n
      (eq_of_boxStage_eq_boxBase hn hp he (norm_pair_of_mem hc hb) heq) hb
    obtain ⟨-, hqA, h'⟩ := boxBase_eq_boxStage hn hc hb hq hf hqf.symm
    rw [injOn_boxStage hn ⟨hp, mem_closedBall_zero_iff.2 he⟩ ⟨hqA, mem_closedBall_zero_iff.2 hf⟩
      (heq.trans h'), hqf]
  rcases mem_kinkBody_cases hn hw with ⟨a, ha1, ha2, ha, hsrc⟩ | ⟨p, hp, hA, e, hbe, rfl, ha⟩ <;>
    rcases mem_kinkBody_cases hn hw' with
      ⟨a', ha1', ha2', ha', hsrc'⟩ | ⟨p', hp', hA', e', hbe', rfl, ha'⟩
  · have haa : a = a' := boxPlace_injective (ha.symm.trans (he.trans ha'))
    rcases hsrc with ⟨p, hp, e, hbe, rfl, hae⟩ | ⟨z, hzc, hzb, rfl, hae⟩ <;>
      rcases hsrc' with ⟨p', hp', e', hbe', rfl, hae'⟩ | ⟨z', hzc', hzb', rfl, hae'⟩ <;>
        rw [hae, hae'] at haa
    · rw [injOn_boxStage hn ⟨hp, mem_closedBall_zero_iff.2 hbe⟩
        ⟨hp', mem_closedBall_zero_iff.2 hbe'⟩ haa]
    · exact hmix hp hbe hzc' hzb' haa
    · exact (hmix hp' hbe' hzc hzb haa.symm).symm
    · rw [injOn_boxBase n (mem_closedBall_zero_iff.2 (norm_pair_of_mem hzc hzb))
        (mem_closedBall_zero_iff.2 (norm_pair_of_mem hzc' hzb')) haa]
  · exact absurd (ha'.symm.trans (he.symm.trans ha)) (band_clear hp' hA' e' ha1 ha2).1
  · exact absurd (ha.symm.trans (he.trans ha')) (band_clear hp hA e ha1' ha2').1
  · have hb := surface_cases hp hA
    have hb' := surface_cases hp' hA'
    have hz := bandMap_injective (n := n) (bandCoord_mem hb) (bandCoord_mem hb')
      (ha.symm.trans (he.trans ha'))
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hz
    rw [injOn_bandCoord hb hb' h1, show e = e' from h2]

/-! ### Continuity -/

theorem continuousOn_phaseTurns : ContinuousOn phaseTurns (sphere 0 1) := by
  have h0 : ∀ {α : ℂ}, α ∈ sphere (0 : ℂ) 1 → α ≠ 0 := fun h => ne_of_mem_sphere h one_ne_zero
  have hA : ContinuousOn (fun α : ℂ => (-α).arg / (2 * Real.pi))
      (sphere 0 1 ∩ {α | α.re ≤ 0}) := by
    refine ContinuousOn.div_const ?_ _
    intro α hα
    refine ((Complex.continuousAt_arg ?_).comp continuous_neg.continuousAt).continuousWithinAt
    rcases lt_or_eq_of_le (show α.re ≤ 0 from hα.2) with h | h
    · exact Or.inl (by simpa using h)
    · exact Or.inr fun e => h0 hα.1 (Complex.ext h (by simpa using e))
  have hB : ContinuousOn (fun α : ℂ => α.arg / (2 * Real.pi) + 1 / 2 -
      slabRamp (-α.im / (4 * max α.re (1 / 16)))) (sphere 0 1 ∩ {α | 0 ≤ α.re}) := by
    intro α hα
    have h1 : ContinuousAt (fun α : ℂ => α.arg / (2 * Real.pi) + 1 / 2) α := by
      refine ((Complex.continuousAt_arg ?_).div_const _).add continuousAt_const
      rcases lt_or_eq_of_le (show 0 ≤ α.re from hα.2) with h | h
      · exact Or.inl h
      · exact Or.inr fun e => h0 hα.1 (Complex.ext h.symm e)
    have h2 : Continuous fun α : ℂ => slabRamp (-α.im / (4 * max α.re (1 / 16))) := by
      have hd : Continuous fun α : ℂ => -α.im / (4 * max α.re (1 / 16)) :=
        Continuous.div (by fun_prop) (by fun_prop) fun α =>
          ne_of_gt (by linarith [le_max_right α.re (1 / 16)])
      unfold slabRamp
      fun_prop
    exact (h1.sub h2.continuousAt).continuousWithinAt
  have hC : ∀ α ∈ sphere (0 : ℂ) 1, α.re = 0 → α.arg / (2 * Real.pi) + 1 / 2 -
      slabRamp (-α.im / (4 * max α.re (1 / 16))) = (-α).arg / (2 * Real.pi) := by
    intro α hα hre
    have hπ := Real.pi_pos
    rw [hre, max_eq_right (by norm_num : (0 : ℝ) ≤ 1 / 16)]
    have hn : |α.im| = 1 := by
      have h1 := mem_sphere_zero_iff_norm.1 hα
      rwa [← Complex.abs_im_eq_norm.2 hre] at h1
    rcases (abs_eq zero_le_one).1 hn with e | e
    · rw [show α = Complex.I from Complex.ext hre e, Complex.arg_I, Complex.arg_neg_I, slabRamp,
        Complex.I_im, min_eq_left (by norm_num), max_eq_right zero_le_one]
      field_simp
      ring
    · rw [show α = -Complex.I from Complex.ext (by simpa using hre) (by simpa using e),
        Complex.arg_neg_I, neg_neg, Complex.arg_I, slabRamp, Complex.neg_im, Complex.I_im,
        max_eq_left (min_le_of_right_le (by norm_num))]
      field_simp
      ring
  have hc : IsClosed (sphere (0 : ℂ) 1) := isClosed_sphere
  refine ((hA.congr fun α hα => ?_ : ContinuousOn phaseTurns _).union_of_isClosed
    (hB.congr fun α hα => ?_ : ContinuousOn phaseTurns _)
    (hc.inter (isClosed_le Complex.continuous_re continuous_const))
    (hc.inter (isClosed_le continuous_const Complex.continuous_re))).mono fun α hα =>
      (le_total α.re 0).imp (fun h => ⟨hα, h⟩) fun h => ⟨hα, h⟩
  · rw [phaseTurns, if_pos (show α.re ≤ 0 from hα.2)]
  · rcases lt_or_eq_of_le (show 0 ≤ α.re from hα.2) with h | h
    · rw [phaseTurns, if_neg (not_le.2 h)]
    · rw [phaseTurns, if_pos h.ge]
      exact (hC α hα.1 h.symm).symm

theorem continuous_childSpin (n : ℤ) : Continuous (childSpin n) := by
  have hg : Continuous fun c : ℂ => ‖c‖ * phaseTurns (-Complex.I * (‖c‖⁻¹ • c)) := by
    obtain ⟨C, hC⟩ := ((isCompact_sphere (0 : ℂ) 1).image_of_continuousOn
      continuousOn_phaseTurns).isBounded.exists_norm_le
    have hsph : ∀ {c : ℂ}, c ≠ 0 → -Complex.I * (‖c‖⁻¹ • c) ∈ sphere (0 : ℂ) 1 := fun hc => by
      rw [mem_sphere_zero_iff_norm, norm_mul, norm_neg, Complex.norm_I, norm_smul, norm_inv,
        norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hc), one_mul]
    rw [continuous_iff_continuousAt]
    intro c
    rcases eq_or_ne c 0 with rfl | hc
    · rw [ContinuousAt, norm_zero, zero_mul]
      refine squeeze_zero_norm (fun x => ?_)
        (show Filter.Tendsto (fun x : ℂ => ‖x‖ * |C|) (nhds 0) (nhds 0) by
          simpa [Pi.mul_def] using
            (continuous_norm.mul (continuous_const (y := |C|))).tendsto (0 : ℂ))
      rcases eq_or_ne x 0 with rfl | hx
      · simp
      · rw [norm_mul, norm_norm]
        exact mul_le_mul_of_nonneg_left
          ((hC _ ⟨_, hsph hx, rfl⟩).trans (le_abs_self C)) (norm_nonneg _)
    · refine continuous_norm.continuousAt.mul ?_
      refine ContinuousOn.continuousAt (s := ({0}ᶜ : Set ℂ)) ?_ (isOpen_compl_singleton.mem_nhds hc)
      exact continuousOn_phaseTurns.comp (continuousOn_const.mul
        ((continuous_norm.continuousOn.inv₀ fun x hx => norm_ne_zero_iff.2 hx).smul
          continuousOn_id)) fun x hx => hsph hx
  exact (continuous_const.mul continuous_fst).prodMk ((continuous_const.mul
    (continuous_unitPoint.comp (hg.comp continuous_fst))).mul
      ((continuous_fibreSign n).comp continuous_snd.neg))

theorem continuousOn_boxStage {n : ℤ} (hn : n = 1 ∨ n = -1) :
    ContinuousOn (boxStage n) (stripA ×ˢ closedBall 0 1) := by
  have hs : Continuous fun z : (ℝ × ℝ × ℝ) × ℂ => square z.2 :=
    continuous_square.comp continuous_snd
  have hY : Continuous fun z : (ℝ × ℝ × ℝ) × ℂ => boxHeight z.1.2.1 :=
    continuous_boxHeight.comp continuous_fst.snd.fst
  have hl : Continuous fun z : (ℝ × ℝ × ℝ) × ℂ =>
      stageLevel (boxHeight z.1.2.1) (square z.2).1 := by
    unfold stageLevel faceLevel
    fun_prop
  have hv : ContinuousOn (fun z : (ℝ × ℝ × ℝ) × ℂ => boxPoint (boxHeight z.1.2.1)
      (stageLevel (boxHeight z.1.2.1) (square z.2).1, n * (square z.2).2))
      (stripA ×ˢ closedBall 0 1) := by
    refine continuousOn_boxPoint.comp (f := fun z : (ℝ × ℝ × ℝ) × ℂ => (boxHeight z.1.2.1,
      stageLevel (boxHeight z.1.2.1) (square z.2).1, (n : ℝ) * (square z.2).2))
      (hY.prodMk (hl.prodMk (continuous_const.mul hs.snd))).continuousOn fun z hz => ?_
    obtain ⟨h1, h2⟩ := stage_bounds hn hz.1 (mem_closedBall_zero_iff.1 hz.2)
    exact ⟨h2, h1⟩
  have hα : ContinuousOn (fun z : (ℝ × ℝ × ℝ) × ℂ => stripPhase z.1)
      (stripA ×ˢ closedBall 0 1) :=
    continuousOn_stripPhase.comp continuous_fst.continuousOn fun z hz => hz.1
  exact (continuous_boxTurn n).comp_continuousOn ((hα.mul hv.fst).prodMk (hα.mul hv.snd))

theorem continuousOn_bandCoord : ContinuousOn bandCoord (swap ⁻¹' outerA) := by
  refine ContinuousOn.prodMk ?_ (Continuous.continuousOn (by fun_prop))
  refine (continuousOn_const.mul ?_).div_const _
  intro p hp
  have hm := bandCoord_mem hp
  have hne : (-stripPhase (swap p)) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff_arg]
    refine ⟨fun e => ?_, neg_ne_zero.2 (norm_ne_zero_iff.1 (by
      rw [norm_stripPhase hp.1]; exact one_ne_zero))⟩
    have h3 := hm.1.1
    have hd : 0 < Real.pi - Real.arctan 4 := by
      linarith [Real.arctan_lt_pi_div_two 4, Real.pi_pos]
    simp only [bandCoord, e, le_div_iff₀ hd] at h3
    nlinarith [arctan_four_pos]
  exact (Complex.continuousAt_arg hne).comp_continuousWithinAt
    (f := fun q => -stripPhase (swap q))
    ((continuousOn_stripPhase.comp SaddleBlock.continuous_swap.continuousOn
      fun q hq => hq.1).neg p hp)

theorem continuousOn_comp_stagePlace {X : Type*} [TopologicalSpace X] {n : ℤ}
    (hn : n = 1 ∨ n = -1) {K : ℂ × ℂ → X} (hK : IsPlumbed n K) :
    ContinuousOn (fun z => K (stagePlace n z)) (surface ×ˢ closedBall 0 1) := by
  have h1 : ContinuousOn (fun z => K (boxPlace (boxStage n z))) (stripA ×ˢ closedBall 0 1) :=
    hK.continuousOn.comp ((Continuous.prodMk (by fun_prop) (by fun_prop) :
      Continuous boxPlace).comp_continuousOn (continuousOn_boxStage hn)) fun z hz => by
        obtain ⟨g1, g2⟩ := norm_boxStage_le hn hz.1 (mem_closedBall_zero_iff.1 hz.2)
        exact mem_domain_boxPlace g1 g2
  have h2 : ContinuousOn (fun z => K (bandMap n (bandCoord z.1, z.2)))
      ((swap ⁻¹' outerA) ×ˢ closedBall 0 1) :=
    hK.continuousOn.comp ((continuousOn_bandMap n).comp
      (((continuousOn_bandCoord.comp continuous_fst.continuousOn fun z hz => hz.1).prodMk
        continuous_snd.continuousOn)) fun z hz =>
          ⟨⟨(bandCoord_mem hz.1).1, mem_univ _⟩, mem_univ _⟩) fun z hz =>
            mem_domain_bandMap n hz.1 (mem_closedBall_zero_iff.1 hz.2)
  have hc : IsClosed (swap ⁻¹' outerA) :=
    (isClosed_stripA.inter (isClosed_le (continuous_snd.snd.add continuous_const)
      continuous_fst.abs)).preimage SaddleBlock.continuous_swap
  refine ((h1.congr fun z hz => ?_).union_of_isClosed (h2.congr fun z hz => ?_)
    (isClosed_stripA.prod isClosed_closedBall) (hc.prod isClosed_closedBall)).mono fun z hz => ?_
  · show K (stagePlace n z) = _
    rw [stagePlace, if_pos hz.1]
  · show K (stagePlace n z) = _
    rw [stagePlace]
    split_ifs with hA
    · obtain ⟨g1, g2⟩ := norm_boxStage_le hn hA (mem_closedBall_zero_iff.1 hz.2)
      show K _ = K (bandMap n (bandCoord z.1, z.2))
      rcases bandMap_end hn hA hz.1 z.2 with e | e <;> rw [e]
      exact hK.plumbed _ g1 g2
    · rfl
  · by_cases hA : z.1 ∈ stripA
    · exact Or.inl ⟨hA, hz.2⟩
    · exact Or.inr ⟨surface_cases hz.1 hA, hz.2⟩

theorem kinkBody_isClosed_parts (n : ℤ) :
    IsCompact (twistedStage n '' (surface ×ˢ closedBall 0 1)) ∧
      IsCompact (childCore false '' (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1)) :=
  ⟨(isCompact_surface.prod (isCompact_closedBall _ _)).image_of_continuousOn
      (continuousOn_twistedStage n),
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).image
      (continuous_childCore false)⟩

/-- **The embedding is continuous.** -/
theorem continuousOn_comp_kinkPlace {X : Type*} [TopologicalSpace X] {n : ℤ}
    (hn : n = 1 ∨ n = -1) {K : ℂ × ℂ → X} (hK : IsPlumbed n K) :
    ContinuousOn (fun w => K (kinkPlace n w)) (kinkBody n) := by
  obtain ⟨hc1, hc2⟩ := kinkBody_isClosed_parts n
  have h1 : ContinuousOn (fun w => K (kinkPlace n w))
      (twistedStage n '' (surface ×ˢ closedBall 0 1)) := by
    refine ((continuousOn_comp_stagePlace hn hK).comp (Port.continuousOn_invFunOn
      (isCompact_surface.prod (isCompact_closedBall _ _)) (continuousOn_twistedStage n)
      (injOn_twistedStage n)) fun w hw => Function.invFunOn_mem hw).congr ?_
    rintro _ ⟨⟨p, e⟩, hz, rfl⟩
    show K _ = K _
    rw [(injOn_twistedStage n).leftInvOn_invFunOn hz,
      kinkPlace_twistedStage hn hz.1 (mem_closedBall_zero_iff.1 hz.2)]
  have h2 : ContinuousOn (fun w => K (kinkPlace n w))
      (childCore false '' (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1)) := by
    have hb : ContinuousOn (fun z => K (boxPlace (boxBase n z)))
        (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1) := by
      refine hK.continuousOn.comp ((Continuous.prodMk (by fun_prop) (by fun_prop) :
        Continuous boxPlace).comp_continuousOn ((continuous_boxTurn n).comp_continuousOn
          (continuousOn_boxChild.comp (continuous_childSpin n).continuousOn fun z hz => ?_)))
        fun z hz => ?_
      · obtain ⟨a, b⟩ := mem_handle_fibre hz
        rw [mem_closedBall_zero_iff, norm_childSpin]
        exact norm_pair_of_mem a b
      · obtain ⟨a, b⟩ := mem_handle_fibre hz
        obtain ⟨g1, g2⟩ := norm_boxBase_le n (norm_pair_of_mem a b)
        exact mem_domain_boxPlace g1 g2
    refine (hb.comp (Port.continuousOn_invFunOn
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
      (continuous_childCore false).continuousOn (injOn_childCore false)) fun w hw =>
        Function.invFunOn_mem hw).congr ?_
    rintro _ ⟨z, hz, rfl⟩
    show K _ = K _
    obtain ⟨a, b⟩ := mem_handle_fibre hz
    rw [(injOn_childCore false).leftInvOn_invFunOn hz, kinkPlace_childCore n a b]
  exact h1.union_of_isClosed h2 hc1.isClosed hc2.isClosed

end

end StageHandle

end DiscEmbedding

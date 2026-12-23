/-
The two circles of a cancelling pair in the model of a birth.
-/
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.BirthHandle
import Canon.Surface.CrossOnce
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The circles of a birth in the model

In the model `u ^ 3 / 3 - u + v ^ 2 - w ^ 2` the two critical points `(±1, 0, 0)` have the values
`∓ 2 / 3`.  The oval `w = 0`, `u ≥ 0` of the level `0` bounds in the half plane a disc over which
the function rises from its value at `(1, 0, 0)`, and the oval `v = 0`, `u ≤ 0` one over which it
falls from its value at `(-1, 0, 0)`.  The two ovals cross once in the level, at the origin.

## Main definitions

* `BordismPresentation.Surgery.BirthCancel.upperDisc`, `lowerDisc`: the two discs.
* `BordismPresentation.Surgery.BirthCancel.levelWindow`: the chart of the level around the origin.

## Main results

* `crossOnce_ovals`: the boundaries cross once in the level.
* `neg_two_thirds_lt_height_upperDisc`, `height_flip`: the values on the discs.
* `injOn_centreShift`: the disc moved so that the origin is at the centre.
-/

open Set Metric Real
open scoped ContDiff Topology
open Canon.BirthModel

noncomputable section

namespace BordismPresentation.Surgery.BirthCancel

/-- The disc over which the model rises from the first critical point. -/
def upperDisc (z : ℂ) : Space := ovalDisc 1 1 z

/-- The disc over which the model falls from the second critical point. -/
def lowerDisc (z : ℂ) : Space := ovalDisc (-1) 2 z

/-- The parameter of the critical point in either disc. -/
def discCentre : ℂ := ((2 / √3 - 1 : ℝ) : ℂ)

/-- The exchange `(u, v, w) ↦ (-u, w, v)`, which reverses the sign of the model. -/
def flip (p : Space) : Space := !₂[-p 0, p 2, p 1]

theorem continuous_flip : Continuous flip := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

theorem flip_flip (p : Space) : flip (flip p) = p := by
  ext i; fin_cases i <;> simp [flip]

/-- The lower disc is the upper one flipped. -/
theorem lowerDisc_eq (z : ℂ) : lowerDisc z = flip (upperDisc z) := by
  ext i
  fin_cases i <;> simp [lowerDisc, upperDisc, flip, ovalDisc]

theorem cutoff_flip (p : Space) : cutoff (flip p) = cutoff p := by
  simp [cutoff, flip, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  ring_nf

/-- The flip reverses the sign of the model. -/
theorem height_flip (m : ℝ) (p : Space) : height 1 (-1) m (flip p) = -height 1 (-1) m p := by
  have h : coeff m (flip p) = coeff m p := by simp only [coeff, cutoff_flip]
  have e0 : flip p 0 = -p 0 := by simp [flip]
  have e1 : flip p 1 = p 2 := by simp [flip]
  have e2 : flip p 2 = p 1 := by simp [flip]
  simp only [height, h, e0, e1, e2]
  ring

/-- Inside the cut-off the model is the polynomial. -/
theorem height_eq {p : Space} (hp : ‖p‖ ≤ 32) :
    height 1 (-1) 0 p = p 0 ^ 3 / 3 - p 0 + p 1 ^ 2 - p 2 ^ 2 := by
  rw [height, coeff, cutoff_eq_one (by nlinarith [norm_nonneg p])]
  ring

theorem norm_upperDisc_le (z : ℂ) : ‖upperDisc z‖ ≤ 8 := norm_ovalDisc_le (by norm_num) 1 z

theorem norm_lowerDisc_le (z : ℂ) : ‖lowerDisc z‖ ≤ 8 := norm_ovalDisc_le (by norm_num) 2 z

theorem contDiff_upperDisc : ContDiff ℝ ∞ upperDisc := contDiff_ovalDisc 1 1

theorem contDiff_lowerDisc : ContDiff ℝ ∞ lowerDisc := contDiff_ovalDisc (-1) 2

/-- The coordinates of a point of the closed upper disc. -/
theorem upperDisc_apply {z : ℂ} (hz : ‖z‖ ≤ 1) :
    upperDisc z 0 = √3 / 2 * (1 + z.re) ∧ upperDisc z 1 = z.im * √(ovalWidth z.re) ∧
      upperDisc z 2 = 0 := by
  have e : squash z = z := squash_eq_self (by nlinarith [norm_nonneg z])
  refine ⟨?_, ?_, ovalDisc_apply_of_ne (by decide) (by decide)⟩
  · rw [upperDisc, ovalDisc_apply_zero (by decide), e, one_mul]
  · rw [upperDisc, ovalDisc_apply_self (by decide), e]

theorem upperDisc_zero_nonneg {z : ℂ} (hz : ‖z‖ ≤ 1) : 0 ≤ upperDisc z 0 := by
  rw [(upperDisc_apply hz).1]
  have := abs_le.1 ((Complex.abs_re_le_norm z).trans hz)
  exact mul_nonneg (by positivity) (by linarith)

theorem norm_discCentre_lt_half : ‖discCentre‖ < 1 / 2 := by
  rw [discCentre, Complex.norm_real, Real.norm_eq_abs, abs_lt]
  have h1 : (3 : ℝ) / 2 < √3 :=
    (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have h2 : √3 < 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  constructor
  · linarith [show 1 < 2 / √3 by rw [lt_div_iff₀ (by linarith)]; linarith]
  · linarith [show 2 / √3 < 3 / 2 by rw [div_lt_iff₀ (by linarith)]; linarith]

theorem norm_discCentre_lt : ‖discCentre‖ < 1 :=
  norm_discCentre_lt_half.trans one_half_lt_one

/-- The centre of the upper disc is the first critical point. -/
theorem upperDisc_discCentre : upperDisc discCentre = axisPoint 1 := by
  obtain ⟨h0, h1, h2⟩ := upperDisc_apply norm_discCentre_lt.le
  have e : discCentre.re = 2 / √3 - 1 ∧ discCentre.im = 0 := ⟨rfl, rfl⟩
  ext i
  fin_cases i
  · change upperDisc discCentre 0 = 1
    rw [h0, e.1]
    field_simp
    ring
  · change upperDisc discCentre 1 = 0
    rw [h1, e.2, zero_mul]
  · exact h2

/-- The centre of the lower disc is the second critical point. -/
theorem lowerDisc_discCentre : lowerDisc discCentre = axisPoint (-1) := by
  rw [lowerDisc_eq, upperDisc_discCentre]
  ext i; fin_cases i <;> simp [flip, axisPoint]

/-- On the upper disc the model is above the value of its centre, elsewhere strictly. -/
theorem neg_two_thirds_lt_height_upperDisc {z : ℂ} (hz : ‖z‖ ≤ 1) (h : z ≠ discCentre) :
    -(2 / 3) < height 1 (-1) 0 (upperDisc z) := by
  obtain ⟨h0, h1, h2⟩ := upperDisc_apply hz
  have hu := upperDisc_zero_nonneg hz
  rw [height_eq (by linarith [norm_upperDisc_le z]), h2]
  by_contra hc
  set u := upperDisc z 0
  set v := upperDisc z 1
  have hq : 0 ≤ (u - 1) ^ 2 * (u + 2) := mul_nonneg (sq_nonneg _) (by linarith)
  have hsum : (u - 1) ^ 2 * (u + 2) + 3 * v ^ 2 ≤ 0 := by nlinarith
  have hv : v = 0 := sq_eq_zero_iff.1 (le_antisymm (by nlinarith) (sq_nonneg v))
  have hu1 : (u - 1) ^ 2 * (u + 2) = 0 := le_antisymm (by nlinarith [sq_nonneg v]) hq
  have hu2 : u = 1 := by
    rcases mul_eq_zero.1 hu1 with e | e
    · linarith [sq_eq_zero_iff.1 e]
    · linarith
  refine h (Complex.ext ?_ ?_)
  · have h3 : 0 < √3 := by positivity
    rw [show discCentre.re = 2 / √3 - 1 from rfl]
    rw [hu2] at h0
    field_simp at h0 ⊢
    linarith
  · rw [show discCentre.im = 0 from rfl]
    have hw : 0 < √(ovalWidth z.re) := Real.sqrt_pos.2
      (ovalWidth_pos (((Complex.abs_re_le_norm z).trans hz).trans (by norm_num)))
    rw [hv] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_right hw.ne'

/-- The boundary of the upper disc lies in the level `0`. -/
theorem height_upperDisc_circle (z : Circle) : height 1 (-1) 0 (upperDisc z) = 0 := by
  rw [upperDisc, height_ovalDisc (by norm_num) (Or.inl ⟨rfl, rfl⟩) _, squash_eq_self
    (by rw [Circle.norm_coe]; norm_num), Circle.norm_coe]
  ring

/-- The boundary of the lower disc lies in the level `0`. -/
theorem height_lowerDisc_circle (z : Circle) : height 1 (-1) 0 (lowerDisc z) = 0 := by
  rw [lowerDisc_eq, height_flip, height_upperDisc_circle, neg_zero]

/-- The level `0` of the model inside the cut-off. -/
def modelLevel : Set Space := {p | ‖p‖ < 32 ∧ height 1 (-1) 0 p = 0}

theorem upperDisc_mem_modelLevel (z : Circle) : upperDisc z ∈ modelLevel :=
  ⟨by linarith [norm_upperDisc_le z], height_upperDisc_circle z⟩

theorem lowerDisc_mem_modelLevel (z : Circle) : lowerDisc z ∈ modelLevel :=
  ⟨by linarith [norm_lowerDisc_le z], height_lowerDisc_circle z⟩

/-- The boundary of the upper disc as a circle of the level. -/
def upperOval (z : Circle) : modelLevel := ⟨upperDisc z, upperDisc_mem_modelLevel z⟩

/-- The boundary of the lower disc as a circle of the level. -/
def lowerOval (z : Circle) : modelLevel := ⟨lowerDisc z, lowerDisc_mem_modelLevel z⟩

theorem flip_mem_modelLevel {p : Space} (hp : p ∈ modelLevel) : flip p ∈ modelLevel := by
  refine ⟨?_, by rw [height_flip, hp.2, neg_zero]⟩
  have e : ‖flip p‖ = ‖p‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, flip]
    ring
  rw [e]; exact hp.1

/-- The points of the upper oval are the points of the level with `w = 0` and `u ≥ 0`. -/
theorem mem_range_upperOval (p : modelLevel) :
    p ∈ range upperOval ↔ p.1 2 = 0 ∧ 0 ≤ p.1 0 := by
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨(upperDisc_apply (Circle.norm_coe z).le).2.2,
      upperDisc_zero_nonneg (Circle.norm_coe z).le⟩
  rintro ⟨hw, hu⟩
  obtain ⟨⟨x, hx, hh⟩, rfl⟩ : ∃ q : modelLevel, q = p := ⟨p, rfl⟩
  simp only at hw hu
  rw [height_eq hx.le, hw] at hh
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hv : x 1 ^ 2 = x 0 * (1 - x 0 ^ 2 / 3) := by linarith
  have hu3 : x 0 ^ 2 ≤ 3 := by
    rcases hu.lt_or_eq with h | h
    · nlinarith [sq_nonneg (x 1)]
    · rw [← h]; norm_num
  have hu4 : x 0 ≤ √3 := (Real.le_sqrt hu (by norm_num)).2 hu3
  set r := 2 / √3 * x 0 - 1
  have hr : |r| ≤ 1 := by
    have h0 : 0 ≤ 2 / √3 * x 0 := mul_nonneg (by positivity) hu
    have h2 : 2 / √3 * x 0 ≤ 2 :=
      (mul_le_mul_of_nonneg_left hu4 (by positivity)).trans_eq (div_mul_cancel₀ _ (by positivity))
    rw [abs_le]; constructor <;> simp only [r] <;> linarith
  have hw0 : 0 < ovalWidth r := ovalWidth_pos (hr.trans (by norm_num))
  set z : ℂ := ⟨r, x 1 / √(ovalWidth r)⟩
  have hn : ‖z‖ = 1 := by
    have e : r ^ 2 + (x 1 / √(ovalWidth r)) ^ 2 = 1 := by
      have hwr : ovalWidth r * (1 - r ^ 2) = x 1 ^ 2 := by
        rw [hv]
        simp only [r, ovalWidth]
        field_simp
        linear_combination (norm := ring_nf) (8 * x 0 ^ 3) * h3
      rw [div_pow, Real.sq_sqrt hw0.le, ← hwr, mul_div_cancel_left₀ _ hw0.ne']
      ring
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_apply]
    simp only [z]; linear_combination e
  refine ⟨⟨z, mem_sphere_zero_iff_norm.2 hn⟩, Subtype.ext ?_⟩
  change upperDisc z = x
  obtain ⟨h0, h1, h2⟩ := upperDisc_apply hn.le
  ext i
  fin_cases i
  · change upperDisc z 0 = x 0
    rw [h0]
    simp only [z, r]
    field_simp
    ring
  · change upperDisc z 1 = x 1
    rw [h1]
    simp only [z]
    rw [div_mul_cancel₀ _ (Real.sqrt_pos.2 hw0).ne']
  · exact h2.trans hw.symm

/-- The points of the lower oval are the points of the level with `v = 0` and `u ≤ 0`. -/
theorem mem_range_lowerOval (p : modelLevel) :
    p ∈ range lowerOval ↔ p.1 1 = 0 ∧ p.1 0 ≤ 0 := by
  have key : p ∈ range lowerOval ↔
      (⟨flip p.1, flip_mem_modelLevel p.2⟩ : modelLevel) ∈ range upperOval := by
    refine exists_congr fun z => ?_
    simp only [Subtype.ext_iff, upperOval, lowerOval, lowerDisc_eq]
    exact ⟨fun h => by rw [← h, flip_flip], fun h => by rw [h, flip_flip]⟩
  rw [key, mem_range_upperOval]
  simp [flip]

/-- The increasing coordinate `u ↦ u - u ^ 3 / 3` on the segment between the critical points. -/
theorem exists_solve {t : ℝ} (ht : |t| ≤ 1 / 4) : ∃ u, |u| ≤ 1 / 2 ∧ u - u ^ 3 / 3 = t := by
  obtain ⟨u, hu, hut⟩ := intermediate_value_Icc (show (-1 / 2 : ℝ) ≤ 1 / 2 by norm_num)
    (f := fun u : ℝ => u - u ^ 3 / 3) (by fun_prop)
    (show t ∈ Icc _ _ from ⟨by norm_num; linarith [(abs_le.1 ht).1],
      by norm_num; linarith [(abs_le.1 ht).2]⟩)
  exact ⟨u, abs_le.2 ⟨by linarith [hu.1], hu.2⟩, hut⟩

theorem strictMonoOn_solve :
    StrictMonoOn (fun u : ℝ => u - u ^ 3 / 3) (Icc (-1 / 2) (1 / 2)) := fun a ha b hb hab => by
  have ha1 := ha.1; have ha2 := ha.2; have hb1 := hb.1; have hb2 := hb.2
  nlinarith [sub_pos.2 hab, mul_pos (sub_pos.2 hab) (show (0 : ℝ) < 3 - (a * a + a * b + b * b) by
    nlinarith)]

/-- The window of the level around the origin. -/
def levelWindow : Set modelLevel :=
  {p | |p.1 0| < 1 / 2 ∧ |p.1 1| < 1 / 4 ∧ |p.1 2| < 1 / 4}

theorem isOpen_levelWindow : IsOpen levelWindow := by
  have h : ∀ i, Continuous fun p : modelLevel => |p.1 i| := fun i =>
    continuous_abs.comp ((PiLp.continuous_apply 2 _ i).comp continuous_subtype_val)
  exact (isOpen_lt (h 0) continuous_const).inter
    ((isOpen_lt (h 1) continuous_const).inter (isOpen_lt (h 2) continuous_const))

/-- The point of the level over `(a, b)` in the plane of `v` and `w`. -/
theorem exists_window {a b : ℝ} (ha : |a| ≤ 1 / 4) (hb : |b| ≤ 1 / 4) :
    ∃ u, |u| < 1 / 2 ∧ (!₂[u, a, b] : Space) ∈ modelLevel := by
  have h1 : a ^ 2 ≤ 1 / 16 := by nlinarith [abs_nonneg a, sq_abs a]
  have h2 : b ^ 2 ≤ 1 / 16 := by nlinarith [abs_nonneg b, sq_abs b]
  have hab : |a ^ 2 - b ^ 2| ≤ 1 / 4 :=
    abs_le.2 ⟨by nlinarith [sq_nonneg a], by nlinarith [sq_nonneg b]⟩
  obtain ⟨u, hu, hut⟩ := exists_solve hab
  have hu' : |u| < 1 / 2 := hu.lt_of_ne fun h => by
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2)).1 h with rfl | rfl <;>
      norm_num at hut <;> linarith [(abs_le.1 hab).1, (abs_le.1 hab).2]
  have hn : ‖(!₂[u, a, b] : Space)‖ < 32 := by
    have : ‖(!₂[u, a, b] : Space)‖ ^ 2 < 32 ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      nlinarith [sq_abs u, abs_nonneg u]
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) this
  refine ⟨u, hu', hn, ?_⟩
  rw [height_eq hn.le]
  simp
  linarith

theorem isEmbedding_arctan : Topology.IsEmbedding Real.arctan :=
  Topology.IsEmbedding.subtypeVal.comp Real.tanOrderIso.symm.toHomeomorph.isEmbedding

/-- The window is a plane, with the two coordinate axes on the two ovals. -/
theorem exists_levelChart : ∃ φ : ℝ × ℝ → modelLevel, Topology.IsOpenEmbedding φ ∧
    range φ = levelWindow ∧
    ∀ q : ℝ × ℝ, (φ q).1 1 = Real.arctan q.1 / (2 * π) ∧ (φ q).1 2 = Real.arctan q.2 / (2 * π) := by
  let Q : Set (ℝ × ℝ) := Icc (-1 / 4) (1 / 4) ×ˢ Icc (-1 / 4) (1 / 4)
  let K : Set Space := {p | p ∈ modelLevel ∧ |p 0| ≤ 1 / 2 ∧ (p 1, p 2) ∈ Q}
  have hc : ∀ i, Continuous fun p : Space => p i := fun i => PiLp.continuous_apply 2 _ i
  have hnorm : ∀ p : Space, |p 0| ≤ 1 / 2 → (p 1, p 2) ∈ Q → ‖p‖ ≤ 1 := fun p h0 hQ => by
    have h1 := abs_le.1 h0
    obtain ⟨⟨a, a'⟩, ⟨b, b'⟩⟩ := hQ
    have : ‖p‖ ^ 2 ≤ 1 ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      nlinarith
    exact le_of_pow_le_pow_left₀ two_ne_zero zero_le_one this
  have hK : K = closedBall 0 1 ∩ ({p | height 1 (-1) 0 p = 0} ∩
      ({p | |p 0| ≤ 1 / 2} ∩ (fun p : Space => (p 1, p 2)) ⁻¹' Q)) := by
    ext p
    exact ⟨fun h => ⟨mem_closedBall_zero_iff.2 (hnorm p h.2.1 h.2.2), h.1.2, h.2.1, h.2.2⟩,
      fun h => ⟨⟨(mem_closedBall_zero_iff.1 h.1).trans_lt (by norm_num), h.2.1⟩, h.2.2.1,
        h.2.2.2⟩⟩
  have hKc : IsCompact K := by
    rw [hK]
    exact (isCompact_closedBall _ _).inter_right
      ((isClosed_eq (contDiff_height 1 (-1) 0).continuous continuous_const).inter
        ((isClosed_le (continuous_abs.comp (hc 0)) continuous_const).inter
          ((isClosed_Icc.prod isClosed_Icc).preimage ((hc 1).prodMk (hc 2)))))
  have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
  let P : K → Q := fun p => ⟨(p.1 1, p.1 2), p.2.2.2⟩
  have hQ : ∀ x : Q, |x.1.1| ≤ 1 / 4 ∧ |x.1.2| ≤ 1 / 4 := fun x =>
    ⟨abs_le.2 ⟨by linarith [x.2.1.1], x.2.1.2⟩, abs_le.2 ⟨by linarith [x.2.2.1], x.2.2.2⟩⟩
  have hlevel : ∀ p : K, p.1 0 ^ 3 / 3 - p.1 0 + p.1 1 ^ 2 - p.1 2 ^ 2 = 0 := fun p =>
    (height_eq p.2.1.1.le).symm.trans p.2.1.2
  have hinj : Function.Injective P := fun p q h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj (congrArg Subtype.val h)
    have : p.1 0 = q.1 0 := strictMonoOn_solve.injOn
      ⟨by linarith [(abs_le.1 p.2.2.1).1], (abs_le.1 p.2.2.1).2⟩
      ⟨by linarith [(abs_le.1 q.2.2.1).1], (abs_le.1 q.2.2.1).2⟩ (by
        have ep := hlevel p; have eq := hlevel q
        change p.1 1 = q.1 1 at h1; change p.1 2 = q.1 2 at h2
        rw [h1, h2] at ep
        simp only; linarith)
    refine Subtype.ext (PiLp.ext fun i => ?_)
    fin_cases i <;> assumption
  have hsurj : ∀ x : Q, ∃ p : K, P p = x ∧ |p.1 0| < 1 / 2 := fun x => by
    obtain ⟨u, hu, hp⟩ := exists_window (hQ x).1 (hQ x).2
    exact ⟨⟨!₂[u, x.1.1, x.1.2], hp, by simpa using hu.le, by simp⟩,
      Subtype.ext (by simp [P]), by simpa using hu⟩
  let e : K ≃ₜ Q := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective P ⟨hinj, fun x => (hsurj x).imp fun p hp => hp.1⟩)
    (Continuous.subtype_mk (((hc 1).comp continuous_subtype_val).prodMk
      ((hc 2).comp continuous_subtype_val)) _)
  have hπ : 0 < 2 * π := by positivity
  have hs : ∀ a : ℝ, |Real.arctan a / (2 * π)| < 1 / 4 := fun a => by
    rw [abs_div, abs_of_pos hπ, div_lt_iff₀ hπ]
    have h1 := Real.neg_pi_div_two_lt_arctan a
    have h2 := Real.arctan_lt_pi_div_two a
    rw [abs_lt]; constructor <;> linarith
  let σ : ℝ × ℝ → Q := fun q => ⟨(Real.arctan q.1 / (2 * π), Real.arctan q.2 / (2 * π)),
    ⟨by linarith [(abs_lt.1 (hs q.1)).1], (abs_lt.1 (hs q.1)).2.le⟩,
    ⟨by linarith [(abs_lt.1 (hs q.2)).1], (abs_lt.1 (hs q.2)).2.le⟩⟩
  have hone : Topology.IsEmbedding fun a : ℝ => Real.arctan a / (2 * π) :=
    (Homeomorph.mulRight₀ (2 * π)⁻¹ (inv_ne_zero hπ.ne')).isEmbedding.comp isEmbedding_arctan
  have hσ : Topology.IsEmbedding σ := (hone.prodMap hone).codRestrict Q _
  let φ : ℝ × ℝ → modelLevel := fun q => ⟨(e.symm (σ q)).1, (e.symm (σ q)).2.1⟩
  have hφe : Topology.IsEmbedding φ := by
    have hval : Topology.IsEmbedding fun k : K => (⟨k.1, k.2.1⟩ : modelLevel) :=
      Topology.IsEmbedding.inclusion (fun p hp => hp.1 : K ⊆ modelLevel)
    exact hval.comp (e.symm.isEmbedding.comp hσ)
  have hφ : ∀ q, ((φ q).1 1, (φ q).1 2) = (σ q).1 := fun q =>
    congrArg Subtype.val (e.apply_symm_apply (σ q))
  have hr : range φ = levelWindow := by
    refine Subset.antisymm ?_ fun p hp => ?_
    · rintro _ ⟨q, rfl⟩
      obtain ⟨h1, h2⟩ := Prod.mk.inj (hφ q)
      obtain ⟨p, hp, hu⟩ := hsurj (σ q)
      have he : e.symm (σ q) = p := e.symm_apply_eq.2 hp.symm
      exact ⟨by simpa only [φ, he] using hu, h1 ▸ hs q.1, h2 ▸ hs q.2⟩
    · obtain ⟨h0, h1, h2⟩ := hp
      let k : K := ⟨p.1, p.2, h0.le, ⟨by linarith [(abs_lt.1 h1).1], (abs_lt.1 h1).2.le⟩,
        ⟨by linarith [(abs_lt.1 h2).1], (abs_lt.1 h2).2.le⟩⟩
      have hb : ∀ {x : ℝ}, |x| < 1 / 4 → x * (2 * π) ∈ Ioo (-(π / 2)) (π / 2) := fun {x} hx => by
        obtain ⟨a, b⟩ := abs_lt.1 hx
        constructor <;> nlinarith [Real.pi_pos]
      refine ⟨(Real.tan (p.1 1 * (2 * π)), Real.tan (p.1 2 * (2 * π))), ?_⟩
      have : σ (Real.tan (p.1 1 * (2 * π)), Real.tan (p.1 2 * (2 * π))) = e k := by
        refine Subtype.ext (Prod.ext ?_ ?_)
        · simp only [σ, Real.arctan_tan (hb h1).1 (hb h1).2, mul_div_cancel_right₀ _ hπ.ne']
          rfl
        · simp only [σ, Real.arctan_tan (hb h2).1 (hb h2).2, mul_div_cancel_right₀ _ hπ.ne']
          rfl
      simp only [φ, this, e.symm_apply_apply]
      rfl
  exact ⟨φ, ⟨hφe, hr ▸ isOpen_levelWindow⟩, hr, fun q => Prod.mk.inj (hφ q)⟩

/-- In the window the sign of `u` is that of `v ^ 2 - w ^ 2`. -/
theorem zero_le_fst_iff {p : modelLevel} (hp : p ∈ levelWindow) :
    0 ≤ p.1 0 ↔ p.1 2 ^ 2 ≤ p.1 1 ^ 2 := by
  obtain ⟨h0, -, -⟩ := hp
  have h := (height_eq p.2.1.le).symm.trans p.2.2
  have hpos : 0 < 1 - p.1 0 ^ 2 / 3 := by nlinarith [abs_nonneg (p.1 0), sq_abs (p.1 0)]
  have e : p.1 1 ^ 2 - p.1 2 ^ 2 = p.1 0 * (1 - p.1 0 ^ 2 / 3) := by linarith
  rw [← sub_nonneg (a := p.1 1 ^ 2), e, mul_nonneg_iff_of_pos_right hpos]

/-- **The two ovals cross once in the level**, at the origin. -/
theorem crossOnce_ovals : Surface.CrossOnce (range upperOval) (range lowerOval) := by
  obtain ⟨φ, hφ, hr, hφq⟩ := exists_levelChart
  have hw : ∀ q, φ q ∈ levelWindow := fun q => hr ▸ mem_range_self q
  have hz : ∀ a : ℝ, Real.arctan a / (2 * π) = 0 ↔ a = 0 := fun a => by
    simp [Real.arctan_eq_zero_iff, Real.pi_ne_zero]
  have h0 : (φ (0, 0)).1 0 = 0 := by
    obtain ⟨a, -⟩ := hw (0, 0)
    obtain ⟨h1, h2⟩ := hφq (0, 0)
    have h := (height_eq (φ (0, 0)).2.1.le).symm.trans (φ (0, 0)).2.2
    rw [h1, h2, Real.arctan_zero, zero_div] at h
    exact strictMonoOn_solve.injOn ⟨by linarith [(abs_lt.1 a).1], by linarith [(abs_lt.1 a).2]⟩
      ⟨by norm_num, by norm_num⟩ (by simp only; norm_num; linarith)
  refine ⟨φ, hφ, ?_, ?_, ?_⟩
  · ext p
    rw [mem_inter_iff, mem_range_upperOval, mem_range_lowerOval, mem_singleton_iff]
    refine ⟨fun ⟨⟨hw', hu⟩, hv, hu'⟩ => ?_, ?_⟩
    · obtain ⟨h1, h2⟩ := hφq (0, 0)
      refine Subtype.ext (PiLp.ext fun i => ?_)
      fin_cases i
      · exact (le_antisymm hu' hu).trans h0.symm
      · exact hv.trans (h1.trans ((hz 0).2 rfl)).symm
      · exact hw'.trans (h2.trans ((hz 0).2 rfl)).symm
    · rintro rfl
      obtain ⟨h1, h2⟩ := hφq (0, 0)
      exact ⟨⟨h2.trans ((hz 0).2 rfl), h0.ge⟩, h1.trans ((hz 0).2 rfl), h0.le⟩
  · ext q
    obtain ⟨h1, h2⟩ := hφq q
    rw [mem_preimage, mem_range_upperOval, h2, hz, mem_ofPred_eq, zero_le_fst_iff (hw q), h2]
    refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    rw [(hz _).2 h]
    simpa using sq_nonneg _
  · ext q
    obtain ⟨h1, h2⟩ := hφq q
    rw [mem_preimage, mem_range_lowerOval, h1, hz, mem_ofPred_eq]
    refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    by_contra hc
    have := (zero_le_fst_iff (hw q)).1 (not_le.1 hc).le
    rw [h1, (hz _).2 h, zero_pow two_ne_zero] at this
    have h0' : (φ q).1 2 = 0 := sq_eq_zero_iff.1 (le_antisymm this (sq_nonneg _))
    rw [h2, hz] at h0'
    have hq : q = (0, 0) := Prod.ext h h0'
    rw [hq, h0] at hc
    exact hc le_rfl

/-- The disc moved so that its origin is the centre, with the circle fixed. -/
def centreShift (z : ℂ) : ℂ := z + (1 - ‖z‖ ^ 2) • discCentre

theorem contDiff_centreShift : ContDiff ℝ ∞ centreShift :=
  contDiff_id.add ((contDiff_const.sub (contDiff_norm_sq ℝ)).smul contDiff_const)

theorem centreShift_zero : centreShift 0 = discCentre := by simp [centreShift]

theorem centreShift_circle {z : ℂ} (hz : ‖z‖ = 1) : centreShift z = z := by
  simp [centreShift, hz]

theorem norm_centreShift_le {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖centreShift z‖ ≤ 1 := by
  have h : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  calc ‖centreShift z‖ ≤ ‖z‖ + ‖(1 - ‖z‖ ^ 2) • discCentre‖ := norm_add_le _ _
    _ = ‖z‖ + (1 - ‖z‖ ^ 2) * ‖discCentre‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h]
    _ ≤ ‖z‖ + (1 - ‖z‖ ^ 2) * (1 / 2) :=
      add_le_add_right (mul_le_mul_of_nonneg_left norm_discCentre_lt_half.le h) _
    _ ≤ 1 := by nlinarith

theorem norm_centreShift_lt {z : ℂ} (hz : ‖z‖ < 1) : ‖centreShift z‖ < 1 := by
  have h : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  calc ‖centreShift z‖ ≤ ‖z‖ + ‖(1 - ‖z‖ ^ 2) • discCentre‖ := norm_add_le _ _
    _ = ‖z‖ + (1 - ‖z‖ ^ 2) * ‖discCentre‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h]
    _ ≤ ‖z‖ + (1 - ‖z‖ ^ 2) * (1 / 2) :=
      add_le_add_right (mul_le_mul_of_nonneg_left norm_discCentre_lt_half.le h) _
    _ < 1 := by nlinarith

theorem injOn_centreShift : InjOn centreShift (closedBall 0 1) := fun z hz w hw h => by
  rw [mem_closedBall_zero_iff] at hz hw
  have e : z - w = (‖z‖ ^ 2 - ‖w‖ ^ 2) • discCentre := by
    simp only [centreShift, sub_smul, one_smul] at h
    rw [sub_smul]
    linear_combination h
  have h1 : ‖z - w‖ ≤ 2 * ‖z - w‖ * ‖discCentre‖ := by
    conv_lhs => rw [e, norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [show ‖z‖ ^ 2 - ‖w‖ ^ 2 = (‖z‖ - ‖w‖) * (‖z‖ + ‖w‖) by ring, abs_mul, mul_comm (2 : ℝ)]
    refine mul_le_mul (abs_norm_sub_norm_le z w) ?_ (abs_nonneg _) (norm_nonneg _)
    rw [abs_of_nonneg (by positivity)]
    linarith
  by_contra hne
  have hpos : 0 < ‖z - w‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  nlinarith [norm_discCentre_lt_half]

theorem fderiv_centreShift_zero : fderiv ℝ centreShift 0 = ContinuousLinearMap.id ℝ ℂ := by
  have h : HasFDerivAt (fun z : ℂ => ‖z‖ ^ 2) (0 : ℂ →L[ℝ] ℝ) 0 := by
    simpa using (hasStrictFDerivAt_norm_sq (0 : ℂ)).hasFDerivAt
  refine (((hasFDerivAt_id (0 : ℂ)).add ((h.const_sub 1).smul_const discCentre)).congr_fderiv
    ?_).fderiv
  ext v
  simp

theorem upperDisc_two (z : ℂ) : upperDisc z 2 = 0 :=
  ovalDisc_apply_of_ne (by decide) (by decide)

theorem lowerDisc_one (z : ℂ) : lowerDisc z 1 = 0 :=
  ovalDisc_apply_of_ne (by decide) (by decide)

end BordismPresentation.Surgery.BirthCancel

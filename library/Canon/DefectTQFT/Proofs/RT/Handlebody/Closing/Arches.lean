/-
The layers of caps over the holes of the closing.
-/
import Canon.DefectTQFT.Proofs.RT.Handlebody.Closing.Caps
import Canon.DefectTQFT.Proofs.RT.Handlebody.Closing.Places
import Canon.DGGPR.Proofs.StateSpace.Model.HandlebodyDiagram
import Canon.Lemmas.LatticeConjectures.Skein.Loop.CurvesDiagram

/-!
# The caps over the holes

Each pair of feet at a hole is closed by an arch over it; other feet go straight up. The linking
feet are closed inside the holes, the feet of the loops round the holes by the upper parts of
these loops.

## Main definitions

* `DefectTQFT.HandlebodyModel.capCurve`: the arch over a pair of feet.
* `DefectTQFT.HandlebodyModel.capData`: the arches beside straight ribbons.

## Main results

* `DefectTQFT.HandlebodyModel.presentedVal_capData`: the value of the layer.
-/

open CategoryTheory MonoidalCategory Set Real RibbonGraphB TensorCat
open DGGPR.StateSpace.Handlebody (loopProfile loopProfile_of_le
  loopProfile_of_ge contDiff_loopProfile abs_loopProfile_le loopStrand loopStrand_injective)
open LatticeConjectures.Skein LatticeConjectures.Skein.LabelledLanes
open scoped ContDiff Topology

noncomputable section

universe v u

namespace DefectTQFT.HandlebodyModel

/-- Half the distance of two partners at a hole. -/
def capWidth : Foot → ℝ
  | .back | .front => 3 / 10
  | .left | .right => 29 / 20

/-- The parameter at which an arch begins on the loop. -/
def capStart : Foot → ℝ
  | .back | .front => 0
  | .left | .right => arcsin (155 / 414) / π

/-- The scale of the height of an arch. -/
def capRise : Foot → ℝ
  | .back | .front => 3 / 5
  | .left | .right => 69 / 50

/-- The parameter on the loop along an arch. -/
def capTime (k : Foot) (s : ℝ) : ℝ :=
  capStart k + (1 - 2 * capStart k) * s

/-- The height along an arch. -/
def capHeight (k : Foot) (s : ℝ) : ℝ :=
  capRise k * (sin (π * capTime k s) - sin (π * capStart k))

/-- The arch over the hole of number `j`. -/
def capCurve (g : ℕ) (k : Foot) (j : ℕ) (s : ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2, cubePlace g (3 * ((j : ℝ) + 1) - capWidth k * loopProfile (capTime k s)), capHeight k s)

theorem capWidth_mem (k : Foot) : capWidth k ∈ Ioo (0 : ℝ) (3 / 2) := by
  cases k <;> norm_num [capWidth]

theorem capStart_mem (k : Foot) : capStart k ∈ Ico (0 : ℝ) (1 / 8) := by
  have h : arcsin (155 / 414) < π / 8 := by
    rw [arcsin_lt_iff_lt_sin (by norm_num) ⟨by linarith [pi_pos], by linarith [pi_pos]⟩,
      sin_pi_div_eight, lt_div_iff₀ (by norm_num : (0 : ℝ) < 2),
      lt_sqrt (by norm_num : (0 : ℝ) ≤ 155 / 414 * 2)]
    nlinarith [sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), sqrt_nonneg 2]
  have h0 : 0 ≤ arcsin (155 / 414) := arcsin_nonneg.2 (by norm_num)
  cases k <;> simp only [capStart, mem_Ico] <;>
    first
      | (norm_num; done)
      | exact ⟨div_nonneg h0 pi_pos.le, (div_lt_iff₀ pi_pos).2 (by linarith)⟩

theorem capTime_mem (k : Foot) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    capTime k s ∈ Icc (capStart k) (1 - capStart k) := by
  obtain ⟨h0, h1⟩ := capStart_mem k
  simp only [capTime]
  constructor <;> nlinarith [hs.1, hs.2]

theorem capTime_mem_Icc (k : Foot) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    capTime k s ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h1, h2⟩ := capTime_mem k hs
  obtain ⟨h0, -⟩ := capStart_mem k
  constructor <;> linarith

theorem capTime_injective (k : Foot) : Function.Injective (capTime k) := fun a b h => by
  obtain ⟨-, h1⟩ := capStart_mem k
  simp only [capTime, add_right_inj] at h
  exact mul_left_cancel₀ (by linarith) h

/-- At its ends an arch is on the bottom, over the feet. -/
theorem capCurve_level (g : ℕ) (k : Foot) (j : ℕ) (e : Bool) :
    capCurve g k j (level e) = (1 / 2,
      cubePlace g (3 * ((j : ℝ) + 1) + (if e then capWidth k else -capWidth k)), 0) := by
  obtain ⟨h0, h1⟩ := capStart_mem k
  cases e
  · simp [capCurve, capHeight, capTime, level, loopProfile_of_le h1.le, sub_eq_add_neg]
  · have e1 : capTime k 1 = 1 - capStart k := by simp only [capTime]; ring
    simp [capCurve, capHeight, level, e1,
      loopProfile_of_ge (by linarith : 7 / 8 ≤ 1 - capStart k),
      mul_sub, sub_neg_eq_add]

/-- Near its ends an arch is vertical. -/
theorem capCurve_eventually (g : ℕ) (k : Foot) (j : ℕ) (e : Bool) :
    ∀ᶠ s in 𝓝 (level e), (capCurve g k j s).2.1 = (capCurve g k j (level e)).2.1 := by
  obtain ⟨h0, h1⟩ := capStart_mem k
  have hc : Continuous (capTime k) := by unfold capTime; fun_prop
  cases e
  · filter_upwards [(hc.isOpen_preimage _ isOpen_Iio).mem_nhds
      (show capTime k (level false) ∈ Iio (1 / 8 : ℝ) by simpa [capTime, level] using h1)]
      with s hs
    simp only [capCurve]
    rw [loopProfile_of_le hs.le, loopProfile_of_le (by simpa [capTime, level] using h1.le)]
  · have e1 : capTime k (level true) = 1 - capStart k := by
      simp only [capTime, level]; norm_num; ring
    filter_upwards [(hc.isOpen_preimage _ isOpen_Ioi).mem_nhds
      (show capTime k (level true) ∈ Ioi (7 / 8 : ℝ) by rw [e1]; simp only [mem_Ioi]; linarith)]
      with s hs
    simp only [capCurve]
    rw [loopProfile_of_ge hs.le, loopProfile_of_ge (by rw [e1]; linarith)]

theorem contDiff_capCurve (g : ℕ) (k : Foot) (j : ℕ) : ContDiff ℝ ∞ (capCurve g k j) := by
  have := contDiff_loopProfile
  have e : ∀ q, cubePlace g q = (1 + (q + 3 / 2) / (3 * (g : ℝ) + 6)) / 2 := fun _ => rfl
  unfold capCurve capHeight capTime
  simp only [e]
  fun_prop

theorem hasDerivAt_capHeight (k : Foot) (s : ℝ) :
    HasDerivAt (capHeight k)
      (capRise k * π * (1 - 2 * capStart k) * cos (π * capTime k s)) s := by
  have ht : HasDerivAt (capTime k) (1 - 2 * capStart k) s :=
    (((hasDerivAt_id' s).const_mul _).const_add _).congr_deriv (mul_one _)
  exact ((((hasDerivAt_sin _).comp s (ht.const_mul π)).sub_const _).const_mul _).congr_deriv
    (by ring)

theorem hasDerivAt_capCurve (g : ℕ) (k : Foot) (j : ℕ) (s : ℝ) :
    HasDerivAt (capCurve g k j) (0,
      -(capWidth k * (1 - 2 * capStart k) * deriv loopProfile (capTime k s)) /
        (3 * (g : ℝ) + 6) / 2,
      capRise k * π * (1 - 2 * capStart k) * cos (π * capTime k s)) s := by
  have ht : HasDerivAt (capTime k) (1 - 2 * capStart k) s :=
    (((hasDerivAt_id' s).const_mul _).const_add _).congr_deriv (mul_one _)
  have hp := ((contDiff_loopProfile.differentiable (by simp) (capTime k s)).hasDerivAt).comp s ht
  have e : ∀ q, cubePlace g q = (1 + (q + 3 / 2) / (3 * (g : ℝ) + 6)) / 2 := fun _ => rfl
  refine (hasDerivAt_const s _).prodMk (HasDerivAt.prodMk ?_ (hasDerivAt_capHeight k s))
  simp only [e]
  exact ((((((hp.const_mul (capWidth k)).const_sub (3 * ((j : ℝ) + 1))).add_const
    (3 / 2)).div_const (3 * (g : ℝ) + 6)).const_add 1).div_const 2).congr_deriv (by ring)

/-- An arch has no point at rest. -/
theorem deriv_capCurve_ne_zero (g : ℕ) (k : Foot) (j : ℕ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (deriv (capCurve g k j) s).2.1 ≠ 0 ∨ (deriv (capCurve g k j) s).2.2 ≠ 0 := by
  have h := DGGPR.StateSpace.Handlebody.deriv_loopStrand_ne_zero 0 0 (capTime_mem_Icc k hs)
  rw [DGGPR.StateSpace.Handlebody.deriv_loopStrand] at h
  rw [(hasDerivAt_capCurve g k j s).deriv]
  have hc : 1 - 2 * capStart k ≠ 0 := by linarith [(capStart_mem k).2]
  have hw : capWidth k ≠ 0 := (capWidth_mem k).1.ne'
  have hr : capRise k ≠ 0 := by cases k <;> norm_num [capRise]
  have hg : (3 * (g : ℝ) + 6) ≠ 0 := by positivity
  refine h.imp (fun h => ?_) fun h => ?_
  · have : deriv loopProfile (capTime k s) ≠ 0 := fun e => h (by simp [e])
    simp [hc, hw, hg, this]
  · have : cos (π * capTime k s) ≠ 0 := fun e => h (by simp [e])
    simp [hc, hr, this, pi_ne_zero]

theorem sin_capStart_le (k : Foot) {t : ℝ} (ht : t ∈ Icc (capStart k) (1 - capStart k)) :
    sin (π * capStart k) ≤ sin (π * t) ∧
      (t ∈ Ioo (capStart k) (1 - capStart k) → sin (π * capStart k) < sin (π * t)) := by
  obtain ⟨h0, h1⟩ := capStart_mem k
  have key : ∀ u, capStart k ≤ u → u ≤ 1 / 2 → sin (π * capStart k) ≤ sin (π * u) ∧
      (capStart k < u → sin (π * capStart k) < sin (π * u)) := fun u a b =>
    ⟨sin_le_sin_of_le_of_le_pi_div_two (by nlinarith [pi_pos]) (by nlinarith [pi_pos])
        (by nlinarith [pi_pos]),
      fun c => sin_lt_sin_of_lt_of_le_pi_div_two (by nlinarith [pi_pos]) (by nlinarith [pi_pos])
        (by nlinarith [pi_pos])⟩
  rcases le_total t (1 / 2) with h | h
  · exact ⟨(key t ht.1 h).1, fun h' => (key t ht.1 h).2 h'.1⟩
  · have e : sin (π * t) = sin (π * (1 - t)) := by rw [mul_sub, mul_one, sin_pi_sub]
    rw [e]
    exact ⟨(key _ (by linarith [ht.2]) (by linarith)).1,
      fun h' => (key _ (by linarith [ht.2]) (by linarith)).2 (by linarith [h'.2])⟩

theorem sin_capStart (k : Foot) (hk : k = .left ∨ k = .right) :
    sin (π * capStart k) = 155 / 414 := by
  rcases hk with rfl | rfl <;> simp only [capStart] <;>
    rw [mul_div_cancel₀ _ pi_ne_zero, sin_arcsin (by norm_num) (by norm_num)]

theorem capHeight_mem (k : Foot) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    capHeight k s ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := capStart_mem k
  have ht : capTime k s ∈ Ioo (capStart k) (1 - capStart k) := by
    simp only [capTime]
    constructor <;> nlinarith [hs.1, hs.2]
  have h := (sin_capStart_le k (Ioo_subset_Icc_self ht)).2 ht
  have h' := sin_le_one (π * capTime k s)
  simp only [capHeight]
  cases k
  case back | front =>
    simp only [capRise, capStart, mul_zero, sin_zero, mem_Ioo] at *
    constructor <;> linarith
  case left | right =>
    rw [sin_capStart _ (by simp)] at *
    simp only [capRise, mem_Ioo]
    constructor <;> linarith

/-- The abscissae along an arch are within its width. -/
theorem abs_capWidth_mul_le (k : Foot) (t : ℝ) :
    |capWidth k * loopProfile t| ≤ capWidth k := by
  rw [abs_mul, abs_of_pos (capWidth_mem k).1]
  exact mul_le_of_le_one_right (capWidth_mem k).1.le (abs_loopProfile_le t)

/-- The arches of one kind do not meet. -/
theorem capCurve_injective (g : ℕ) (k : Foot) {i j : ℕ} {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) (h : capCurve g k i s = capCurve g k j t) : i = j ∧ s = t := by
  simp only [capCurve, Prod.mk.injEq, true_and] at h
  obtain ⟨hy, hh⟩ := h
  have hy' := (strictMono_cubePlace g).injective hy
  obtain ⟨a1, a2⟩ := abs_le.1 (abs_capWidth_mul_le k (capTime k s))
  obtain ⟨b1, b2⟩ := abs_le.1 (abs_capWidth_mul_le k (capTime k t))
  obtain ⟨w0, w1⟩ := capWidth_mem k
  obtain rfl : i = j := by
    rcases lt_trichotomy i j with hl | hl | hl
    · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hl
      linarith
    · exact hl
    · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast hl
      linarith
  have hp : loopProfile (capTime k s) = loopProfile (capTime k t) :=
    mul_left_cancel₀ w0.ne' (by linarith)
  have hr : capRise k ≠ 0 := by cases k <;> norm_num [capRise]
  simp only [capHeight, mul_eq_mul_left_iff, hr, or_false, sub_left_inj] at hh
  refine ⟨rfl, capTime_injective k (loopStrand_injective 0 (j := 0) (k := 0)
    (capTime_mem_Icc k hs) (capTime_mem_Icc k ht) ?_).2⟩
  simp [loopStrand, DGGPR.StateSpace.Handlebody.loopPlace,
    DGGPR.StateSpace.Handlebody.loopHeight, hp, hh]

theorem endAbscissa_cap {k : Foot} (hk : k = .back ∨ k = .left) (j : ℕ) :
    endAbscissa (k, j) = 3 * ((j : ℝ) + 1) + -capWidth k ∧
      endAbscissa (k.partner, j) = 3 * ((j : ℝ) + 1) + capWidth k := by
  rcases hk with rfl | rfl <;> simp [endAbscissa, capWidth, Foot.partner, sub_eq_add_neg]

section Data

variable {g : ℕ} {C : Type u} [Category.{v} C] (X Y : ℕ → C) {k : Foot}
  (hk : k = .back ∨ k = .left) {A B : Boundary C} {L l : List HoleFoot}
  (hA : A.pts = footPoint (footColour X Y) (endPlace g) '' {x | x ∈ L})
  (hB : B.pts = footPoint (footColour X Y) (endPlace g) '' {x | x ∈ l})
  (hL : ∀ x, x ∈ L ↔ x ∈ l ∨ ((x.1 = k ∨ x.1 = k.partner) ∧ x.2 < g + 1))
  (hlt : ∀ x ∈ l, x.2 < g + 1) (hnd : l.Nodup)
  (hfar : ∀ x ∈ l, ∀ i : ℕ, capWidth k < |endAbscissa x - 3 * ((i : ℝ) + 1)|)

/-- **The arches over the holes beside straight ribbons.** -/
def capData : CurvesData A B (g + 1 + l.length) where
  curve := Fin.addCases (fun j : Fin (g + 1) => capCurve g k j)
    fun i => vsegment (1 / 2, endPlace g (l.get i)) 0 1
  colour := Fin.addCases (fun j : Fin (g + 1) => (footColour X Y (k, (j : ℕ))).1)
    fun i => (footColour X Y (l.get i)).1
  dir := Fin.addCases (fun _ => false) fun i => (footColour X Y (l.get i)).2
  contDiff r := by
    induction r using Fin.addCases with
    | left j => simpa using contDiff_capCurve g k j
    | right i => simpa using contDiff_vsegment _ _ _
  independent r s hs := by
    rw [LinearIndependent.pair_iff]
    intro a b hab
    induction r using Fin.addCases with
    | left j =>
      simp only [Fin.addCases_left] at hab
      have h1 := congrArg Prod.fst hab
      have h2 := congrArg (fun z : ℝ × ℝ × ℝ => z.2.1) hab
      have h3 := congrArg (fun z : ℝ × ℝ × ℝ => z.2.2) hab
      simp at h1 h2 h3
      have ha : a = 0 := (deriv_capCurve_ne_zero g k j hs).elim
        (fun hne => h2.resolve_right hne) fun hne => h3.resolve_right hne
      exact ⟨ha, by simpa [ha] using h1⟩
    | right i =>
      simp only [Fin.addCases_right, deriv_vsegment] at hab
      simpa [and_comm] using hab
  injective r r' s hs s' hs' h := by
    have hne : ∀ (j : Fin (g + 1)) (i : Fin l.length) (s t : ℝ),
        capCurve g k j s ≠ vsegment (1 / 2, endPlace g (l.get i)) 0 1 t := fun j i s t h => by
      have e : cubePlace g _ = endPlace g (l.get i) := congrArg (fun z => z.2.1) h
      have e' := (strictMono_cubePlace g).injective e
      have hf := hfar _ (l.get_mem i) j
      rw [← e'] at hf
      simp only [sub_sub_cancel_left, abs_neg] at hf
      linarith [abs_capWidth_mul_le k (capTime k s)]
    induction r using Fin.addCases with
    | left j =>
      induction r' using Fin.addCases with
      | left j' =>
        simp only [Fin.addCases_left] at h
        obtain ⟨e, rfl⟩ := capCurve_injective g k hs hs' h
        exact ⟨by rw [Fin.ext e], rfl⟩
      | right i => exact absurd (by simpa using h) (hne j i s s')
    | right i =>
      induction r' using Fin.addCases with
      | left j => exact absurd (by simpa using h.symm) (hne j i s' s)
      | right i' =>
        simp only [Fin.addCases_right] at h
        obtain rfl := hnd.injective_get (endAbscissa_injective
          ((strictMono_cubePlace g).injective (congrArg (fun z => z.2.1) h :)))
        exact ⟨rfl, vsegment_injective _ zero_ne_one h⟩
  mem_openCube r s hs := by
    induction r using Fin.addCases with
    | left j =>
      simp only [Fin.addCases_left]
      obtain ⟨a1, a2⟩ := abs_le.1 (abs_capWidth_mul_le k (capTime k s))
      obtain ⟨w0, w1⟩ := capWidth_mem k
      have hj : ((j : ℕ) : ℝ) + 1 ≤ g + 1 := by exact_mod_cast j.2
      have hj0 : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
      obtain ⟨h1, h2⟩ := half_lt_cubePlace g
        (q := 3 * (((j : ℕ) : ℝ) + 1) - capWidth k * loopProfile (capTime k s))
        (by linarith) (by linarith)
      exact ⟨⟨⟨by norm_num [capCurve], by norm_num [capCurve]⟩,
        (by norm_num : (0 : ℝ) < 1 / 2).trans h1, h2⟩, capHeight_mem k hs⟩
    | right i =>
      simp only [Fin.addCases_right]
      obtain ⟨h1, h2⟩ := endPlace_mem (hlt _ (l.get_mem i))
      refine ⟨⟨⟨by norm_num [vsegment], by norm_num [vsegment]⟩,
        (by norm_num : (0 : ℝ) < 1 / 2).trans h1, h2⟩, ?_⟩
      simpa [vsegment] using hs
  free_end r e := by
    induction r using Fin.addCases with
    | left j =>
      simp only [Fin.addCases_left]
      have hp : ∃ x ∈ L, endPlace g x =
          cubePlace g (3 * ((j : ℝ) + 1) + (if e then capWidth k else -capWidth k)) ∧
          footColour X Y x = ((footColour X Y (k, (j : ℕ))).1, e) := by
        obtain ⟨h1, h2⟩ := endAbscissa_cap hk (j : ℕ)
        cases e
        · exact ⟨(k, j), (hL _).2 (Or.inr ⟨Or.inl rfl, j.2⟩), by simp [endPlace, h1],
            by rcases hk with rfl | rfl <;> rfl⟩
        · exact ⟨(k.partner, j), (hL _).2 (Or.inr ⟨Or.inr rfl, j.2⟩), by simp [endPlace, h2],
            by rcases hk with rfl | rfl <;> rfl⟩
      obtain ⟨x, hx, hpl, hcol⟩ := hp
      refine ⟨false, (1 / 2, endPlace g x), ?_, ?_, ?_⟩
      · rw [capCurve_level, hpl]
        simp [level]
      · refine nhdsWithin_le_nhds ((capCurve_eventually g k j e).mono fun s h => ⟨rfl, ?_⟩)
        rw [h, capCurve_level, hpl]
      · simp only [Bool.false_eq_true, if_false, hA]
        refine ⟨x, hx, ?_⟩
        simp only [footPoint, hcol]
        cases e <;> rfl
    | right i =>
      simp only [Fin.addCases_right]
      refine ⟨e, (1 / 2, endPlace g (l.get i)), ?_, ?_, ?_⟩
      · rw [vsegment_level]
        cases e <;> simp [level]
      · exact Filter.Eventually.of_forall fun s => ⟨rfl, rfl⟩
      · cases e
        · simp only [Bool.false_eq_true, if_false, hA]
          refine ⟨l.get i, (hL _).2 (Or.inl (l.get_mem i)), ?_⟩
          simp only [footPoint]
          cases h : (footColour X Y (l.get i)).2 <;> simp [Prod.ext_iff] at h ⊢ <;> exact h
        · simp only [if_true, hB]
          refine ⟨l.get i, l.get_mem i, ?_⟩
          simp only [footPoint]
          cases h : (footColour X Y (l.get i)).2 <;> simp [Prod.ext_iff] at h ⊢ <;> exact h
  covered top a ha := by
    cases top
    · simp only [Bool.false_eq_true, if_false, hA] at ha
      obtain ⟨x, hx, rfl⟩ := ha
      rcases (hL x).1 hx with h | ⟨h, hn⟩
      · obtain ⟨i, hi⟩ := List.get_of_mem h
        refine ⟨Fin.natAdd _ i, false, ?_⟩
        rw [Fin.addCases_right, vsegment_level, hi]
        simp [footPoint, level]
      · obtain ⟨f, j⟩ := x
        obtain ⟨h1, h2⟩ := endAbscissa_cap hk j
        rcases h with rfl | rfl
        · refine ⟨Fin.castAdd _ ⟨j, hn⟩, false, ?_⟩
          rw [Fin.addCases_left, capCurve_level]
          simp [footPoint, level, endPlace, h1]
        · refine ⟨Fin.castAdd _ ⟨j, hn⟩, true, ?_⟩
          rw [Fin.addCases_left, capCurve_level]
          simp [footPoint, level, endPlace, h2]
    · simp only [if_true, hB] at ha
      obtain ⟨x, hx, rfl⟩ := ha
      obtain ⟨i, hi⟩ := List.get_of_mem hx
      refine ⟨Fin.natAdd _ i, true, ?_⟩
      rw [Fin.addCases_right, vsegment_level, hi]
      simp [footPoint, level]

end Data

section Value

variable {g : ℕ} {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  (hθ : IsRibbon θ) (X Y : ℕ → C) {k : Foot} (hk : k = .back ∨ k = .left) {A B : Boundary C}
  {W W' : FreeMonoidalCategory HoleFoot}
  (hA : A.pts = footPoint (footColour X Y) (endPlace g) '' {x | x ∈ labels W})
  (hB : B.pts = footPoint (footColour X Y) (endPlace g) '' {x | x ∈ labels W'})
  (hL : ∀ x, x ∈ labels W ↔
    x ∈ labels W' ∨ ((x.1 = k ∨ x.1 = k.partner) ∧ x.2 < g + 1))
  (hlt : ∀ x ∈ labels W', x.2 < g + 1) (hnd : (labels W').Nodup)
  (hfar : ∀ x ∈ labels W', ∀ i : ℕ, capWidth k < |endAbscissa x - 3 * ((i : ℝ) + 1)|)

/-- **The value of a layer of arches** is the row of caps on its pairs. -/
theorem presentedVal_capData (hsub : (labels W').Sublist (labels W))
    (hsort : (labels W).Pairwise fun x y => endPlace g x < endPlace g y)
    {κ : labelObj (footColour X Y) W ⟶ labelObj (footColour X Y) W'}
    (hκ : AdjacentCaps footPartner (footCap θ X Y) (labels W) (labels W')
      ((wordIso (footColour X Y) W).inv ≫ κ ≫ (wordIso (footColour X Y) W').hom))
    (h : A.pointList.map Boundary.ptObj =
      RibbonDiagramB.endObjs (labelRow (footColour X Y) W))
    (h' : B.pointList.map Boundary.ptObj =
      RibbonDiagramB.endObjs (labelRow (footColour X Y) W')) :
    (capData X Y hk hA hB hL hlt hnd hfar).diagram.presentedVal hθ
        (isCentred_of_pts hA) (isCentred_of_pts hB) =
      (rowComparison A _ h).hom ≫ κ ≫ (rowComparison B _ h').inv := by
  set K := capData X Y hk hA hB hL hlt hnd hfar with hK
  have hl := pointList_of_pts hA (fun _ => Iff.rfl) hsort
  have hl' := pointList_of_pts hB (fun _ => Iff.rfl) (hsort.sublist hsub)
  have hinj : ∀ {x y : HoleFoot}, endPlace g x = endPlace g y → x = y := fun e =>
    endAbscissa_injective ((strictMono_cubePlace g).injective e)
  have hplane : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (K.curve r s).1 = 1 / 2 := fun r s _ => by
    induction r using Fin.addCases with
    | left j => simp [hK, capData, capCurve]
    | right i => simp [hK, capData, vsegment]
  have hderiv : ∀ r, ∀ s : ℝ, (deriv (K.curve r) s).2.2 = 0 →
      ∃ j : Fin (g + 1), r = Fin.castAdd _ j ∧ cos (π * capTime k s) = 0 := fun r s h0 => by
    induction r using Fin.addCases with
    | left j =>
      refine ⟨j, rfl, ?_⟩
      simp only [hK, capData, Fin.addCases_left, (hasDerivAt_capCurve g k j s).deriv] at h0
      have hr : capRise k ≠ 0 := by cases k <;> norm_num [capRise]
      have hc : 1 - 2 * capStart k ≠ 0 := by linarith [(capStart_mem k).2]
      simpa [hr, hc, pi_ne_zero] using h0
    | right i => simp [hK, capData, deriv_vsegment] at h0
  have hmid : ∀ {s}, s ∈ Icc (0 : ℝ) 1 → cos (π * capTime k s) = 0 →
      π * capTime k s = π / 2 := fun {s} hs hc => by
    obtain ⟨t0, t1⟩ := capTime_mem_Icc k hs
    refine injOn_cos ⟨mul_nonneg pi_pos.le t0, by nlinarith [pi_pos]⟩
      ⟨by positivity, by linarith [pi_pos]⟩ ?_
    rw [hc, cos_pi_div_two]
  obtain ⟨f, hf, hval⟩ := exists_adjacentCaps_presentedVal hθ K.diagram K.coupons_diagram
    K.annular_diagram (isCentred_of_pts hA) (isCentred_of_pts hB)
    (K.inCentrePlane_diagram hplane)
    (fun r s hs h0 => by
      obtain ⟨j, rfl, hc⟩ := hderiv r s h0
      have e : (fun t => (K.diagram.strand (Fin.castAdd _ j) t).2.2) = capHeight k := by
        funext t; simp [CurvesData.diagram, hK, capData, capCurve]
      rw [e, iteratedDeriv_succ, iteratedDeriv_one,
        funext fun t => (hasDerivAt_capHeight k t).deriv]
      have ht : HasDerivAt (capTime k) (1 - 2 * capStart k) s :=
        (((hasDerivAt_id' s).const_mul _).const_add _).congr_deriv (mul_one _)
      have hd : HasDerivAt (fun t => capRise k * π * (1 - 2 * capStart k) * cos (π * capTime k t))
          (capRise k * π * (1 - 2 * capStart k) *
            (-sin (π * capTime k s) * (π * (1 - 2 * capStart k)))) s :=
        ((hasDerivAt_cos _).comp s (ht.const_mul π)).const_mul _
      rw [hd.deriv, hmid hs hc, sin_pi_div_two]
      have hr : 0 < capRise k := by cases k <;> norm_num [capRise]
      have hc' : 0 < 1 - 2 * capStart k := by linarith [(capStart_mem k).2]
      have := mul_pos (mul_pos (mul_pos hr pi_pos) hc') (mul_pos pi_pos hc')
      linarith)
    (fun r s hs s' hs' h0 h0' => by
      obtain ⟨-, -, hc⟩ := hderiv r s h0
      obtain ⟨-, -, hc'⟩ := hderiv r s' h0'
      exact capTime_injective k (mul_left_cancel₀ pi_ne_zero
        ((hmid hs hc).trans (hmid hs' hc').symm)))
    (footPoint (footColour X Y) (endPlace g)) (footPoint (footColour X Y) (endPlace g))
    footPartner (labels W) (labels W') hl hl' hsub (fun _ _ => rfl)
    (fun a ha => by
      obtain ⟨i, hi⟩ := List.get_of_mem ha
      refine ⟨Fin.natAdd _ i, false, true, ?_, ?_⟩ <;>
        simp [CurvesData.diagram, hK, capData, vsegment, footPoint, level, ← hi])
    (fun x y hx hsl => by
      have hp := hsort.sublist hsl
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq] at hp
      have hxy := (strictMono_cubePlace g).lt_iff_lt.1 hp.1.1
      have hyp := (strictMono_cubePlace g).lt_iff_lt.1 hp.2.1
      obtain ⟨f, j⟩ := x
      have hxk := ((hL (f, j)).1 (hsl.subset (by simp))).resolve_left hx
      obtain ⟨h1, h2⟩ := endAbscissa_cap hk j
      obtain ⟨w0, w1⟩ := capWidth_mem k
      rcases hxk.1 with rfl | rfl
      · change endAbscissa y < endAbscissa (f.partner, j) at hyp
        rw [h1] at hxy
        rw [h2] at hyp
        rcases (hL y).1 (hsl.subset (by simp)) with h | ⟨h, -⟩
        · have := hfar y h j
          rw [lt_abs] at this
          rcases this with e | e <;> linarith
        · obtain ⟨f', i⟩ := y
          obtain ⟨k1, k2⟩ := endAbscissa_cap hk i
          rcases lt_trichotomy i j with hl | rfl | hl
          · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hl
            rcases h with rfl | rfl
            · rw [k1] at hxy; linarith
            · rw [k2] at hxy; linarith
          · rcases h with rfl | rfl
            · rw [k1] at hxy; linarith
            · rw [k2] at hyp; linarith
          · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast hl
            rcases h with rfl | rfl
            · rw [k1] at hyp; linarith
            · rw [k2] at hyp; linarith
      · have e : footPartner (k.partner, j) = (k, j) := by cases k <;> rfl
        rw [e, h1] at hyp
        rw [h2] at hxy
        linarith)
    (fun a b hab r e e' ha hb => by
      have hp := hsort.sublist hab
      simp only [List.pairwise_cons, List.mem_singleton, forall_eq] at hp
      induction r using Fin.addCases with
      | left j =>
        simp only [CurvesData.diagram, hK, capData, Fin.addCases_left, capCurve_level] at ha hb
        obtain ⟨h1, h2⟩ := endAbscissa_cap hk (j : ℕ)
        have ea : endPlace g a = cubePlace g _ := (congrArg (fun z => z.2.1) ha).symm
        have eb : endPlace g b = cubePlace g _ := (congrArg (fun z => z.2.1) hb).symm
        have hlt' := hp.1
        rw [ea, eb] at hlt'
        have hlt'' := (strictMono_cubePlace g).lt_iff_lt.1 hlt'
        obtain ⟨w0, -⟩ := capWidth_mem k
        cases e <;> cases e' <;> simp only [Bool.false_eq_true, if_false, if_true] at hlt'' ea eb
        case false.true =>
          obtain rfl : a = (k, (j : ℕ)) := hinj (ea.trans (by rw [endPlace, h1]))
          obtain rfl : b = (k.partner, (j : ℕ)) := hinj (eb.trans (by rw [endPlace, h2]))
          have hnot : ∀ x : HoleFoot, |endAbscissa x - 3 * ((j : ℝ) + 1)| = capWidth k →
              x ∉ labels W' := fun x hx h => absurd hx (hfar x h j).ne'
          exact ⟨rfl, hnot _ (by rw [h1]; simp [abs_of_pos w0]),
            hnot _ (by rw [h2]; simp [abs_of_pos w0])⟩
        all_goals linarith
      | right i =>
        simp only [CurvesData.diagram, hK, capData, Fin.addCases_right, vsegment_level] at ha hb
        have he := hinj ((congrArg (fun z => z.2.1) ha).symm.trans (congrArg (fun z => z.2.1) hb) :
          endPlace g a = endPlace g b)
        subst he
        exact absurd hp.1 (lt_irrefl _))
    (footCap θ X Y)
    (fun a _ _ _ => ⟨by simp [footPoint, footColour_footPartner], rfl⟩)
  have hnd' : (labels W).Nodup := hsort.imp fun h e => by subst e; exact lt_irrefl _ h
  exact presentedVal_eq_rowComparison_comp (pt := footColour X Y) hθ (fun _ => rfl) _
    (fun _ => rfl) (isCentred_of_pts hA) (isCentred_of_pts hB) hl hl' hval
    (AdjacentCaps.unique hnd' hf hκ) h h'

end Value

end DefectTQFT.HandlebodyModel

end

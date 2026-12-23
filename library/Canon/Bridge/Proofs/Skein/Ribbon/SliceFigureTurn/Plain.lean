import Canon.Bridge.Proofs.Skein.Ribbon.BendPaths
import Canon.Bridge.Proofs.Skein.Ribbon.SliceCores
import Canon.Bridge.Proofs.Skein.Ribbon.SliceFigureTurn.Height

/-!
# The plain middle of a cup or cap against its direction

Before it is turned a cup or cap against its direction is a bend at the levels of the plain arc:
one curve that changes from one arm to the other in the arc, with the ends of the elementary
tangle.

## Main definitions

* `RibbonSkein.OtherBridge.turnPlain`: the plain middle.

## Main results

* `RibbonSkein.OtherBridge.isMiddle_turn`: it is a middle part.
-/

noncomputable section

open Set Function RibbonGraphB
open scoped Manifold ContDiff

namespace RibbonSkein.OtherBridge

open Canon (TangleEnd SlicedTangle)
open Canon.Skein (coord IsStrands IsElementary)

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v} {a b : ℝ}

/-- The height of the plain middle. -/
def turnRise (top : Bool) (s : ℝ) : ℝ := turnHeight top (-arcHeight s)

/-- The heights of the plain middle. -/
def riseRange (top : Bool) : Set ℝ := bif top then Icc (41 / 64) 1 else Icc 0 (87 / 128)

/-- The share of the upper arm: the arc runs upwards along the row in a cup and downwards in a
cap. -/
def turnShare (top : Bool) (s : ℝ) : ℝ :=
  bif top then smoothStep (1 / 3) (2 / 3) s else 1 - smoothStep (1 / 3) (2 / 3) s

/-- The second coordinate of the plain middle. -/
def turnY (top : Bool) (L : ℕ) (s : ℝ) : ℝ :=
  (1 - turnShare top s) * armY L 0 (turnRise top s) + turnShare top s * armY L 1 (turnRise top s)

/-- The plain middle. -/
def turnPlain (top : Bool) (L : ℕ) (s : ℝ) : ℝ × ℝ × ℝ := (1 / 2, turnY top L s, turnRise top s)

/-- The parameter at the distance given by `u` from the end of the arm `i`. -/
def turnParam (top : Bool) (i : Fin 2) (u : ℝ) : ℝ := armParam (bif top then i else i.rev) u

theorem armY_eq_middle (L : ℕ) (i : Fin 2) {t : ℝ} (ht : t ∈ Icc (7 / 12 : ℝ) (17 / 24)) :
    armY L i t = 1 / 2 + armEnd i / 4 := by
  have hu : 4 * t - 2 ∈ Icc (1 / 3 : ℝ) (5 / 6) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [armY, wrapPath_of_mem ⟨by linarith [ht.1], by linarith [ht.2]⟩, armInner]
  rcases le_or_gt (4 * t - 2) (1 / 2) with h | h
  · rw [wrapPath_of_le (isFlatPath_const _) h, slidePath_of_ge (by linarith [hu.1])]
    ring
  rcases le_or_gt (4 * t - 2) (3 / 4) with h' | h'
  · rw [wrapPath_of_mem ⟨h.le, h'⟩]
    ring
  · rw [wrapPath_of_ge (isFlatPath_const _) h'.le, slidePath_of_le (by linarith [hu.2])]
    ring

theorem contDiff_turnRise (top : Bool) : ContDiff ℝ ∞ (turnRise top) :=
  (contDiff_turnHeight top).comp contDiff_arcHeight.neg

theorem hasDerivAt_turnRise (top : Bool) (s : ℝ) :
    HasDerivAt (turnRise top)
      (-(deriv (turnHeight top) (-arcHeight s) * deriv arcHeight s)) s :=
  ((((contDiff_turnHeight top).differentiable (by simp) _).hasDerivAt).comp s
    ((contDiff_arcHeight.differentiable (by simp) s).hasDerivAt.neg)).congr_deriv (mul_neg _ _)

theorem contDiff_turnShare (top : Bool) : ContDiff ℝ ∞ (turnShare top) := by
  cases top
  exacts [contDiff_const.sub (contDiff_smoothStep _ _), contDiff_smoothStep _ _]

theorem contDiff_turnY (top : Bool) (L : ℕ) : ContDiff ℝ ∞ (turnY top L) :=
  ((contDiff_const.sub (contDiff_turnShare top)).mul
      ((isFlatPath_armY L 0).contDiff.comp (contDiff_turnRise top))).add
    ((contDiff_turnShare top).mul
      ((isFlatPath_armY L 1).contDiff.comp (contDiff_turnRise top)))

theorem contDiff_turnPlain (top : Bool) (L : ℕ) : ContDiff ℝ ∞ (turnPlain top L) :=
  contDiff_const.prodMk ((contDiff_turnY top L).prodMk (contDiff_turnRise top))

theorem hasDerivAt_turnPlain (top : Bool) (L : ℕ) (s : ℝ) :
    HasDerivAt (turnPlain top L) (0, deriv (turnY top L) s,
      -(deriv (turnHeight top) (-arcHeight s) * deriv arcHeight s)) s :=
  (hasDerivAt_const _ _).prodMk
    ((((contDiff_turnY top L).differentiable (by simp)) s).hasDerivAt.prodMk
      (hasDerivAt_turnRise top s))

theorem turnRise_one_sub (top : Bool) (s : ℝ) : turnRise top (1 - s) = turnRise top s := by
  rw [turnRise, turnRise, arcHeight_one_sub]

theorem turnRise_param (top : Bool) (i : Fin 2) (u : ℝ) :
    turnRise top (turnParam top i u) = turnRise top u := by
  unfold turnParam armParam
  split_ifs
  exacts [rfl, turnRise_one_sub top u]

theorem turnShare_param (top : Bool) (i : Fin 2) (u : ℝ) :
    turnShare top (turnParam top i u) =
      if i = 0 then smoothStep (1 / 3) (2 / 3) u else 1 - smoothStep (1 / 3) (2 / 3) u := by
  have h := smoothStep_third_one_sub u
  fin_cases i <;> cases top <;> simp [turnShare, turnParam, armParam] at h ⊢ <;> linarith

/-- The arm that is followed at the parameter. -/
theorem turnY_param_of_le (top : Bool) (L : ℕ) (i : Fin 2) {u : ℝ} (hu : u ≤ 1 / 3) :
    turnY top L (turnParam top i u) = armY L i (turnRise top u) := by
  rw [turnY, turnShare_param, turnRise_param, smoothStep_of_le (by norm_num) hu]
  fin_cases i <;> simp

theorem turnY_param_sub (top : Bool) (L : ℕ) (u : ℝ) :
    turnY top L (turnParam top 1 u) - turnY top L (turnParam top 0 u) =
      (1 - 2 * smoothStep (1 / 3) (2 / 3) u) *
        (armY L 1 (turnRise top u) - armY L 0 (turnRise top u)) := by
  simp only [turnY, turnShare_param, turnRise_param, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
    if_true, if_false]
  ring

theorem arcHeight_mem_of_turn {s : ℝ} (hs : s ∈ Icc (-11 : ℝ) 12) :
    arcHeight s ∈ Icc (-11 : ℝ) (1 / 2) := by
  have h := arcHeight_mem_of_le (w := 11) (by norm_num) (s := s) (by norm_num; exact ⟨hs.1, hs.2⟩)
  exact h

theorem turnHeight_neg_half (top : Bool) :
    turnHeight top (-(1 / 2)) = bif top then 41 / 64 else 87 / 128 := by
  cases top
  · rw [turnHeight_cap_of_le (by norm_num)]; norm_num
  · norm_num [turnHeight]

theorem turnHeight_eleven (top : Bool) :
    turnHeight top 11 = bif top then 1 else 0 := by
  cases top
  · rw [turnHeight_cap_of_ge (by norm_num)]; norm_num
  · norm_num [turnHeight]

theorem turnRise_mem (top : Bool) {s : ℝ} (hs : s ∈ Icc (-11 : ℝ) 12) :
    turnRise top s ∈ riseRange top := by
  have h := arcHeight_mem_of_turn hs
  have h0 := outward_mul_turnHeight_le (top := top) (show -(1 / 2) ≤ -arcHeight s by linarith [h.2])
  have h1 := outward_mul_turnHeight_le (top := top) (show -arcHeight s ≤ 11 by linarith [h.1])
  rw [turnHeight_neg_half] at h0
  rw [turnHeight_eleven] at h1
  cases top <;>
    simp only [riseRange, turnRise, outward, cond_true, cond_false, Bool.false_eq_true, if_true,
      if_false, mem_Icc] at h0 h1 ⊢ <;>
    constructor <;> linarith

theorem turnRise_half (top : Bool) :
    turnRise top (1 / 2) = bif top then 41 / 64 else 87 / 128 := by
  rw [turnRise, arcHeight_half, turnHeight_neg_half]

/-- Each half of the plain middle has every height once. -/
theorem bijOn_turnRise (top : Bool) :
    BijOn (turnRise top) (Icc (-11) (1 / 2)) (riseRange top) := by
  refine ⟨fun s hs => turnRise_mem top ⟨hs.1, by linarith [hs.2]⟩, fun s hs t ht e => ?_, ?_⟩
  · rcases eq_or_eq_one_sub_of_arcHeight_eq (neg_injective (injective_turnHeight top e)) with h | h
    · exact h.symm
    · linarith [hs.2, ht.2]
  · have hc := (contDiff_turnRise top).continuous.continuousOn (s := Icc (-11 : ℝ) (1 / 2))
    have h2 := turnRise_half top
    have h1 : turnRise top (-11) = bif top then 1 else 0 := by
      rw [turnRise, arcHeight_of_le (by norm_num), neg_neg, turnHeight_eleven]
    cases top
    · have := intermediate_value_Icc (by norm_num) hc
      rw [h1, h2] at this
      exact this
    · have := intermediate_value_Icc' (by norm_num) hc
      rw [h1, h2] at this
      exact this

theorem turnParam_mem {top : Bool} (i : Fin 2) {u : ℝ} (hu : u ∈ Icc (-11 : ℝ) (1 / 2)) :
    turnParam top i u ∈ Icc (-11 : ℝ) 12 := by
  unfold turnParam armParam
  split_ifs <;> constructor <;> linarith [hu.1, hu.2]

theorem exists_turnParam (top : Bool) {s : ℝ} (hs : s ∈ Icc (-11 : ℝ) 12) :
    ∃ i u, u ∈ Icc (-11 : ℝ) (1 / 2) ∧ turnParam top i u = s := by
  have key : ∀ j : Fin 2, ∃ i : Fin 2, (bif top then i else i.rev) = j := fun j => by
    cases top
    exacts [⟨j.rev, Fin.rev_rev j⟩, ⟨j, rfl⟩]
  rcases le_total s (1 / 2) with h | h
  · obtain ⟨i, hi⟩ := key 0
    exact ⟨i, s, ⟨hs.1, h⟩, by simp [turnParam, hi, armParam]⟩
  · obtain ⟨i, hi⟩ := key 1
    exact ⟨i, 1 - s, ⟨by linarith [hs.2], by linarith⟩, by simp [turnParam, hi, armParam]⟩

/-- The plain middle meets itself nowhere. -/
theorem injective_turnPlain (top : Bool) (L : ℕ) : Injective (turnPlain top L) := by
  intro s t e
  have eh : arcHeight s = arcHeight t :=
    neg_injective (injective_turnHeight top (congrArg (fun w => w.2.2) e))
  rcases eq_or_eq_one_sub_of_arcHeight_eq eh with h | rfl
  · exact h.symm
  by_contra hne
  have ey : turnY top L s = turnY top L (1 - s) := congrArg (fun w => w.2.1) e
  have hd := (sub_pos.2 (armY_lt L (turnRise top s))).ne'
  have hS : 1 - 2 * turnShare top s ≠ 0 := by
    rcases lt_trichotomy s (1 / 2) with h | h | h
    · have := smoothStep_third_lt_half h
      cases top <;> simp only [turnShare, cond_true, cond_false] <;> intro h' <;> linarith
    · exact absurd (by linarith) hne
    · have := half_lt_smoothStep_third h
      cases top <;> simp only [turnShare, cond_true, cond_false] <;> intro h' <;> linarith
  have hsum : turnShare top (1 - s) = 1 - turnShare top s := by
    have := smoothStep_third_one_sub s
    cases top <;> simp only [turnShare, cond_true, cond_false] <;> linarith
  refine mul_ne_zero hS hd ?_
  rw [turnY, turnY, turnRise_one_sub, hsum] at ey
  linarith

/-- The plain middle lies between the arms. -/
theorem turnY_mem (top : Bool) (L : ℕ) (s : ℝ) :
    turnY top L s ∈ Icc (armY L 0 (turnRise top s)) (armY L 1 (turnRise top s)) := by
  have h0 : 0 ≤ turnShare top s ∧ turnShare top s ≤ 1 := by
    have := smoothStep_nonneg (1 / 3) (2 / 3) s
    have := smoothStep_le_one (1 / 3) (2 / 3) s
    cases top <;> simp only [turnShare, cond_true, cond_false] <;> constructor <;> linarith
  have h := (armY_lt L (turnRise top s)).le
  simp only [turnY, mem_Icc]
  constructor <;> nlinarith [mul_nonneg h0.1 (sub_nonneg.2 h), mul_nonneg (sub_nonneg.2 h0.2)
      (sub_nonneg.2 h)]

/-- The plain middle never stands still in the plane. -/
theorem deriv_turnPlain_ne_zero (top : Bool) (L : ℕ) (s : ℝ) :
    (deriv (turnPlain top L) s).2.1 ≠ 0 ∨ (deriv (turnPlain top L) s).2.2 ≠ 0 := by
  rw [(hasDerivAt_turnPlain top L s).deriv]
  rcases lt_trichotomy s (1 / 2) with h | rfl | h
  · exact Or.inr (by simp [deriv_turnHeight_ne_zero, (deriv_arcHeight_pos h).ne'])
  · left
    have hh := hasDerivAt_turnRise top (1 / 2)
    rw [deriv_arcHeight_half, mul_zero, neg_zero] at hh
    have hA : ∀ i, HasDerivAt (fun s => armY L i (turnRise top s)) 0 (1 / 2) := fun i =>
      ((((isFlatPath_armY L i).contDiff.differentiable (by simp))
        (turnRise top (1 / 2))).hasDerivAt.comp (1 / 2) hh).congr_deriv (mul_zero _)
    have hS := ((contDiff_turnShare top).differentiable (by simp) (1 / 2)).hasDerivAt
    have hY := (((hS.const_sub 1).mul (hA 0)).add (hS.mul (hA 1)))
    rw [show deriv (turnY top L) (1 / 2) = _ from hY.deriv]
    have hpos := deriv_smoothStep_pos (show (1 / 3 : ℝ) < 2 / 3 by norm_num)
      (t := 1 / 2) ⟨by norm_num, by norm_num⟩
    have hne : deriv (turnShare top) (1 / 2) ≠ 0 := by
      cases top
      · show deriv (fun x => 1 - smoothStep (1 / 3) (2 / 3) x) (1 / 2) ≠ 0
        rw [deriv_const_sub]
        exact neg_ne_zero.2 hpos.ne'
      · exact hpos.ne'
    have hlt := armY_lt L (turnRise top (1 / 2))
    simp only [mul_zero, add_zero]
    intro h0
    exact mul_ne_zero hne (sub_pos.2 hlt).ne' (by linarith)
  · exact Or.inr (by simp [deriv_turnHeight_ne_zero, (deriv_arcHeight_neg h).ne])

/-- The plain middle seen in the slab is an arc. -/
theorem isArcFamily_turn (hab : a < b) (top : Bool) (L : ℕ) :
    IsArcFamily (fun _ : Unit => slabChart a b ∘ turnPlain top L)
      (fun _ => Icc (-11) 12) fun _ => outward top := by
  refine ⟨fun _ => contDiff_slabChart.comp (contDiff_turnPlain top L),
    fun _ => ⟨_, _, by norm_num, rfl⟩, fun _ => by cases top <;> simp [outward],
    fun _ s _ => ?_, fun _ _ s _ t _ e =>
      ⟨rfl, injective_turnPlain top L (slabChart_injective hab e)⟩⟩
  rw [deriv_slabChart_comp a b ((contDiff_turnPlain top L).differentiable (by simp) s),
    slabLinear_apply]
  refine (deriv_turnPlain_ne_zero top L s).imp (fun h => ?_) fun h => ?_ <;>
    simp [h, (sub_pos.2 hab).ne']

/-- **The plain middle shows two strands that meet once.** -/
theorem exists_turn_strands (hab : a < b) (top : Bool) (L : ℕ) (k : κ) :
    ∃ (γ : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3)) (m : ℝ),
      m = (bif top then a + 41 / 64 * (b - a) else a + 87 / 128 * (b - a)) ∧ m ∈ Ioo a b ∧
      IsStrands (arcPicture (Coupon := Coupon) (fun _ : Unit => slabChart a b ∘ turnPlain top L)
          (fun _ => Icc (-11) 12) (fun _ => outward top) (fun _ => k) ∅)
        ![(k, !top), (k, top)] (fun _ => bif top then m else a)
        (fun _ => bif top then b else m) γ ∧
      γ 0 m = γ 1 m ∧
      ∀ y ∈ Icc (bif top then m else a) (bif top then b else m),
        y ≠ m → γ 0 y 0 < γ 1 y 0 := by
  have hba : 0 < b - a := sub_pos.2 hab
  set m := (bif top then a + 41 / 64 * (b - a) else a + 87 / 128 * (b - a)) with hm
  have hmI : m ∈ Ioo a b := by
    cases top <;> simp only [hm, cond_true, cond_false, mem_Ioo] <;> constructor <;> nlinarith
  have hmr : a + turnRise top (1 / 2) * (b - a) = m := by
    rw [turnRise_half]; cases top <;> rfl
  have hbij := bijOn_turnRise top
  set lo := bif top then m else a with hlo
  set hi := bif top then b else m with hhi
  set K := Icc (-11 : ℝ) (1 / 2)
  set g := invFunOn (turnRise top) K
  set T := fun y : ℝ => (y - a) / (b - a)
  have hT : ∀ y, a + T y * (b - a) = y := fun y => by
    simp only [T, div_mul_cancel₀ _ hba.ne']; ring
  have hTR : ∀ y, y ∈ Icc lo hi ↔ T y ∈ riseRange top := fun y => by
    have := hT y
    cases top <;> simp only [hlo, hhi, hm, riseRange, cond_true, cond_false, mem_Icc] <;>
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> nlinarith
  have hg : ∀ y ∈ Icc lo hi, g (T y) ∈ K ∧ turnRise top (g (T y)) = T y := fun y hy =>
    invFunOn_pos (hbij.surjOn ((hTR y).1 hy))
  have hgc : ContinuousOn g (riseRange top) := hbij.image_eq ▸
    Jordan.continuousOn_invFunOn isCompact_Icc (contDiff_turnRise top).continuous.continuousOn
      hbij.injOn
  have hpc : ∀ i, Continuous (turnParam top i) := fun i => by
    show Continuous fun u => if (bif top then i else i.rev) = 0 then u else 1 - u
    split_ifs <;> fun_prop
  refine ⟨fun i y => slabChart a b (turnPlain top L (turnParam top i (g (T y)))), m, rfl, hmI,
    ⟨fun i => ?_, fun i y hy => ?_, ?_, fun d hd => ?_⟩, ?_, fun y hy hne => ?_⟩
  · exact ((contDiff_slabChart (a := a) (b := b)).continuous.comp
      ((contDiff_turnPlain top L).continuous.comp (hpc i))).comp_continuousOn
        (hgc.comp (by fun_prop) fun y hy => (hTR y).1 hy)
  · rw [slabChart_height]
    show a + turnRise top (turnParam top i (g (T y))) * (b - a) = y
    rw [turnRise_param, (hg y hy).2, hT]
  · rw [ribbonSet_arcPicture, iUnion_const]
    ext q
    simp only [mem_iUnion, mem_image, comp_apply]
    constructor
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨i, u, hu, rfl⟩ := exists_turnParam top hs
      have hTu : T (a + turnRise top u * (b - a)) = turnRise top u := by
        simp [T, hba.ne']
      refine ⟨i, a + turnRise top u * (b - a), (hTR _).2 (by rw [hTu]; exact hbij.mapsTo hu), ?_⟩
      simp only [g, hTu, hbij.injOn.leftInvOn_invFunOn hu]
    · rintro ⟨i, y, hy, rfl⟩
      exact ⟨_, turnParam_mem i (hg y hy).1, rfl⟩
  · refine ⟨(isArcFamily_turn hab top L).isFramedLeft hd, fun i y hy he => ?_⟩
    obtain ⟨u', s, hs, r, hr, rfl⟩ := hd
    have hse : s = turnParam top i (g (T y)) :=
      injective_turnPlain top L (slabChart_injective hab he)
    subst hse
    obtain ⟨⟨-, hu⟩, hh⟩ := hg y (Ioo_subset_Icc_self hy)
    have hne : g (T y) ≠ 1 / 2 := fun h => by
      rw [h] at hh
      have := hT y
      rw [← hh, hmr] at this
      simp only [mem_Ioo] at hy
      cases top <;> simp only [cond_true, cond_false] at hy <;> linarith [hy.1, hy.2]
    have hlt : g (T y) < 1 / 2 := lt_of_le_of_ne hu hne
    refine ⟨by fin_cases i <;> rfl, ?_⟩
    have hd : coord 1 (leftPoint ((slabChart a b ∘ turnPlain top L) (turnParam top i (g (T y))))
        ((r * outward top) • deriv (slabChart a b ∘ turnPlain top L) (turnParam top i (g (T y))))
          k).direction =
        -(r * (b - a) * (outward top * deriv (turnHeight top)
          (-arcHeight (turnParam top i (g (T y))))) *
            deriv arcHeight (turnParam top i (g (T y)))) := by
      show ((r * outward top) • deriv (slabChart a b ∘ turnPlain top L)
        (turnParam top i (g (T y))) : EuclideanSpace ℝ (Fin 3)) 1 = _
      rw [deriv_slabChart_comp a b ((contDiff_turnPlain top L).differentiable (by simp) _),
        (hasDerivAt_turnPlain top L _).deriv, slabLinear_apply]
      simp
      ring
    simp only [Function.comp_apply] at hd ⊢
    rw [hd]
    have hH := outward_mul_deriv_turnHeight top (-arcHeight (turnParam top i (g (T y))))
    set D := outward top * deriv (turnHeight top) (-arcHeight (turnParam top i (g (T y)))) with hD
    have hA : 0 < r * (b - a) * D := mul_pos (mul_pos hr hba) (by linarith)
    have hp := mul_pos hA (deriv_arcHeight_pos hlt)
    have hn := mul_neg_of_pos_of_neg hA
      (deriv_arcHeight_neg (show 1 / 2 < 1 - g (T y) by linarith))
    fin_cases i <;> cases top <;> simp [turnParam, armParam, outward] at hp hn hD ⊢ <;> linarith
  · have hmm : m ∈ Icc lo hi := by
      cases top <;> simp only [hlo, hhi, cond_true, cond_false, mem_Icc] <;>
        exact ⟨by linarith [hmI.1], by linarith [hmI.2]⟩
    have h2 : g (T m) = 1 / 2 := by
      obtain ⟨hu, hh⟩ := hg _ hmm
      refine hbij.injOn hu ⟨by norm_num, le_rfl⟩ (hh.trans ?_)
      rw [← hmr]
      simp [T, hba.ne']
    simp only [h2]
    congr 2
    cases top <;> norm_num [turnParam, armParam]
  · obtain ⟨⟨-, hu⟩, hh⟩ := hg y hy
    have hlt : g (T y) < 1 / 2 := lt_of_le_of_ne hu fun h => hne <| by
      rw [h] at hh
      rw [← hT y, ← hh, hmr]
    have h1 := turnY_param_sub top L (g (T y))
    have h2 := mul_pos (show 0 < 1 - 2 * smoothStep (1 / 3) (2 / 3) (g (T y)) by
        linarith [smoothStep_third_lt_half hlt])
      (sub_pos.2 (armY_lt L (turnRise top (g (T y)))))
    show 2 * turnY top L (turnParam top 0 (g (T y))) - 1 <
      2 * turnY top L (turnParam top 1 (g (T y))) - 1
    linarith

/-- A height near the faces belongs to an arm. -/
theorem turnPlain_band (top : Bool) {s : ℝ} (hs : s ∈ Icc (-11 : ℝ) 12)
    (h : turnRise top s ≤ 1 / 12 ∨ 11 / 12 ≤ turnRise top s) :
    ∃ i u, u < 0 ∧ turnParam top i u = s := by
  obtain ⟨i, u, hu, rfl⟩ := exists_turnParam top hs
  refine ⟨i, u, ?_, rfl⟩
  by_contra hu0
  have h0 := arcHeight_nonneg (s := u) ⟨not_lt.1 hu0, by linarith [hu.2]⟩
  have h1 := arcHeight_le_half u
  have hm := turnHeight_mem_middle top (d := -arcHeight u) ⟨by linarith, by linarith⟩
  rw [turnRise_param, turnRise] at h
  rcases h with h | h <;> linarith [hm.1, hm.2]

/-- Near the face of its ends the plain middle consists of its two vertical ends. -/
theorem isRowBand_turn (top : Bool) (L : ℕ) (k : κ) :
    IsRowBand (fun _ : Unit => turnPlain top L)
      (fun _ => Icc (-11) 12) (fun _ => outward top) (fun _ => k) L
      [(k, !top), (k, top)] (bif top then Icc (11 / 12) 1 else Icc 0 (1 / 12)) := by
  set I := (bif top then Icc (11 / 12 : ℝ) 1 else Icc 0 (1 / 12)) with hI
  have hY : ∀ i, EqOn (armY L i) (fun _ => rowPos (L + i)) I := fun i t ht => by
    cases top <;> simp only [hI, cond_true, cond_false] at ht
    exacts [armY_eq_of_le L i ht.2, armY_eq_of_ge L i ht.1]
  have hget : ∀ i : Fin 2, [(k, !top), (k, top)][(i : ℕ)]? = some (k, armUp (!top) i) := fun i => by
    fin_cases i <;> simp [armUp]
  have hband : ∀ t ∈ I, t ≤ 1 / 12 ∨ 11 / 12 ≤ t := fun t ht => by
    cases top <;> simp only [hI, cond_true, cond_false] at ht
    exacts [Or.inl ht.2, Or.inr ht.1]
  have hrange : ∀ t ∈ I, t ∈ riseRange top := fun t ht => by
    cases top <;> simp only [hI, riseRange, cond_true, cond_false, mem_Icc] at ht ⊢ <;>
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨fun _ s hs hsI => ?_, fun j e hj t ht => ?_⟩
  · have hh : turnRise top s ∈ I := hsI
    obtain ⟨i, u, hu, rfl⟩ := turnPlain_band top hs (hband _ hh)
    rw [turnRise_param] at hh
    refine ⟨i, _, hget i, rfl, ?_, -(deriv (turnHeight top) (-arcHeight (turnParam top i u)) *
      deriv arcHeight (turnParam top i u)), ?_, ?_⟩
    · refine Prod.ext rfl (Prod.ext ?_ rfl)
      show turnY top L (turnParam top i u) = _
      rw [turnY_param_of_le top L i (by linarith), hY i hh]
    · have hpar : HasDerivAt (turnParam top i) (if (bif top then i else i.rev) = 0 then 1 else -1)
          u := by
        show HasDerivAt (fun u => if (bif top then i else i.rev) = 0 then u else 1 - u) _ u
        split_ifs
        exacts [hasDerivAt_id u, (hasDerivAt_id u).const_sub 1]
      have hY0 : deriv (turnY top L) (turnParam top i u) = 0 := by
        have hd := (((contDiff_turnY top L).differentiable (by simp)) _).hasDerivAt.comp u hpar
        have hA := ((isFlatPath_armY L i).contDiff.differentiable (by simp) (turnRise top u))
        have hA0 : deriv (armY L i) (turnRise top u) = 0 :=
          (show UniqueDiffOn ℝ I by cases top <;> exact uniqueDiffOn_Icc (by norm_num)) _ hh
            |>.eq_deriv _ hA.hasDerivAt.hasDerivWithinAt
              ((hasDerivWithinAt_const _ I (rowPos (L + i))).congr (hY i) (hY i hh))
        have hc : HasDerivAt (turnY top L ∘ turnParam top i) 0 u := by
          refine HasDerivAt.congr_of_eventuallyEq ?_ (Filter.eventually_of_mem
            (Iio_mem_nhds (show u < 1 / 3 by linarith)) fun v hv =>
              turnY_param_of_le top L i (le_of_lt hv))
          exact (hA.hasDerivAt.comp u (hasDerivAt_turnRise top u)).congr_deriv (by simp [hA0])
        have := hd.unique hc
        exact (mul_eq_zero.1 this).resolve_right (by split_ifs <;> norm_num)
      rw [(hasDerivAt_turnPlain top L _).deriv, hY0]
    · have h1 := mul_pos (show 0 < outward top * deriv (turnHeight top) (-arcHeight u) by
        linarith [outward_mul_deriv_turnHeight top (-arcHeight u)])
        (deriv_arcHeight_pos (show u < 1 / 2 by linarith))
      have h2 := mul_neg_of_pos_of_neg (show 0 < outward top * deriv (turnHeight top)
          (-arcHeight (1 - u)) by
        linarith [outward_mul_deriv_turnHeight top (-arcHeight (1 - u))])
        (deriv_arcHeight_neg (show 1 / 2 < 1 - u by linarith))
      fin_cases i <;> cases top <;> simp [turnParam, armParam, armUp, outward] at h1 h2 ⊢ <;>
        linarith
  · obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.1 hj
    obtain ⟨u, hu, rfl⟩ := (bijOn_turnRise top).surjOn (hrange t ht)
    have hu0 : u ≤ 1 / 3 := by
      by_contra hh
      have h0 := arcHeight_nonneg (s := u) ⟨by linarith, by linarith [hu.2]⟩
      have hm := turnHeight_mem_middle top (d := -arcHeight u)
        ⟨by linarith [arcHeight_le_half u], by linarith⟩
      rcases hband _ ht with h | h <;> rw [turnRise] at h <;> linarith [hm.1, hm.2]
    refine ⟨(), _, turnParam_mem ⟨j, hlt⟩ hu, Prod.ext rfl (Prod.ext ?_ (turnRise_param top _ u))⟩
    show turnY top L _ = _
    rw [turnY_param_of_le top L _ hu0, hY _ ht]

variable {x : SlicedTangle.Slice κ Coupon}

/-- **The plain middle of a cup or cap against its direction.** -/
theorem isMiddle_turn (hab : a < b) (top : Bool) (k : κ)
    (hx : x.gen = bif top then .cup (k, false) else .cap (k, true)) :
    IsMiddle x a b (fun _ : Unit => turnPlain top x.left.length)
      (fun _ => Icc (-11) 12) (fun _ => outward top) (fun _ => k) ∅ := by
  set L := x.left.length
  refine
    { contDiff := fun _ => contDiff_turnPlain top L
      interval := fun _ => ⟨_, _, by norm_num, rfl⟩
      sign_ne_zero := fun _ => by cases top <;> simp [outward]
      regular := fun _ s _ => deriv_turnPlain_ne_zero top L s
      injective := fun _ _ s _ t _ e => ⟨rfl, injective_turnPlain top L e⟩
      height := fun _ s hs => ?_
      between := fun _ s hs => ?_
      coupons := fun e he => absurd he (notMem_empty e)
      elementary := ?_
      bottom := ?_
      top := ?_
      face := fun _ => ⟨-11, ⟨le_rfl, by norm_num⟩, ?_⟩ }
  · have h := turnRise_mem top hs
    cases top <;> simp only [riseRange, cond_true, cond_false, mem_Icc] at h <;>
      exact ⟨h.1.trans' (by norm_num), h.2.trans (by norm_num)⟩
  · obtain ⟨h0, h1⟩ := turnY_mem top L s
    obtain ⟨ha0, ha1, -⟩ := armY_between L 0 (turnRise top s)
    obtain ⟨-, -, hb2⟩ := armY_between L 1 (turnRise top s)
    have hh := turnRise_mem top hs
    refine ⟨by norm_num [turnPlain], ha0.trans_le h0, ha1.trans_le h0, h1.trans_lt ?_⟩
    cases top <;>
      simp only [riseRange, cond_true, cond_false, mem_Icc] at hh hx <;>
      rw [hx]
    · exact hb2.trans_eq (wallRight_congr_of_le (by linarith [hh.2]) _ _ _)
    · exact hb2.trans_eq (wallRight_congr_of_ge (by linarith [hh.1]) _ _ _)
  · rw [hx]
    obtain ⟨γ, m, -, hm, hγ, hmeet, hlt⟩ :=
      exists_turn_strands (Coupon := Coupon) (a := a) (b := b) hab top L k
    cases top <;> simp only [cond_true, cond_false, Bool.not_true, Bool.not_false] at hγ hlt ⊢
    · refine ⟨rfl, γ, m, hm, hγ, hmeet, fun y hy => ?_⟩
      exact hlt y (Ico_subset_Icc_self hy) hy.2.ne
    · refine ⟨rfl, γ, m, hm, hγ, hmeet, fun y hy => ?_⟩
      exact hlt y (Ioc_subset_Icc_self hy) hy.1.ne'
  · rw [hx]
    cases top
    · exact isRowBand_turn false L k
    · refine isRowBand_nil fun _ s hs h => ?_
      have := turnRise_mem true hs
      simp only [riseRange, cond_true, mem_Icc] at this
      linarith [this.1, show turnRise true s ≤ 1 / 12 from h.2]
  · rw [hx]
    cases top
    · refine isRowBand_nil fun _ s hs h => ?_
      have := turnRise_mem false hs
      simp only [riseRange, cond_false, mem_Icc] at this
      linarith [this.2, show 11 / 12 ≤ turnRise false s from h.1]
    · exact isRowBand_turn true L k
  · show turnRise top (-11) = 0 ∨ turnRise top (-11) = 1
    rw [turnRise, arcHeight_of_le (by norm_num), neg_neg, turnHeight_eleven]
    cases top
    exacts [Or.inl rfl, Or.inr rfl]

end RibbonSkein.OtherBridge

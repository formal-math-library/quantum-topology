/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.Screen
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.SpiderSqueeze
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.SpiderSign
import Canon.Lemmas.Analysis.BendProfile
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.StagedLeg

/-!
# The move of a spider

In a window straight space has coordinates along the axes of the screen about the middle of the
spider, linear in the model.  The move of the spider squeezes its middle in the model, puts it
through the four staged shears, far inside the straight parts of the legs, and translates it
across the page, fading linearly up to the height of the ends of the legs.  A straight part of a
leg then is the sheared line plus the profile of the bend times the translation.

## Main definitions

* `Coordinates.screenFrame`: the coordinates along the axes of the screen about a point.
* `Coordinates.SpiderMove`: the parameters of a move, `SpiderMove.apply` the move.
* `Coordinates.SpiderMove.still`: an open set where nothing moves.

## Main results

* `Coordinates.screen_eq_add`: the screen in these coordinates.
* `Coordinates.exists_windowFrame`: the map to a window in these coordinates.
* `Coordinates.SpiderMove.inFrame_ray`: the move along a straight part of a leg.
* `Coordinates.SpiderMove.exists_bound`: with a small range and corner the picture stays inside.
-/

open Set Filter Function
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Coordinates

open RibbonGraphB.ScreenShear (staged stagedUpTo)
open MoveBall (squeezeTo rateTo radiusSq squeezeOuterSq)
open Cell (toSpace place windowTime straightPoint)

/-- The coordinates of straight space about `o` along the axes of the screen: depth towards the
viewer, across and height. -/
def screenFrame (o p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (o.2.1 - p.2.1, p.1 - o.1 + (p.2.1 - o.2.1) / 20, o.2.2 - p.2.2)

/-- The point with given coordinates about `o`. -/
def screenUnframe (o x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (o.1 + x.2.1 + x.1 / 20, o.2.1 - x.1, o.2.2 - x.2.2)

theorem screenUnframe_screenFrame (o p : ℝ × ℝ × ℝ) : screenUnframe o (screenFrame o p) = p := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [screenFrame, screenUnframe]
  ring

theorem screenFrame_screenUnframe (o x : ℝ × ℝ × ℝ) : screenFrame o (screenUnframe o x) = x := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [screenFrame, screenUnframe]
  ring

theorem contDiff_screenFrame (o : ℝ × ℝ × ℝ) : ContDiff ℝ ∞ (screenFrame o) := by
  unfold screenFrame
  fun_prop

theorem contDiff_screenUnframe (o : ℝ × ℝ × ℝ) : ContDiff ℝ ∞ (screenUnframe o) := by
  unfold screenUnframe
  fun_prop

/-- **The screen in these coordinates** differs by positive factors and a shift. -/
theorem screen_eq_add (n : ℕ) (ε : ℝ) (o p : ℝ × ℝ × ℝ) :
    screen n ε p = screen n ε o + (straightScale n * (screenFrame o p).1,
      4 / 3 * straightScale n * (screenFrame o p).2.1, (screenFrame o p).2.2 / (1 - 2 * ε)) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp [screen, screenFrame, slant, straightPos, straightPoint] <;> ring

/-- **The map to a window** is linear in these coordinates about its middle. -/
theorem exists_windowFrame {P : Fin 4 → ℂ}
    (hP : LinearIndependent ℝ ![P 1 - P 3, P 2 - P 0]) {F : ℕ} (hF : 0 < F) (k : ℕ) :
    ∃ M : (ℝ × ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ × ℝ), ∀ u,
      screenFrame (toSpace (place P 0) (windowTime F k 0))
        (toSpace (place P u) (windowTime F k u)) = M u := by
  set D : ℝ × ℝ × ℝ → ℂ := fun v => ∑ a, MoveBall.baryRate a v • P a with hD
  set L : (ℝ × ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ × ℝ) :=
    { toFun := fun v => (-(D v).im, (D v).re + (D v).im / 20,
        -(MoveBall.rate * (v.2.2 / 4) / F))
      map_add' := fun v v' => by
        refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
          simp [hD, Fin.sum_univ_four, MoveBall.baryRate, DualModel.bary] <;> ring
      map_smul' := fun t v => by
        refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
          simp [hD, Fin.sum_univ_four, MoveBall.baryRate, DualModel.bary] <;> ring }
  have hinj : Injective L := (injective_iff_map_eq_zero _).2 fun v hv => by
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero,
      neg_eq_zero] at hv
    obtain ⟨h₁, h₂, h₃⟩ := hv
    have hz : v.2.2 = 0 := by
      have hF' : (F : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hF.ne'
      simpa [hF', MoveBall.rate] using h₃
    have hre : (D v).re = 0 := by simpa [h₁] using h₂
    have e : (v.1 / 2) • (P 1 - P 3) + (v.2.1 / 2) • (P 2 - P 0) = 0 := by
      refine Complex.ext ?_ ?_
      · refine Eq.trans ?_ hre
        simp [hD, Fin.sum_univ_four, MoveBall.baryRate, DualModel.bary, hz]
        ring
      · refine Eq.trans ?_ h₁
        simp [hD, Fin.sum_univ_four, MoveBall.baryRate, DualModel.bary, hz]
        ring
    obtain ⟨e₁, e₂⟩ := LinearIndependent.pair_iff.1 hP _ _ e
    exact Prod.ext (show v.1 = 0 by linarith) (Prod.ext (show v.2.1 = 0 by linarith) hz)
  refine ⟨(LinearEquiv.ofInjectiveEndo L hinj).toContinuousLinearEquiv, fun u => ?_⟩
  rw [LinearEquiv.coe_toContinuousLinearEquiv', LinearEquiv.coe_ofInjectiveEndo]
  have hu := Cell.place_add_smul P 0 u 1
  simp only [zero_add, one_smul] at hu
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp [L, hD, screenFrame, toSpace, windowTime, hu]; all_goals ring

/-- The parameters of the move of a spider. -/
structure SpiderMove where
  /-- The middle of the spider. -/
  origin : ℝ × ℝ × ℝ
  /-- The model in the coordinates along the axes of the screen about the middle. -/
  frame : (ℝ × ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ × ℝ)
  /-- The forms of the four shears. -/
  forms : ℕ → ℝ × ℝ
  /-- The ratio of their ranges. -/
  ratio : ℝ
  /-- The largest range. -/
  range : ℝ
  /-- The factor of the squeeze at the centre. -/
  factor : ℝ
  /-- The translation of the middle: in depth and across. -/
  shift : ℝ × ℝ
  /-- The height at which it has faded. -/
  height : ℝ
  /-- The width of the corners of the bend. -/
  corner : ℝ

namespace SpiderMove

/-- The parameters are in their ranges. -/
structure IsFit (S : SpiderMove) : Prop where
  one_le_ratio : 1 ≤ S.ratio
  range_pos : 0 < S.range
  factor_mem : S.factor ∈ Ioc (0 : ℝ) 1
  height_pos : 0 < S.height
  corner_pos : 0 < S.corner
  corner_le : S.corner ≤ 1 / 6

variable (S : SpiderMove) {r : ℝ} {p x : ℝ × ℝ × ℝ}

/-- The translation, as a vector. -/
def shiftVec : ℝ × ℝ × ℝ := (S.shift.1, S.shift.2, 0)

/-- The bend in the proportion `r`. -/
def bend (r : ℝ) (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  x + (r * Real.bendProfile S.corner (x.2.2 / S.height)) • S.shiftVec

/-- The move in the coordinates about the middle. -/
def inFrame (r : ℝ) (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  S.bend r (staged S.forms S.ratio S.range r (S.frame (squeezeTo S.factor r (S.frame.symm x))))

/-- **The move** of straight space in the proportion `r`. -/
def apply (r : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  screenUnframe S.origin (S.inFrame r (screenFrame S.origin p))

/-- Where nothing moves: outside the squeeze, beyond all shears and above the bend. -/
def still : Set (ℝ × ℝ × ℝ) :=
  {p | squeezeOuterSq < radiusSq (S.frame.symm (screenFrame S.origin p)) ∧
    2 * S.range < |(screenFrame S.origin p).1| ∧ S.height < |(screenFrame S.origin p).2.2|}

theorem bend_zero (x : ℝ × ℝ × ℝ) : S.bend 0 x = x := by simp [bend]

theorem bend_bend_neg (r : ℝ) (x : ℝ × ℝ × ℝ) : S.bend r (S.bend (-r) x) = x := by
  simp [bend, shiftVec, Prod.ext_iff]

theorem bend_neg_bend (r : ℝ) (x : ℝ × ℝ × ℝ) : S.bend (-r) (S.bend r x) = x := by
  simpa using S.bend_bend_neg (-r) x

theorem contDiff_bend : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ × ℝ => S.bend q.1 q.2 :=
  contDiff_snd.add ((contDiff_fst.mul ((Real.bendProfile.contDiff _).comp
    ((contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).div_const _))).smul contDiff_const)

theorem bijective_fderiv_bend (r : ℝ) (x : ℝ × ℝ × ℝ) : Bijective (fderiv ℝ (S.bend r) x) := by
  have hd : ∀ r, Differentiable ℝ (S.bend r) := fun r =>
    (S.contDiff_bend.comp (contDiff_const (c := r) |>.prodMk contDiff_id)).differentiable (by simp)
  have h : ∀ r w, fderiv ℝ (fun u => S.bend r (S.bend (-r) u)) w =
      ContinuousLinearMap.id ℝ _ := fun r w => by simp only [bend_bend_neg, fderiv_fun_id]
  have hinj : Injective (fderiv ℝ (S.bend r) x) := fun a b e => by
    have h' := h (-r) x
    rw [neg_neg, fderiv_fun_comp x (hd _ _) (hd _ x)] at h'
    simpa [← ContinuousLinearMap.comp_apply, h'] using
      congrArg (fderiv ℝ (S.bend (-r)) (S.bend r x)) e
  exact ⟨hinj, LinearMap.surjective_of_injective
    (f := (fderiv ℝ (S.bend r) x : ℝ × ℝ × ℝ →ₗ[ℝ] ℝ × ℝ × ℝ)) hinj⟩

theorem apply_zero (p : ℝ × ℝ × ℝ) : S.apply 0 p = p := by
  simp [apply, inFrame, bend_zero, staged, RibbonGraphB.ScreenShear.stagedUpTo_zero,
    MoveBall.squeezeTo_zero, screenUnframe_screenFrame]

theorem contDiff_apply : ContDiff ℝ ∞ (uncurry S.apply) := by
  have hx : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ × ℝ =>
      S.frame (squeezeTo S.factor q.1 (S.frame.symm (screenFrame S.origin q.2))) :=
    S.frame.contDiff.comp ((MoveBall.contDiff_squeezeTo S.factor).comp
      (contDiff_fst.prodMk (S.frame.symm.contDiff.comp
        ((contDiff_screenFrame S.origin).comp contDiff_snd))))
  exact (contDiff_screenUnframe S.origin).comp (S.contDiff_bend.comp (contDiff_fst.prodMk
    ((RibbonGraphB.ScreenShear.contDiff_stagedUpTo 4).comp (contDiff_fst.prodMk hx))))

variable {S}

theorem apply_injective (hS : S.IsFit) (hr : r ∈ Icc (0 : ℝ) 1) : Injective (S.apply r) := by
  show Injective (screenUnframe S.origin ∘ S.bend r ∘ stagedUpTo S.forms S.ratio S.range r 4 ∘
    S.frame ∘ squeezeTo S.factor r ∘ S.frame.symm ∘ screenFrame S.origin)
  exact (LeftInverse.injective (screenFrame_screenUnframe S.origin)).comp
    ((LeftInverse.injective (S.bend_neg_bend r)).comp
    ((RibbonGraphB.ScreenShear.stagedUpTo_injective r 4).comp (S.frame.injective.comp
    ((MoveBall.squeezeTo_injective hS.factor_mem hr).comp (S.frame.symm.injective.comp
    (LeftInverse.injective (screenUnframe_screenFrame S.origin)))))))

theorem bijective_fderiv_apply (hS : S.IsFit) (hr : r ∈ Icc (0 : ℝ) 1) (p : ℝ × ℝ × ℝ) :
    Bijective (fderiv ℝ (S.apply r) p) := by
  have hdiag : ∀ {f g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {q : ℝ × ℝ × ℝ}, Differentiable ℝ f →
      Differentiable ℝ g → Bijective (fderiv ℝ f (g q)) → Bijective (fderiv ℝ g q) →
      Bijective (fderiv ℝ (f ∘ g) q) := fun {f g q} hf hg h h' => by
    rw [fderiv_comp q (hf _) (hg _), ContinuousLinearMap.coe_comp]
    exact h.comp h'
  have inv : ∀ {f g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (q : ℝ × ℝ × ℝ), Differentiable ℝ f →
      Differentiable ℝ g → (∀ y, g (f y) = y) →
      Bijective (fderiv ℝ f q) := fun {f g} q hf hg e => by
    have h := (hg (f q)).hasFDerivAt.comp q (hf q).hasFDerivAt
    have h' : HasFDerivAt (g ∘ f) (ContinuousLinearMap.id ℝ _) q := by
      simpa [show g ∘ f = id from funext e] using hasFDerivAt_id q
    have hi : Injective (fderiv ℝ f q) := fun a b hab => by
      simpa [← ContinuousLinearMap.comp_apply, h.unique h'] using
        congrArg (fderiv ℝ g (f q)) hab
    exact ⟨hi, LinearMap.surjective_of_injective
      (f := (fderiv ℝ f q : ℝ × ℝ × ℝ →ₗ[ℝ] ℝ × ℝ × ℝ)) hi⟩
  have d₁ := (contDiff_screenUnframe S.origin).differentiable (by simp)
  have d₂ := (S.contDiff_bend.comp (contDiff_const (c := r) |>.prodMk contDiff_id)).differentiable
    (by simp)
  have d₃ := ((RibbonGraphB.ScreenShear.contDiff_stagedUpTo (g := S.forms) (P := S.ratio)
    (ξ := S.range) 4).comp (contDiff_const (c := r) |>.prodMk contDiff_id)).differentiable
      (by simp)
  have d₅ := ((MoveBall.contDiff_squeezeTo S.factor).comp
    (contDiff_const (c := r) |>.prodMk contDiff_id)).differentiable (by simp)
  have d₄ := S.frame.differentiable
  have d₆ := S.frame.symm.differentiable
  have d₇ := (contDiff_screenFrame S.origin).differentiable (by simp)
  show Bijective (fderiv ℝ (screenUnframe S.origin ∘ (S.bend r ∘
    (stagedUpTo S.forms S.ratio S.range r 4 ∘ (S.frame ∘ (squeezeTo S.factor r ∘
      (S.frame.symm ∘ screenFrame S.origin)))))) p)
  refine hdiag d₁ (d₂.comp (d₃.comp (d₄.comp (d₅.comp (d₆.comp d₇)))))
    (inv _ d₁ d₇ (screenFrame_screenUnframe S.origin)) ?_
  refine hdiag d₂ (d₃.comp (d₄.comp (d₅.comp (d₆.comp d₇)))) (S.bijective_fderiv_bend r _) ?_
  refine hdiag d₃ (d₄.comp (d₅.comp (d₆.comp d₇)))
    (RibbonGraphB.ScreenShear.bijective_fderiv_stagedUpTo r 4 _) ?_
  refine hdiag d₄ (d₅.comp (d₆.comp d₇)) (inv _ d₄ d₆ S.frame.symm_apply_apply) ?_
  refine hdiag d₅ (d₆.comp d₇) (MoveBall.bijective_fderiv_squeezeTo hS.factor_mem hr _) ?_
  exact hdiag d₆ d₇ (inv _ d₆ d₄ S.frame.apply_symm_apply)
    (inv _ d₇ d₁ (screenUnframe_screenFrame S.origin))

/-! ### The shears move little and the bend is a translation near the middle height -/

/-- Each shear moves by at most twice the range. -/
theorem norm_staged_sub_le (hS : S.IsFit) (hr : r ∈ Icc (0 : ℝ) 1) (x : ℝ × ℝ × ℝ) :
    ‖staged S.forms S.ratio S.range r x - x‖ ≤ 8 * S.range := by
  have hP : 0 < S.ratio := zero_lt_one.trans_le hS.one_le_ratio
  suffices h : ∀ k, ‖stagedUpTo S.forms S.ratio S.range r k x - x‖ ≤ k * (2 * S.range) by
    have := h 4
    norm_num at this
    unfold staged
    linarith
  intro k
  induction k with
  | zero => simp [stagedUpTo]
  | succ k ih =>
    set Z := RibbonGraphB.ScreenShear.stage S.forms S.ratio S.range k
    have hw : Z.width ≤ S.range :=
      div_le_self hS.range_pos.le (one_le_pow₀ hS.one_le_ratio)
    have hwpos : 0 < Z.width := RibbonGraphB.ScreenShear.width_pos hP hS.range_pos k
    have h : ∀ y, ‖Z.move r y - y‖ ≤ 2 * S.range := fun y => by
      have hb : ∀ a b, |r * Z.way a b| ≤ 2 * S.range := fun a b => by
        rw [abs_mul, abs_of_nonneg hr.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) hr.2).trans
          ((Z.abs_way_le hwpos a b).trans (by linarith))
      have h0 : (0 : ℝ) ≤ 2 * S.range := by linarith [hS.range_pos]
      have hb' : ∀ a b, |r| * |Z.way a b| ≤ 2 * S.range := fun a b => by
        rw [← abs_mul]
        exact hb a b
      unfold RibbonGraphB.ScreenShear.move
      cases Z.up <;> simp [Prod.norm_def, Real.norm_eq_abs, hb', h0]
    rw [show stagedUpTo S.forms S.ratio S.range r (k + 1) x =
      Z.move r (stagedUpTo S.forms S.ratio S.range r k x) from rfl]
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (le_trans (add_le_add (h _) ih) ?_)
    push_cast
    linarith

/-- Near the middle height the bend is the translation. -/
theorem bend_of_abs_le (hS : S.IsFit) (h : |x.2.2| ≤ S.corner * S.height) (r : ℝ) :
    S.bend r x = x + r • S.shiftVec := by
  rw [bend, Real.bendProfile.of_abs_le hS.corner_pos hS.corner_le, mul_one]
  rwa [abs_div, abs_of_pos hS.height_pos, div_le_iff₀ hS.height_pos]

/-- Far in depth only the squeeze and the bend move. -/
theorem inFrame_of_far (hS : S.IsFit)
    (h : 2 * S.range ≤ |(S.frame (squeezeTo S.factor r (S.frame.symm x))).1|) :
    S.inFrame r x = S.bend r (S.frame (squeezeTo S.factor r (S.frame.symm x))) := by
  have hP : 0 < S.ratio := zero_lt_one.trans_le hS.one_le_ratio
  rw [inFrame, RibbonGraphB.ScreenShear.staged_of_reach hP hS.range_pos fun j _ => le_trans ?_ h]
  exact mul_le_mul_of_nonneg_left (div_le_self hS.range_pos.le (one_le_pow₀ hS.one_le_ratio))
    zero_le_two

/-- **A straight part of a leg** is its sheared line plus the bend times the translation, when
the range of the shears is small against the corner of the bend. -/
theorem inFrame_ray (hS : S.IsFit) {v : ℝ × ℝ × ℝ}
    (hv : 2 * S.range * |v.2.2| + 8 * S.range * |v.1| ≤ S.corner * S.height * |v.1|)
    (hv₀ : v.1 ≠ 0) {w : ℝ × ℝ × ℝ} {s : ℝ}
    (hw : S.frame (squeezeTo S.factor 1 w) = s • v) :
    S.inFrame 1 (S.frame w) = staged S.forms S.ratio S.range 1 (s • v) +
      Real.bendProfile S.corner (s * v.2.2 / S.height) • S.shiftVec := by
  rw [inFrame, S.frame.symm_apply_apply, hw]
  rcases le_or_gt (2 * S.range) |s * v.1| with h | h
  · have hP : 0 < S.ratio := zero_lt_one.trans_le hS.one_le_ratio
    rw [RibbonGraphB.ScreenShear.staged_of_reach hP hS.range_pos fun j _ => le_trans ?_ h,
      bend, one_mul]
    · rfl
    · exact mul_le_mul_of_nonneg_left
        (div_le_self hS.range_pos.le (one_le_pow₀ hS.one_le_ratio)) zero_le_two
  · have hx : 0 < |v.1| := abs_pos.2 hv₀
    have hs : |s * v.2.2| + 8 * S.range ≤ S.corner * S.height := by
      rw [abs_mul] at h ⊢
      refine le_of_mul_le_mul_right ?_ hx
      have := mul_le_mul_of_nonneg_right h.le (abs_nonneg v.2.2)
      nlinarith
    have hle := ((norm_snd_le _).trans (norm_snd_le
      (staged S.forms S.ratio S.range 1 (s • v) - s • v))).trans
      (norm_staged_sub_le hS ⟨zero_le_one, le_rfl⟩ (s • v))
    rw [Real.norm_eq_abs, Prod.snd_sub, Prod.snd_sub, Prod.smul_snd, Prod.smul_snd, smul_eq_mul]
      at hle
    rw [bend_of_abs_le hS, one_smul, Real.bendProfile.of_abs_le hS.corner_pos hS.corner_le,
      one_smul]
    · rw [abs_div, abs_of_pos hS.height_pos, div_le_iff₀ hS.height_pos]
      linarith [hS.range_pos]
    · have := abs_sub_abs_le_abs_sub (staged S.forms S.ratio S.range 1 (s • v)).2.2 (s * v.2.2)
      linarith

/-- The moved point on the screen. -/
theorem screen_apply (n : ℕ) (ε r : ℝ) (p : ℝ × ℝ × ℝ) :
    screen n ε (S.apply r p) = screen n ε S.origin +
      (straightScale n * (S.inFrame r (screenFrame S.origin p)).1,
        4 / 3 * straightScale n * (S.inFrame r (screenFrame S.origin p)).2.1,
        (S.inFrame r (screenFrame S.origin p)).2.2 / (1 - 2 * ε)) := by
  rw [screen_eq_add n ε S.origin, apply, screenFrame_screenUnframe]

/-! ### Where the picture stays -/

theorem isOpen_still : IsOpen S.still := by
  have hc := (contDiff_screenFrame S.origin).continuous
  exact (isOpen_lt continuous_const
    (MoveBall.contDiff_radiusSq.continuous.comp (S.frame.symm.continuous.comp hc))).inter
    ((isOpen_lt continuous_const hc.fst.abs).inter (isOpen_lt continuous_const hc.snd.snd.abs))

/-- **Where nothing moves.** -/
theorem apply_of_still (hS : S.IsFit) (hp : p ∈ S.still) (r : ℝ) : S.apply r p = p := by
  obtain ⟨h₁, h₂, h₃⟩ := hp
  have e : S.frame (squeezeTo S.factor r (S.frame.symm (screenFrame S.origin p))) =
      screenFrame S.origin p := by
    rw [MoveBall.squeezeTo_eq_self _ _ h₁.le, S.frame.apply_symm_apply]
  rw [apply, inFrame_of_far hS (by rw [e]; exact h₂.le), e, bend,
    Real.bendProfile.of_one_le hS.corner_pos hS.corner_le, mul_zero, zero_smul, add_zero,
    screenUnframe_screenFrame]
  rw [abs_div, abs_of_pos hS.height_pos, one_le_div hS.height_pos]
  exact h₃.le

/-- **With a small range and corner the picture stays inside** a convex open set that contains
the middle and its translate, or where nothing moves. -/
theorem exists_bound {o : ℝ × ℝ × ℝ} {M : (ℝ × ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ × ℝ)} {h : ℝ} (hh : 0 < h)
    {d : ℝ × ℝ} {U K : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U) (hc : Convex ℝ U) (ho : o ∈ U)
    (hd : screenUnframe o (d.1, d.2, 0) ∈ U) (hK : IsCompact K)
    (hcases : ∀ p ∈ K, (p ∈ U ∧ screenUnframe o (screenFrame o p +
        max 0 (1 - |(screenFrame o p).2.2 / h|) • (d.1, d.2, 0)) ∈ U) ∨
      (squeezeOuterSq < radiusSq (M.symm (screenFrame o p)) ∧ (screenFrame o p).1 ≠ 0 ∧
        h < |(screenFrame o p).2.2|)) :
    ∃ δ > 0, ∀ S : SpiderMove, S.IsFit → S.origin = o → S.frame = M → S.shift = d →
      S.height = h → S.range < δ → S.corner < δ →
      ∀ r ∈ Icc (0 : ℝ) 1, ∀ p ∈ K, S.apply r p ∈ U ∨ p ∈ S.still := by
  set D : ℝ × ℝ × ℝ := (d.1, d.2, 0)
  set U' := screenUnframe o ⁻¹' U
  have hU' : IsOpen U' := hU.preimage (contDiff_screenUnframe o).continuous
  have hc' : Convex ℝ U' := fun x hx y hy a b ha hb hab => by
    have e : screenUnframe o (a • x + b • y) = a • screenUnframe o x + b • screenUnframe o y := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [screenUnframe]
      · linear_combination (-o.1) * hab
      · linear_combination (-o.2.1) * hab
      · linear_combination (-o.2.2) * hab
    show screenUnframe o _ ∈ U
    rw [e]
    exact hc hx hy ha hb hab
  have h0' : (0 : ℝ × ℝ × ℝ) ∈ U' := by simpa [U', screenUnframe] using ho
  have hD' : D ∈ U' := hd
  set Kf := screenFrame o '' K
  have hKf : IsCompact Kf := hK.image (contDiff_screenFrame o).continuous
  set A := U' ∩ {x : ℝ × ℝ × ℝ | x + max 0 (1 - |x.2.2 / h|) • D ∈ U'}
  set B := {x : ℝ × ℝ × ℝ | squeezeOuterSq < radiusSq (M.symm x) ∧ h < |x.2.2|}
  have hA : IsOpen A := hU'.inter (hU'.preimage (continuous_id.add
    ((continuous_const.max (continuous_const.sub (continuous_snd.snd.div_const h).abs)).smul
      continuous_const)))
  have hB : IsOpen B := (isOpen_lt continuous_const
      (MoveBall.contDiff_radiusSq.continuous.comp M.symm.continuous)).inter
    (isOpen_lt continuous_const continuous_snd.snd.abs)
  have hsplit : ∀ x ∈ Kf \ A, x ∈ B ∧ x.1 ≠ 0 := by
    rintro x ⟨⟨p, hp, rfl⟩, hx⟩
    rcases hcases p hp with h₁ | ⟨h₁, h₂, h₃⟩
    · exact absurd ⟨by simpa [U', screenUnframe_screenFrame] using h₁.1, h₁.2⟩ hx
    · exact ⟨⟨h₁, h₃⟩, h₂⟩
  obtain ⟨δ₁, hδ₁, hfar⟩ := (hKf.diff hA).exists_forall_le' (f := fun x : ℝ × ℝ × ℝ => |x.1|)
    (continuous_fst.abs.continuousOn) (a := 0) fun x hx => abs_pos.2 (hsplit x hx).2
  set A' := Kf \ (B ∩ {x : ℝ × ℝ × ℝ | δ₁ / 2 < |x.1|})
  have hA' : IsCompact A' := hKf.diff (hB.inter (isOpen_lt continuous_const continuous_fst.abs))
  have hA'A : A' ⊆ A := fun x hx => by_contra fun hxA =>
    hx.2 ⟨(hsplit x ⟨hx.1, hxA⟩).1, (half_lt_self hδ₁).trans_le (hfar x ⟨hx.1, hxA⟩)⟩
  set Q : Set (ℝ × ℝ × ℝ × ℝ × ℝ) := (Icc 0 1 ×ˢ Icc 0 1 ×ˢ A') ∩
    {q | q.2.1 ≤ max 0 (1 - |q.1 * q.2.2.2.2 / h|)}
  have hQ : IsCompact Q := (isCompact_Icc.prod (isCompact_Icc.prod hA')).inter_right
    (isClosed_le (by fun_prop) (by fun_prop))
  set G := (fun q : ℝ × ℝ × ℝ × ℝ × ℝ => q.1 • q.2.2 + q.2.1 • D) '' Q
  have hG : IsCompact G := hQ.image (by fun_prop)
  have hGU : G ⊆ U' := by
    rintro _ ⟨⟨t, a, x⟩, ⟨⟨ht, ha, hx⟩, hle⟩, rfl⟩
    obtain ⟨hxU, hxm⟩ := hA'A hx
    change a ≤ max 0 (1 - |t * x.2.2 / h|) at hle
    set s := |x.2.2 / h| with hs
    rw [mul_div_assoc, abs_mul, abs_of_nonneg ht.1, ← hs] at hle
    set m := max 0 (1 - s)
    have hm : 0 ≤ m := le_max_left _ _
    have hb : a ≤ (1 - t) + t * m := by
      refine hle.trans (max_le (add_nonneg (by linarith [ht.2]) (mul_nonneg ht.1 hm)) ?_)
      nlinarith [le_max_right (0 : ℝ) (1 - s), ht.1]
    have h₀ : 0 ≤ (1 - t) + t * m := ha.1.trans hb
    obtain ⟨θ, hθ, rfl⟩ : ∃ θ ∈ Icc (0 : ℝ) 1, θ * ((1 - t) + t * m) = a := by
      rcases h₀.eq_or_lt with e | e
      · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by linarith [ha.1]⟩
      · exact ⟨a / ((1 - t) + t * m), ⟨div_nonneg ha.1 h₀, (div_le_one e).2 hb⟩,
          div_mul_cancel₀ a e.ne'⟩
    have e₁ : t • (x + m • D) + (1 - t) • D ∈ U' :=
      hc' hxm hD' ht.1 (by linarith [ht.2]) (by ring)
    have e₂ : t • x + (1 - t) • (0 : ℝ × ℝ × ℝ) ∈ U' :=
      hc' hxU h0' ht.1 (by linarith [ht.2]) (by ring)
    have e₃ := hc' e₁ e₂ hθ.1 (sub_nonneg.2 hθ.2) (by ring)
    convert e₃ using 1
    show t • x + (θ * ((1 - t) + t * m)) • D = _
    module
  obtain ⟨ρ, hρ, hGρ⟩ := hG.exists_thickening_subset_open hU' hGU
  set c := 8 * (1 + (4 + 1 / h) * ‖D‖) + 4 * ‖D‖
  have hc₀ : 0 < c := by positivity
  refine ⟨min (δ₁ / 4) (ρ / c), lt_min (by linarith) (div_pos hρ hc₀),
    fun S hS eo eM ed eh hr₁ hr₂ r hr p hp => ?_⟩
  subst eo eM ed eh
  set x := screenFrame S.origin p
  by_cases hxA : x ∈ A'
  · left
    show screenUnframe S.origin (S.inFrame r x) ∈ U
    refine hGρ (Metric.mem_thickening_iff.2 ?_)
    set t := rateTo S.factor r (radiusSq (S.frame.symm x))
    obtain ⟨t₀, t₁⟩ := MoveBall.rateTo_mem hS.factor_mem hr (radiusSq (S.frame.symm x))
    have e : S.frame (squeezeTo S.factor r (S.frame.symm x)) = t • x := by
      rw [squeezeTo, map_smul, S.frame.apply_symm_apply]
    set y := staged S.forms S.ratio S.range r (t • x)
    have hy : ‖y - t • x‖ ≤ 8 * S.range := norm_staged_sub_le hS hr _
    set a := r * max 0 (1 - |t * x.2.2 / S.height|)
    have hmax : max 0 (1 - |t * x.2.2 / S.height|) ≤ 1 :=
      max_le zero_le_one (by linarith [abs_nonneg (t * x.2.2 / S.height)])
    refine ⟨t • x + a • D, ⟨(t, a, x), ⟨⟨⟨hS.factor_mem.1.le.trans t₀, t₁⟩,
      ⟨mul_nonneg hr.1 (le_max_left _ _), mul_le_one₀ hr.2 (le_max_left _ _) hmax⟩, hxA⟩,
      mul_le_of_le_one_left (le_max_left _ _) hr.2⟩, rfl⟩, ?_⟩
    rw [inFrame, e, dist_eq_norm, bend]
    set q := Real.bendProfile S.corner (y.2.2 / S.height)
    have hH : |y.2.2 - t * x.2.2| ≤ 8 * S.range := by
      simpa [Real.norm_eq_abs] using ((norm_snd_le _).trans (norm_snd_le (y - t • x))).trans hy
    have hmax' : |max 0 (1 - |y.2.2 / S.height|) - max 0 (1 - |t * x.2.2 / S.height|)| ≤
        8 * S.range / S.height := by
      rw [max_comm 0, max_comm 0]
      refine (abs_max_sub_max_le_abs _ _ _).trans ?_
      rw [sub_sub_sub_cancel_left]
      refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
      rw [← sub_div, abs_div, abs_of_pos hS.height_pos, abs_sub_comm]
      exact div_le_div_of_nonneg_right hH hS.height_pos.le
    have hq : |r * q - a| ≤ 4 * S.corner + 8 * S.range / S.height := by
      rw [← mul_sub, abs_mul, abs_of_nonneg hr.1]
      refine (mul_le_of_le_one_left (abs_nonneg _) hr.2).trans ((abs_sub_le _ _ _).trans
        (add_le_add (Real.bendProfile.abs_sub_le hS.corner_pos hS.corner_le _) hmax'))
    calc ‖y + (r * q) • S.shiftVec - (t • x + a • D)‖
        = ‖(y - t • x) + (r * q - a) • D‖ := by
          rw [show S.shiftVec = D from rfl]
          congr 1
          module
      _ ≤ 8 * S.range + |r * q - a| * ‖D‖ := (norm_add_le _ _).trans
          (add_le_add hy (by rw [norm_smul, Real.norm_eq_abs]))
      _ ≤ 8 * S.range + (4 * S.corner + 8 * S.range / S.height) * ‖D‖ := by gcongr
      _ < ρ := by
          have h₁ := hr₁.trans_le (min_le_right _ _)
          have h₂ := hr₂.trans_le (min_le_right _ _)
          have hb : 8 * S.range / S.height = 8 * S.range * (1 / S.height) := by ring
          rw [hb]
          rw [lt_div_iff₀ hc₀] at h₁ h₂
          have := hS.range_pos
          have := hS.corner_pos
          have := hS.height_pos
          have := norm_nonneg D
          have : (0 : ℝ) < 1 / S.height := by positivity
          have hm : (max S.range S.corner) * c < ρ := by
            rcases max_choice S.range S.corner with e | e <;> rw [e] <;> assumption
          refine lt_of_le_of_lt ?_ hm
          have hR := le_max_left S.range S.corner
          have hK := le_max_right S.range S.corner
          simp only [c]
          nlinarith [mul_le_mul_of_nonneg_right hR
              (by positivity : 0 ≤ 1 / S.height * ‖D‖),
            mul_le_mul_of_nonneg_right hK (norm_nonneg D),
            mul_le_mul_of_nonneg_right (le_trans hS.range_pos.le hR) (norm_nonneg D)]
  · right
    have hxB : x ∈ B ∩ {x : ℝ × ℝ × ℝ | δ₁ / 2 < |x.1|} :=
      by_contra fun h => hxA ⟨mem_image_of_mem _ hp, h⟩
    exact ⟨hxB.1.1, by linarith [hr₁.trans_le (min_le_left _ _), hxB.2.out], hxB.1.2⟩

end SpiderMove

end DefectTQFT.SurgeryHQFT.OpenBook.Coordinates

end

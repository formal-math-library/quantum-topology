/-
The based loops of the two dug faces of a row of clasps in its exterior.
-/
import Canon.Lemmas.FiniteTypeFoundations.Topology.Clasp.Conjugate
import Canon.Lemmas.FiniteTypeFoundations.Topology.HandleSwap

/-!
# The based loops of the faces of a row of clasps

The meridian of a hook is the parallel of the other hook of its slab: in the exterior of a row of
clasps, a loop `αᵢ` or `βᵢ` of the top is, conjugated by a path in front, the loop to which an
exchange of the meridians and parallels sends it, on the bottom.

## Main results

* `FiniteTypeFoundations.Clasp.mk_alphaLoop`, `FiniteTypeFoundations.Clasp.mk_betaLoop`.
-/

open Set Topology Real
open scoped unitInterval

noncomputable section

namespace FiniteTypeFoundations

theorem liftedPath_trans {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] (Φ : C(E, X))
    {a b c : E} (γ : Path a b) (γ' : Path b c) {x y z : X} (hx : x = Φ a) (hy : y = Φ b)
    (hz : z = Φ c) :
    liftedPath Φ (γ.trans γ') hx hz = (liftedPath Φ γ hx hy).trans (liftedPath Φ γ' hy hz) :=
  Path.ext (funext fun t => by
    show Φ ((γ.trans γ') t) = _
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs <;> rfl)

theorem liftedPath_symm {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] (Φ : C(E, X))
    {a b : E} (γ : Path a b) {x y : X} (hx : x = Φ a) (hy : y = Φ b) :
    liftedPath Φ γ.symm hy hx = (liftedPath Φ γ hx hy).symm := rfl

namespace Clasp

variable {g : ℕ}

/-- In the view of its face the point of the side of a hook with the parameter `t` of the handle
and the angle `θ`. -/
def sideView (top : Bool) (t θ : ℝ) : ℝ × ℝ × ℝ :=
  let S := hookParam (1 - t)
  let l := 1 / 4 + discScale S * sin θ / 12
  (-viewSign top * (20 * discScale S * cos θ), 240 * (l * hookSide S), 240 * hookHeight S l)

/-- The side of a hook in the view of its face. -/
theorem claspTube_eq_viewPoint (i : Fin g) (top : Bool) (t θ : ℝ) :
    claspTube (faceArc top i) (if top then 1 - t else t, (Circle.exp θ : ℂ)) =
      viewPoint i top (sideView top t θ) := by
  have hre : (Circle.exp θ : ℂ).re = cos θ ∧ (Circle.exp θ : ℂ).im = sin θ := by
    simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have hw : ‖(Circle.exp θ : ℂ)‖ ≤ 1 := (Circle.norm_coe _).le
  set q := claspTube (faceArc top i) (if top then 1 - t else t, (Circle.exp θ : ℂ)) with hq
  have key : planeTurn 1 (chart i q) = faceTurn top (sideView top t θ) := by
    cases top
    · obtain ⟨-, h⟩ := planeTurn_claspTube i t hw
      have hS : -hookParam t = hookParam (1 - t) := by unfold hookParam; ring
      rw [← turnHalf_turnHalf (planeTurn 1 (chart i q))]
      refine congrArg turnHalf (h.trans ?_)
      rw [hre.1, hS]
      simp only [sideView, viewSign, hookSize, hre.2, neg_mul, one_mul]
      rw [show discScale (hookParam t) = discScale (hookParam (1 - t)) by
        rw [← hS]; simp [discScale, outward, hookRise, hookSide_neg]]
    · obtain ⟨h, -⟩ := planeTurn_claspTube i (1 - t) hw
      show _ = sideView true t θ
      refine h.trans ?_
      rw [hre.1]
      simp only [sideView, viewSign, hookSize, hre.2, neg_neg, one_mul]
  rw [viewPoint, ← key, planeTurn_planeTurn, Homeomorph.symm_apply_apply]

theorem sideView_middle (top : Bool) (θ : ℝ) :
    sideView top (1 / 2) θ = (-viewSign top * (5 * cos θ), 0, -36 - 3 * sin θ) := by
  have hS : hookParam (1 - 1 / 2) = 0 := by norm_num [hookParam]
  have hR : hookRise 0 = -1 := by simp [hookRise]
  have hd : discScale 0 = 1 / 4 := by rw [discScale, outward_of_le (by norm_num [hR])]; ring
  simp only [sideView, hS, hd, hookSide_zero, hookHeight_of_nonpos (hR.le.trans (by norm_num)), hR]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ring

/-- The parallel of a hook in the view of its face. -/
theorem sideView_zero (top : Bool) (t : ℝ) :
    sideView top t 0 = (-viewSign top * (20 * discScale (hookParam (1 - t))),
      60 * hookSide (hookParam (1 - t)), 240 * hookHeight (hookParam (1 - t)) (1 / 4)) := by
  simp only [sideView, sin_zero, cos_zero, mul_zero, zero_div, add_zero, mul_one]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  ring

theorem sideView_ends (top : Bool) :
    sideView top 0 0 = (-viewSign top * 20, 60, 240) ∧
      sideView top 1 0 = (-viewSign top * 20, -60, 240) := by
  have hS : hookParam (1 - 0) = 6 ∧ hookParam (1 - 1) = -6 := by norm_num [hookParam]
  have e : ∀ S : ℝ, |S| = 6 → hookRise S = 5 := fun S hS => by
    rw [hookRise_eq (by rw [hS]; norm_num), hS]; norm_num
  have hd : ∀ S : ℝ, |S| = 6 → discScale S = 1 := fun S hS => by
    rw [discScale, outward_of_ge (by rw [e S hS]; norm_num)]; norm_num
  have hH : ∀ S : ℝ, |S| = 6 → hookHeight S (1 / 4) = 1 := fun S hS => by
    rw [hookHeight_of_one_le (by rw [e S hS]; norm_num), e S hS]; norm_num
  refine ⟨?_, ?_⟩ <;> rw [sideView_zero]
  · rw [hS.1, hd 6 (by norm_num), hH 6 (by norm_num), hookSide_of_ge (by norm_num)]
    norm_num
  · rw [hS.2, hd (-6) (by norm_num), hH (-6) (by norm_num), hookSide_of_le (by norm_num)]
    norm_num

theorem radiusScale_height (S : ℝ) :
    radiusScale (240 * hookHeight S (1 / 4)) = discScale S := by
  have h := (outward_eq (T := S) (w := 0) (by simp)).1
  rw [hookSize, Complex.zero_im, mul_zero, zero_div, add_zero] at h
  rw [radiusScale, h, discScale]

theorem abs_height_le {S : ℝ} (hS : |S| ≤ 6) : |240 * hookHeight S (1 / 4)| ≤ 240 := by
  rw [abs_mul, abs_of_pos (show (0 : ℝ) < 240 by norm_num)]
  refine mul_le_of_le_one_right (by norm_num) ?_
  rcases lt_or_ge (hookRise S) 1 with h | h
  · have := hookHeight_mem (l := 1 / 4) ⟨by norm_num, by norm_num⟩ h
    exact abs_le.2 ⟨by linarith [this.1], by linarith [this.2]⟩
  · rw [hookHeight_of_one_le h, abs_of_pos (by linarith),
      hookRise_eq (hookRise_nonneg_iff.1 (by linarith))]
    linarith

theorem height_nonpos {S : ℝ} (h : |S| ≤ 1) : hookHeight S (1 / 4) ≤ 0 := by
  rcases h.eq_or_lt with e | e
  · rw [hookHeight, hookRise_eq e.ge, e]; norm_num
  · exact ((hookHeight_neg_iff (by norm_num)).2 e).le

/-- A leg of a hook in the region beside it. -/
theorem legPoint_sideView {top : Bool} {t : ℝ}
    (ht : t ∈ if top then Icc (1 / 2 : ℝ) 1 else Icc 0 (1 / 2)) :
    legPoint top (viewSign top) (sideView top t 0) = sideView top t 0 := by
  have htI : t ∈ Icc (0 : ℝ) 1 := by
    cases top <;> simp only [Bool.false_eq_true, ↓reduceIte, mem_Icc] at ht ⊢ <;>
      constructor <;> linarith [ht.1, ht.2]
  set S := hookParam (1 - t) with hS
  have hS6 : |S| ≤ 6 := by
    rw [hS, hookParam, abs_le]; constructor <;> linarith [htI.1, htI.2]
  obtain ⟨hd0, hd1⟩ := discScale_mem S
  have hC := abs_le.1 (abs_hookSide_le S)
  have hb : InBox (faceTurn top (sideView top t 0)) := by
    rw [sideView_zero]
    refine inBox_of_bounds ?_ ?_ (abs_height_le hS6)
    · rw [abs_mul, abs_neg, abs_viewSign, one_mul, abs_of_pos (by linarith)]
      cases top <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith
    · rw [abs_le]
      cases top <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> constructor <;> linarith
  have hss : viewSign top * viewSign top = 1 := by cases top <;> norm_num [viewSign]
  refine legPoint_eq_self (abs_viewSign top) hb ?_ ?_ <;> rw [sideView_zero, ← hS]
  · rw [radiusScale_height, ← mul_assoc, neg_mul_neg, hss, one_mul]
  rcases le_total |S| 1 with h | h
  · refine Or.inr ⟨by linarith [height_nonpos h], ?_⟩
    rw [← mul_assoc, neg_mul_neg, hss, one_mul]
    linarith
  · refine Or.inl ?_
    have hS' : S = 6 * (1 - 2 * t) := by rw [hS, hookParam]; ring
    cases top <;> simp only [Bool.false_eq_true, ↓reduceIte, mem_Icc] at ht <;>
      simp only [viewSign]
    · rw [hookSide_of_ge (by rw [abs_of_nonneg (by linarith)] at h; exact h)]; norm_num
    · rw [hookSide_of_le (by rw [abs_of_nonpos (by linarith)] at h; linarith)]; norm_num

/-- A hook in the region around it of the view of the other face. -/
theorem bandPoint_sideView (top : Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    bandPoint top (viewSign top) (turnHalf (sideView (!top) t 0)) =
      turnHalf (sideView (!top) t 0) := by
  set S := hookParam (1 - t) with hS
  have hS6 : |S| ≤ 6 := by
    rw [hS, hookParam, abs_le]; constructor <;> linarith [ht.1, ht.2]
  obtain ⟨hd0, hd1⟩ := discScale_mem S
  have hC := abs_le.1 (abs_hookSide_le S)
  have hv : viewSign top * (-viewSign (!top)) = 1 := by cases top <;> norm_num [viewSign]
  have e : turnHalf (sideView (!top) t 0) = (60 * hookSide S,
      -viewSign (!top) * (20 * discScale S), -(240 * hookHeight S (1 / 4))) := by
    rw [sideView_zero, turnHalf_apply]
  rw [e]
  refine bandPoint_eq_self (abs_viewSign top) (inBox_of_bounds ?_ ?_ ?_) ?_ ?_ ?_
  · rw [abs_le]
    cases top <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> constructor <;> linarith
  · rw [abs_mul, abs_neg, abs_viewSign, one_mul, abs_of_pos (by linarith)]
    cases top <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith
  · rw [abs_neg]; exact abs_height_le hS6
  · rw [neg_neg, radiusScale_height, ← mul_assoc, hv, one_mul]
  · rw [← mul_assoc, hv, one_mul]; linarith
  · rcases le_total |S| 1 with h | h
    · exact Or.inl (by linarith [height_nonpos h])
    · refine Or.inr ?_
      rcases le_abs.1 h with h' | h'
      · rw [hookSide_of_ge h']; norm_num
      · rw [hookSide_of_le (by linarith)]; norm_num

/-! ### Parametrisations of the dug faces -/

variable (D : Bool → C(standardSurface g, (claspBottomTop g).exterior))
  (hflat : ∀ top, ∀ x ∈ flatPart g,
    (D top x : (claspBottomTop g).carrier) = (claspBottomTop g).param (faceUnder top x))
  (htube : ∀ top (i : Fin g) (t θ : ℝ), t ∈ Icc (0 : ℝ) 1 →
    spacePoint (D top (tubeStrip i (t, θ)) : (claspBottomTop g).carrier) =
      claspTube (faceArc top i) (if top then 1 - t else t, (Circle.exp θ : ℂ)))

include htube in
theorem apply_tubeStrip (top : Bool) (i : Fin g) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (θ : ℝ) :
    D top (tubeStrip i (t, θ)) = viewExt i top (sideView top t θ) := by
  rw [eq_extPoint (D top (tubeStrip i (t, θ))), htube top i t θ ht, claspTube_eq_viewPoint]
  rfl

include htube in
theorem apply_footFront (top : Bool) (i : Fin g) (right : Bool) :
    D top (footFront i right) = viewExt i top
      (-viewSign top * 20, if right then 60 else -60, 240) := by
  cases right
  · rw [show footFront i false = tubeStrip i (1, 0) from Subtype.ext (by
      rw [coe_tubeStrip i ⟨zero_le_one, le_rfl⟩, handleTubePoint_one_zero]; rfl),
      apply_tubeStrip D htube top i ⟨zero_le_one, le_rfl⟩, (sideView_ends top).2]
    rfl
  · rw [show footFront i true = tubeStrip i (0, 0) from Subtype.ext (by
      rw [coe_tubeStrip i ⟨le_rfl, zero_le_one⟩, handleTubePoint_zero_zero]; rfl),
      apply_tubeStrip D htube top i ⟨le_rfl, zero_le_one⟩, (sideView_ends top).1]
    rfl

include htube in
/-- The foot of a hook at the floor of the view of the other face. -/
theorem apply_footFront_not (top : Bool) (i : Fin g) (right : Bool) :
    D (!top) (footFront i right) = viewExt i top
      ((if right then 60 else -60), viewSign top * 20, -240) := by
  rw [apply_footFront D htube]
  show extPoint g _ = extPoint g _
  congr 1
  cases top <;> simp [viewPoint, faceTurn, turnHalf_apply, viewSign]

include hflat in
theorem inFront_footApproach (top : Bool) (i : Fin g) (right : Bool) {x y}
    (hx : x = D top (surfaceBasepoint g)) (hy : y = D top (footFront i right)) :
    InFront (liftedPath (D top) (footApproach i right) hx hy) := fun t => by
  rw [liftedPath_apply, hflat top _ (show (footApproach i right t : Space) 2 = 0 by
    simp [footApproach])]
  show (faceUnder top (footApproach i right t) : Space) 1 ≤
    frontLimit ((faceUnder top (footApproach i right t) : Space) 2)
  rw [coe_faceUnder, frontLimit_of_one_le (by cases top <;> simp [faceHeight])]
  show -1 + (t : ℝ) * (11 / 12) ≤ _
  linarith [t.2.2]

include htube in
/-- The parallel of a hook, as a path around it in the view of the other face. -/
theorem liftsTo_parallel (top : Bool) (i : Fin g) {x y}
    (hx : x = D (!top) (footFront i true)) (hy : y = D (!top) (footFront i false)) :
    LiftsTo (bandChart i top (abs_viewSign top))
      (liftedPath (D (!top)) (handleParallel i) hx hy)
      (60, viewSign top * 20, -240) (-60, viewSign top * 20, -240) := by
  have hs : -viewSign (!top) = viewSign top := by cases top <;> norm_num [viewSign]
  refine liftsTo_of_apply (fun t : I => turnHalf (sideView (!top) (t : ℝ) 0)) ?_ ?_ ?_ fun t => ?_
  · simp only [sideView_zero]
    have h1 := contDiff_discScale.continuous
    have h2 := contDiff_hookSide.continuous
    have h3 : Continuous hookRise := contDiff_hookRise.continuous
    have h4 : Continuous fun x : ℝ => smoothTransition x := smoothTransition.continuous
    unfold hookHeight hookParam
    fun_prop
  · rw [Icc.coe_zero, (sideView_ends _).1, turnHalf_apply, hs]
  · rw [Icc.coe_one, (sideView_ends _).2, turnHalf_apply, hs]
  · rw [liftedPath_apply]
    show D (!top) (handleParallel i t) =
      extPoint g (viewPoint i top (bandPoint top (viewSign top) _))
    rw [bandPoint_sideView top t.2,
      show handleParallel i t = tubeStrip i ((t : ℝ), 0) from Subtype.ext (by
        rw [coe_tubeStrip i t.2]; rfl),
      apply_tubeStrip D htube (!top) i t.2]
    show extPoint g _ = extPoint g _
    congr 1
    cases top <;> simp [viewPoint, faceTurn, turnHalf_turnHalf]

include hflat htube in
/-- The meridian at the own foot of a hook is the parallel of the other. -/
theorem mk_meridian (top : Bool) (i : Fin g) (γ : Path (footFront i (!top)) (footFront i (!top)))
    (hγ : ∀ t, γ t =
      tubeStrip i (Path.segment ((if top then 1 else 0 : ℝ), (0 : ℝ))
        (if top then 1 else 0, 2 * π) t))
    {base : (claspBottomTop g).exterior} (hbase : base = D top (surfaceBasepoint g))
    (U : Path base (viewExt i top (-viewSign top * 60, viewSign top * 20, -240))) (hU : InFront U)
    (W : Path base (viewExt i top (viewSign top * 60, viewSign top * 20, -240))) (hW : InFront W)
    (P : Path (viewExt i top (viewSign top * 60, viewSign top * 20, -240))
      (viewExt i top (-viewSign top * 60, viewSign top * 20, -240)))
    (hP : LiftsTo (bandChart i top (abs_viewSign top)) P
      (viewSign top * 60, viewSign top * 20, -240) (-viewSign top * 60, viewSign top * 20, -240)) :
    Path.Homotopic.Quotient.mk (liftedPath (D top)
        (((footApproach i (!top)).trans γ).trans (footApproach i (!top)).symm) hbase hbase) =
      Path.Homotopic.Quotient.mk ((W.trans P).trans U.symm) := by
  set t₀ : ℝ := if top then 1 else 0 with ht₀
  have ht₀m : t₀ ∈ Icc (0 : ℝ) 1 := by cases top <;> simp [ht₀]
  have hm : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hown : D top (footFront i (!top)) =
      viewExt i top (-viewSign top * 20, viewSign top * 60, 240) := by
    rw [apply_footFront D htube]
    cases top <;> simp [viewSign]
  let Φ : C(ℝ × ℝ, (claspBottomTop g).exterior) := (D top).comp (tubeStrip i)
  have hΦ : ∀ p : ℝ × ℝ, p.1 ∈ Icc (0 : ℝ) 1 → Φ p = viewExt i top (sideView top p.1 p.2) :=
    fun p hp => apply_tubeStrip D htube top i hp p.2
  have hper : ∀ t, Φ (t, 2 * π) = Φ (t, 0) := fun t => by
    show D top _ = D top _
    rw [show (2 : ℝ) * π = 0 + 2 * π by ring, tubeStrip_add_two_pi]
  have hseg : ∀ (a b : ℝ) (t : I), a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 →
      (1 - (t : ℝ)) * a + t * b ∈ Icc (0 : ℝ) 1 := fun a b t ha hb =>
    convex_Icc 0 1 ha hb (by linarith [t.2.2]) t.2.1 (by ring)
  have e0 : Φ (t₀, 0) = viewExt i top (-viewSign top * 20, viewSign top * 60, 240) := by
    rw [hΦ _ ht₀m]
    cases top <;> simp [ht₀, sideView_ends, viewSign]
  have e1 : Φ (1 / 2, 0) = viewExt i top (-viewSign top * 5, 0, -36) := by
    rw [hΦ _ hm, sideView_middle]; simp
  let K := liftedPath Φ (Path.segment (t₀, (0 : ℝ)) (1 / 2, 0)) e0.symm e1.symm
  let C := liftedPath Φ (Path.segment ((1 / 2 : ℝ), (0 : ℝ)) (1 / 2, 2 * π)) e1.symm
    (e1.symm.trans (hper _).symm)
  have hK : LiftsTo (legChart i top (abs_viewSign top)) K
      (-viewSign top * 20, viewSign top * 60, 240) (-viewSign top * 5, 0, -36) := by
    refine liftsTo_of_apply
      (fun t : I => sideView top ((1 - (t : ℝ)) * t₀ + t * (1 / 2)) 0) ?_ ?_ ?_ fun t => ?_
    · simp only [sideView_zero]
      have h1 := contDiff_discScale.continuous
      have h2 := contDiff_hookSide.continuous
      have h3 : Continuous hookRise := contDiff_hookRise.continuous
      have h4 : Continuous fun x : ℝ => smoothTransition x := smoothTransition.continuous
      unfold hookHeight hookParam
      fun_prop
    · cases top <;> simp [ht₀, sideView_ends, viewSign]
    · rw [Icc.coe_one, sub_self, zero_mul, zero_add, one_mul, sideView_middle]; simp
    · rw [liftedPath_apply, lineMap_two]
      simp only [mul_zero, add_zero]
      rw [hΦ _ (hseg _ _ t ht₀m hm)]
      show viewExt i top _ = extPoint g (viewPoint i top (legPoint top (viewSign top) _))
      rw [legPoint_sideView]
      · rfl
      · cases top <;> simp only [ht₀, Bool.false_eq_true, ↓reduceIte, mem_Icc] <;>
          constructor <;> linarith [t.2.1, t.2.2]
  have hC : ∀ t, C t = viewExt i top
      (-viewSign top * (5 * cos (2 * π * t)), 0, -36 - 3 * sin (2 * π * t)) := fun t => by
    rw [liftedPath_apply, lineMap_two]
    simp only [← add_mul, sub_add_cancel, one_mul, mul_zero, zero_add]
    rw [hΦ _ hm, sideView_middle, mul_comm (t : ℝ) (2 * π)]
  let Γ := liftedPath (D top) γ hown.symm hown.symm
  let A := liftedPath (D top) (footApproach i (!top)) hbase hown.symm
  have hΓ : Path.Homotopic.Quotient.mk Γ =
      Path.Homotopic.Quotient.mk ((K.trans C).trans K.symm) := by
    refine mk_eq_of_liftsTo (Φ := Φ) (a := (t₀, (0 : ℝ))) (b := (t₀, 2 * π))
      ⟨_, fun t => congrArg (D top) (hγ t)⟩
      ((LiftsTo.trans ⟨_, liftedPath_apply Φ _ _ _⟩ ⟨_, liftedPath_apply Φ _ _ _⟩).trans
        (LiftsTo.symm (liftsTo_of_apply
          (fun t : I => ((1 - (t : ℝ)) * t₀ + t * (1 / 2), 2 * π)) (by fun_prop) (by simp)
          (by simp) fun t => ?_)))
    rw [liftedPath_apply, lineMap_two, hper]
    simp
  have E := mk_conj_hook i top A (inFront_footApproach D hflat top i _ _ _) K hK C hC U hU W hW
    P hP
  have eL : liftedPath (D top) (((footApproach i (!top)).trans γ).trans
      (footApproach i (!top)).symm) hbase hbase = (A.trans Γ).trans A.symm := by
    rw [liftedPath_trans (D top) _ _ hbase hown.symm hbase,
      liftedPath_trans (D top) _ _ hbase hown.symm hown.symm]
    rfl
  rw [eL]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at E hΓ ⊢
  rw [hΓ, ← E]
  generalize Path.Homotopic.Quotient.mk A = a
  generalize Path.Homotopic.Quotient.mk K = k
  induction a using Path.Homotopic.Quotient.ind with | mk a =>
  induction k using Path.Homotopic.Quotient.ind with | mk k =>
  simp only [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm,
    Path.trans_symm]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]

variable {D} (V : Path (D true (surfaceBasepoint g)) (D false (surfaceBasepoint g)))

include hflat htube in
/-- **The loop `αᵢ` of the top is the swapped one of the bottom**, conjugated by a path in
front. -/
theorem mk_alphaLoop (hV : InFront V) (i : Fin g) :
    Path.Homotopic.Quotient.mk ((alphaLoop i).map (D true).continuous) =
      ((Path.Homotopic.Quotient.mk V).trans (Path.Homotopic.Quotient.mk
        ((((footApproach i false).trans (handleParallel i).symm).trans
          (footApproach i true).symm).map (D false).continuous))).trans
        (Path.Homotopic.Quotient.mk V).symm := by
  have hR : viewExt i true (-viewSign true * 60, viewSign true * 20, -240) =
      D false (footFront i true) := by
    rw [show false = !true from rfl, apply_footFront_not D htube]; simp [viewSign]
  have hL : viewExt i true (viewSign true * 60, viewSign true * 20, -240) =
      D false (footFront i false) := by
    rw [show D false = D (!true) from rfl, apply_footFront_not D htube]; simp [viewSign]
  let AR := liftedPath (D false) (footApproach i true) rfl hR
  let AL := liftedPath (D false) (footApproach i false) rfl hL
  let P := liftedPath (D false) (handleParallel i).symm hL hR
  have hP : LiftsTo (bandChart i true (abs_viewSign true)) P
      (viewSign true * 60, viewSign true * 20, -240)
      (-viewSign true * 60, viewSign true * 20, -240) := by
    have h := (liftsTo_parallel D htube true i hR hL).symm
    simp [viewSign] at h ⊢
    exact h
  have E := mk_meridian D hflat htube true i (footCircle i)
    (by simpa using lifts_footCircle i) rfl (V.trans AR)
    (hV.trans (inFront_footApproach D hflat false i true _ _)) (V.trans AL)
    (hV.trans (inFront_footApproach D hflat false i false _ _)) P hP
  have eR : (((footApproach i false).trans (handleParallel i).symm).trans
      (footApproach i true).symm).map (D false).continuous = (AL.trans P).trans AR.symm := by
    rw [Path.map_trans, Path.map_trans]
    refine Path.ext (funext fun t => ?_)
    simp only [Path.trans_apply]
    split_ifs <;> rfl
  rw [show (alphaLoop i).map (D true).continuous = liftedPath (D true) (alphaLoop i) rfl rfl
    from Path.ext rfl]
  refine E.trans ?_
  rw [eR]
  generalize AL = al
  generalize AR = ar
  generalize P = p
  rw [Path.trans_symm]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc]

include hflat htube in
/-- **The loop `βᵢ` of the top is the swapped one of the bottom**, conjugated by a path in
front. -/
theorem mk_betaLoop (hV : InFront V) (i : Fin g) :
    Path.Homotopic.Quotient.mk ((betaLoop i).map (D true).continuous) =
      ((Path.Homotopic.Quotient.mk V).trans (Path.Homotopic.Quotient.mk
        ((((footApproach i true).trans (footCircleRight i)).trans
          (footApproach i true).symm).map (D false).continuous))).trans
        (Path.Homotopic.Quotient.mk V).symm := by
  have hR : viewExt i false (viewSign false * 60, viewSign false * 20, -240) =
      D true (footFront i true) := by
    rw [show D true = D (!false) from rfl, apply_footFront_not D htube]; simp [viewSign]
  have hL : viewExt i false (-viewSign false * 60, viewSign false * 20, -240) =
      D true (footFront i false) := by
    rw [show D true = D (!false) from rfl, apply_footFront_not D htube]; simp [viewSign]
  let AR := liftedPath (D true) (footApproach i true) rfl hR
  let AL := liftedPath (D true) (footApproach i false) rfl hL
  let P := liftedPath (D true) (handleParallel i) hR hL
  have hP : LiftsTo (bandChart i false (abs_viewSign false)) P
      (viewSign false * 60, viewSign false * 20, -240)
      (-viewSign false * 60, viewSign false * 20, -240) := by
    have h := liftsTo_parallel D htube false i hR hL
    simp [viewSign] at h ⊢
    exact h
  have E := mk_meridian D hflat htube false i (footCircleRight i)
    (by simpa using lifts_footCircleRight i) rfl (V.symm.trans AL)
    (hV.symm.trans (inFront_footApproach D hflat true i false _ _)) (V.symm.trans AR)
    (hV.symm.trans (inFront_footApproach D hflat true i true _ _)) P hP
  have eT : (betaLoop i).map (D true).continuous = (AR.trans P).trans AL.symm := by
    rw [betaLoop, Path.map_trans, Path.map_trans]
    refine Path.ext (funext fun t => ?_)
    simp only [Path.trans_apply]
    split_ifs <;> rfl
  rw [eT, show (((footApproach i true).trans (footCircleRight i)).trans
      (footApproach i true).symm).map (D false).continuous = liftedPath (D false)
        (((footApproach i true).trans (footCircleRight i)).trans (footApproach i true).symm)
        rfl rfl from Path.ext rfl]
  refine Eq.trans ?_ (congrArg (fun q => (Path.Homotopic.Quotient.trans
    ((Path.Homotopic.Quotient.mk V).trans q) (Path.Homotopic.Quotient.mk V).symm)) E.symm)
  generalize AL = al
  generalize AR = ar
  generalize P = p
  rw [Path.trans_symm]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc]
  simp only [trans_symm_trans_cancel]
  rw [Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl]

end Clasp

end FiniteTypeFoundations

end

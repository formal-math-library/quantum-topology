import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.ArcClasses
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.StdCircles
import Canon.Lemmas.CobordismLow.SeamWinding

/-!
# The numbers of turns of the standard states are unique

A 2-cell on the cylinder of a standard state moves the change of frame along the arc
continuously with the height and keeps it fixed at the two ends. So its turns are the same at
the bottom and at the top.

## Main results

* `CobordismLow.FramedModel.eq_of_hom_stateTurn`: cells over identifications join only equal
  numbers of turns.
-/

open Set Topology Filter CategoryTheory
open scoped ContDiff Real

noncomputable section

namespace CobordismLow

open FramedSurface

/-- A class whose oriented class is an identification has a representative with the orientation
of the cylinder on its source. -/
theorem FramedTwoCell.exists_rep_cylinder {X Y : FramedPoints} {M N : FramedBordism X Y}
    (x : M ⟶ N) (h : M.oriented = N.oriented) (hx : FramedTwoCell.oriented x = eqToHom h) :
    ∃ S : FramedTwoBordism M N, FramedTwoCell.mk S = x ∧
      S.toSurface.orientation = M.toSurface.orientation := by
  obtain ⟨S, hS, hT⟩ := FramedTwoCell.exists_rep_oriented x
    (T := (Canon.TwoBordism.id M.oriented).copy rfl h) (by
      rw [hx, Canon.TwoCell.mk_copy_comp]
      exact (Category.id_comp _).trans (Category.id_comp _))
  refine ⟨S, hS, ?_⟩
  rw [← FramedTwoBordism.toSubmanifold_oriented, hT, Canon.TwoBordism.copy_toSubmanifold]
  exact M.cylinder_oriented

/-- Two framings of one surface turn equally against each other along two copies of a path at
different heights, if they do so at the two ends of the path at all heights between them. If at
both heights the change is a rotation, the angles vary equally. -/
theorem FramedSurface.angle_variation_eq {A U : FramedSurface} (hA : A.IsHeightInvariant)
    (hc : A.carrier = U.carrier) {γ : ℝ → ℝ × Ambient} (hγ : Continuous γ)
    (hmem : ∀ v, ((0 : ℝ), γ v) ∈ A.carrier) {a b : ℝ}
    (hends : ∀ s, changeMatrix A U (s, γ a) = changeMatrix A U (s, γ b)) {s₀ s₁ : ℝ}
    {θ₀ θ₁ : ℝ → ℝ} (hθ₀ : Continuous θ₀) (hθ₁ : Continuous θ₁)
    (h₀ : ∀ v, U.frame (s₀, γ v) = recombine (rotation2 (θ₀ v)) (A.frame (s₀, γ v)))
    (h₁ : ∀ v, U.frame (s₁, γ v) = recombine (rotation2 (θ₁ v)) (A.frame (s₁, γ v))) :
    θ₁ b - θ₁ a = θ₀ b - θ₀ a := by
  have hline : ∀ s v, ((s, γ v) : SurfaceSpace) ∈ A.carrier := fun s v ↦
    (hA.mem_iff s ((0 : ℝ), γ v)).1 (hmem v)
  set H : ℝ → ℝ → ℂ := fun s v ↦ seamRow A U (γ v) s
  have hM : Continuous fun p : ℝ × ℝ ↦ changeMatrix A U (p.1, γ p.2) :=
    (contDiffOn_changeMatrix hc).continuousOn.comp_continuous
      (continuous_fst.prodMk (hγ.comp continuous_snd)) fun p ↦ hline _ _
  have hH : Continuous fun p : ℝ × ℝ ↦ H p.1 p.2 := by
    refine (Complex.continuous_ofReal.comp ((continuous_apply_apply 0 0).comp hM)).add
      ((Complex.continuous_ofReal.comp ((continuous_apply_apply 0 1).comp hM)).mul
        (continuous_const (y := Complex.I))) |>.congr fun p ↦ ?_
    apply Complex.ext <;> simp [H, seamRow]
  have hne : ∀ s v, H s v ≠ 0 := fun s v h ↦ by
    refine det2_changeMatrix_ne_zero hc (hline s v) ?_
    have h0 := congrArg Complex.re h
    have h1 := congrArg Complex.im h
    simp only [H, seamRow, Complex.zero_re, Complex.zero_im] at h0 h1
    simp [det2, h0, h1]
  have hloop : ∀ s, H s a = H s b := fun s ↦ by simp only [H, seamRow, hends s]
  have hrot : ∀ {s : ℝ} {θ : ℝ → ℝ}, Continuous θ →
      (∀ v, U.frame (s, γ v) = recombine (rotation2 (θ v)) (A.frame (s, γ v))) →
        winding (H s) a b = (θ b - θ a) / (2 * π) := fun {s θ} hθ h ↦
    winding_polar (r := fun _ ↦ 1) continuous_const (fun _ ↦ one_pos) hθ fun v ↦ by
      simp only [H, seamRow]
      rw [changeMatrix_eq (hline s v) (h v).symm]
      apply Complex.ext <;>
        simp [rotation2, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have e := (winding_eq_of_homotopy_loop hH hne hloop s₁).trans
    (winding_eq_of_homotopy_loop hH hne hloop s₀).symm
  rw [hrot hθ₁ h₁, hrot hθ₀ h₀] at e
  field_simp at e
  linarith

namespace FramedModel

open Canon.Bord2 (IsRegularFunction sheet band elbowFn)

/-- The point with parameter `v` on the band of `g` going in the sense `c` of time from the time
`1/2`: above the middle for positive parameters, below it for negative ones. -/
def elbowPoint (g : ℝ → ℝ) (c v : ℝ) : ℝ × Ambient :=
  (1 / 2 + c * |v| / 2, (if 0 ≤ v then (1 + √(g (1 / 2 + c * |v| / 2))) / 2
    else (1 - √(g (1 / 2 + c * |v| / 2))) / 2) • Canon.firstAxis)

/-- The points of an elbow vary continuously. -/
theorem continuous_elbowPoint {g : ℝ → ℝ} (hg : Continuous g) (h : g (1 / 2) = 0) (c : ℝ) :
    Continuous (elbowPoint g c) := by
  have ht : Continuous fun v : ℝ ↦ 1 / 2 + c * |v| / 2 := by fun_prop
  have hs : Continuous fun v : ℝ ↦ √(g (1 / 2 + c * |v| / 2)) :=
    Real.continuous_sqrt.comp (hg.comp ht)
  refine ht.prodMk ((Continuous.if_le ((continuous_const.add hs).div_const 2)
    ((continuous_const.sub hs).div_const 2) continuous_const continuous_id fun v hv ↦ ?_).smul
      continuous_const)
  subst hv
  norm_num [h]

/-- The points of an elbow lie on its band. -/
theorem elbowPoint_mem {g : ℝ → ℝ} (B : BandFraming (timeFn g)) {c v : ℝ}
    (h : 0 ≤ g (1 / 2 + c * |v| / 2)) : ((0 : ℝ), elbowPoint g c v) ∈ B.surface.carrier := by
  have key : ∀ y : ℝ, (2 * y - 1) ^ 2 = g (1 / 2 + c * |v| / 2) →
      ((0 : ℝ), ((1 / 2 + c * |v| / 2, y • Canon.firstAxis) : ℝ × Ambient)) ∈
        B.surface.carrier := fun y hy ↦ by
    have := B.bandEmbed_mem (q := ((0 : ℝ), (1 / 2 + c * |v| / 2, y))).2
      (by simp only [sheet, timeFn]; linarith)
    rw [bandEmbed_apply] at this
    exact this
  unfold elbowPoint
  split_ifs
  · refine key _ ?_
    rw [show 2 * ((1 + √(g (1 / 2 + c * |v| / 2))) / 2) - 1 = √(g (1 / 2 + c * |v| / 2)) by ring,
      Real.sq_sqrt h]
  · refine key _ ?_
    rw [show 2 * ((1 - √(g (1 / 2 + c * |v| / 2))) / 2) - 1 =
      -√(g (1 / 2 + c * |v| / 2)) by ring, neg_sq, Real.sq_sqrt h]

/-- The arc of the coevaluation: the first axis point is at the positive parameters. -/
def coevArc : ℝ → ℝ × Ambient := elbowPoint (fun t ↦ -elbowFn t) 1

/-- The arc of the coevaluation is continuous. -/
theorem continuous_coevArc : Continuous coevArc :=
  continuous_elbowPoint Canon.Bord2.contDiff_elbowFn.continuous.neg
    (neg_eq_zero.2 (Canon.Bord2.elbowFn_eq_zero_iff.2 rfl)) 1

/-- The arc lies on the coevaluation. -/
theorem coevArc_mem (v : ℝ) : ((0 : ℝ), coevArc v) ∈ coev.toSurface.carrier := by
  refine elbowPoint_mem _ (neg_nonneg.2 ?_)
  exact (antitone_elbowFn (by linarith [abs_nonneg v])).trans_eq
    (Canon.Bord2.elbowFn_eq_zero_iff.2 (rfl : (1 / 2 : ℝ) = 1 / 2))

/-- At parameters of absolute value at least one the arc is at one of the two end points. -/
theorem coevArc_of_one_le {v : ℝ} (h : 1 ≤ |v|) :
    coevArc v = (1 / 2 + |v| / 2, if 0 ≤ v then Canon.firstAxis else 0) := by
  have hg : -elbowFn (1 / 2 + |v| / 2) = 1 := by
    rw [Canon.Bord2.elbowFn_of_ge (by linarith), neg_neg]
  simp only [coevArc, elbowPoint, one_mul, hg]
  split_ifs <;> simp

/-- The angle of a turned coevaluation along the arc. -/
theorem stateAngle_coevArc (n : ℤ) {v : ℝ} (h : 1 ≤ |v|) :
    stateAngle n (coevArc v) = if 0 ≤ v then 0 else n * (2 * π) := by
  rw [coevArc_of_one_le h,
    stateAngle_of_ge (x := (1 / 2 + |v| / 2, if 0 ≤ v then Canon.firstAxis else 0))
      (show 7 / 8 ≤ 1 / 2 + |v| / 2 by linarith)]
  split_ifs <;> simp [Canon.firstCoord_firstAxis]

/-- A 2-cell over an identification joins only turned coevaluations with equal turns. -/
theorem eq_of_hom_stateTurn {n m : ℤ} (x : stateTurn n ⟶ stateTurn m)
    (hx : FramedTwoCell.oriented x =
      eqToHom ((oriented_stateTurn n).trans (oriented_stateTurn m).symm)) : n = m := by
  obtain ⟨S, -, hS⟩ := FramedTwoCell.exists_rep_cylinder x _ hx
  have hor : S.toSurface.orientation = coev.toSurface.orientation := by
    rw [hS, ← FramedBordism.cylinder_oriented, oriented_stateTurn, FramedBordism.cylinder_oriented]
  have hc : coev.toSurface.carrier = S.toSurface.carrier :=
    (congrArg Canon.SignedSubmanifold.carrier hor).symm
  obtain ⟨r, hr⟩ := S.exists_right
  obtain ⟨a, ha⟩ := S.exists_bottom
  obtain ⟨b, hb⟩ := S.exists_top
  set R : ℝ := 2 * |r| + 1
  have hR : 1 ≤ |R| ∧ 1 ≤ |-R| ∧ r < 1 / 2 + |R| / 2 ∧ r < 1 / 2 + |-R| / 2 := by
    have h0 : (0 : ℝ) ≤ R := by positivity
    rw [abs_neg, abs_of_nonneg h0]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [le_abs_self r, abs_nonneg r]
  have hfar : ∀ v, 1 ≤ |v| → r < 1 / 2 + |v| / 2 → ∀ s,
      changeMatrix coev.toSurface S.toSurface (s, coevArc v) = one2 := fun v hv hv' s ↦ by
    have e : (coevArc v).1 = 1 / 2 + |v| / 2 := by rw [coevArc_of_one_le hv]
    refine changeMatrix_eq_one2 ?_
    exact (agreeOn_coev_pairEnd _ (show 3 / 4 < (coevArc v).1 by rw [e]; linarith)).2.trans
      (hr (s, coevArc v) (show r < (coevArc v).1 by rw [e]; exact hv')).2.symm
  have hlev : ∀ (s : ℝ) (k : ℤ),
      (∀ q : SurfaceSpace, q.1 = s → S.toSurface.frame q = (stateTurn k).toSurface.frame q) →
      ∀ v, S.toSurface.frame (s, coevArc v) =
        recombine (rotation2 (stateAngle k (coevArc v)))
          (coev.toSurface.frame (s, coevArc v)) := fun s k h v ↦
    (h _ rfl).trans (FramedBordism.frame_rotate _ _ _)
  have key := FramedSurface.angle_variation_eq coev.isHeightInvariant hc continuous_coevArc
    coevArc_mem (a := -R) (b := R)
    (fun s ↦ (hfar _ hR.2.1 hR.2.2.2 s).trans (hfar _ hR.1 hR.2.2.1 s).symm)
    (θ₀ := fun v ↦ stateAngle n (coevArc v)) (θ₁ := fun v ↦ stateAngle m (coevArc v))
    ((contDiff_stateAngle n).continuous.comp continuous_coevArc)
    ((contDiff_stateAngle m).continuous.comp continuous_coevArc)
    (hlev (a - 1) n fun q hq ↦ (ha q (show q.1 < a by linarith)).2)
    (hlev (b + 1) m fun q hq ↦ (hb q (show b < q.1 by linarith)).2)
  have hpos : (0 : ℝ) ≤ R := by positivity
  have hneg : ¬(0 : ℝ) ≤ -R := by
    have : (0 : ℝ) < R := by positivity
    linarith
  simp only [stateAngle_coevArc _ hR.1, stateAngle_coevArc _ hR.2.1, if_pos hpos,
    if_neg hneg, zero_sub, neg_inj] at key
  exact_mod_cast (mul_right_cancel₀ Real.two_pi_pos.ne' key).symm

end FramedModel

end CobordismLow

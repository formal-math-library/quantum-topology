/-
Tests for standard linked balls and standard cobordisms between them.
-/
import Canon.FoamCategories.Ball.Standard
import Canon.FoamCategories.Ball.Standard.Witnesses.Adapted
import Canon.FoamCategories.Ball.Coordinates.Sanity
import Canon.Lemmas.FoamCategories.Ball.BareCobordism
import Canon.Lemmas.FoamCategories.Ball.RadialCobordism
import Canon.Lemmas.FoamCategories.Ball.TiltedStandard
import Canon.Lemmas.FloerLinks.Ball.StandardForm
import Canon.Knot.CobordismCylinder
import Canon.Lemmas.KhovanovStudies.Ball.InsideMoved
import Canon.Knot.Standard

/-!
# Tests for standard balls

* The unit ball with a link has a standard chart, in which the link is the given one; a translate
  of that chart is not standard.
* A standard chart is determined by the identification, which is then a positive diffeomorphism
  from the unit ball with the link of the chart to the linked ball.
* The radial cylinder over a link is its product cobordism in standard form, so the empty morphism
  of the bare ball is the empty cobordism; the quartered ball is none, and
  neither is the halved ball with a small sphere in the shell.
* The cylinder tilted more the higher it is, is the track of the turned link in standard form:
  height `0` is the inner sphere.
* Identifications that are no parametrisations of the balls give no standard form: neither does one
  of the outer ball that bends at the inner sphere, nor one of the inner ball that is right on its
  sphere and wrong inside.
* Every link cobordism between standard charts has a standard form, and every morphism of linked
  balls is one for some parametrisations.
-/

namespace FoamCat.Standard.Sanity

open scoped Manifold ContDiff
open Metric Module Manifold Set FoamCat.UnitBall FoamCat.BareShell

noncomputable section

/-- The unit ball with a link has a standard chart, in which the link is that one. -/
theorem exists_standard_chart : ∀ (n : ℕ) (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n),
    ∃ c : LinkChart (BallLink.unitBall K), c.IsStandard retract ∧ c.link = K := fun _ K =>
  have hc : (BallLink.unitBall K).IsChart (retract (EuclideanSpace.single 3 1)) chart :=
    ⟨pole_mem_boundary, pole_notMem_link K, contMDiff_chart, chart_injective,
      mfderiv_chart_injective, range_chart, fun x _ hν => exists_positive_chart_basis x hν⟩
  ⟨⟨_, _, hc, K, ⟨_, hc⟩, fun _ _ => rfl⟩,
    ⟨⟨contMDiffOn_retract, injOn_retract, image_retract, fun _ hx =>
        exists_positive_basis (mem_closedBall_zero_iff.1 hx)⟩,
      rfl, fun x => (retract_stereoInv x).symm⟩, rfl⟩

/-- Under one identification two standard charts are equal, and see the same link. -/
theorem standard_chart_unique : ∀ (X : BallLink) (φ : EuclideanSpace ℝ (Fin 4) → X.space)
    (c c' : LinkChart X), c.IsStandard φ → c'.IsStandard φ →
      c.point = c'.point ∧ c.toFun = c'.toFun ∧ c.link = c'.link := by
  intro X φ c c' h h'
  have e : c.toFun = c'.toFun := funext fun x => (h.2.2 x).trans (h'.2.2 x).symm
  exact ⟨h.2.1.trans h'.2.1.symm, e, Knot.Link.ext fun i t => c.isChart'.2.2.2.1
    ((c.isLinkInChart'.2 i t).trans ((c'.isLinkInChart'.2 i t).symm.trans (congrFun e.symm _)))⟩

/-- The link of the ball is read from the identification at the points of the link of the chart. -/
theorem standard_chart_link : ∀ (X : BallLink) (φ : EuclideanSpace ℝ (Fin 4) → X.space)
    (c : LinkChart X), c.IsStandard φ → ∀ i t, φ (Knot.stereoInv (c.link i t)) = X.link i t :=
  fun _ _ c h i t => (h.2.2 _).symm.trans (c.isLinkInChart'.2 i t)

/-- The linked ball of a standard chart is the unit ball with the link of the chart: a positive
diffeomorphism, the identification on the closed ball, carries chart to chart and link to link. -/
theorem standard_chart_unitBall : ∀ (X : BallLink) (φ : EuclideanSpace ℝ (Fin 4) → X.space)
    (c : LinkChart X), c.IsStandard φ → ∃ T : Pt ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ X.space,
      UnitBall.orientation.Preserves X.orientation T ∧
      (∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, T (retract x) = φ x) ∧
      T (retract (EuclideanSpace.single 3 1)) = c.point ∧ (∀ x, T (chart x) = c.toFun x) ∧
      ∀ i t, T (UnitBall.link c.link i t) = X.link i t :=
  fun _ _ c h => ⟨FloerLinks.Ball.paramDiffeo h.1,
    FloerLinks.Ball.preserves_paramDiffeo h.1,
    fun _ hx => FloerLinks.Ball.paramDiffeo_retract h.1 (mem_closedBall_zero_iff.1 hx),
    (FloerLinks.Ball.paramDiffeo_retract h.1 (by simp)).trans h.2.1.symm,
    fun x => (FloerLinks.Ball.paramDiffeo_apply h.1 _).trans (h.2.2 x).symm,
    fun i t => FloerLinks.Ball.paramDiffeo_link h i t⟩

/-- Every morphism of linked balls is, for some parametrisations of the two balls, a link
cobordism between the links in the standard charts placed in the shell. -/
theorem exists_standard_parametrisations : ∀ (X Y : BallLink) (f : BallCobordism X Y),
    ∃ (φ : EuclideanSpace ℝ (Fin 4) → X.space) (φ' : EuclideanSpace ℝ (Fin 4) → Y.space)
      (c : LinkChart X) (c' : LinkChart Y) (S : Knot.LinkCobordism c.link c'.link),
      c.IsStandard φ ∧ c'.IsStandard φ' ∧ f.IsStandard φ φ' S :=
  fun _ _ f => Witnesses.exists_isStandard_form f

/-- Every link cobordism between the links in standard charts has a standard form. -/
theorem exists_standard_morphism : ∀ (X Y : BallLink) (c : LinkChart X) (c' : LinkChart Y)
    (φ : EuclideanSpace ℝ (Fin 4) → X.space) (φ' : EuclideanSpace ℝ (Fin 4) → Y.space),
    c.IsStandard φ → c'.IsStandard φ' → ∀ S : Knot.LinkCobordism c.link c'.link,
      ∃ f : BallCobordism X Y, f.IsStandard φ φ' S :=
  fun _ _ _ _ _ _ h h' S => FloerLinks.Ball.exists_isStandard h h' S

/-- A chart moved by a translation is not standard. -/
theorem not_isStandard_translated : ∀ (c : LinkChart (BallLink.unitBall Knot.unknot))
    (a : EuclideanSpace ℝ (Fin 3)), a ≠ 0 → (∀ x, c.toFun x = chart (x + a)) →
      ¬ c.IsStandard retract := by
  intro c a ha hc h
  have h0 : chart (0 + a) = chart 0 :=
    (hc 0).symm.trans ((h.2.2 0).trans (retract_stereoInv 0))
  exact ha (by simpa using chart_injective h0)

/-- The radial cylinder over a link is the product cobordism placed in the shell. -/
theorem isStandard_radial : ∀ (n : ℕ) (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n),
    (BallCobordism.radial K).IsStandard retract retract (Knot.LinkCobordism.cylinder K) :=
  fun _ K => BallCobordism.isStandard_radial K

/-- The cylinder over a link turned more the higher it is, is the track of the turned link placed
in the shell, from the link at the inner sphere to the turned link at the outer one. -/
theorem isStandard_tilted : ∀ (n : ℕ) (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n),
    (BallCobordism.tilted K).IsStandard retract retract (PlaneTurn.track K) :=
  fun _ K => BallCobordism.isStandard_tilted K

/-- An identification of the inner ball can be right on its sphere, read the cylinder rightly and
be moved inside: it gives no standard form. -/
theorem not_isStandard_inside : ∀ (n : ℕ) (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n),
    ∃ φ : EuclideanSpace ℝ (Fin 4) → (BallLink.unitBall K).space,
      IsBallParametrization (BallLink.unitBall K).orientation φ ∧
      (∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        (BallCobordism.radial K).embedding (φ x) = retract ((1 / 2 : ℝ) • x)) ∧
      (BallCobordism.radial K).IsCobordismInCoordinates
        (fun q => retract (((1 + q.2) / 2) • (q.1 : EuclideanSpace ℝ (Fin 4))))
        Knot.stereoInv (Knot.LinkCobordism.cylinder K) ∧
      ∀ S : Knot.LinkCobordism K K, ¬ (BallCobordism.radial K).IsStandard φ retract S :=
  fun _ K => KhovanovStudies.Ball.exists_moved_inside_not_isStandard K

/-- The empty morphism of the bare ball is the empty cobordism placed in the shell. -/
theorem isStandard_empty : emptyCobordism.IsStandard retract retract
    (Knot.LinkCobordism.cylinder noLink3) := by
  refine ⟨isBallParametrization_pt, isBallParametrization_pt, fun x hx => ?_, ?_⟩
  · show half (retract x) = _
    rw [half, coe_retract (mem_closedBall_zero_iff.1 hx)]
  · rw [show (fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ =>
        retract (((1 + q.2) / 2) • (q.1 : EuclideanSpace ℝ (Fin 4)))) = shell from
      (funext BallCobordism.radialCollar_half).symm]
    exact Coordinates.Sanity.isCobordismInCoordinates_empty

/-- The quartered ball is the standard form of no cobordism. -/
theorem not_isStandard_quarter :
    ∀ S : Knot.LinkCobordism noLink3 noLink3, ¬ quarterCobordism.IsStandard retract retract S := by
  rintro S ⟨-, -, h, -⟩
  set e : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 3 1
  have h1 : quarter (retract e) = retract ((1 / 2 : ℝ) • e) :=
    h e (mem_closedBall_zero_iff.2 (by simp [e]))
  have h2 := congrArg (fun z : Pt => ‖(z : EuclideanSpace ℝ (Fin 4))‖) h1
  simp only [norm_quarter, coe_retract (show ‖e‖ ≤ 1 by simp [e]),
    coe_retract (show ‖(1 / 2 : ℝ) • e‖ ≤ 1 by rw [norm_smul]; norm_num [e]), norm_smul] at h2
  norm_num [e] at h2

/-- The halved ball with a small sphere in the shell is not the standard form of the empty
cobordism. -/
theorem not_isStandard_sphere :
    ¬ southCobordism.IsStandard retract retract (Knot.LinkCobordism.cylinder noLink3) := by
  intro h
  refine Coordinates.Sanity.not_isCobordismInCoordinates_sphere ?_
  rw [show shell = _ from funext BallCobordism.radialCollar_half]
  exact h.2.2.2

/-- With the antipodal identification of the inner ball the halved ball is no standard form: the
embedding is compared point by point. -/
theorem not_isStandard_antipodal : ∀ S : Knot.LinkCobordism noLink3 noLink3,
    ¬ emptyCobordism.IsStandard (fun x => retract (-x)) retract S := by
  rintro S ⟨-, -, h, -⟩
  set e : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 3 1
  have hn : ‖(1 / 2 : ℝ) • e‖ ≤ 1 := by rw [norm_smul]; norm_num [e]
  have h1 : half (retract (-e)) = retract ((1 / 2 : ℝ) • e) :=
    h e (mem_closedBall_zero_iff.2 (by simp [e]))
  have h2 := congrArg (fun z : Pt => (z : EuclideanSpace ℝ (Fin 4)) 3) h1
  simp only [coe_half, coe_retract (show ‖-e‖ ≤ 1 by simp [e]), coe_retract hn] at h2
  norm_num [e] at h2

open Classical in
/-- Identifications that pinch the centre onto another point give no standard form, though they
agree with the radial ones on the shell: both are parametrisations of the balls. -/
theorem not_isStandard_pinched (S : Knot.LinkCobordism noLink3 noLink3) :
    ¬ emptyCobordism.IsStandard (fun x => if x = 0 then retract (EuclideanSpace.single 3 1) else
        retract x)
      (fun x => if x = 0 then retract ((1 / 2 : ℝ) • EuclideanSpace.single 3 1) else retract x)
      S := fun h => by
  have hinj := h.1.2.1 (mem_closedBall_self zero_le_one)
    (mem_closedBall_zero_iff.2 (by simp) : EuclideanSpace.single (3 : Fin 4) (1 : ℝ) ∈
      closedBall 0 1)
  have hne : (EuclideanSpace.single (3 : Fin 4) (1 : ℝ) : EuclideanSpace ℝ (Fin 4)) ≠ 0 := by simp
  exact hne (hinj ((if_pos rfl).trans (if_neg hne).symm)).symm

/-- An identification of the outer ball that is radial inside the inner ball and turns the shell
between its two spheres gives no standard form: it is smooth on either side of the inner sphere,
but bends there, so it is no parametrisation of the ball. -/
theorem not_isStandard_bent (S : Knot.LinkCobordism noLink3 noLink3) :
    ¬ emptyCobordism.IsStandard retract (fun x => if ‖x‖ ≤ 1 / 2 then retract x else
        retract (PlaneTurn.turn (m := 1) ((‖x‖ ^ 2 - 1 / 4) * (1 - ‖x‖ ^ 2)) x)) S := fun h => by
  -- on the ray through the first basis vector the third coordinate `g` is zero up to the inner
  -- sphere, and leaves it with the slope `3 / 8`
  set φ : EuclideanSpace ℝ (Fin 4) → Pt := fun x => if ‖x‖ ≤ 1 / 2 then retract x else
    retract (PlaneTurn.turn (m := 1) ((‖x‖ ^ 2 - 1 / 4) * (1 - ‖x‖ ^ 2)) x)
  set e : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 1
  have he : ∀ {r : ℝ}, 0 ≤ r → ‖r • e‖ = r := fun hr => by
    rw [norm_smul, Real.norm_of_nonneg hr]; simp [e]
  let g : ℝ → ℝ := fun r => val (φ (r • e)) 2
  have hin : ∀ r ∈ Icc (0 : ℝ) (1 / 2), g r = 0 := fun r hr => by
    show val (φ (r • e)) 2 = 0
    rw [show φ (r • e) = retract (r • e) from if_pos ((he hr.1).trans_le hr.2)]
    refine (congrArg (· 2) (coe_retract ((he hr.1).trans_le (by linarith [hr.2])))).trans ?_
    simp [e]
  have hout : ∀ r ∈ Icc (1 / 2 : ℝ) 1, g r = Real.sin ((r ^ 2 - 1 / 4) * (1 - r ^ 2)) * r :=
    fun r hr => by
      have h0 : 0 ≤ r := by linarith [hr.1]
      rcases hr.1.eq_or_lt with rfl | hlt
      · rw [hin _ ⟨h0, le_rfl⟩]; norm_num
      · show val (φ (r • e)) 2 = _
        rw [show φ (r • e) = retract _ from if_neg (not_le.2 (hlt.trans_eq (he h0).symm)), he h0]
        refine (congrArg (· 2) (coe_retract
          ((PlaneTurn.norm_turn _ _).trans_le ((he h0).trans_le hr.2)))).trans ?_
        simp [PlaneTurn.turn_apply, e, mul_comm]
  have hg : HasDerivAt g (deriv g (1 / 2)) (1 / 2) := by
    have h1 : ContDiffOn ℝ ∞ (fun x => val (φ x)) (closedBall 0 1) :=
      contMDiffOn_iff_contDiffOn.1 (contMDiff_val.comp_contMDiffOn h.2.1.1)
    have h2 : ContDiffAt ℝ ∞ (fun x => val (φ x)) ((1 / 2 : ℝ) • e) :=
      h1.contDiffAt (closedBall_mem_nhds_of_mem (mem_ball_zero_iff.2 (by
        rw [he (by norm_num)]; norm_num)))
    have h3 : ContDiffAt ℝ ∞ (fun r : ℝ => val (φ (r • e))) (1 / 2) :=
      ContDiffAt.comp (g := fun x => val (φ x)) (f := fun r : ℝ => r • e) (1 / 2) h2
        (contDiff_id.smul contDiff_const).contDiffAt
    exact ((contDiffAt_euclidean.1 h3 2).differentiableAt (by simp)).hasDerivAt
  have hl : HasDerivWithinAt g 0 (Icc 0 (1 / 2)) (1 / 2) :=
    (hasDerivWithinAt_const _ _ _).congr hin (hin _ ⟨by norm_num, le_rfl⟩)
  have hr : HasDerivWithinAt g (3 / 8) (Icc (1 / 2) 1) (1 / 2) := by
    refine HasDerivWithinAt.congr (f := fun r : ℝ => Real.sin ((r ^ 2 - 1 / 4) * (1 - r ^ 2)) * r)
      (HasDerivAt.hasDerivWithinAt ?_) hout (hout _ ⟨le_rfl, by norm_num⟩)
    have h4 := ((((hasDerivAt_pow 2 (1 / 2 : ℝ)).sub_const (1 / 4)).mul
      ((hasDerivAt_pow 2 (1 / 2 : ℝ)).const_sub 1)).sin).mul (hasDerivAt_id (1 / 2 : ℝ))
    refine h4.congr_deriv ?_
    norm_num
  have e1 := (uniqueDiffOn_Icc (show (0 : ℝ) < 1 / 2 by norm_num) (1 / 2)
    ⟨by norm_num, le_rfl⟩).eq_deriv _ hl hg.hasDerivWithinAt
  have e2 := (uniqueDiffOn_Icc (show (1 / 2 : ℝ) < 1 by norm_num) (1 / 2)
    ⟨le_rfl, by norm_num⟩).eq_deriv _ hr hg.hasDerivWithinAt
  linarith

end

end FoamCat.Standard.Sanity

/-
The two balls of the double of the round two-point sphere, with radial collars.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.ArcBall.DoubleSurface

/-!
# Two balls with radial collars

Two copies of the unit ball with one arc each, read through the quarter turn, fill the double of
the round two-point sphere.  Read in space by the turned coordinates their collars are radial.

## Main definitions

* `DefectTQFT.FRS.SphereSketch.sideBalls`: the filling.
* `DefectTQFT.FRS.SphereSketch.ballSide`, `DefectTQFT.FRS.SphereSketch.ballSpace`: side and
  coordinates of a point.

## Main results

* `DefectTQFT.FRS.SphereSketch.isArcBalls_sideBalls`: two arc balls.
* `DefectTQFT.FRS.SphereSketch.ballSpace_outCollar`: radial collars.
* `DefectTQFT.FRS.SphereSketch.part_sideBalls`: the graph of one side.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB CategoryTheory MonoidalCategory Set Function RibbonGraphB DGGPR
open DefectTQFT.RoundSphere DefectTQFT.RoundSheets DefectTQFT.MappingCylinder DefectTQFT.ArcBall

noncomputable section

universe v u

namespace DefectTQFT.FRS.SphereSketch

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  (M : CGP.UnitBall.Model) {l r : Bool → C} (e : l true ⟶ (l false)ᘁ) (e' : r true ⟶ (r false)ᘁ)

/-- The coupons of the two sides. -/
def sideCoupon : ∀ n, (![l, r] : Fin 2 → Bool → C) n true ⟶ ((![l, r] : Fin 2 → Bool → C) n false)ᘁ
  | 0 => e
  | 1 => e'

/-- The quarter turns of both spheres. -/
abbrev turnPair : (ClosedOrientedManifold.sphere 2).sum (ClosedOrientedManifold.sphere 2) |>.carrier
    ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      ((ClosedOrientedManifold.sphere 2).sum (ClosedOrientedManifold.sphere 2)).carrier :=
  ClosedOrientedManifold.sumCongr turnSphere turnSphere

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem comap_lagrangian_turnPair (l r : Bool → C) :
    ((arcSphere ![l true, l false]).sum (arcSphere ![r true, r false])).lagrangian.comap
        (singularCohomologyB.map ℝ ℝ 1 ⟨turnPair, turnPair.continuous⟩) =
      (doubleSurface l r).lagrangian := by
  have h : Subsingleton (singularCohomologyB ℝ (S2 ⊕ S2) ℝ 1) := inferInstance
  exact SetLike.ext fun a => iff_of_true ((h.elim a 0) ▸ zero_mem _) ((h.elim a 0) ▸ zero_mem _)

/-- The isomorphism of the turned pair. -/
def turnPairIso (l r : Bool → C) :
    SurfaceIso ((arcSphere ![l true, l false]).sum (arcSphere ![r true, r false]))
      (rayTarget (S := (arcSphere ![l true, l false]).sum (arcSphere ![r true, r false]))
        (doubleSurface l r) turnPair) :=
  rayIso (S := (arcSphere ![l true, l false]).sum (arcSphere ![r true, r false]))
    (T := doubleSurface l r) turnPair
    (ClosedOrientedManifold.preserves_sumCongr preserves_turnSphere preserves_turnSphere)
    (comap_lagrangian_turnPair l r)

/-- **The two balls.** -/
def sideBalls : DecoratedCobordism DecoratedSurface.empty (doubleSurface l r) :=
  readRays (sameRays_turn_sum l r)
    ((pairFilling M (sideCoupon e e')).relabelOut (turnPairIso l r))

/-- The side of a point of the balls: `true` for the ball over the upper sheet. -/
def ballSide (x : M.W.carrier ⊕ M.W.carrier) : Bool :=
  x.isLeft

/-- A point of the balls in space. -/
def ballSpace : M.W.carrier ⊕ M.W.carrier → ℝ × ℝ × ℝ :=
  Sum.elim (ballPoint M) (ballPoint M)

/-- The inclusion of the ball of a side. -/
def ballIncl (above : Bool) (x : M.W.carrier) : M.W.carrier ⊕ M.W.carrier :=
  if above then Sum.inl x else Sum.inr x

theorem continuous_ballSide : Continuous (ballSide M) :=
  continuous_isLeft

theorem preimage_ballSide (above : Bool) :
    ballSide M ⁻¹' {above} = range (ballIncl M above) := by
  ext x
  cases above <;> rcases x with x | x <;> simp [ballSide, ballIncl]

theorem ballSpace_ballIncl (above : Bool) (x : M.W.carrier) :
    ballSpace M (ballIncl M above x) = ballPoint M x := by
  cases above <;> rfl

/-- The turned sphere at the end of a ball reads its own coordinates. -/
theorem ballPoint_outEnd_turn (p : S2) :
    ballPoint M (M.W.outEnd (turnSphere.symm p)) = spacePoint p :=
  (congrArg ArcBall.rotation (M.ι_outEnd (turnSphere.symm p))).trans
    ((FlatDisc.spacePoint_turn _).symm.trans (congrArg spacePoint
      ((congrFun coe_turnSphere _).symm.trans (turnSphere.apply_symm_apply p))))

/-- **The collars are radial.** -/
theorem ballSpace_outCollar {u : EuclideanHalfSpace 1} (hu : u.1 0 < 1 / 8)
    (y : S2 ⊕ S2) :
    ballSpace M ((sideBalls M e e').toBordismB.outCollar (u, y)) =
      (1 - u.1 0) • spacePoint (Sum.elim id id y) := by
  have key : ∀ p, ballPoint M (M.W.outCollar (u, turnSphere.symm p)) =
      (1 - u.1 0) • spacePoint p := fun p => by
    rw [← ballPoint_outEnd_turn M p]
    show ArcBall.rotation _ = _ • ArcBall.rotation _
    rw [M.ι_outCollar u hu, M.ι_outEnd, ← map_smul]
    rfl
  rcases y with p | p <;> exact key p

theorem ballSide_outCollar (u : EuclideanHalfSpace 1) (y : S2 ⊕ S2) :
    ballSide M ((sideBalls M e e').toBordismB.outCollar (u, y)) = y.isLeft := by
  rcases y with p | p <;> rfl

/-- The two balls are two arc balls over the double. -/
theorem isArcBalls_sideBalls :
    IsArcBalls (Sum.elim (fun q => ((0 : Fin 2), spacePoint q)) fun q => (1, spacePoint q))
      ![l, r] (sideCoupon e e') (sideBalls M e e') := by
  refine isArcBalls_readRays (S := (arcSphere ![l true, l false]).sum
      (arcSphere ![r true, r false])) (T := doubleSurface l r) (g := turnPair)
    (isArcBalls_pairFilling M (sideCoupon e e')) _ _ _ ?_
  rintro (p | p)
  exacts [Prod.ext rfl (ballPoint_outEnd_turn M p), Prod.ext rfl (ballPoint_outEnd_turn M p)]

/-- The figure of both balls. -/
theorem figure_sideBalls : (sideBalls M e e').graph.figure =
    (arcInBall M ![l true, l false] e).figure.map
        (Sum.inl : M.W.carrier → M.W.carrier ⊕ M.W.carrier) ⊔
      (arcInBall M ![r true, r false] e').figure.map
        (Sum.inr : M.W.carrier → M.W.carrier ⊕ M.W.carrier) := by
  refine (figure_reframeOut ((pairFilling M (sideCoupon e e')).relabelOut (turnPairIso l r))
    (doubleSurface l r).finite_marks (doubleSurface l r).injOn_pt (sameRays_turn_sum l r)).trans ?_
  exact Prod.ext (CobordismGraph.figure_juxtapose_fst (δ := 1 / 8)
      (hδ := ⟨by norm_num, le_rfl⟩) ..)
    (CobordismGraph.figure_juxtapose_snd (δ := 1 / 8) (hδ := ⟨by norm_num, le_rfl⟩) ..)

/-- **The graph on one side.** -/
theorem part_sideBalls :
    (sideBalls M e e').graph.figure.part (ballSide M ⁻¹' {true}) =
        (arcInBall M ![l true, l false] e).figure.map (ballIncl M true) ∧
      (sideBalls M e e').graph.figure.part (ballSide M ⁻¹' {false}) =
        (arcInBall M ![r true, r false] e').figure.map (ballIncl M false) := by
  have key : ∀ T T' : BordismFigure C M.W.carrier,
      (T.map (Sum.inl : M.W.carrier → M.W.carrier ⊕ M.W.carrier) ⊔
            T'.map (Sum.inr : M.W.carrier → M.W.carrier ⊕ M.W.carrier)).part
          (ballSide M ⁻¹' {true}) = T.map (ballIncl M true) ∧
        (T.map (Sum.inl : M.W.carrier → M.W.carrier ⊕ M.W.carrier) ⊔
            T'.map (Sum.inr : M.W.carrier → M.W.carrier ⊕ M.W.carrier)).part
          (ballSide M ⁻¹' {false}) = T'.map (ballIncl M false) := fun T T' => by
    rw [BordismFigure.part_sup, BordismFigure.part_sup]
    constructor
    · rw [BordismFigure.part_eq_self, BordismFigure.part_eq_bot, sup_bot_eq]
      · rfl
      all_goals
        rintro _ ⟨z, -, rfl⟩
        intros
        simp [ballSide]
    · rw [BordismFigure.part_eq_bot, BordismFigure.part_eq_self, bot_sup_eq]
      · rfl
      all_goals
        rintro _ ⟨z, -, rfl⟩
        intros
        simp [ballSide]
  rw [figure_sideBalls]
  exact key _ _

end DefectTQFT.FRS.SphereSketch

end

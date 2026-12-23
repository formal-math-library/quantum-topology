/-
The ends and sides of two balls and of the outside of the shell in the three-sphere.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.ArcBallVector
import Canon.DefectTQFT.Proofs.FRS.Factorisation.BulkPairing.SideReading
import Canon.DefectTQFT.Proofs.FRS.Factorisation.BulkPairing.TwoBalls
import Canon.Lemmas.Manifold.LocalDiffeomorphAt

/-!
# The ends of a side

The marks of a side, read in the three-sphere, are the two marks of its loop, and with them the
points of the loop are those of the arc of the ball and of the two columns and the square outside.
Off its end each ball is read diffeomorphically in space.

## Main results

* `DefectTQFT.FRS.SphereSketch.image_ends_side`: the marks of a side.
* `DefectTQFT.FRS.SphereSketch.points_sideFigure`: the points of the loop of a side.
* `DefectTQFT.FRS.SphereSketch.image_support_inter`: the points of one side of a graph.
* `DefectTQFT.FRS.SphereSketch.sqLength_ballSpace_lt`: off the end in the open ball.
-/

open scoped Manifold ContDiff Topology
open CategoryTheory MonoidalCategory BordismB DGGPR RibbonGraphB Set Function
open DefectTQFT.RoundSphere DefectTQFT.RoundSheets
open DGGPR.StateSpace.SphereGluing (near)
open DefectTQFT.ArcBall (ballPoint)

noncomputable section

universe v u

namespace DefectTQFT.FRS.SphereSketch

theorem shellReading_inCollar_eq (u : EuclideanHalfSpace 1) (y : twoSpheres.carrier) :
    shellReading (outerShell.inCollar (u, y)) =
      near (Knot.coords3 (shellCollar (y, -u.1 0))) :=
  SpaceDomain.outerReading_inCollar u y

theorem shellReading_inEnd (y : twoSpheres.carrier) :
    shellReading (outerShell.inEnd y) = near (Knot.coords3 (shellCollar (y, 0))) := by
  refine (shellReading_inCollar_eq (Manifold.halfLineMk 0) y).trans ?_
  rw [show (Manifold.halfLineMk 0).1 0 = (0 : ℝ) from
    Manifold.halfLineCoord_mk_of_nonneg le_rfl, neg_zero]

theorem shellCollar_sideIncl (above : Bool) (y : S2) (t : ℝ) :
    shellCollar (doublePt above y, t) = sideCollar above (y, t) := by
  cases above <;> rfl

theorem isLeft_sideIncl (above : Bool) (y : S2) : (doublePt above y).isLeft = above := by
  cases above <;> rfl

theorem elim_sideIncl (above : Bool) (y : S2) : Sum.elim id id (doublePt above y) = y := by
  cases above <;> rfl

theorem exists_sideIncl_eq (y : twoSpheres.carrier) : ∃ above p, doublePt above p = y := by
  rcases y with p | p
  exacts [⟨true, p, rfl⟩, ⟨false, p, rfl⟩]

section Points

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  (l r : Bool → C)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The marks of one side read in the three-sphere. -/
theorem image_ends_side (above : Bool) :
    shellReading '' (outerShell.inEnd '' (MarkedPoint.pt '' (doubleSurface l r).marks) ∩
        outerSide ⁻¹' {above}) = (near ∘ drawingSpace) '' sideMarks above := by
  ext p
  constructor
  · rintro ⟨_, ⟨⟨y, hy, rfl⟩, hs⟩, rfl⟩
    obtain ⟨b, above', rfl⟩ := mem_marks_doubleSurface.1 hy
    obtain rfl : above' = above :=
      (isLeft_sideIncl above' _).symm.trans ((outerSide_inEnd _).symm.trans hs)
    exact ⟨_, ⟨b, rfl⟩, (shellReading_doublePole b above').symm⟩
  · rintro ⟨_, ⟨b, rfl⟩, rfl⟩
    exact ⟨_, ⟨mem_image_of_mem _ (mem_marks_doubleSurface.2 ⟨b, above, rfl⟩),
      (outerSide_inEnd _).trans (isLeft_sideIncl above _)⟩, shellReading_doublePole b above⟩

theorem outerCurve_one (b above : Bool) :
    outerCurve b above 1 = innerPoint above (poleLevel b) := by
  rw [innerPoint_pole, (outerCurve_eq_of_near b above le_rfl (by norm_num)).1]
  simp

/-- **The points of the loop of a side.** -/
theorem points_sideFigure (above : Bool) (δ : ℝ) (col : Bool → C)
    (a : 𝟙_ C ⟶ col true ⊗ col false) (e : col true ⟶ (col false)ᘁ) :
    (Prod.fst '' (sideFigure above δ col a e).1 ∪
        ⋃ w ∈ (sideFigure above δ col a e).2, range w.1) ∪ sideMarks above =
      sidePoints above δ := by
  have hm : sideMarks above = {innerPoint above 1, innerPoint above (-1)} := by
    ext p
    simp only [sideMarks, mem_range, outerCurve_one, Bool.exists_bool, mem_insert_iff,
      mem_singleton_iff, poleLevel, if_true, Bool.false_eq_true, if_false, eq_comm (a := p)]
    tauto
  have hc : ∀ b, outerCurve b above '' Icc 0 1 =
      insert (innerPoint above (poleLevel b)) (outerCurve b above '' Ico 0 1) := fun b => by
    rw [← Ico_insert_right zero_le_one, image_insert_eq, outerCurve_one]
  simp only [sideFigure, sidePoints, image_union, image_iUnion, fst_image_curveFigureOn,
    biUnion_insert, biUnion_singleton, range_domRestrict, hm, hc,
    ← Ico_insert_right (show (51 / 100 : ℝ) ≤ 1 by norm_num),
    ← Ioc_insert_left (show (-1 : ℝ) ≤ 49 / 100 by norm_num), image_insert_eq]
  ext p
  simp only [mem_union, mem_insert_iff, mem_singleton_iff, mem_iUnion, Bool.exists_bool, poleLevel,
    if_true, Bool.false_eq_true, if_false]
  tauto

end Points

/-- The points of one side of a graph, carried by a map. -/
theorem image_support_inter {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] {S S' : DecoratedSurface C} {W : BordismB S.surface S'.surface}
    (T : CobordismGraph (S := S) (S' := S') W) {a : W.carrier → Bool}
    (h : ∀ w ∈ T.figure.2, ∀ q q', a (w.1 q) = a (w.1 q'))
    (k : W.carrier → (BordismB.sphere 2).carrier) (b : Bool) :
    k '' (T.support ∩ a ⁻¹' {b}) =
      (Sigma.fst '' ((T.figure.part (a ⁻¹' {b})).map k).1 ∪
        ⋃ w ∈ ((T.figure.part (a ⁻¹' {b})).map k).2, range w.1) ∪
      k '' ((W.inEnd '' (MarkedPoint.pt '' S.marks) ∪ W.outEnd '' (MarkedPoint.pt '' S'.marks)) ∩
        a ⁻¹' {b}) := by
  rw [ArcBall.support_eq_figure, union_assoc, union_inter_distrib_right, image_union,
    points_inter T.figure h b, ArcBall.image_points]

section Balls

variable (M : CGP.UnitBall.Model)

theorem injective_ballCoord {x x' : M.W.carrier ⊕ M.W.carrier}
    (hs : ballSide M x = ballSide M x') (hp : ballSpace M x = ballSpace M x') : x = x' := by
  rcases x with x | x <;> rcases x' with x' | x'
  · exact congrArg Sum.inl (ArcBall.ballPoint_injective M hp)
  · simp [ballSide] at hs
  · simp [ballSide] at hs
  · exact congrArg Sum.inr (ArcBall.ballPoint_injective M hp)

theorem image_ballSide (above : Bool) :
    ballSpace M '' (ballSide M ⁻¹' {above}) = roundBall := by
  rw [preimage_ballSide, ← range_comp]
  ext p
  constructor
  · rintro ⟨x, rfl⟩
    rw [Function.comp_apply, ballSpace_ballIncl]
    exact ((ArcBall.range_arcPoint M).le (mem_range_self x)).2
  · intro hp
    obtain ⟨x, hx⟩ := exists_ballPoint_eq M hp
    exact ⟨x, (ballSpace_ballIncl M above x).trans hx⟩

theorem ballSpace_mem (x : M.W.carrier ⊕ M.W.carrier) : ballSpace M x ∈ roundBall :=
  (image_ballSide M (ballSide M x)).le ⟨x, rfl, rfl⟩

theorem contMDiff_ballSpace :
    ContMDiff (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (ballSpace M) :=
  (ArcBall.contMDiff_ballPoint M).sumElim (ArcBall.contMDiff_ballPoint M)

theorem isLocalDiffeomorphAt_ballPoint {w : M.W.carrier}
    (hw : (M.ι w).1 ^ 2 + (M.ι w).2.1 ^ 2 + (M.ι w).2.2 ^ 2 < 1) :
    IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (ballPoint M) w := by
  let O : Set (ℝ × ℝ × ℝ) := {p | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 < 1}
  let P : PartialDiffeomorph (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) M.W.carrier (ℝ × ℝ × ℝ) ∞ :=
    { toFun := M.ι
      invFun := M.σ
      source := M.ι ⁻¹' O
      target := O
      map_source' := fun _ h => h
      map_target' := fun p hp => by
        show M.ι (M.σ p) ∈ O
        rw [M.ι_σ (le_of_lt hp)]
        exact hp
      left_inv' := fun x _ => M.σ_ι x
      right_inv' := fun _ hp => M.ι_σ (le_of_lt hp)
      open_source := CGP.UnitBall.Model.isOpen_openBall.preimage M.isSpaceModel.1.continuous
      open_target := CGP.UnitBall.Model.isOpen_openBall
      contMDiffOn_toFun := M.isSpaceModel.1.contMDiffOn
      contMDiffOn_invFun := M.contMDiffOn_σ }
  have h4 : ∀ p, ArcBall.rotation (ArcBall.rotation (ArcBall.rotation (ArcBall.rotation p))) = p :=
    fun p => by simp [ArcBall.rotation_apply]
  let R := ContinuousLinearEquiv.equivOfInverse ArcBall.rotation
    (ArcBall.rotation.comp (ArcBall.rotation.comp ArcBall.rotation)) h4 h4
  exact IsLocalDiffeomorphAt.comp 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ)
    (show IsLocalDiffeomorphAt _ _ _ M.ι w from ⟨P, hw, fun _ _ => rfl⟩)
    (R.toDiffeomorph.isLocalDiffeomorph _)

theorem isLocalDiffeomorphAt_ballSpace {x : M.W.carrier ⊕ M.W.carrier}
    (hx : sqLength (ballSpace M x) < 1) :
    IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (ballSpace M) x := by
  have key : ∀ w, sqLength (ballPoint M w) < 1 →
      IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (ballPoint M) w := fun w h =>
    isLocalDiffeomorphAt_ballPoint M (by
      simp only [sqLength, ArcBall.ballPoint, ArcBall.rotation_apply, neg_sq] at h
      linarith)
  rcases x with w | w
  · exact Manifold.isLocalDiffeomorphAt_of_comp_right (j := Sum.inl)
      (Canon.isLocalDiffeomorph_inl w) (key w hx)
  · exact Manifold.isLocalDiffeomorphAt_of_comp_right (j := Sum.inr)
      (Canon.isLocalDiffeomorph_inr w) (key w hx)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {l r : Bool → C} (e : l true ⟶ (l false)ᘁ) (e' : r true ⟶ (r false)ᘁ)

theorem ballSpace_outEnd (y : S2 ⊕ S2) :
    ballSpace M ((sideBalls M e e').toBordismB.outEnd y) = spherePos (Sum.elim id id y) := by
  have h := ballSpace_outCollar M e e' (u := Manifold.halfLineMk 0)
    (by rw [show (Manifold.halfLineMk 0).1 0 = (0 : ℝ) from
      Manifold.halfLineCoord_mk_of_nonneg le_rfl]; norm_num) y
  rw [show (Manifold.halfLineMk 0).1 0 = (0 : ℝ) from
    Manifold.halfLineCoord_mk_of_nonneg le_rfl, sub_zero, one_smul] at h
  exact h

theorem ballSide_outEnd (y : S2 ⊕ S2) :
    ballSide M ((sideBalls M e e').toBordismB.outEnd y) = y.isLeft :=
  ballSide_outCollar M e e' _ y

/-- Off the end a point of the balls is in the open ball. -/
theorem sqLength_ballSpace_lt {x : (sideBalls M e e').toBordismB.carrier}
    (hx : x ∉ (sideBalls M e e').toBordismB.outCollar '' {p | p.1.1 0 = 0}) :
    sqLength (ballSpace M x) < 1 := by
  refine lt_of_le_of_ne (ballSpace_mem M x) fun h => hx ?_
  refine ⟨(Manifold.halfLineMk 0, doublePt (ballSide M x) (ofSpace (ballSpace M x))),
    Manifold.halfLineCoord_mk_of_nonneg le_rfl, injective_ballCoord M ?_ ?_⟩
  · exact (ballSide_outEnd M e e' _).trans (isLeft_sideIncl _ _)
  · refine (ballSpace_outEnd M e e' _).trans ?_
    rw [elim_sideIncl, spherePos_ofSpace (h ▸ one_pos), h, Real.sqrt_one, inv_one, one_smul]

theorem preserves_ballSpace :
    (sideBalls M e e').toBordismB.orientation.Preserves
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) (ballSpace M) :=
  (Manifold.Orientation.preserves_sum_iff _ _ _ (ballSpace M)).2
    ⟨ArcBall.preserves_ballPoint M, ArcBall.preserves_ballPoint M⟩

theorem square_ballSide {w : (unitSquare → (sideBalls M e e').toBordismB.carrier) × Arrow C}
    (hw : w ∈ (sideBalls M e e').graph.figure.2) (q q' : unitSquare) :
    ballSide M (w.1 q) = ballSide M (w.1 q') := by
  rw [figure_sideBalls] at hw
  rcases hw with ⟨w₀, -, rfl⟩ | ⟨w₀, -, rfl⟩ <;> rfl

end Balls

end DefectTQFT.FRS.SphereSketch

end

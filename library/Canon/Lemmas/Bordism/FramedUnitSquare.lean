import Canon.Geometry.Manifold.Bordism.Structured.Witnesses.Framing

/-!
# The framed unit square

With a constant framing of the plane the point and the interval are framed. The framings of the
horizontal edges of the unit square and of its upright sides agree at its corners, which are right
angles. The framed interval is not made a `CylinderOn` the point here, nor the square a
`FHaloedBordism.TwoBordism`.
-/

open CategoryTheory Set Manifold TopologicalSpace SmoothManifoldCat HaloedObject
open SmoothManifoldCat.CoorientedHalation HaloedBordism.PointInterval HaloedBordism.IdSquare
open AdditionalLemmas.HaloedSquare
open scoped ContDiff

noncomputable section

namespace AdditionalLemmas.Framed

variable (R : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ)

/-- The point with the constant framing `R` of the plane. -/
def framedPoint : FHaloedObject (n := 0) (framed 2) where
  toHaloedObject := point
  fStructure := around R pointTopEmb _ _

/-- The interval with the constant framing `R` of the plane. -/
def framedArc : FHaloedBordism (framedPoint R) (framedPoint R) where
  toHaloedBordism := interval
  fStructure := around R intervalTopEmb _ _
  restrictsIn := along (endHom 0 _).top (shift (0, 0)) (endHom_top_apply 0 _) (restrict_shift R _)
  restrictsOut := along (endHom 1 _).top (shift (1, 0)) (endHom_top_apply 1 _) (restrict_shift R _)

/-- The framed point turned by a right angle, as at the ends of the framed interval put upright.
This is only the turn of a `Side`: its cylinder is not constructed. -/
def framedSide : (framedPoint R).Turn where
  halo := pointHalo
  fStructure := around (quarterTurn.trans R) pointTopEmb _ _
  turn := pointTurn
  turnRestriction := along pointTurn _ pointTurn_apply (restrict_turn_symm R _)

/-- The corner of the square at the end `e` of the horizontal edge `w`, which is the end `w` of the
side `e`. -/
theorem agreeOnComp_corner {e w : ℝ} (he : e ∈ Icc (0 : ℝ) 1) (hw : w ∈ Icc (0 : ℝ) 1) :
    FStructure.Restriction.AgreeOnComp (.refl (framedPoint R).fStructure)
      (along (hd₁ := intervalHalo.top.dim_eq) (co₁ := intervalHalo.top.coorientation)
        (endHom e he).top (shift (e, 0)) (endHom_top_apply e he) (restrict_shift R _))
      (along (hd₁ := squareHalo.dim_eq) (co₁ := squareHalo.coorientation) (edgeGerm w hw)
        (shift (0, w)) (edgeGerm_apply w hw) (restrict_shift R _))
      (framedSide R).turnRestriction
      (along (hd₁ := intervalHalo.top.dim_eq) (co₁ := intervalHalo.top.coorientation)
        (endHom w hw).top (shift (w, 0)) (endHom_top_apply w hw) (restrict_shift _ _))
      (along (hd₁ := squareHalo.dim_eq) (co₁ := squareHalo.coorientation)
        (sideTurnGerm e he) _ (sideTurnGerm_apply e he) (restrict_turn R _)) := by
  refine ⟨(endHom e he).top, sideEnd w hw, _,
    along (sideEnd w hw) _ (sideEnd_apply w hw) (restrict_turn_symm R _),
    factors _ _ _ (𝟙 _) (𝟙 _) (𝟙 _) rfl rfl rfl fun x _ => ⟨x, rfl⟩,
    factors_along pointTurn (endHom w hw).top (sideEnd w hw) pointTurn_apply
      (endHom_top_apply w hw) (sideEnd_apply w hw) (restrict_turn_symm R _) (restrict_shift _ _)
      (restrict_turn_symm R _) fun y => ?_,
    agreeOn_along (endHom e he).top (sideEnd w hw) (edgeGerm w hw) (sideTurnGerm e he)
      (endHom_top_apply e he) (sideEnd_apply w hw) (edgeGerm_apply w hw) (sideTurnGerm_apply e he)
      (restrict_shift R _) (restrict_turn_symm R _) (restrict_shift R _) (restrict_turn R _)
      fun y => ?_⟩
  · change quarterTurn.symm y + 0 + (w, 0) = quarterTurn.symm y + (w, 0)
    rw [add_zero]
  · change y + (e, 0) + (0, w) = quarterTurn (quarterTurn.symm y + (w, 0)) + (e, 0)
    rw [map_add, ContinuousLinearEquiv.apply_symm_apply, quarterTurn_apply]
    ext <;> simp

end AdditionalLemmas.Framed

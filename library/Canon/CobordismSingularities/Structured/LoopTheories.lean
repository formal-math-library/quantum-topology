import Canon.Bordism.Higher.FramedPoint
import Canon.CobordismSingularities.Cone
import Canon.CobordismSingularities.Structured.LoopTheorySpaces

/-!
# Restriction and evaluation of framed theories with values in a looping

Restriction of theories with free boundary to the manifolds with empty free boundary, and the
values of theories at the framed point and at the half-interval.

## Main definitions

* `CobordismSingularities.loopTheoriesRestriction k d e C`: restriction to empty free boundary.
* `CobordismSingularities.evalLoopPoint k d e C`, `CobordismSingularities.evalLoopHalfInterval`:
  the values at the framed point and at the half-interval.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat HigherBord

namespace CobordismSingularities

variable {n : ℕ} (k d : ℕ) (e : k + (d + 1) = n) (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)

/-- Restriction of theories with free boundary to the manifolds with empty free boundary.

See more: lurie-classification-tft-cobordism-hypothesis p.100
Convention: restriction along the inclusion of framed bordisms as those with empty free boundary, `halfIntervalEndModInclusion`. -/
noncomputable def loopTheoriesRestriction :
    (boundaryLoopTheories k d e C).X ⟶ (framedLoopTheories k d e C).X :=
  coherentNat.precomp (Functor.whiskerRight (cubeProductModMap (orthogonalSing d) k e
    (Functor.uncurry.map (halfIntervalEndModInclusion d))) (Mod.forget _)) _

/-- Restriction commutes with the actions of `O(d)`. -/
instance isModHom_loopTheoriesRestriction :
    IsModHom (orthogonalSing d) (loopTheoriesRestriction k d e C) := by
  refine (isModHom_iff_smulApp (orthogonalSing d) _ _ _).2 fun c g φ => Subtype.ext ?_
  let t := Functor.whiskerRight (cubeProductModMap (orthogonalSing d) k e
    (Functor.uncurry.map (halfIntervalEndModInclusion d))) (Mod.forget _)
  have : ∀ x, IsModHom (orthogonalSing d) (t.app x) := fun x => (Mod.Hom.isModHom _)
  exact CoherentFamily.translate_precomp (orthogonalSing d) t (SSet.yonedaEquiv.symm g) φ.1

/-- The value of a framed theory at the standard framed point, an object of the looping.

See more: lurie-classification-tft-cobordism-hypothesis p.100
Convention: the point with its standard framing, suspended to a closed k-morphism; it is carried by precomposition with the cell that the point gives. -/
noncomputable def evalLoopPoint :
    (framedLoopTheories k d e C).X ⟶ loopObjects ⟨k, by omega⟩ C :=
  coherentNat.precomp (cubeProductCell (orthogonalSing d) k e
    (Functor.uncurry.obj (framedBlockMod d)) (PBordFrGamma.point (d + 1))) _

/-- The half-interval, the cone of `halfIntervalEnd`, starts at the unit. -/
theorem isTrivialOn_halfInterval :
    (UnitPart.outOfUnit (0 : Fin (d + 1)) (morphismIndex (d + 1) 1)).IsTrivialOn
      (A := Functor.curry.obj (Functor.uncurry.obj (halfIntervalEndMod d) ⋙ Mod.forget _))
      ((halfIntervalEnd d).datum.cone (halfIntervalEnd d).singularLabel) := by
  intro l φ hφ
  have h := (halfIntervalEnd d).datum.isTrivialOn_cone (halfIntervalEnd d).singularLabel φ hφ
  simp only [Functor.curry_obj_obj_map, Functor.curry_obj_map_app, Functor.comp_map,
    Functor.uncurry_obj_map, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp,
    Category.comp_id, Mod.forget_map]
  exact h

/-- The half-interval as a cell of the suspension. -/
noncomputable def halfIntervalSuspensionCell :
    pointedCellDiagram.{0} (UnitPart.outOfUnit ⟨k, by omega⟩ (morphismIndex n (k + 1))) ⟶
      boundarySuspension k d e ⋙ Mod.forget _ :=
  cubeProductUnitCell (orthogonalSing d) k e (Functor.uncurry.obj (halfIntervalEndMod d))
    ((halfIntervalEnd d).datum.cone (halfIntervalEnd d).singularLabel) (isTrivialOn_halfInterval d)

/-- The value of a theory with free boundary at the half-interval, an arrow out of the unit of the
looping.

See more: lurie-classification-tft-cobordism-hypothesis p.100
See more: lurie-classification-tft-cobordism-hypothesis p.104
Convention: the half-interval is the cone on halfIntervalEnd, a 1-morphism out of the unit to its end, whose framing is (∂₁, …, ∂_d, ∂₀), the standard one of the point cyclically reordered; the target of the arrow is the value of the restriction at that end. -/
noncomputable def evalLoopHalfInterval :
    (boundaryLoopTheories k d e C).X ⟶ loopUnitArrows ⟨k, by omega⟩ C :=
  coherentNat.precomp (halfIntervalSuspensionCell k d e) _

end CobordismSingularities

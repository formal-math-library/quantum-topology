/-
The boundary of an oriented theory of surfaces, fixed by the rotations of space.
-/
import Canon.CobordismGeneral.Slices.Proofs.Point
import Canon.CobordismGeneral.Slices.Proofs.Reindex
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SignClasses
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SlicedAction
import Canon.Lemmas.HigherCat.CoherentReindexEval

/-!
# The boundary of an oriented theory of surfaces

An oriented theory of surfaces with values in the truncation of a target gives, along the sign of
the frames, a theory of the bordisms with sliced values in one direction more. The signs do not
see the rotations of space, so this theory is fixed by them.

## Main definitions

* `FusionFieldTheory.Extension.raiseTheories C X`: theories with values in the truncation, read
  in one direction more.
* `FusionFieldTheory.Extension.orientedBoundary C`: the boundary of an oriented theory.

## Main results

* `FusionFieldTheory.Extension.smulApp_orientedBoundary_vertex`: it is fixed by the rotations.
* `FusionFieldTheory.Extension.orientedBoundary_evalAt`: its value at the sliced point is the value
  of the theory at the point of positive sign.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HigherBord Canon.Bordism
open CobordismLow (stdRestrict objectIndex continuousPoint Opens.fieldBord Opens.fieldBordMap)
open CobordismGeneral.Slices

noncomputable section

namespace FusionFieldTheory.Extension

section Raise

variable {m : ℕ}

/-- Theories with values in the truncation of a target, as theories in one direction more with
values in the target: an index is read without its last direction, and the values are carried
along the degeneracy in that direction. -/
def raiseTheories (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (m + 1))
    (X : CobordismLow.Local.Diagram m) :
    coherentNat X (Functor.uncurry.obj (C ⋙ NUpleSimplicialSpace.truncation m 1)) ⟶
      coherentNat (forgetLast m ⋙ X) (Functor.uncurry.obj C) :=
  coherentNat.reindex (forgetLast m) _ (appendLast m ⋙ Functor.uncurry.obj C) ≫
    coherentNat.postcomp _ (Functor.whiskerRight (appendLastAdjunction m).counit
      (Functor.uncurry.obj C))

/-- Reading in one direction more commutes with restriction. -/
theorem precomp_raiseTheories (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (m + 1))
    {X Y : CobordismLow.Local.Diagram m} (α : X ⟶ Y) :
    coherentNat.precomp α _ ≫ raiseTheories C X =
      raiseTheories C Y ≫ coherentNat.precomp (Functor.whiskerLeft (forgetLast m) α) _ :=
  rfl

end Raise

section Invariant

variable {D : Type} [SmallCategory D] {G : SSet.{0}} [GrpObj G] {F F₁ T : D ⥤ SSet.{0}}
  [∀ d, ModObj G (F₁.obj d)] [∀ (d d' : D) (f : d ⟶ d'), IsModHom G (F₁.map f)]

/-- **Restrictions along an invariant map are fixed.** If a map of diagrams out of one with an
action does not see it, the restrictions of coherent transformations along it are fixed. -/
theorem smulApp_precomp_of_invariant (t : F₁ ⟶ F)
    (ht : ∀ (d : D) (c : SimplexCategoryᵒᵖ) (g : G.obj c) (x : (F₁.obj d).obj c),
      (t.app d).app c (smulApp G (F₁.obj d) g x) = (t.app d).app c x)
    {L : SimplexCategoryᵒᵖ} (g : G.obj L) (φ : (coherentNat F T).obj L) :
    letI := coherentNat.modObj G F₁ T
    smulApp G (coherentNat F₁ T) g ((coherentNat.precomp t T).app L φ) =
      (coherentNat.precomp t T).app L φ := by
  refine Subtype.ext (funext fun m ↦ funext fun σ ↦ ?_)
  ext c x
  exact congrArg (fun y ↦ (φ.1 m σ).app c (y, x.2)) (ht σ.left c _ x.1)

end Invariant

/-- The simplicial group of the rotations of space. -/
abbrev spaceRotations : SSet.{0} :=
  ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 3)

attribute [local instance] slicedModObj

/-- The rotations of space act on the bordisms with sliced values, read in three directions,
through the orthogonal group. -/
@[reducible]
def spatialSlicedModObj (d : CobordismLow.Local.Index 3) :
    ModObj spaceRotations ((forgetLast 2 ⋙ Opens.fieldBord (slicedType 2)).obj d) :=
  extSing.compHom (Matrix.rotationGroup.inclusion 3)
    ((Opens.fieldBord (slicedType 2)).obj ((forgetLast 2).obj d))

attribute [local instance] spatialSlicedModObj

/-- The maps of this diagram are equivariant. -/
theorem spatialSlicedIsModHom (d d' : CobordismLow.Local.Index 3) (f : d ⟶ d') :
    IsModHom spaceRotations ((forgetLast 2 ⋙ Opens.fieldBord (slicedType 2)).map f) :=
  (isModHom_iff_smulApp _ _ _ _).2 fun L g x ↦
    (isModHom_iff_smulApp _ _ _ _).1 (slicedIsModHom _ _ ((forgetLast 2).map f)) L
      ((extSing.map (Matrix.rotationGroup.inclusion 3 :
        C(Matrix.rotationGroup 3, Matrix.orthogonalGroup (Fin 3) ℝ))).app L g) x

attribute [local instance] spatialSlicedIsModHom

/-- **Classes of signs do not see values changed by rotations.** -/
theorem mapValue_changeSliced {a : SimplexCategory} {m : ℕ} {k : Fin 2 → ℕ}
    (g : C(Canon.TopologicalSimplex a.len, Matrix.orthogonalGroup (Fin 3) ℝ))
    (hg : ∀ t, (g t).1.det = 1)
    (σ : StructuredFamily (fieldStructure (slicedType 2)) m k a) :
    CobordismLow.Opens.mapValue signValue (changeSliced g σ) (fun _ ↦ isAdmissible_signValue _ _
        (((changeSliced g σ).str :
          TangentField _ (changeSliced g σ).family.total).isAdmissible _)) =
      CobordismLow.Opens.mapValue signValue σ (fun _ ↦ isAdmissible_signValue _ _
        ((σ.str : TangentField _ σ.family.total).isAdmissible _)) :=
  StructuredFamily.eq_of_value_eq rfl fun p _ _ ↦ signValue_rotate (g p.2) (hg p.2) _ _ rfl rfl

/-- **The signs of frames do not see the rotations of space.** -/
theorem signMap_smulApp (d : CobordismLow.Local.Index 3) (L : SimplexCategoryᵒᵖ)
    (g : spaceRotations.obj L) (σ : ((forgetLast 2 ⋙ Opens.fieldBord (slicedType 2)).obj d).obj L) :
    ((Functor.whiskerLeft (forgetLast 2) (signMap 1)).app d).app L
        (smulApp spaceRotations ((forgetLast 2 ⋙ Opens.fieldBord (slicedType 2)).obj d) g σ) =
      ((Functor.whiskerLeft (forgetLast 2) (signMap 1)).app d).app L σ :=
  mapValue_changeSliced (stdRestrict ((extSing.map (Matrix.rotationGroup.inclusion 3 :
    C(Matrix.rotationGroup 3, Matrix.orthogonalGroup (Fin 3) ℝ))).app L g))
    (fun t ↦ (stdRestrict (P := Matrix.rotationGroup 3) g t).2) σ

variable (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3)

/-- The rotations of space act on the theories of bordisms with sliced values. -/
@[reducible]
def spatialSlicedTheoryModObj :
    ModObj spaceRotations (coherentNat (forgetLast 2 ⋙ Opens.fieldBord (slicedType 2))
      (Functor.uncurry.obj C)) :=
  coherentNat.modObj spaceRotations _ _

/-- The boundary of an oriented theory of surfaces: read in three directions and restricted along
the signs of the frames. -/
def orientedBoundary :
    coherentNat (Opens.fieldBord (structureClassType 2 (Signs 2)))
        (Functor.uncurry.obj (C ⋙ NUpleSimplicialSpace.truncation 2 1)) ⟶
      coherentNat (forgetLast 2 ⋙ Opens.fieldBord (slicedType 2)) (Functor.uncurry.obj C) :=
  raiseTheories C (Opens.fieldBord (structureClassType 2 (Signs 2))) ≫
    coherentNat.precomp (Functor.whiskerLeft (forgetLast 2) (signMap 1)) _

/-- **The boundary of an oriented theory is fixed by the rotations of space.** -/
theorem smulApp_orientedBoundary {L : SimplexCategoryᵒᵖ} (g : spaceRotations.obj L)
    (W : (coherentNat (Opens.fieldBord (structureClassType 2 (Signs 2)))
      (Functor.uncurry.obj (C ⋙ NUpleSimplicialSpace.truncation 2 1))).obj L) :
    letI := spatialSlicedTheoryModObj C
    smulApp spaceRotations (coherentNat (forgetLast 2 ⋙ Opens.fieldBord (slicedType 2))
      (Functor.uncurry.obj C)) g ((orientedBoundary C).app L W) = (orientedBoundary C).app L W :=
  smulApp_precomp_of_invariant _ signMap_smulApp g
    ((raiseTheories C (Opens.fieldBord (structureClassType 2 (Signs 2)))).app L W)

/-- A vertex underlying the boundary of an oriented theory is strictly fixed. -/
theorem smulApp_orientedBoundary_vertex
    (W : (coherentNat (Opens.fieldBord (structureClassType 2 (Signs 2)))
      (Functor.uncurry.obj (C ⋙ NUpleSimplicialSpace.truncation 2 1))) _⦋0⦌)
    (c : SimplexCategoryᵒᵖ) (g : spaceRotations.obj c) :
    letI := spatialSlicedTheoryModObj C
    smulApp spaceRotations
        (coherentNat (forgetLast 2 ⋙ Opens.fieldBord (slicedType 2)) (Functor.uncurry.obj C)) g
        ((coherentNat (forgetLast 2 ⋙ Opens.fieldBord (slicedType 2)) (Functor.uncurry.obj C)).map
          (c.unop.const ⦋0⦌ 0).op ((orientedBoundary C).app (op ⦋0⦌) W)) =
      (coherentNat (forgetLast 2 ⋙ Opens.fieldBord (slicedType 2)) (Functor.uncurry.obj C)).map
        (c.unop.const ⦋0⦌ 0).op ((orientedBoundary C).app (op ⦋0⦌) W) := by
  rw [← NatTrans.naturality_apply]
  exact smulApp_orientedBoundary C g _

/-- The point with the class of the positive sign and the standard frame. -/
def signPoint :
    ((Opens.fieldBord (structureClassType 2 (Signs 2))).obj (objectIndex 2)) _⦋0⦌ :=
  CobordismLow.frameFamily (a := ⦋0⦌) (ContinuousMap.const _ (QuotientGroup.mk 1))
    (continuousPoint 2)

/-- The sliced point with the last basis vector as direction has the positive sign. -/
theorem signMap_slicedPoint :
    ((signMap 1).app (objectIndex 2)).app (op ⦋0⦌) (slicedPoint default) = signPoint := by
  refine StructuredFamily.eq_of_value_eq rfl fun p _ _ ↦ ?_
  refine (congrArg (CobordismLow.mapPoint frameSign frameSign_smul)
    (classOf_classToSliced (Quotient.mk _ (default, _)))).trans ?_
  exact congrArg (fun s ↦ Quotient.mk _ (s, _)) frameSign_default

/-- **The boundary at the sliced point**: it is the value of the oriented theory at the point of
positive sign, carried along the degeneracy in the last direction. -/
theorem orientedBoundary_evalAt :
    orientedBoundary C ≫
        coherentNat.evalAt (F := forgetLast 2 ⋙ Opens.fieldBord (slicedType 2))
          (G := Functor.uncurry.obj C) (objectIndex 3) (slicedPoint default) =
      coherentNat.evalAt (G := appendLast 2 ⋙ Functor.uncurry.obj C) (objectIndex 2) signPoint ≫
        (Functor.uncurry.obj C).map
          ((appendLastAdjunction 2).counit.app (objectIndex 3)) := by
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (coherentNat.precomp_evalAt _ _ _)).trans ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (coherentNat.postcomp_evalAt _ _ _)).trans ?_)
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  exact (coherentNat.reindex_evalAt _ _ _ _ _).trans (congrArg
    (coherentNat.evalAt (G := appendLast 2 ⋙ Functor.uncurry.obj C) (objectIndex 2))
    signMap_slicedPoint)

end FusionFieldTheory.Extension

/-
The coordinates of disjoint unions of empty surfaces.
-/
import Canon.DefectTQFT.RTDefect.Proofs.ClassSplit.EmptyParts
import Canon.DefectTQFT.RTDefect.Proofs.Value.Sum

/-!
# Coordinates of unions of empty surfaces

In a theory the space of a disjoint union of two surfaces without points is the line, compatibly
with the two identifications.  So the coordinate of a union of surfaces with circles and without
points is the product of the two coordinates.

## Main results

* `FieldTheoryResults.RTDefect.μ_emptyIso`: the theory.
* `FieldTheoryResults.RTDefect.IsWallValue.circleSpaceSum_emptyCoordinate`: surfaces with circles.
-/

open Set CategoryTheory MonoidalCategory BordismB DGGPR
open DefectTQFT DefectTQFT.RTDefect
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k}
  (Z : RTTheory k θ D)

/-- The identification of surfaces without points only depends on the surface. -/
theorem eqToHom_emptyIso {E E' : DecoratedSurface C} (e : E = E')
    (hE : IsEmpty E.surface.carrier) (hE' : IsEmpty E'.surface.carrier) :
    eqToHom (congrArg Z.obj e) ≫ (emptyIso Z E' hE').hom = (emptyIso Z E hE).hom := by
  subst e
  exact Category.id_comp _

/-- **The line of a union of surfaces without points** is the product of their lines. -/
theorem μ_emptyIso (E E' : DecoratedSurface C) (hE : IsEmpty E.surface.carrier)
    (hE' : IsEmpty E'.surface.carrier) (h : IsEmpty (E.sum E').surface.carrier) :
    (Z.μ E E').hom ≫ (emptyIso Z (E.sum E') h).hom =
      ((emptyIso Z E hE).hom ⊗ₘ (emptyIso Z E' hE').hom) ≫ (λ_ _).hom := by
  have h₀ : IsEmpty (DecoratedSurface.empty (C := C)).surface.carrier :=
    inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty 2).carrier)
  have h₁ : IsEmpty ((DecoratedSurface.empty (C := C)).sum
      DecoratedSurface.empty).surface.carrier :=
    inferInstanceAs (IsEmpty ((ClosedOrientedManifold.empty 2).carrier ⊕
      (ClosedOrientedManifold.empty 2).carrier))
  have hsum := DecoratedCobordism.isDisjointUnion_ofIsEmpty E DecoratedSurface.empty E'
    DecoratedSurface.empty 0 0
  rw [add_zero] at hsum
  have hl := Z.isGraphTQFT.1.left_unitality DecoratedSurface.empty
    (DecoratedCobordism.ofIsEmpty _ _ 0) (DecoratedCobordism.isMappingCylinder_ofIsEmpty _ _ _)
  simp only [emptyIso]
  rw [← map_ofIsEmpty_comp Z (E.sum E') ((DecoratedSurface.empty (C := C)).sum
      DecoratedSurface.empty) DecoratedSurface.empty, Category.assoc,
    ← reassoc_of% (Z.isGraphTQFT.1.μ_natural _ _ _ hsum), ← tensorHom_comp_tensorHom,
    Category.assoc]
  congr 1
  have e : (Z.μ _ _).hom ≫ Z.map (DecoratedCobordism.ofIsEmpty
      ((DecoratedSurface.empty (C := C)).sum DecoratedSurface.empty) DecoratedSurface.empty 0) =
      (Z.unit.inv ▷ Z.obj DecoratedSurface.empty) ≫
        (λ_ (Z.obj DecoratedSurface.empty)).hom := by
    rw [hl, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]
  rw [reassoc_of% e, ← leftUnitor_naturality, MonoidalCategory.tensorHom_def,
    Category.assoc]

variable [MonoidalPreadditive C] [MonoidalLinear k C] {val : WallValues Z} (h : IsWallValue Z val)
  (hne : HasStates θ)
include h

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The coordinate is read in every state. -/
theorem IsWallValue.emptyCoordinate_eq (X : CircleSurface θ)
    (hX : IsEmpty X.surface.surface.carrier) (a : CircleMarks X.pattern) :
    (h.emptyCoordinate Z hne X hX).hom =
      stateInclusion val hne a ≫ (emptyIso Z (a.model.marked true) hX).hom := by
  obtain ⟨M, hM, hn, e⟩ := h.val_of_isEmpty Z (idCylinder X.surface) (productPattern X.pattern)
    hX hX
    ⟨fun x => hX.false (cylinderDiffeomorph X.surface.surface x).2⟩ (hne X).some a
  simp only [stateInclusion, IsWallValue.emptyCoordinate, Category.assoc]
  rw [e, map_comp_emptyIso Z hX hX M hM hn]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- **The coordinate of a union** is the product of the coordinates. -/
theorem IsWallValue.circleSpaceSum_emptyCoordinate (X Y : CircleSurface θ)
    (hX : IsEmpty X.surface.surface.carrier) (hY : IsEmpty Y.surface.surface.carrier)
    (hXY : IsEmpty (X.sum Y).surface.surface.carrier) :
    (h.circleSpaceSum val hne X Y (h.stateProj_join X Y)).hom ≫
        (h.emptyCoordinate Z hne (X.sum Y) hXY).hom =
      ((h.emptyCoordinate Z hne X hX).hom ⊗ₘ (h.emptyCoordinate Z hne Y hY).hom) ≫
        (λ_ _).hom := by
  rw [h.emptyCoordinate_eq Z hne (X.sum Y) hXY (sumState (hne X).some (hne Y).some),
    h.emptyCoordinate_eq Z hne X hX (hne X).some, h.emptyCoordinate_eq Z hne Y hY (hne Y).some,
    h.circleSpaceSum_hom_stateInclusion_assoc, ← tensorHom_comp_tensorHom, Category.assoc]
  congr 1
  have he : IsEmpty (((hne X).some.model.marked true).sum
      ((hne Y).some.model.marked true)).surface.carrier := hXY
  simp only [stateJoin, Iso.trans_hom, eqToIso.hom, Category.assoc]
  erw [eqToHom_emptyIso Z (marked_circleModelSum _ _ true).symm he hXY]
  exact μ_emptyIso Z _ _ hX hY he

end FieldTheoryResults.RTDefect

end

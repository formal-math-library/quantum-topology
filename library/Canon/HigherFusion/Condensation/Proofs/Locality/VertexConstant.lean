import Canon.HigherFusion.Condensation.Proofs.Locality.VertexPowers
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Exponential
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Lifting
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Postcomp
import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.Injective

/-!
# Exponentials constant over the vertices

For a diagram `A` over the indices after the first, the exponential of `D` by the diagram constant
in the first index at `A` has a subdiagram of the maps that do not depend on `A` over each vertex.
The maps into it out of `X` are those out of the product with `A` that are constant over the
levels of `X` at the vertex.

## Main definitions

* `HigherFusion.Condensation.constFirstAdjunction`
* `HigherFusion.Condensation.vertexConstant A D`

## Main results

* `HigherFusion.Condensation.isInjectivelyFibrant_vertexConstant`
* `HigherFusion.Condensation.isPullback_vertexConstant`
-/

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial Opposite
open Limits Canon

attribute [local instance] CategoryTheory.Functor.functorCategoryMonoidalClosed

universe u

namespace HigherFusion.Condensation

variable {m : ℕ}

/-- Diagrams constant in the first index are left adjoint to the restriction to the vertex. -/
def constFirstAdjunction (m : ℕ) : constFirst.{u} m ⊣ vertexRestriction.{u} m where
  unit :=
    { app := fun _ => 𝟙 _
      naturality := fun _ _ f => (Category.comp_id f).trans (Category.id_comp f).symm }
  counit :=
    { app := constFirstCounit
      naturality := fun _ _ f => constFirstCounit_naturality f }
  left_triangle_components A := by
    ext p : 2
    refine (Category.id_comp _).trans ?_
    exact A.map_id p.2
  right_triangle_components X := by
    ext k : 2
    exact (Category.id_comp _).trans (constFirstCounit_atVertex X k)

/-- The maps that do not depend on a factor. -/
noncomputable abbrev constantMaps (W D : SplitIndex m ⥤ SSet.{u}) : D ⟶ diagramExp W D :=
  curry (snd W D)

/-- The part of the exponential of `D` by a diagram constant in the first index whose vertices
are constant maps. -/
noncomputable abbrev vertexConstant (A : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u})
    (D : SplitIndex m ⥤ SSet.{u}) : SplitIndex m ⥤ SSet.{u} :=
  pullback ((vertexPowerAdjunction m).unit.app (diagramExp ((constFirst m).obj A) D))
    ((vertexPower m).map ((vertexRestriction m).map (constantMaps ((constFirst m).obj A) D)))

/-- It is injectively fibrant. -/
theorem isInjectivelyFibrant_vertexConstant (A : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u})
    {D : SplitIndex m ⥤ SSet.{u}} (hD : IsInjectivelyFibrant D) :
    IsInjectivelyFibrant (vertexConstant A D) := by
  have hG : IsInjectivelyFibrant ((vertexPower m).obj ((vertexRestriction m).obj D)) := by
    refine IsInjectivelyFibrant.of_adjunction (vertexPowerAdjunction m) ?_
    exact IsInjectivelyFibrant.of_adjunction (constFirstAdjunction m) hD
  have sq := IsPullback.of_hasPullback
    ((vertexPowerAdjunction m).unit.app (diagramExp ((constFirst m).obj A) D))
    ((vertexPower m).map ((vertexRestriction m).map (constantMaps ((constFirst m).obj A) D)))
  exact (IsInjectiveFibration.of_isPullback sq
    (isInjectiveFibration_vertexPower_unit (isInjectivelyFibrant_diagramExp _ hD)))
      |>.isInjectivelyFibrant hG

/-- The mapping space into the powers over the vertices of the levels at the vertex is the one
out of the degenerate simplices. -/
noncomputable def vertexPowerIso (X D : SplitIndex m ⥤ SSet.{u}) :
    mapSpace X ((vertexPower m).obj ((vertexRestriction m).obj D)) ≅
      mapSpace ((constFirst m).obj ((vertexRestriction m).obj X)) D :=
  mapSpace.adjointIso (vertexPowerAdjunction m) X ((vertexRestriction m).obj D) ≪≫
    mapSpace.adjointIso (constFirstAdjunction m) ((vertexRestriction m).obj X) D

/-- The identification is natural in the target. -/
theorem vertexPowerIso_postcomp (X : SplitIndex m ⥤ SSet.{u}) {D D' : SplitIndex m ⥤ SSet.{u}}
    (g : D ⟶ D') :
    mapSpace.postcomp X ((vertexPower m).map ((vertexRestriction m).map g)) ≫
        (vertexPowerIso X D').hom =
      (vertexPowerIso X D).hom ≫ mapSpace.postcomp _ g := by
  have h := mapSpace.postcomp_adjointIso (constFirstAdjunction m)
    ((vertexRestriction m).obj X) g
  rw [vertexPowerIso, vertexPowerIso, Iso.trans_hom, Iso.trans_hom, ← Category.assoc,
    mapSpace.postcomp_adjointIso, Category.assoc]
  exact (congrArg (_ ≫ ·) h).trans (Category.assoc _ _ _).symm

/-- The transpose of a map followed by the vertices is its restriction to the degenerate
simplices. -/
theorem vertexPower_symm_comp_unit (Y D : SplitIndex m ⥤ SSet.{u}) (φ : Y ⟶ D) :
    ((constFirstAdjunction m).homEquiv _ D).symm (((vertexPowerAdjunction m).homEquiv Y _).symm
        (φ ≫ (vertexPowerAdjunction m).unit.app D)) =
      constFirstCounit Y ≫ φ := by
  have h : φ ≫ (vertexPowerAdjunction m).unit.app D =
      (vertexPowerAdjunction m).homEquiv Y _ ((vertexRestriction m).map φ) := by
    rw [Adjunction.homEquiv_unit]
    exact (vertexPowerAdjunction m).unit.naturality φ
  rw [h, Equiv.symm_apply_apply, Adjunction.homEquiv_symm_apply]
  exact constFirstCounit_naturality φ

/-- Composition with the vertices is restriction to the degenerate simplices. -/
theorem postcomp_unit_vertexPowerIso (X D : SplitIndex m ⥤ SSet.{u}) :
    mapSpace.postcomp X ((vertexPowerAdjunction m).unit.app D) ≫ (vertexPowerIso X D).hom =
      mapSpace.precomp (constFirstCounit X) D := by
  refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun φ => ?_
  exact vertexPower_symm_comp_unit (X ⋙ tensorRight (SSet.stdSimplex.{u}.obj l.unop)) D φ

/-- A map followed by the constant maps is, transposed, the map after the projection. -/
theorem diagramExpEquiv_comp_constantMaps (W X D : SplitIndex m ⥤ SSet.{u}) {K : SSet.{u}}
    (φ : X ⋙ tensorRight K ⟶ D) :
    mapSpace.diagramExpEquiv W X D K (φ ≫ constantMaps W D) =
      Functor.whiskerRight (snd W X) (tensorRight K) ≫ φ := by
  change (mapSpace.tensorAssocIso W X K).hom ≫ uncurry (φ ≫ curry (snd W D)) = _
  rw [uncurry_natural_left, uncurry_curry]
  refine NatTrans.ext (funext fun p => SSet.hom_ext fun q => ConcreteCategory.hom_ext _ _
    fun x => ?_)
  rfl

/-- Composition with the constant maps is restriction along the projection. -/
theorem postcomp_constantMaps (W X D : SplitIndex m ⥤ SSet.{u}) :
    mapSpace.postcomp X (constantMaps W D) ≫ (mapSpace.diagramExpIso W X D).hom =
      mapSpace.precomp (snd W X) D := by
  refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun φ => ?_
  exact diagramExpEquiv_comp_constantMaps W X D φ

/-- **Maps into the exponential constant over the vertices.** They are the maps out of the
product that over the levels of the source at the vertex are pulled back along the projection. -/
theorem isPullback_vertexConstant (A : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u})
    (X D : SplitIndex m ⥤ SSet.{u}) :
    IsPullback
      (mapSpace.postcomp X (pullback.fst _ _ : vertexConstant A D ⟶ _) ≫
        (mapSpace.diagramExpIso ((constFirst m).obj A) X D).hom)
      (mapSpace.postcomp X (pullback.snd _ _ : vertexConstant A D ⟶ _) ≫
        (vertexPowerIso X D).hom)
      (mapSpace.precomp ((constFirst m).obj A ◁ constFirstCounit X) D)
      (mapSpace.precomp (snd ((constFirst m).obj A) ((constFirst m).obj
        ((vertexRestriction m).obj X))) D) := by
  let W := (constFirst m).obj A
  let X₀ := (constFirst m).obj ((vertexRestriction m).obj X)
  refine (mapSpace.isPullback_postcomp (IsPullback.of_hasPullback
    ((vertexPowerAdjunction m).unit.app (diagramExp W D))
    ((vertexPower m).map ((vertexRestriction m).map (constantMaps W D)))) X).of_iso
    (Iso.refl _) (mapSpace.diagramExpIso W X D) (vertexPowerIso X D)
    (vertexPowerIso X (diagramExp W D) ≪≫ mapSpace.diagramExpIso W X₀ D) ?_ ?_ ?_ ?_
  · rw [Iso.refl_hom, Category.id_comp]
  · rw [Iso.refl_hom, Category.id_comp]
  · rw [Iso.trans_hom, ← Category.assoc, postcomp_unit_vertexPowerIso]
    exact mapSpace.diagramExpIso_precomp _ _ _
  · rw [Iso.trans_hom, ← Category.assoc, vertexPowerIso_postcomp, Category.assoc,
      postcomp_constantMaps]

end HigherFusion.Condensation

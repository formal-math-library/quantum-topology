import Mathlib.CategoryTheory.Localization.Triangulated
import Mathlib.CategoryTheory.Preadditive.Transfer
import Mathlib.CategoryTheory.Shift.Adjunction
import Mathlib.CategoryTheory.Triangulated.Adjunction

/-!
# Transporting a triangulated structure along an equivalence

The target of an equivalence from a pretriangulated category is pretriangulated, with the shift
and the distinguished triangles of the source, and the equivalence and its inverse are
triangulated.

## Main results

* `CategoryTheory.Equivalence.exists_pretriangulated`: the transported structure.
-/

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

open Category Limits Pretriangulated
open scoped ZeroObject

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  [HasShift C ℤ] [Preadditive C] [HasZeroObject C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- The distinguished triangles of the target of a triangulated equivalence: the essential image
of those of the source. -/
@[instance_reducible]
def Functor.pretriangulatedOfEquivalence [HasShift D ℤ] [Preadditive D] [HasZeroObject D]
    [∀ n : ℤ, (shiftFunctor D n).Additive] (F : C ⥤ D) [F.CommShift ℤ] [F.IsEquivalence]
    [F.Additive] : Pretriangulated D where
  distinguishedTriangles := F.essImageDistTriang
  isomorphic_distinguished _ hT₁ _ e := F.essImageDistTriang_mem_of_iso e hT₁
  contractible_distinguished := F.contractible_mem_essImageDistTriang
  distinguished_cocone_triangle {X Y} f := by
    obtain ⟨Z, g, h, H⟩ := Pretriangulated.distinguished_cocone_triangle
      (F.preimage ((F.objObjPreimageIso X).hom ≫ f ≫ (F.objObjPreimageIso Y).inv))
    refine ⟨F.obj Z, (F.objObjPreimageIso Y).inv ≫ F.map g,
      F.map h ≫ (F.commShiftIso (1 : ℤ)).hom.app _ ≫ (F.objObjPreimageIso X).hom⟦(1 : ℤ)⟧' , _,
      ?_, H⟩
    refine Triangle.isoMk _ _ (F.objObjPreimageIso X).symm (F.objObjPreimageIso Y).symm
      (Iso.refl _) ?_ ?_ ?_
    · change f ≫ (F.objObjPreimageIso Y).inv =
        (F.objObjPreimageIso X).inv ≫ F.map (F.preimage _)
      rw [Functor.map_preimage, Iso.inv_hom_id_assoc]
    · change ((F.objObjPreimageIso Y).inv ≫ F.map g) ≫ 𝟙 (F.obj Z) = _ ≫ F.map g
      exact Category.comp_id _
    · change (F.map h ≫ (F.commShiftIso (1 : ℤ)).hom.app (F.objPreimage X) ≫
          (F.objObjPreimageIso X).hom⟦(1 : ℤ)⟧' ) ≫ (F.objObjPreimageIso X).inv⟦(1 : ℤ)⟧' =
        𝟙 (F.obj Z) ≫ F.map h ≫ (F.commShiftIso (1 : ℤ)).hom.app (F.objPreimage X)
      simp only [Category.assoc, ← Functor.map_comp, Iso.hom_inv_id, Functor.map_id,
        Category.id_comp]
      exact congrArg _ (Category.comp_id _)
  rotate_distinguished_triangle := F.rotate_essImageDistTriang
  complete_distinguished_triangle_morphism :=
    F.complete_distinguished_essImageDistTriang_morphism fun T₁ T₂ hT₁ hT₂ a b fac => by
      obtain ⟨a, rfl⟩ := F.map_surjective a
      obtain ⟨b, rfl⟩ := F.map_surjective b
      exact ⟨F.mapTriangle.map (completeDistinguishedTriangleMorphism T₁ T₂ hT₁ hT₂ a b
        (F.map_injective (by simpa using fac))), rfl, rfl⟩

/-- The target of an equivalence from a pretriangulated category has a pretriangulated structure
for which the equivalence and its inverse are triangulated; it is triangulated with the source. -/
theorem Equivalence.exists_pretriangulated (E : C ≌ D) :
    ∃ (_ : Preadditive D) (_ : HasShift D ℤ) (_ : HasZeroObject D)
      (_ : ∀ n : ℤ, (shiftFunctor D n).Additive) (_ : Pretriangulated D)
      (_ : E.functor.CommShift ℤ) (_ : E.inverse.CommShift ℤ),
      E.functor.IsTriangulated ∧ E.inverse.IsTriangulated ∧
        (CategoryTheory.IsTriangulated C → CategoryTheory.IsTriangulated D) := by
  let : Preadditive D := Preadditive.ofFullyFaithful E.fullyFaithfulInverse
  have : E.inverse.Additive := E.fullyFaithfulInverse.additive_ofFullyFaithful
  let s : ℤ → D ⥤ D := fun n => E.inverse ⋙ shiftFunctor C n ⋙ E.functor
  let i : ∀ n, s n ⋙ E.inverse ≅ E.inverse ⋙ shiftFunctor C n := fun n =>
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ E.unitIso.symm ≪≫ Functor.rightUnitor _)
  let : HasShift D ℤ := E.fullyFaithfulInverse.hasShift s i
  let : E.inverse.CommShift ℤ :=
    Functor.CommShift.ofHasShiftOfFullyFaithful E.fullyFaithfulInverse s i
  let : E.functor.CommShift ℤ := E.commShiftFunctor ℤ
  have := E.commShift_of_inverse ℤ
  have : E.functor.Additive := E.toAdjunction.left_adjoint_additive
  have : HasZeroObject D := (E.functor.map_isZero (isZero_zero C)).hasZeroObject
  have : ∀ n : ℤ, (shiftFunctor D n).Additive := fun n => by
    have : (shiftFunctor D n ⋙ E.inverse).Additive :=
      Functor.additive_of_iso (E.inverse.commShiftIso n).symm
    exact Functor.additive_of_comp_faithful _ E.inverse
  let : Pretriangulated D := E.functor.pretriangulatedOfEquivalence
  have : E.functor.IsTriangulated := ⟨fun T hT => ⟨T, Iso.refl _, hT⟩⟩
  refine ⟨_, _, inferInstance, inferInstance, _, inferInstance, inferInstance, inferInstance,
    E.toAdjunction.isTriangulated_rightAdjoint, fun _ => ?_⟩
  have := E.toAdjunction.isTriangulated_rightAdjoint
  exact CategoryTheory.IsTriangulated.of_fully_faithful_triangulated_functor E.inverse

end CategoryTheory

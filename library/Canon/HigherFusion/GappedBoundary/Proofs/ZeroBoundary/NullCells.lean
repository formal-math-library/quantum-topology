/-
2-morphisms absorbed by an endomorphism of the unit.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.Duality.PathScalars
import Canon.HigherFusion.GappedBoundary.Proofs.ScalarAction.Horizontal
import Canon.HigherFusion.GappedBoundary.Proofs.ScalarAction.PresentationMultiples
import Canon.HigherFusion.GappedBoundary.Proofs.ScalarAction.UnitArrowModel

/-!
# Null 2-morphisms

For an endomorphism `φ` of the unit, in use the scalar `0`, a 2-morphism is null when `φ` times
its identity is its identity.  A 2-morphism with only the identity as endomorphism is null,
composites with a null one along a 1-morphism or along an object are null, and in the fully
dualizable part a null 2-morphism out of the identity of a unit is zero.

## Main definitions

* `HigherFusion.IsNullCell φ c`: null 2-morphisms.

## Main results

* `HigherFusion.IsNullCell.of_source`, `HigherFusion.IsNullCell.of_isEquivalentObj`: null
  1-morphisms.
* `HigherFusion.IsNullCell.horizontal`, `HigherFusion.IsNullCell.compComposite_first`: composites.
* `HigherFusion.IsNullCell.isZero`: null cells at a unit of the part are zero objects.
-/

open CategoryTheory CategoryTheory.Limits Simplicial Opposite HigherCat
open HigherCat.NUpleSimplicialSpace TensorCat
open FusionFieldTheory (Core.compositionFunctor)

noncomputable section

namespace HigherFusion

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {x y : (C.obj (1 : ℕ)).Obj}
  {f f' f'' : ((C.obj (1 : ℕ)).homSpace x y).Obj}
  {a : hoCat (closedTwo (C.map (SegalGamma.unitHom (1 : ℕ))))}

/-- The 2-morphism `c` is absorbed by the endomorphism `φ` of the unit. -/
def IsNullCell (φ : a ⟶ a) (c : hoCat (((C.obj (1 : ℕ)).homSpace x y).homSpace f f')) : Prop :=
  IsUnitMultiple φ (𝟙 c) (𝟙 c)

namespace IsNullCell

variable {φ : a ⟶ a} (hC : IsSymmetricMonoidalComplete C)

/-- A map carries null cells to null cells. -/
theorem map {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (Z : C ⟶ D) {x' y' : (D.obj (1 : ℕ)).Obj}
    (hx : objMap (Z.app (1 : ℕ)) x = x') (hy : objMap (Z.app (1 : ℕ)) y = y')
    {k k' : ((D.obj (1 : ℕ)).homSpace x' y').Obj}
    (hk : objMap (homSpaceMapOfEq (Z.app (1 : ℕ)) hx hy) f = k)
    (hk' : objMap (homSpaceMapOfEq (Z.app (1 : ℕ)) hx hy) f' = k')
    {c : hoCat (((C.obj (1 : ℕ)).homSpace x y).homSpace f f')} (H : IsNullCell φ c) :
    IsNullCell ((hoCat.map (closedTwoMap (Z.app (0 : ℕ)) (Z.app (1 : ℕ)) (Z.naturality _))).map φ)
      ((hoCat.map (HigherFusion.twoHomMap (Z.app (1 : ℕ)) hx hy hk hk')).obj c) := by
  have h := IsUnitMultiple.twoHomMap Z hx hy hk hk' H
  rwa [CategoryTheory.Functor.map_id] at h

include hC

/-- A cell with only the identity as endomorphism is null. -/
theorem of_subsingleton {o : hoCat (closedTwoZero (C.obj (0 : ℕ)))}
    (i : (hoCat.map (closedTwoUnit (C.map (SegalGamma.unitHom (1 : ℕ))))).obj o ≅ a)
    (c : hoCat (((C.obj (1 : ℕ)).homSpace x y).homSpace f f')) [Subsingleton (End c)] :
    IsNullCell φ c := by
  obtain ⟨θ, hθ⟩ := exists_isUnitMultiple hC φ (𝟙 c)
    ((hoCat.map (closedTwoUnit (C.map (SegalGamma.unitHom (1 : ℕ))))).mapIso
      (nonempty_iso_closedTwoZero (hC.2 (0 : ℕ)).1 hC.1.isWeakEquivalence_toUnit_obj_zero _
        o).some ≪≫ i)
  obtain rfl : θ = 𝟙 c := Subsingleton.elim (α := End c) _ _
  exact hθ

/-- Being null passes along isomorphisms. -/
theorem of_iso {c d : hoCat (((C.obj (1 : ℕ)).homSpace x y).homSpace f f')}
    (H : IsNullCell φ c) (e : c ≅ d) : IsNullCell φ d := by
  show IsUnitMultiple φ (𝟙 d) (𝟙 d)
  simpa using IsUnitMultiple.comp hC H e.inv e.hom

/-- A composite along a 1-morphism with null first cell is null. -/
theorem compComposite_first (W : hoCat (((C.obj (1 : ℕ)).homSpace x y).compSpace f f' f''))
    (H : IsNullCell φ
      ((hoCat.map (((C.obj (1 : ℕ)).homSpace x y).compFirst f f' f'')).obj W)) :
    IsNullCell φ
      ((hoCat.map (((C.obj (1 : ℕ)).homSpace x y).compComposite f f' f'')).obj W) := by
  have h := (isUnitMultiple_compComposite hC (𝟙 W) (𝟙 W) φ).1 rfl
    (by rw [CategoryTheory.Functor.map_id]; exact H)
  rw [CategoryTheory.Functor.map_id] at h
  exact h

/-- A composite along a 1-morphism with null second cell is null. -/
theorem compComposite_second (W : hoCat (((C.obj (1 : ℕ)).homSpace x y).compSpace f f' f''))
    (H : IsNullCell φ
      ((hoCat.map (((C.obj (1 : ℕ)).homSpace x y).compSecond f f' f'')).obj W)) :
    IsNullCell φ
      ((hoCat.map (((C.obj (1 : ℕ)).homSpace x y).compComposite f f' f'')).obj W) := by
  have h := (isUnitMultiple_compComposite hC (𝟙 W) (𝟙 W) φ).2 rfl
    (by rw [CategoryTheory.Functor.map_id]; exact H)
  rw [CategoryTheory.Functor.map_id] at h
  exact h

/-- All cells out of a null 1-morphism are null. -/
theorem of_source (H : IsNullCell φ (hoCat.mk (((C.obj (1 : ℕ)).homSpace x y).idHom f)))
    (c : hoCat (((C.obj (1 : ℕ)).homSpace x y).homSpace f f')) : IsNullCell φ c := by
  have hX := isCompleteNFoldSegal_homSpace (hC.2 (1 : ℕ)) x y
  have : IsIso (hoCat.homMk (((C.obj (1 : ℕ)).homSpace x y).idHom f)) := by
    rw [hoCat.homMk_idHom]
    infer_instance
  have := isEquivalence_compositionFunctor_left hX (c := f')
    (((C.obj (1 : ℕ)).homSpace x y).idHom f)
  let T := Prod.sectR (hoCat.mk (((C.obj (1 : ℕ)).homSpace x y).idHom f))
    (hoCat (((C.obj (1 : ℕ)).homSpace x y).homSpace f f')) ⋙ Core.compositionFunctor f f f' hX
  have h := IsUnitMultiple.compositionFunctor hC H (𝟙 (T.objPreimage c))
  refine of_iso hC (c := T.obj (T.objPreimage c)) ?_ (T.objObjPreimageIso c)
  show IsUnitMultiple φ (𝟙 _) (𝟙 _)
  rw [← T.map_id]
  exact h

/-- All cells into a null 1-morphism are null. -/
theorem of_target (H : IsNullCell φ (hoCat.mk (((C.obj (1 : ℕ)).homSpace x y).idHom f')))
    (c : hoCat (((C.obj (1 : ℕ)).homSpace x y).homSpace f f')) : IsNullCell φ c := by
  have hX := isCompleteNFoldSegal_homSpace (hC.2 (1 : ℕ)) x y
  have : IsIso (hoCat.homMk (((C.obj (1 : ℕ)).homSpace x y).idHom f')) := by
    rw [hoCat.homMk_idHom]
    infer_instance
  have := isEquivalence_compositionFunctor_right hX (a := f)
    (((C.obj (1 : ℕ)).homSpace x y).idHom f')
  let T := Prod.sectL (hoCat (((C.obj (1 : ℕ)).homSpace x y).homSpace f f'))
    (hoCat.mk (((C.obj (1 : ℕ)).homSpace x y).idHom f')) ⋙ Core.compositionFunctor f f' f' hX
  have h := IsUnitMultiple.compositionFunctor_left hC H (𝟙 (T.objPreimage c))
  refine of_iso hC (c := T.obj (T.objPreimage c)) ?_ (T.objObjPreimageIso c)
  show IsUnitMultiple φ (𝟙 _) (𝟙 _)
  rw [← T.map_id]
  exact h

/-- A 1-morphism equivalent to a null one is null. -/
theorem of_isEquivalentObj (H : IsNullCell φ (hoCat.mk (((C.obj (1 : ℕ)).homSpace x y).idHom f)))
    (h : IsEquivalentObj ((C.obj (1 : ℕ)).homSpace x y) f' f) :
    IsNullCell φ (hoCat.mk (((C.obj (1 : ℕ)).homSpace x y).idHom f')) := by
  obtain ⟨T, hT, hm⟩ := exists_multiples_equivalence_source hC (f'' := f') h
  let c := T.objPreimage (hoCat.mk (((C.obj (1 : ℕ)).homSpace x y).idHom f'))
  refine of_iso hC (c := T.obj c) ?_ (T.objObjPreimageIso _)
  have := hm φ _ _ (of_source hC H c)
  rwa [CategoryTheory.Functor.map_id] at this

/-- A composite along an object with null first factor is null. -/
theorem horizontal {x y z : (C.obj (1 : ℕ)).Obj} {f : ((C.obj (1 : ℕ)).homSpace x y).Obj}
    {k : ((C.obj (1 : ℕ)).homSpace x z).Obj} (W : ((C.obj (1 : ℕ)).compSpace x y z).Obj)
    (hf : objMap ((C.obj (1 : ℕ)).compFirst x y z) W = f)
    (hk : objMap ((C.obj (1 : ℕ)).compComposite x y z) W = k)
    (H : IsNullCell φ (hoCat.mk (((C.obj (1 : ℕ)).homSpace x y).idHom f))) :
    IsNullCell φ (hoCat.mk (((C.obj (1 : ℕ)).homSpace x z).idHom k)) := by
  let P := hoCat.mk (((C.obj (1 : ℕ)).compSpace x y z).idHom W)
  have h := (isUnitMultiple_horizontal hC hf hf (g := objMap ((C.obj (1 : ℕ)).compSecond x y z) W)
    rfl rfl hk hk (𝟙 P) (𝟙 P) φ).1 rfl
  simp only [CategoryTheory.Functor.map_id] at h
  have e₁ : (hoCat.map (homSpaceMapOfEq ((C.obj (1 : ℕ)).compFirst x y z) hf hf)).obj P =
      hoCat.mk (((C.obj (1 : ℕ)).homSpace x y).idHom f) :=
    congrArg hoCat.mk (objMap_homSpaceMapOfEq_idHom _ hf)
  have e₂ : (hoCat.map (homSpaceMapOfEq ((C.obj (1 : ℕ)).compComposite x y z) hk hk)).obj P =
      hoCat.mk (((C.obj (1 : ℕ)).homSpace x z).idHom k) :=
    congrArg hoCat.mk (objMap_homSpaceMapOfEq_idHom _ hk)
  exact e₂ ▸ h (e₁.symm ▸ H)

omit hC

variable (E : FusEmbedding C)

/-- A null cell of the fully dualizable part out of the identity of a unit is a zero object among
the 2-morphisms with its ends. -/
theorem isZero {u : (E.part.obj (1 : ℕ)).Obj} (hu : IsUnitObj E.part u)
    {w : ((E.part.obj (1 : ℕ)).homSpace u u).Obj}
    {o : hoCat (closedTwo (E.part.map (SegalGamma.unitHom (1 : ℕ))))} {ψ : o ⟶ o}
    (hψ : E.IsUnitScalar 0 ψ)
    {c : hoCat (((E.part.obj (1 : ℕ)).homSpace u u).homSpace ((E.part.obj (1 : ℕ)).idHom u) w)}
    (H : IsNullCell ψ c) : IsZero c := by
  obtain ⟨M, -, G, _, hG⟩ := E.exists_linearComparison_unitArrow hu w
  have h0 := hG 0 (𝟙 c) (𝟙 c) ⟨o, ψ, hψ, H⟩
  rw [zero_smul] at h0
  exact IsZero.of_full_of_faithful_of_isZero G c
    ((IsZero.iff_id_eq_zero _).2 (by rw [← CategoryTheory.Functor.map_id, h0]))

end IsNullCell

end HigherFusion

end

import Canon.CategoryTheory.Presentable.DGCategory.IndCompletion.QuasiPerfect
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero

universe t' w v u

namespace CategoryTheory.Triangulated.TStructure.QuasiPerfectSanity

open CategoryTheory Limits Opposite Pretriangulated ZeroObject

section Helpers

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- The single complex in degree `0` lies in the heart of the canonical t-structure. -/
theorem heart_singleFunctor_obj (Y : C) :
    (DerivedCategory.TStructure.t : TStructure (DerivedCategory C)).heart
      ((DerivedCategory.singleFunctor C 0).obj Y) :=
  ⟨TStructure.IsLE.le, TStructure.IsGE.ge⟩

/-- The functor `C ⥤ heart` sending `Y` to its single complex in degree `0`. -/
noncomputable def toHeart :
    C ⥤ (DerivedCategory.TStructure.t : TStructure (DerivedCategory C)).heart.FullSubcategory :=
  ObjectProperty.lift _ (DerivedCategory.singleFunctor C 0) heart_singleFunctor_obj

/-- Every object of the heart is a single complex in degree `0`. -/
theorem toHeart_essSurj : (toHeart (C := C)).EssSurj where
  mem_essImage X := by
    have : DerivedCategory.IsLE X.obj 0 := ⟨X.property.1⟩
    have : DerivedCategory.IsGE X.obj 0 := ⟨X.property.2⟩
    obtain ⟨Y, ⟨e⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE X.obj 0
    exact ⟨Y, ⟨ObjectProperty.isoMk _ e.symm⟩⟩

/-- `C ⥤ heart` is an equivalence. -/
theorem toHeart_isEquivalence : (toHeart (C := C)).IsEquivalence :=
  have := toHeart_essSurj (C := C)
  have : (toHeart (C := C)).Full :=
    inferInstanceAs (ObjectProperty.lift _ (DerivedCategory.singleFunctor C 0) _).Full
  have : (toHeart (C := C)).Faithful :=
    inferInstanceAs (ObjectProperty.lift _ (DerivedCategory.singleFunctor C 0) _).Faithful
  { }

end Helpers

/-- Characterisation: at the canonical t-structure of the derived category `D(C)` of an abelian
category, the wide predicate is the narrow `DerivedCategory.IsQuasiPerfect`: the heart is `C`
through the single complexes in degree `0`, so direct sums in the heart are direct sums in `C`.
Catalogue: rt-def-quasi-perfect-object-d. -/
theorem isQuasiPerfect_t_iff {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
    (X : DerivedCategory C) :
    (DerivedCategory.TStructure.t : TStructure (DerivedCategory C)).IsQuasiPerfect.{t'} X ↔
      DerivedCategory.IsQuasiPerfect.{w, v, u, t'} X := by
  have := toHeart_isEquivalence (C := C)
  refine and_congr Iff.rfl (forall_congr' fun i => forall_congr' fun J => ?_)
  let G := shiftFunctor (DerivedCategory C) i ⋙ preadditiveCoyoneda.obj (op X)
  let e : DerivedCategory.singleFunctor C 0 ⋙ G ≅ toHeart ⋙ (ObjectProperty.ι _ ⋙ G) :=
    Iso.refl _
  constructor
  · intro h
    exact preservesColimitsOfShape_of_natIso e.symm
  · intro h
    have : PreservesColimitsOfShape (Discrete J) (toHeart ⋙ (ObjectProperty.ι _ ⋙ G)) :=
      preservesColimitsOfShape_of_natIso e
    have : PreservesColimitsOfShape (Discrete J) (toHeart (C := C)).asEquivalence.inverse :=
      inferInstance
    have : PreservesColimitsOfShape (Discrete J)
        ((toHeart (C := C)).asEquivalence.inverse ⋙ toHeart ⋙ (ObjectProperty.ι _ ⋙ G)) :=
      comp_preservesColimitsOfShape _ _
    exact preservesColimitsOfShape_of_natIso
      (F := (toHeart (C := C)).asEquivalence.inverse ⋙ toHeart ⋙ (ObjectProperty.ι _ ⋙ G))
      ((Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (toHeart (C := C)).asEquivalence.counitIso _ ≪≫
        Functor.leftUnitor _ : _ ≅ ObjectProperty.ι _ ⋙ G)

/-- Non-instance: for a t-structure whose every `t.le n` holds only of zero objects, no non-zero
object is quasi-perfect: it is not bounded above, although its direct-sum clause holds (the heart
is zero). Fails if the bounded-above clause is dropped.
Catalogue: rt-def-quasi-perfect-object-d. -/
theorem not_isQuasiPerfect_of_le_isZero {D : Type (u + 1)} [Category.{u + 1} D] [Preadditive D]
    [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    (t : TStructure D) (ht : ∀ (n : ℤ) (Y : D), t.le n Y → IsZero Y) (X : D) (hX : ¬ IsZero X) :
    ¬ t.IsQuasiPerfect.{t'} X := by
  rintro ⟨⟨n, hn⟩, -⟩
  exact hX (ht n X hn.le)

/-- Instance: for a t-structure under which every object is bounded above and only zero objects
lie in any `t.ge n`, every object, non-zero ones included, is quasi-perfect: it is bounded
above, and the heart is zero, so `Hom(X, -[i])` is zero on it and commutes with direct sums.
-/
theorem isQuasiPerfect_of_ge_isZero {D : Type u} [Category.{v} D] [Preadditive D]
    [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    (t : TStructure D) (hle : ∀ (n : ℤ) (Y : D), t.le n Y)
    (hge : ∀ (n : ℤ) (Y : D), t.ge n Y → IsZero Y) (X : D) :
    t.IsQuasiPerfect.{t'} X := by
  refine ⟨⟨0, ⟨hle 0 X⟩⟩, fun i J => ?_⟩
  refine Functor.preservesColimitsOfShape_of_isZero _ ?_ _
  rw [Functor.isZero_iff]
  intro Y
  have hY : IsZero ((shiftFunctor D i).obj Y.obj) :=
    Functor.map_isZero _ (hge 0 Y.obj Y.property.2)
  have : Subsingleton (X ⟶ (shiftFunctor D i).obj Y.obj) :=
    ⟨fun f g => hY.eq_of_tgt f g⟩
  exact @AddCommGrpCat.isZero_of_subsingleton _ this

end CategoryTheory.Triangulated.TStructure.QuasiPerfectSanity

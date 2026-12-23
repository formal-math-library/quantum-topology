import Canon.AlgebraicGeometry.Perverse.SixFunctor.SchemeCategory
import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic

/-!
# The category with the point as its only scheme

The point over an algebraically closed field and its identity form a category of schemes with
products.
-/

open CategoryTheory Limits AlgebraicGeometry

namespace ComplementaryLemmas.Perverse

/-- The category with one object, the point. -/
inductive PointCategory : Type
  /-- The point. -/
  | point

namespace PointCategory

instance : Category PointCategory where
  Hom _ _ := Unit
  id _ := ()
  comp _ _ := ()

instance : CartesianMonoidalCategory PointCategory :=
  .ofChosenFiniteProducts
    ⟨asEmptyCone point, { lift _ := (), fac _ := by rintro ⟨⟨⟩⟩, uniq _ _ _ := rfl }⟩
    fun X Y => ⟨BinaryFan.mk (P := point) (X := X) (Y := Y) () (),
      { lift _ := (), fac _ _ := rfl, uniq _ _ _ := rfl }⟩

instance : BraidedCategory PointCategory := .ofCartesianMonoidalCategory

end PointCategory

/-- The point as the only scheme over an algebraically closed field. -/
noncomputable def pointScheme (k : Type) [Field k] [IsAlgClosed k] :
    SchemeCategory PointCategory where
  k := k
  scheme := (Functor.const _).obj (Over.mk (𝟙 _))
  full := ⟨fun f => ⟨(), by ext1; simpa using (Over.w f).symm⟩⟩
  faithful := ⟨fun _ => rfl⟩
  locallyOfFiniteType _ := inferInstanceAs (LocallyOfFiniteType (𝟙 (Spec (.of k))))
  quasiCompact _ := inferInstanceAs (QuasiCompact (𝟙 (Spec (.of k))))
  point := .point
  isIso_point := inferInstanceAs (IsIso (𝟙 (Spec (.of k))))

end ComplementaryLemmas.Perverse

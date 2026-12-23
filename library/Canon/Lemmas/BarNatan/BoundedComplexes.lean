/-
Formal complexes and the bounded homotopy category.
-/
import Canon.Algebra.Homology.BoundedHomotopyCategory
import Canon.BarNatan.FormalComplex
import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Finite.Lattice

/-!
# Formal complexes and the bounded homotopy category

A complex has finite length exactly when only finitely many of its objects are nonzero, and the
category `BarNatan.KomH` of such complexes modulo homotopy is the homotopy category of bounded
complexes.

* `BarNatan.finiteLength_iff_isBounded`: complexes of finite length.
* `BarNatan.komHFunctor`, `BarNatan.isEquivalence_komHFunctor`: the equivalence of categories.
-/

open CategoryTheory

namespace BarNatan

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- A complex has finite length exactly when only finitely many of its objects are nonzero. -/
theorem finiteLength_iff_isBounded {K : CochainComplex C ℤ} : finiteLength C K ↔ K.IsBounded := by
  refine ⟨fun ⟨a, b, h⟩ => (Set.finite_Icc a b).subset fun i hi => ?_, fun h => ?_⟩
  · by_contra hab
    exact hi (h i (by simpa [or_iff_not_imp_left] using hab))
  · obtain ⟨⟨b, hb⟩, a, ha⟩ := h.bddAbove, h.bddBelow
    exact ⟨a, b, fun i hi => by_contra fun h0 => hi.elim (ha h0).not_gt (hb h0).not_gt⟩

variable (C) in
/-- The functor from formal complexes modulo homotopy to the bounded homotopy category that keeps
the complexes. -/
def komHFunctor : KomH C ⥤ BoundedHomotopyCategory C :=
  CategoryTheory.Quotient.lift _
    (ObjectProperty.lift _ ((finiteLength C).ι ⋙ HomotopyCategory.quotient C _)
      fun K => finiteLength_iff_isBounded.1 K.property) fun _ _ _ _ ⟨h⟩ =>
        ObjectProperty.hom_ext _ (HomotopyCategory.eq_of_homotopy _ _ h)

/-- **Formal complexes modulo homotopy form the bounded homotopy category.** -/
instance isEquivalence_komHFunctor : (komHFunctor C).IsEquivalence where
  faithful := ⟨fun {_ _} f g h => by
    obtain ⟨f, rfl⟩ := (CategoryTheory.Quotient.functor (Kom.homotopic C)).map_surjective f
    obtain ⟨g, rfl⟩ := (CategoryTheory.Quotient.functor (Kom.homotopic C)).map_surjective g
    exact CategoryTheory.Quotient.sound _
      ⟨HomotopyCategory.homotopyOfEq _ _ (congrArg (fun φ => φ.hom) h)⟩⟩
  full := ⟨fun f => by
    obtain ⟨g, hg⟩ := (HomotopyCategory.quotient C _).map_surjective f.hom
    exact ⟨(KomH.quotient C).map (ObjectProperty.homMk g), ObjectProperty.hom_ext _ hg⟩⟩
  essSurj := ⟨fun K => ⟨(KomH.quotient C).obj ⟨K.obj.as, finiteLength_iff_isBounded.2 K.property⟩,
    ⟨Iso.refl K⟩⟩⟩

end BarNatan

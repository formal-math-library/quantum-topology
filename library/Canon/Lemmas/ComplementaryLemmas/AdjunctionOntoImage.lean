import Canon.Lemmas.InfinityCat.AdjunctionComposition
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.NerveQCat

/-!
# Adjunctions whose right adjoint is injective

When the right adjoint of an adjunction of quasicategories is a monomorphism of simplicial sets, the
inclusion of its image is a right adjoint as well.

## Main results

* `ComplementaryLemmas.exists_adjunction_range`: the adjunction with the inclusion of the image.
* `ComplementaryLemmas.nonempty_adjunction_nerve`: the adjunction of the nerves of two adjoint functors.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace ComplementaryLemmas

/-- The nerves of two adjoint functors are adjoint. -/
theorem nonempty_adjunction_nerve {C D : Type u} [Category.{v} C] [Category.{v} D] {F : C ⥤ D}
    {G : D ⥤ C} (a : F ⊣ G) :
    Nonempty (InfinityCat.Adjunction (InfinityCat.nerveQCatMap F) (InfinityCat.nerveQCatMap G)) :=
  ⟨{ unit := InfinityCat.nerveHomotopy a.unit
     counit := InfinityCat.nerveHomotopy a.counit
     ι₀_unit := InfinityCat.ι₀_nerveHomotopy a.unit
     ι₁_unit := InfinityCat.ι₁_nerveHomotopy a.unit
     ι₀_counit := InfinityCat.ι₀_nerveHomotopy a.counit
     ι₁_counit := InfinityCat.ι₁_nerveHomotopy a.counit
     left_triangle := (InfinityCat.exists_prisms_of_adjunction a).1
     right_triangle := (InfinityCat.exists_prisms_of_adjunction a).2 }⟩

/-- If the right adjoint of an adjunction is a monomorphism, the inclusion of its image is a right
adjoint as well. -/
theorem exists_adjunction_range {C D : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C} [Mono G.hom]
    (adj : InfinityCat.Adjunction F G) :
    ∃ h : Quasicategory (Subcomplex.range G.hom : SSet.{u}), Nonempty (Bicategory.Adjunction
      (ObjectProperty.homMk (F.hom ≫ Subcomplex.toRange G.hom) : C ⟶ ⟨_, h⟩)
      (ObjectProperty.homMk (Subcomplex.range G.hom).ι)) := by
  have hD : Quasicategory D.obj := D.property
  have h : Quasicategory (Subcomplex.range G.hom : SSet.{u}) :=
    InfinityCat.quasicategory_of_iso (asIso (Subcomplex.toRange G.hom))
  let R : SSet.QCat.{u} := ⟨_, h⟩
  let E : D ⟶ R := ObjectProperty.homMk (Subcomplex.toRange G.hom)
  let E' : R ⟶ D := ObjectProperty.homMk (inv (Subcomplex.toRange G.hom))
  obtain ⟨a⟩ := adj.nonempty_comp (InfinityCat.Adjunction.ofIso E E'
    (IsIso.hom_inv_id (Subcomplex.toRange G.hom)) (IsIso.inv_hom_id (Subcomplex.toRange G.hom)))
  have e : E' ≫ G = ObjectProperty.homMk (Subcomplex.range G.hom).ι := by
    apply ObjectProperty.hom_ext
    exact (IsIso.inv_comp_eq _).2 (Subcomplex.toRange_ι G.hom).symm
  exact ⟨h, (InfinityCat.Adjunction.nonempty_iff_bicategory _ _).1 ⟨e ▸ a⟩⟩

end ComplementaryLemmas

import Canon.CategoryTheory.Limits.FunctorTensorProduct
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Logic.Small.Defs

universe u

namespace CategoryTheory.Limits

open Opposite

/-- The wedge with point `Bool` on the diagram `(d', d) ↦ (∗ ⟶ Bool)` over the large category
`Type`, whose legs send `b` to the map constant at `b`.
Original citation: Riehl, Categorical Homotopy Theory, §4.3.
See more: Loregian, This is the (co)end, my only (co)friend, arXiv:1501.02503, Definition 1.2.

Catalogue: ht-def-functor-cotensor-product-end. -/
abbrev typeIndexBoolWedge :
    Wedge (functorCotensorProductDiagram coyoneda ((Functor.const Type).obj PUnit.{1})
      ((Functor.const Type).obj Bool)) :=
  Wedge.mk Bool (fun _ => ↾fun b => (↾fun _ => b : PUnit.{1} ⟶ Bool)) (by
    intro i j f
    rfl)

/-- The wedge `typeIndexBoolWedge` is an end: every wedge is read off from its leg at the point,
each object of `Type` mapping to the point.
Original citation: Riehl, Categorical Homotopy Theory, §4.3.
See more: Loregian, This is the (co)end, my only (co)friend, arXiv:1501.02503, Definition 1.2.

Catalogue: ht-def-functor-cotensor-product-end. -/
noncomputable def typeIndexBoolWedgeIsLimit : IsLimit typeIndexBoolWedge :=
  Multifork.IsLimit.mk _
    (fun E => ↾fun x => @id (PUnit.{1} ⟶ Bool) (E.ι (PUnit.{1} : Type) x) PUnit.unit)
    (fun E (j : Type) => by
      ext x
      exact (types_congr_hom (Wedge.condition E (↾fun _ => PUnit.unit : j ⟶ PUnit.{1})) x).symm)
    (fun E m hm => by
      ext x
      exact types_congr_hom (types_congr_hom (hm (PUnit.{1} : Type)) x) PUnit.unit)

/-- The end of `(d', d) ↦ (∗ ⟶ Bool)` over the category `Type`, which is not small, exists: the
functor cotensor product is defined at an indexing category that the usual smallness assumption excludes.
Original citation: Riehl, Categorical Homotopy Theory, §4.3.
See more: Loregian, This is the (co)end, my only (co)friend, arXiv:1501.02503, Definition 1.2.
Catalogue: ht-def-functor-cotensor-product-end. -/
theorem functorCotensorProduct_typeIndex_hasEnd :
    HasEnd (functorCotensorProductDiagram coyoneda ((Functor.const Type).obj PUnit.{1})
      ((Functor.const Type).obj Bool)) :=
  HasLimit.mk ⟨_, typeIndexBoolWedgeIsLimit⟩

attribute [local instance] functorCotensorProduct_typeIndex_hasEnd

/-- The usual smallness assumption fails of the indexing category: `Type` is not small (its
objects are in bijection with no type of universe 0, the universe of its hom-sets).
Original citation: Riehl, Categorical Homotopy Theory, §4.3.
See more: Loregian, This is the (co)end, my only (co)friend, arXiv:1501.02503, Definition 1.2.
Catalogue: ht-def-functor-cotensor-product-end. -/
theorem functorCotensorProduct_typeIndex_not_small : ¬ Small.{0} Type :=
  not_small_type.{0, 0}

/-- Over the large category `Type`, with the hom bifunctor, `G` constant at the point and `F`
constant at `Bool`, the functor cotensor product is isomorphic to `Bool`.
Original citation: Riehl, Categorical Homotopy Theory, §4.3.
See more: Loregian, This is the (co)end, my only (co)friend, arXiv:1501.02503, Definition 1.2.
Catalogue: ht-def-functor-cotensor-product-end. -/
theorem functorCotensorProduct_typeIndex_iso_bool :
    Nonempty (functorCotensorProduct coyoneda ((Functor.const Type).obj PUnit.{1})
      ((Functor.const Type).obj Bool) ≅ Bool) :=
  ⟨IsLimit.conePointUniqueUpToIso (limit.isLimit _) typeIndexBoolWedgeIsLimit⟩

/-- The witness is not degenerate: the functor cotensor product over `Type` has two distinct
points. A reading that takes it terminal, or empty over a large category, fails here.
Original citation: Riehl, Categorical Homotopy Theory, §4.3.
See more: Loregian, This is the (co)end, my only (co)friend, arXiv:1501.02503, Definition 1.2.
Catalogue: ht-def-functor-cotensor-product-end. -/
theorem functorCotensorProduct_typeIndex_nontrivial :
    Nontrivial (functorCotensorProduct coyoneda ((Functor.const Type).obj PUnit.{1})
      ((Functor.const Type).obj Bool)) := by
  obtain ⟨e⟩ := functorCotensorProduct_typeIndex_iso_bool
  exact e.toEquiv.nontrivial

/-- A special case, by instance: over a small category `A`, with the hom bifunctor of `Type u`, the
end
defining `{G, F}` exists for every `G` and `F`, so `functorCotensorProduct` needs no further word
there.
Original citation: Riehl, Categorical Homotopy Theory, §4.3.
See more: Loregian, This is the (co)end, my only (co)friend, arXiv:1501.02503, Definition 1.2.
Catalogue: ht-def-functor-cotensor-product-end. -/
theorem functorCotensorProduct_hasEnd_of_small {A : Type u} [SmallCategory A]
    (G F : A ⥤ Type u) : HasEnd (functorCotensorProductDiagram coyoneda G F) :=
  inferInstance

end CategoryTheory.Limits

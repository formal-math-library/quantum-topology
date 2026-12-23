import Canon.CategoryTheory.Limits.FunctorTensorProduct
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.Logic.Small.Defs

universe u

namespace CategoryTheory.Limits

open Opposite MonoidalCategory

/-- The cowedge with point `Bool` on the diagram `(a', a) ↦ ∗ × Bool` over the large category
`Type`, whose legs are the second projections.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, p. 478.
See more: Loregian, Coend calculus, arXiv:1501.02503, Definition 1.1.6.

Catalogue: ht-def-functor-tensor-product-coend-2. -/
abbrev typeIndexBoolCowedge :
    Cowedge (functorTensorProductDiagram (curriedTensor Type)
      ((Functor.const Typeᵒᵖ).obj PUnit.{1}) ((Functor.const Type).obj Bool)) :=
  Cowedge.mk Bool (fun _ => ↾fun p => p.2) (by
    intro i j f
    rfl)

/-- The cowedge `typeIndexBoolCowedge` is a coend: every cowedge factors through its leg at the
point, each object of `Type` mapping to the point.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, p. 478.
See more: Loregian, Coend calculus, arXiv:1501.02503, Definition 1.1.6.

Catalogue: ht-def-functor-tensor-product-coend-2. -/
noncomputable def typeIndexBoolCowedgeIsColimit : IsColimit typeIndexBoolCowedge :=
  Multicofork.IsColimit.mk _
    (fun E => ↾fun b => E.π (PUnit.{1} : Type) (⟨PUnit.unit, b⟩ : PUnit.{1} × Bool))
    (fun E (j : Type) => by
      ext ⟨u, b⟩
      have := types_congr_hom (Cowedge.condition E (↾fun _ => PUnit.unit : j ⟶ PUnit.{1}))
        (⟨u, b⟩ : PUnit.{1} × Bool)
      exact this.symm)
    (fun E m hm => by
      ext b
      exact types_congr_hom (hm (PUnit.{1} : Type)) (⟨PUnit.unit, b⟩ : PUnit.{1} × Bool))

/-- The coend of `(a', a) ↦ ∗ × Bool` over the category `Type`, which is not small, exists: the
functor tensor product is defined at an indexing category that the sources exclude.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, p. 478.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040, §A.2.9, paragraph before Proposition
A.2.9.26; Loregian, Coend calculus, arXiv:1501.02503; Riehl, Inductive presentations of generalized
Reedy categories.
Catalogue: ht-def-functor-tensor-product-coend-2. -/
theorem functorTensorProduct_typeIndex_hasCoend :
    HasCoend (functorTensorProductDiagram (curriedTensor Type)
      ((Functor.const Typeᵒᵖ).obj PUnit.{1}) ((Functor.const Type).obj Bool)) :=
  HasColimit.mk ⟨_, typeIndexBoolCowedgeIsColimit⟩

attribute [local instance] functorTensorProduct_typeIndex_hasCoend

/-- The assumed smallness of the indexing category fails at
`Type`: no type in universe 0 is in bijection with its objects.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, p. 478.
See more: Loregian, Coend calculus, arXiv:1501.02503, Definition 1.1.6.
Catalogue: ht-def-functor-tensor-product-coend-2. -/
theorem functorTensorProduct_typeIndex_not_small : ¬ Small.{0} Type :=
  not_small_type.{0, 0}

/-- Over the large category `Type`, with `F` constant at the point, `G` constant at `Bool` and
`⊗ = ×`, the functor tensor product is `Bool`, the colimit of `G` over a connected category.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, p. 478.
See more: Loregian, Coend calculus, arXiv:1501.02503, Definition 1.1.6.
Catalogue: ht-def-functor-tensor-product-coend-2. -/
theorem functorTensorProduct_typeIndex_iso_bool :
    Nonempty (functorTensorProduct (curriedTensor Type)
      ((Functor.const Typeᵒᵖ).obj PUnit.{1}) ((Functor.const Type).obj Bool) ≅ Bool) :=
  ⟨IsColimit.coconePointUniqueUpToIso (colimit.isColimit _) typeIndexBoolCowedgeIsColimit⟩

/-- The witness is not degenerate: the functor tensor product over `Type` has two distinct points.
A reading that collapses the coend to the point, or that takes it empty over a large category,
fails here.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, p. 478.
See more: Loregian, Coend calculus, arXiv:1501.02503, Definition 1.1.6.
Catalogue: ht-def-functor-tensor-product-coend-2. -/
theorem functorTensorProduct_typeIndex_nontrivial :
    Nontrivial (functorTensorProduct (curriedTensor Type)
      ((Functor.const Typeᵒᵖ).obj PUnit.{1}) ((Functor.const Type).obj Bool)) := by
  obtain ⟨e⟩ := functorTensorProduct_typeIndex_iso_bool
  exact e.toEquiv.nontrivial

/-- The standard case back: over a small category `A`, with `⊗ = ×` in `Type u`, the coend defining
`F ⊗_A G` exists for every `F` and `G`, so `functorTensorProduct` needs no further word there.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, p. 478.
See more: Loregian, Coend calculus, arXiv:1501.02503, Definition 1.1.6.
Catalogue: ht-def-functor-tensor-product-coend-2. -/
theorem functorTensorProduct_hasCoend_of_small {A : Type u} [SmallCategory A]
    (F : Aᵒᵖ ⥤ Type u) (G : A ⥤ Type u) :
    HasCoend (functorTensorProductDiagram (curriedTensor (Type u)) F G) :=
  inferInstance

end CategoryTheory.Limits

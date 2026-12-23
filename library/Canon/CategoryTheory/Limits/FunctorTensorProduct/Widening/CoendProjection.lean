import Canon.CategoryTheory.Limits.FunctorTensorProduct
import Mathlib.Topology.Category.TopCat.Limits.Basic
import Mathlib.Topology.Category.TopCat.Monoidal

namespace CategoryTheory.Limits

open Opposite MonoidalCategory

/-- The bifunctor of the witness is not Dugger's: the first projection `(V, M) ↦ V` on `TopCat`
differs from the product of spaces, since the point times the empty space is empty.
See more: Dugger, A primer on homotopy colimits, §9.13, unnumbered.
Catalogue: ht-def-coend. -/
theorem topCat_const_ne_curriedTensor : Functor.const TopCat.{0} ≠ curriedTensor TopCat.{0} := by
  intro h
  have e : TopCat.of PUnit.{1} = TopCat.of PUnit.{1} ⊗ TopCat.of PEmpty.{1} :=
    congrArg (fun T : TopCat.{0} ⥤ TopCat.{0} ⥤ TopCat.{0} =>
      (T.obj (TopCat.of PUnit.{1})).obj (TopCat.of PEmpty.{1})) h
  let x : (TopCat.of PUnit.{1} ⊗ TopCat.of PEmpty.{1} : TopCat.{0}) :=
    cast (congrArg (fun Z : TopCat.{0} => (Z : Type)) e) PUnit.unit
  exact PEmpty.elim ((CartesianMonoidalCategory.snd (TopCat.of PUnit.{1})
    (TopCat.of PEmpty.{1})).hom x)

/-- Along the first projection `Functor.const TopCat`, over the discrete category on `Bool`, with
both diagrams constant at the point, the coend defining the tensor product exists.
See more: Dugger, A primer on homotopy colimits, §9.13, unnumbered.
Catalogue: ht-def-coend. -/
theorem functorTensorProduct_topCatConst_hasCoend :
    HasCoend (functorTensorProductDiagram (Functor.const TopCat.{0})
      ((Functor.const (Discrete Bool)ᵒᵖ).obj (TopCat.of PUnit.{1}))
      ((Functor.const (Discrete Bool)).obj (TopCat.of PUnit.{1}))) :=
  inferInstance

/-- The witness is not degenerate: along the first projection, over the discrete category on
`Bool`, the tensor product of the diagrams constant at the point has two distinct points, the
coprojections of the two summands, told apart by the map to `Bool` reading off the summand.
See more: Dugger, A primer on homotopy colimits, §9.13, unnumbered.
Catalogue: ht-def-coend. -/
theorem functorTensorProduct_topCatConst_nontrivial :
    Nontrivial ((functorTensorProduct (Functor.const TopCat.{0})
      ((Functor.const (Discrete Bool)ᵒᵖ).obj (TopCat.of PUnit.{1}))
      ((Functor.const (Discrete Bool)).obj (TopCat.of PUnit.{1})) : TopCat.{0}) : Type) := by
  let D := functorTensorProductDiagram (Functor.const TopCat.{0})
    ((Functor.const (Discrete Bool)ᵒᵖ).obj (TopCat.of PUnit.{1}))
    ((Functor.const (Discrete Bool)).obj (TopCat.of PUnit.{1}))
  let f (j : Discrete Bool) : (D.obj (op j)).obj j ⟶ TopCat.of Bool :=
    TopCat.ofHom ⟨fun _ => j.as, continuous_const⟩
  let d : coend D ⟶ TopCat.of Bool := coend.desc f (by
    rintro ⟨i⟩ ⟨j⟩ g
    obtain rfl : i = j := Discrete.eq_of_hom g
    rfl)
  let t (b : Bool) : (coend D : TopCat.{0}) := (coend.ι D (Discrete.mk b)).hom PUnit.unit
  have hd (b : Bool) : d.hom (t b) = b :=
    congrArg (fun k : (D.obj (op (Discrete.mk b))).obj (Discrete.mk b) ⟶ TopCat.of Bool =>
      k.hom PUnit.unit) (coend.ι_desc (F := D) f _ (Discrete.mk b))
  exact ⟨⟨t true, t false, fun h =>
    absurd ((hd true).symm.trans ((congrArg d.hom h).trans (hd false))) (by decide)⟩⟩

/-- The printed case back: along the product of spaces, over any small category `I`, the coend
defining Dugger's `X ⊗ Ω` (rendered with the factors in the order `Ω i × X i`) exists.
See more: Dugger, A primer on homotopy colimits, §9.13, unnumbered.
Catalogue: ht-def-coend. -/
theorem functorTensorProduct_topCat_hasCoend_of_small {I : Type} [SmallCategory I]
    (Ω : Iᵒᵖ ⥤ TopCat.{0}) (X : I ⥤ TopCat.{0}) :
    HasCoend (functorTensorProductDiagram (curriedTensor TopCat.{0}) Ω X) :=
  inferInstance

end CategoryTheory.Limits

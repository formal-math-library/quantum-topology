import Canon.AlgebraicTopology.Quasicategory.Colimit
import Canon.CategoryTheory.InfinityOne.Cat
import Canon.Export.Higher.RightAnodyne
import Canon.Export.Higher.SliceForget

/-!
# The slice over a diagram and final objects

Let `F : I ⟶ A` be a diagram in an ∞-category `A`.  The slice `A/F` is the pullback of the slice
`Hom(I, A)/F` of the ∞-category of diagrams along the functor `c_I : A ⟶ Hom(I, A)` of constant
diagrams.  Its objects are the cones over `F`: an object `a` of `A`, the apex, with a natural
transformation from the constant diagram at `a` to `F`.  A limit of `F` is a cone that is a final
object of `A/F`.

## Main definitions

* `ComparisonTheorems.LimitOfDiagram.IsFinalObject x`: the object `x` of a simplicial set is final.
* `ComparisonTheorems.LimitOfDiagram.sliceOverDiagram F`: the slice `A/F`.
-/

universe u

open CategoryTheory Limits MonoidalClosed Simplicial

namespace ComparisonTheorems.LimitOfDiagram

variable {I A C : SSet.{u}}

/-- An object `x` of a simplicial set `C` is **final** if the map `Δ⁰ ⟶ C` at `x` is final.  As this
map is a monomorphism, that means that it is right anodyne: it has the left lifting property
against all right fibrations.

Original citation: Cisinski (2019), Higher Categories and Homotopical Algebra, p.165.
See more: Lurie, Kerodon, Corollary 4.6.7.24 (Tag 02J5); Groth, A short course on ∞-categories,
arXiv:1007.2925, Definition 2.22 -/
def IsFinalObject (x : C _⦋0⦌) : Prop :=
  Export.rightAnodyne (SSet.const x : Δ[0] ⟶ C)

/-- The **slice `A/F`** of `A` over a diagram `F : I ⟶ A`: the pullback of the projection
`Hom(I, A)/F ⟶ Hom(I, A)`, from the slice over `F` as an object of `Hom(I, A)`, along the functor
`c_I : A ⟶ Hom(I, A)` that sends an object to the constant diagram at it.

Original citation: Cisinski (2019), Higher Categories and Homotopical Algebra, p.293.
See more: Lurie, Kerodon, Exercise 4.6.4.16 (Tag 02GK); Variant 4.6.6.10 (Tag 02GN)
Convention: defined for every simplicial set `A`; in the usual definition `A` is an ∞-category. -/
noncomputable def sliceOverDiagram (F : I ⟶ A) : SSet.{u} :=
  pullback (Export.sliceOverVertexForget (SSet.diagramVertex F)) (SSet.constDiagram I A)

end ComparisonTheorems.LimitOfDiagram

import Canon.AlgebraicTopology.ModelCategory.Transferred
import Mathlib.CategoryTheory.Comma.Over.Pullback
import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

universe v u v' u'

open HomotopicalAlgebra

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

/-- The category `A/M/B` of objects under `A` and over `B`: an object is a diagram
`A ⟶ X ⟶ B` (an object of `Under A` with a map to `B`, no condition on the composite), a morphism
is a map `X ⟶ Y` compatible with both maps.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 15.3.1.
See more: Bauer, Characteristic classes in topology, geometry, and algebra; Leinster, Basic Category
Theory, arXiv:1612.09375.
Catalogue: ht-def-coslice-and-slice-category. -/
abbrev UnderOver (A B : C) := CostructuredArrow (Under.forget A) B

namespace UnderOver

/-- The forgetful functor `U : A/M/B ⥤ M/B`, forgetting the map from `A`; the one to `A/M` is
`CostructuredArrow.proj (Under.forget A) B`.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 15.3.1.
See more: Bauer, Characteristic classes in topology, geometry, and algebra; Leinster, Basic Category
Theory, arXiv:1612.09375.
Catalogue: ht-def-coslice-and-slice-category. -/
def toOver (A B : C) : UnderOver A B ⥤ Over B where
  obj Y := Over.mk Y.hom
  map g := Over.homMk g.left.right (CostructuredArrow.w g)

/-- For `f : A ⟶ B`, the objects `A ⟶ X ⟶ B` of `A/M/B` whose composite is `f`; their full
subcategory is May–Ponto's `(A/M/B)_f`, and `A/M/B` is the disjoint union of these.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 15.3.1.
See more: Bauer, Characteristic classes in topology, geometry, and algebra; Leinster, Basic Category
Theory, arXiv:1612.09375.
Catalogue: ht-def-coslice-and-slice-category. -/
def fibre {A B : C} (f : A ⟶ B) : ObjectProperty (UnderOver A B) :=
  fun Y => Y.left.hom ≫ Y.hom = f

end UnderOver

/-- The category `M_B` of sectioned objects over `B`: projections `p : X ⟶ B` with a section
`s : B ⟶ X`, `s ≫ p = 𝟙 B`, realised as May–Ponto's `(B/M/B)_{id}`.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 15.3.1.
See more: Bauer, Characteristic classes in topology, geometry, and algebra; Leinster, Basic Category
Theory, arXiv:1612.09375.
Catalogue: ht-def-coslice-and-slice-category. -/
abbrev SectionedOver (B : C) := (UnderOver.fibre (𝟙 B)).FullSubcategory

namespace SectionedOver

/-- The forgetful functor `U : M_B ⥤ B/M`, forgetting the projection.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 15.3.1.
See more: Bauer, Characteristic classes in topology, geometry, and algebra; Leinster, Basic Category
Theory, arXiv:1612.09375.
Catalogue: ht-def-coslice-and-slice-category. -/
def toUnder (B : C) : SectionedOver B ⥤ Under B :=
  ObjectProperty.ι _ ⋙ CostructuredArrow.proj _ _

/-- The forgetful functor `U : M_B ⥤ M/B`, forgetting the section.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 15.3.1.
See more: Bauer, Characteristic classes in topology, geometry, and algebra; Leinster, Basic Category
Theory, arXiv:1612.09375.
Catalogue: ht-def-coslice-and-slice-category. -/
def toOver (B : C) : SectionedOver B ⥤ Over B :=
  ObjectProperty.ι _ ⋙ UnderOver.toOver B B

end SectionedOver

namespace Functor

variable {D : Type u'} [Category.{v'} D]

/-- A functor `R : D ⥤ C` to a model category *strongly creates* a model structure on `D` if
`D` has a model structure whose weak equivalences, fibrations and cofibrations are exactly the
maps `f` with `R f` a weak equivalence, fibration, resp. cofibration.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 15.3.5(iv).
See more: Stonek, Higher topological Hochschild homology of periodic complex K-theory,
arXiv:1801.00156, footnote 1.
Catalogue: ht-def-strongly-created-model-structure. -/
def StronglyCreatesModelStructure [ModelCategory C] (R : D ⥤ C) : Prop :=
  ∃ M : ModelCategory D, letI := M;
    weakEquivalences D = (weakEquivalences C).inverseImage R ∧
    fibrations D = (fibrations C).inverseImage R ∧
    cofibrations D = (cofibrations C).inverseImage R

end Functor

end CategoryTheory

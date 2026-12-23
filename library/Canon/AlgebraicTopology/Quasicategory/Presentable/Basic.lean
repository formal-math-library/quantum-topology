import Canon.AlgebraicTopology.Quasicategory.Stable
import Canon.AlgebraicTopology.Quasicategory.CommMon.GroupCompletion
import Canon.AlgebraicTopology.Quasicategory.Presentable.Localization
import Mathlib.CategoryTheory.EssentialImage
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Full subcategories of functors and dualizable objects

The file defines the essential image of a functor of ∞-categories, the full sub-∞-categories of
`Fun(C, D)` on the functors that preserve small colimits, have a right adjoint or have a left
adjoint, and the full sub-∞-category on the dualizable objects of a monoidal ∞-category.
-/

open CategoryTheory MonoidalCategory Limits Simplicial

namespace CategoryTheory.Bicategory

variable {B : Type*} [Bicategory B]

/-- A generalized element `y : z ⟶ b` lies in the *essential image* of `u : a ⟶ b` if there are a
generalized element `x : z ⟶ a` and an invertible 2-cell `β : y ≅ ux`; in Mathlib's diagrammatic
order `ux` is `x ≫ u`. The set of such `y` for a fixed shape `z`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, p. 431.
See more: Lurie, Kerodon, Definition 4.6.2.11 (Tag 01JQ).
Catalogue: ht-def-essential-image. -/
def essImage {a b : B} (u : a ⟶ b) (z : B) : Set (z ⟶ b) :=
  {y | ∃ x : z ⟶ a, Nonempty (y ≅ x ≫ u)}

end CategoryTheory.Bicategory

namespace CategoryTheory.MonoidalCategory

/-- The dualizable objects of a monoidal category: those with a dual in Mathlib's sense
(`HasRightDual`: coevaluation, evaluation and both zigzag identities). `C^fd` is the full
subcategory `(dualizableObjects C).FullSubcategory`.
See more: Lurie, Elliptic Cohomology I, §3.2, unnumbered.
Catalogue: ht-not-notation-c-fd-for-the-subcategory-of-dualizable-objects. -/
def dualizableObjects (C : Type*) [Category C] [MonoidalCategory C] : ObjectProperty C :=
  fun X => Nonempty (HasRightDual X)

end CategoryTheory.MonoidalCategory

namespace SSet

/-- The *essential image* of a functor `F : C ⟶ D` of ∞-categories: the full part of `D` on the
objects equivalent to some `F c`, i.e. whose image in `hD` lies in the essential image of
`hF : hC ⥤ hD`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, p. 431.
See more: Lurie, Kerodon, Definition 4.6.2.11 (Tag 01JQ).
Catalogue: ht-def-essential-image. -/
def essImage.{u} {C D : SSet.{u}} (F : C ⟶ D) : D.Subcomplex :=
  fullSubcomplex D fun d => (hoFunctor.map F).toFunctor.essImage (hoObj d)

/-- `Fun^L(C, D)`: the full sub-∞-category of `Fun(C, D)` on the functors that preserve small
(`w`-small) colimits.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 6.3.11.
See more: Lurie, Higher Topos Theory (arXiv numbering), arXiv:math/0608040, Notation 5.1.5.1.
See more: Ando–Blumberg–Gepner–Hopkins–Rezk, An ∞-categorical approach to R-line bundles, p. 16,
prose.
See more: Groth, A short course on ∞-categories, p. 42, unnumbered.
Catalogue: ht-not-funl-c-d-colimit-preserving-functors. -/
def funPreservingColimits.{w, u} (C D : SSet.{u}) : ((ihom C).obj D).Subcomplex :=
  fullSubcomplex _ fun F => PreservesSmallColimits.{w} (homOfVertex F)

/-- `LFun(C, D)`: the full sub-∞-category of `Fun(C, D)` spanned by the functors which have
right adjoints (adjunctions in the homotopy 2-category `SSet.QCat`).
See more: Lurie, Higher Algebra, p. 13, prose (Notation and Terminology).
See more: Gepner–Groth–Nikolaus, Universality of multiplicative infinite loop space machines,
§Appendix A, unnumbered, prose before Lemma A.1.
See more: Lurie, Higher Algebra, §Notation and Terminology, unnumbered.
See more: Lurie, Higher Algebra, p. 157, prose (unnumbered, before Corollary 1.4.4.5).
Catalogue: ht-not-funrad-c-d-the-category-of-right-adjoint-functors. -/
def funLeftAdjoint.{u} (C D : SSet.{u}) [hC : C.Quasicategory] [hD : D.Quasicategory] :
    ((ihom C).obj D).Subcomplex :=
  fullSubcomplex _ fun F =>
    Bicategory.IsLeftAdjoint (ObjectProperty.homMk (homOfVertex F) : (⟨C, hC⟩ : QCat) ⟶ ⟨D, hD⟩)

/-- `RFun(C, D) = Fun^{RAd}(C, D)`: the full sub-∞-category of `Fun(C, D)` spanned by the
functors which have left adjoints (adjunctions in the homotopy 2-category `SSet.QCat`).
See more: Lurie, Higher Algebra, p. 13, prose (Notation and Terminology).
See more: Gepner–Groth–Nikolaus, Universality of multiplicative infinite loop space machines,
§Appendix A, unnumbered, prose before Lemma A.1.
See more: Lurie, Higher Algebra, §Notation and Terminology, unnumbered.
See more: Lurie, Higher Algebra, p. 157, prose (unnumbered, before Corollary 1.4.4.5).
Catalogue: ht-not-funrad-c-d-the-category-of-right-adjoint-functors. -/
def funRightAdjoint.{u} (C D : SSet.{u}) [hC : C.Quasicategory] [hD : D.Quasicategory] :
    ((ihom C).obj D).Subcomplex :=
  fullSubcomplex _ fun F =>
    Bicategory.IsRightAdjoint (ObjectProperty.homMk (homOfVertex F) : (⟨C, hC⟩ : QCat) ⟶ ⟨D, hD⟩)

/-- `C^fd`: the full sub-∞-category of a monoidal ∞-category `X` (monoidal structure recorded on
its homotopy category `hX`) spanned by the dualizable objects, those dualizable in `hX`.
See more: Lurie, Elliptic Cohomology I, §3.2, unnumbered.
Catalogue: ht-not-notation-c-fd-for-the-subcategory-of-dualizable-objects. -/
def dualizableObjects.{u} (X : SSet.{u}) [MonoidalCategory (hoFunctor.obj X)] : X.Subcomplex :=
  fullSubcomplex X fun x => CategoryTheory.MonoidalCategory.dualizableObjects _ (hoObj x)

end SSet

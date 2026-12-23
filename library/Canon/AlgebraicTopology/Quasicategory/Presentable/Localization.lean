import Mathlib.AlgebraicTopology.Quasicategory.StrictBicategory
import Mathlib.AlgebraicTopology.SimplicialSet.CompStruct
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.MorphismProperty.Basic
/-!
# Localizations of symmetric monoidal ∞-categories

Idempotent objects, and reflective localizations with the symmetric monoidal and the smashing ones
among them.
-/

universe v w u

open CategoryTheory MonoidalCategory Simplicial

namespace CategoryTheory.MonoidalCategory

/-- A morphism `e : 𝟙_ 𝒞 ⟶ I` of a monoidal category exhibits `I` as an *idempotent object*: the
two maps `𝟙 ⊗ I ⟶ I ⊗ I` and `I ⊗ 𝟙 ⟶ I ⊗ I`, obtained by tensoring `e` with `id_I` on either
side, are isomorphisms. This is the condition of `SSet.IdempotentObject`, read in the homotopy
category of a symmetric monoidal ∞-category.
See more: Gepner–Groth–Nikolaus, Universality of multiplicative infinite loop space machines, §3,
unnumbered (recalled after Definition 3.2).
Catalogue: ht-def-idempotent-object-idempotent-algebra. -/
def IsIdempotentObject {𝒞 : Type w} [Category.{v} 𝒞] [MonoidalCategory 𝒞] {I : 𝒞}
    (e : 𝟙_ 𝒞 ⟶ I) : Prop :=
  IsIso (e ▷ I) ∧ IsIso (I ◁ e)

end CategoryTheory.MonoidalCategory

namespace SSet

/-- An *idempotent object* of a symmetric monoidal ∞-category `X` (its symmetric monoidal structure
read on the homotopy category `hX`): an object `I` of `X` with a morphism `e : 𝟙 ⟶ I` from the
tensor unit, an edge of `X`, such that `e ⊗ id_I` and `id_I ⊗ e` are equivalences `I ⟶ I ⊗ I`.
See more: Gepner–Groth–Nikolaus, Universality of multiplicative infinite loop space machines, §3,
unnumbered (recalled after Definition 3.2).
Catalogue: ht-def-idempotent-object-idempotent-algebra. -/
structure IdempotentObject (X : SSet.{u}) [X.Quasicategory] [MonoidalCategory (hoFunctor.obj X)]
    [SymmetricCategory (hoFunctor.obj X)] where
  /-- The object `I`. -/
  obj : X _⦋0⦌
  /-- The unit map `e : 𝟙 ⟶ I`, an edge from the vertex underlying the tensor unit of `hX`. -/
  unit : Edge (𝟙_ (hoFunctor.obj X)).as.as obj
  /-- Tensoring `e` with `id_I` on either side gives equivalences. -/
  isIdempotent : IsIdempotentObject
    (show 𝟙_ (hoFunctor.obj X) ⟶ _ from Truncated.HomotopyCategory.homMk unit.toTruncated)

namespace QCat

/-- A functor `γ : C ⟶ D` of ∞-categories is a *reflective localization* (left Bousfield
localization) if it has a fully faithful right adjoint: an adjunction `γ ⊣ G` in the homotopy
2-category of quasi-categories whose counit `γ ∘ G ⟶ id_D` is invertible.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 7.11.1.
See more: Lurie, Higher Topos Theory (arXiv numbering), arXiv:math/0608040, Definition 5.2.7.2;
Warning 5.2.7.3; Lurie, Kerodon, Variant 6.3.3.11.
See more: Gepner–Groth–Nikolaus, Universality of multiplicative infinite loop space machines, §3,
unnumbered (opening paragraphs).
See more: Groth, A short course on ∞-categories, pp. 42–43, unnumbered.
See more: Lurie, Higher Algebra, §1.2.1, unnumbered.
Catalogue: ht-def-reflective-localization. -/
def IsReflectiveLocalization {C D : QCat.{u}} (γ : C ⟶ D) : Prop :=
  ∃ (G : D ⟶ C) (adj : Bicategory.Adjunction γ G), IsIso adj.counit

/-- The *local equivalences* of a functor `γ : C ⟶ D` of ∞-categories: the morphisms of the
homotopy category `hC` whose image under `hγ` is an isomorphism (an equivalence of `D`).
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 7.11.1.
See more: Lurie, Higher Topos Theory (arXiv numbering), arXiv:math/0608040, Definition 5.2.7.2;
Warning 5.2.7.3; Lurie, Kerodon, Variant 6.3.3.11.
See more: Gepner–Groth–Nikolaus, Universality of multiplicative infinite loop space machines, §3,
unnumbered (opening paragraphs).
See more: Groth, A short course on ∞-categories, pp. 42–43, unnumbered.
See more: Lurie, Higher Algebra.
Catalogue: ht-def-reflective-localization. -/
def localEquivalences {C D : QCat.{u}} (γ : C ⟶ D) : MorphismProperty (hoFunctor.obj C.obj) :=
  (MorphismProperty.isomorphisms _).inverseImage (hoFunctor.map γ.hom).toFunctor

/-- A reflective localization `γ : C ⟶ D` of a symmetric monoidal ∞-category `C` is *symmetric
monoidal* (compatible with the symmetric monoidal structure) if for every local equivalence
`f : X ⟶ Y` and every object `Z`, the map `f ⊗ id_Z : X ⊗ Z ⟶ Y ⊗ Z` is a local equivalence.
See more: Gepner–Groth–Nikolaus, Universality of multiplicative infinite loop space machines,
Definition 3.3.
Catalogue: ht-def-symmetric-monoidal-localization. -/
def IsSymmetricMonoidalLocalization {C D : QCat.{u}} (γ : C ⟶ D)
    [MonoidalCategory (hoFunctor.obj C.obj)] [SymmetricCategory (hoFunctor.obj C.obj)] : Prop :=
  IsReflectiveLocalization γ ∧
    ∀ ⦃X Y : hoFunctor.obj C.obj⦄ (f : X ⟶ Y), localEquivalences γ f →
      ∀ Z : hoFunctor.obj C.obj, localEquivalences γ (f ▷ Z)

/-- A reflective localization `γ : C ⟶ D` of a symmetric monoidal ∞-category `C` is *smashing* if
its localization functor `L = G ∘ γ` (`G` the fully faithful right adjoint) is isomorphic, on the
homotopy category, to `- ⊗ I` for an object `I` of `C`.
See more: Gepner–Groth–Nikolaus, Universality of multiplicative infinite loop space machines,
Definition 3.2.
Catalogue: ht-def-smashing-localization-2. -/
def IsSmashingLocalization {C D : QCat.{u}} (γ : C ⟶ D)
    [MonoidalCategory (hoFunctor.obj C.obj)] [SymmetricCategory (hoFunctor.obj C.obj)] : Prop :=
  ∃ (G : D ⟶ C) (adj : Bicategory.Adjunction γ G), IsIso adj.counit ∧
    ∃ I : hoFunctor.obj C.obj,
      Nonempty ((hoFunctor.map (γ.hom ≫ G.hom)).toFunctor ≅ tensorRight I)

end QCat

end SSet

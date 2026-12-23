import Canon.HigherCat.GammaComplete
import Canon.HigherCat.InvertibleTheory

/-!
# Higher Picard groupoids and completion to one

A higher Picard groupoid is a symmetric monoidal `(∞, n)`-category in which objects are
invertible for the monoidal product and morphisms of every dimension are invertible. A map out of
a symmetric monoidal `(∞, n)`-category is a Picard completion, or group completion, when it is
initial among maps to higher Picard groupoids, in the homotopical sense: restriction along it
identifies the spaces of symmetric monoidal functors into any higher Picard groupoid.

## Main definitions

* `HigherCat.IsHigherPicardGroupoid A`: the functor `A` from Segal's category is a higher Picard
  groupoid.
* `HigherCat.IsPicardCompletion η`: the map `η` exhibits its target as the higher Picard groupoid
  quotient of its source.
* `HigherCat.IsPicardCompletionFunctor L η`: `L`, with unit `η`, is a functor taking every
  symmetric monoidal `(∞, n)`-category to its completion.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory

namespace HigherCat

variable {n : ℕ}

/-- A functor `A` from Segal's category `Γ` to n-uple simplicial spaces is a **higher Picard
groupoid** when it is a symmetric monoidal complete n-fold Segal space, every object of `A⟨1⟩`
has an inverse for the monoidal product, and for `1 ≤ j ≤ n` every `j`-morphism of `A⟨1⟩` is
invertible as an arrow of the simplicial space in which the `j`-morphisms are composed.

See more: freed-hopkins-reflection-positivity-invertible-phases p.34
Convention: a symmetric monoidal (∞,n)-category is a symmetric monoidal complete n-fold Segal space; for n = 0 no condition on morphisms is left and A is a grouplike Γ-space. -/
def IsHigherPicardGroupoid (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) : Prop :=
  IsSymmetricMonoidalComplete A ∧
    (∀ x : (A.obj (1 : ℕ)).Obj, IsInvertibleObj A x) ∧
      ∀ j : ℕ, 0 < j → j ≤ n → ∀ f : (((A.obj (1 : ℕ)).cellLine j) _⦋1⦌) _⦋0⦌,
        IsInvertible ((A.obj (1 : ℕ)).cellLine j) f

/-- Restriction of symmetric monoidal functors into `Q` along a map `η : A ⟶ B`, as a map from
the space of those out of `B` to the space of those out of `A`. -/
def symmMonoidalFun.restrictAlong {A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (η : A ⟶ B)
    (Q : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) :
    (symmMonoidalFun B Q).core ⟶ (symmMonoidalFun A Q).core :=
  coherentNat.precomp (Functor.uncurry.map η ▷ _) _

/-- The map `η : A ⟶ B` of functors from Segal's category **exhibits `B` as the higher Picard
groupoid quotient**, or group completion, of the symmetric monoidal `(∞, n)`-category `A`: `A`
is a symmetric monoidal complete n-fold Segal space, `B` is a higher Picard groupoid, and for
every higher Picard groupoid `Q` restriction along `η`, from the space of symmetric monoidal
functors `B → Q` to that of the functors `A → Q`, is a weak homotopy equivalence.  So every
such functor out of `A` factors through `η`, with a contractible space of choices.  Read with
connective spectra as the higher Picard groupoids, `B` is the value at `A` of the left adjoint
of their inclusion.

See more: freed-hopkins-reflection-positivity-invertible-phases p.34
See more: freed-hopkins-reflection-positivity-invertible-phases p.34
See more: ayala-francis-cobordism-hypothesis p.29
Convention: the quotient functor is given strictly, as a natural transformation, as any can be after replacing its target by an equivalent one; the space of functors is the space of objects of `symmMonoidalFun`, homotopy coherent transformations. -/
def IsPicardCompletion {A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (η : A ⟶ B) : Prop :=
  IsSymmetricMonoidalComplete A ∧ IsHigherPicardGroupoid B ∧
    ∀ Q : SegalGamma ⥤ NUpleSimplicialSpace.{u} n, IsHigherPicardGroupoid Q →
      IsWeakEquivalence (symmMonoidalFun.restrictAlong η Q)

/-- A functor `L` on the symmetric monoidal complete n-fold Segal spaces, with a natural map
`η A : A ⟶ L A`, is a **Picard completion functor** `B^⊗` when, for every such `A`, the value
`L A` is a higher Picard groupoid and `η A` exhibits it as the completion of `A`: this is the
left adjoint of the inclusion of the connective spectra in the symmetric monoidal
`(∞, n)`-categories, with its unit.

See more: ayala-francis-cobordism-hypothesis p.29
See more: ayala-francis-cobordism-hypothesis p.29
Convention: connective spectra are modelled by higher Picard groupoids; the left adjoint is given by a strict functor with a natural unit and characterised by the mapping spaces of homotopy coherent functors. -/
def IsPicardCompletionFunctor
    (L : ObjectProperty.FullSubcategory (IsSymmetricMonoidalComplete.{u} (n := n)) ⥤
      SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (η : ObjectProperty.ι _ ⟶ L) : Prop :=
  ∀ A, IsPicardCompletion (η.app A)

end HigherCat

import Mathlib.CategoryTheory.Triangulated.Subcategory

namespace CategoryTheory

open Limits Pretriangulated

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, Functor.Additive (shiftFunctor C n)] [Pretriangulated C]

namespace ObjectProperty

/-- The iterated `*`-product `A₁ * (A₂ * (⋯ * (A_q * {[0]})))` of a finite sequence
`[A₁, …, A_q]` of (isomorphism-closed) classes of objects of a pretriangulated category, where
`*` is Mathlib's `extensionProduct` (BBD's `*` of 1.3.9). The empty product is the class of the
zero objects, `{[0]}`, as BBD prescribe. For `q ≥ 1` the trailing factor `{[0]}` only replaces
`A_q` by its isomorphism closure, so the value is the set of classes `A₁ * ⋯ * A_q`. Over a
triangulated category (`[IsTriangulated C]`) the value does not depend on the bracketing, by
the associativity of the extension product (BBD Lemme 1.3.10).
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §1.3.10, unnumbered remark.
Catalogue: rt-con-iterated-star-product-sequence-subsets. -/
def iteratedExtensionProduct : List (ObjectProperty C) → ObjectProperty C
  | [] => fun X => IsZero X
  | A :: l => extensionProduct A (iteratedExtensionProduct l)

/-- The empty `*`-product is the class of the zero objects.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §1.3.10, unnumbered remark.
Catalogue: rt-con-iterated-star-product-sequence-subsets. -/
@[simp]
lemma iteratedExtensionProduct_nil :
    iteratedExtensionProduct ([] : List (ObjectProperty C)) = fun X => IsZero X :=
  rfl

/-- The `*`-product of `A :: l` is `A * (product of l)`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §1.3.10, unnumbered remark.
Catalogue: rt-con-iterated-star-product-sequence-subsets. -/
@[simp]
lemma iteratedExtensionProduct_cons (A : ObjectProperty C) (l : List (ObjectProperty C)) :
    iteratedExtensionProduct (A :: l) = extensionProduct A (iteratedExtensionProduct l) :=
  rfl

/-- The extension closure `EA` of a class of objects `A` of a pretriangulated category: the
smallest strictly full subcategory (isomorphism-closed property) that contains `A` and all zero
objects and is stable under extensions (`IsTriangulatedClosed₂`: the middle vertex of a
distinguished triangle whose outer vertices lie in it lies in it). It is the intersection of all
such properties; `⊤` is one of them, so the intersection is over a nonempty family. Zero objects
belong to `EA` even when `A` is empty (BBD's empty `*`-product `{[0]}`).
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, 1.3.11 (i).
Catalogue: rt-con-extension-closure-subcategory. -/
def triangExtensionClosure (A : ObjectProperty C) : ObjectProperty C := fun X =>
  ∀ Q : ObjectProperty C, Q.IsClosedUnderIsomorphisms → Q.IsTriangulatedClosed₂ →
    A ≤ Q → (∀ Y : C, IsZero Y → Q Y) → Q X

end ObjectProperty

end CategoryTheory

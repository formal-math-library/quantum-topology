import Mathlib.CategoryTheory.Subobject.Limits
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Canon.CategoryTheory.Limits.Shapes.Universal

universe v u

namespace CategoryTheory

open Limits

variable {C : Type u} [Category.{v} C]

/-- A *quotient object* of `Y`: an object `Z` together with an epimorphism `π : Y ⟶ Z`. This is
data, not an isomorphism class; `Under.mk P.π` is the corresponding object of `Under Y`.

See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §1.3, Definition 1.3.5.
Catalogue: qt-def-quotient-object. -/
structure QuotientObject (Y : C) where
  /-- The object `Z`. -/
  obj : C
  /-- The epimorphism `π : Y ⟶ Z`. -/
  π : Y ⟶ obj
  /-- `π` is an epimorphism. -/
  [epi : Epi π]

/-- A *subquotient* of `Y`: a quotient object of a subobject of `Y`, i.e. a monomorphism
`i : X ⟶ Y` (the subobject `sub`) together with an epimorphism `p : X ⟶ Z` (the quotient object
`quot` of `X`). The subquotient object is `S.quot.obj`.

See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §1.3, Definition 1.3.5.
Catalogue: qt-def-subquotient. -/
structure Subquotient (Y : C) where
  /-- The subobject `X ⊂ Y`. -/
  sub : MonoOver Y
  /-- The quotient object of `X`. -/
  quot : QuotientObject (sub : C)

section Zero

variable [HasZeroMorphisms C]

/-- The *quotient* `Y/X` of `Y` by a subobject `X`, given by a monomorphism `f : X ⟶ Y`: the
quotient object of `Y` whose epimorphism is the cokernel projection `Y ⟶ cokernel f`.

See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §1.3, unnumbered (prose after
Exercise 1.3.6).
Catalogue: qt-def-quotient-by-a-subobject. -/
noncomputable def MonoOver.quotient [HasCokernels C] {Y : C} (X : MonoOver Y) :
    QuotientObject Y where
  obj := cokernel X.arrow
  π := cokernel.π X.arrow

variable [HasImages C] [HasKernels C]

/-- A composable pair `X --f--> Y --g--> Z` is *exact* (at `Y`) if `Im(f) = Ker(g)` as
subobjects of `Y`: the image subobject of `f` equals the kernel subobject of `g`.

See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §1.4, Definition 1.4.1.
Catalogue: qt-def-exact-sequence. -/
def ExactPair {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : Prop :=
  imageSubobject f = kernelSubobject g

/-- A bi-infinite sequence `⋯ → X i → X (i + 1) → ⋯` with differentials `d` is *exact* if it
is exact in every degree: for every `i : ℤ` the pair `(d i, d (i + 1))` is exact at `X (i + 1)`.

See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §1.4, Definition 1.4.1.
Catalogue: qt-def-exact-sequence. -/
def ExactSequence {X : ℤ → C} (d : ∀ i, X i ⟶ X (i + 1)) : Prop :=
  ∀ i, ExactPair (d i) (d (i + 1))

/-- A finite sequence `X₀ → X₁ → ⋯ → Xₙ` is *exact* if it is exact at every interior object
`X (i + 1)`, `i + 2 ≤ n`; nothing is asked at `X₀` and `Xₙ`.

See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §1.4, Definition 1.4.1.
Catalogue: qt-def-exact-sequence. -/
def ComposableArrows.ExactSequence {n : ℕ} (S : ComposableArrows C n) : Prop :=
  ∀ i (hi : i + 2 ≤ n), ExactPair (S.map' i (i + 1)) (S.map' (i + 1) (i + 2))

end Zero

end CategoryTheory

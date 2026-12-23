import Canon.TensorCat.Basic
import Canon.TensorCat.Grothendieck
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Braided categorifications of a ring with a distinguished basis

Tuba and Wenzl classify the braided tensor categories whose Grothendieck ring is a given
ring with a distinguished basis: the representation ring of an orthogonal or a symplectic
group, or one of the fusion rings that go with them.

* `TubaWenzl.BraidedCategorification k B`: for an algebraically closed field `k`, an abelian
  braided tensor category over `k` that is
  semisimple, together with an isomorphism from the ring with distinguished basis `B` to its
  Grothendieck ring that maps `B` onto the set of classes of the simple objects.
-/

open CategoryTheory MonoidalCategory

namespace TubaWenzl

universe w' w v u

set_option linter.checkUnivs false in
/-- A **braided categorification** over the algebraically closed field `k` of a ring `A` with a distinguished set
`B` of elements, in practice a based ring with its basis. It consists of

* an abelian category `C` with a `k`-linear structure, a tensor product and a braiding that
  is a tensor category over `k`: morphism spaces are finite dimensional, objects have finite
  length and duals, the tensor product is bilinear, and `End 𝟙 = k`;
* the condition that `C` is semisimple: every object is a direct sum of finitely many simple
  objects;
* `iso`: a ring isomorphism from `A` to the Grothendieck ring of `C` that maps `B` onto the
  set of classes of simple objects, the isomorphism and this condition forming one element
  of a subtype.

So `C` with `iso` is a categorification of `(A, B)` by a semisimple tensor category, with a
braiding. Nothing is asked of `A` and `B` beforehand: since `k` is algebraically closed, a set
with a braided categorification is the basis of a based ring.

When `A` is the representation ring of an orthogonal or symplectic group, or one of the
associated fusion rings, this is a category of orthogonal or symplectic type.

Convention: semisimple, rigid, braided, End(1) = k over algebraically closed k (k = ℂ in Tuba and Wenzl); the based ring enters as a ring with its set of basis elements, its axioms being consequences and not asked beforehand; infinitely many simple classes are allowed, as for O(N) and Sp(N).

See more: tuba-wenzl-braided p.15
See more: egno-tensor-categories p.95 -/
structure BraidedCategorification (k : Type w') [Field k] [IsAlgClosed k] {A : Type w} [Ring A] (B : Set A) where
  /-- The underlying type of objects. -/
  C : Type u
  /-- The category structure. -/
  [category : Category.{v} C]
  /-- The structure of an abelian category. -/
  [abelian : Abelian C]
  /-- The category is semisimple. -/
  [isSemisimple : TensorCat.IsSemisimple C]
  /-- The `k`-linear structure on morphisms. -/
  [linear : Linear k C]
  /-- The tensor product. -/
  [monoidal : MonoidalCategory C]
  /-- The braiding. -/
  [braided : BraidedCategory C]
  /-- The category is a tensor category over `k`. -/
  [isTensor : TensorCat.IsTensor k C]
  /-- The identification of the ring with the Grothendieck ring, which maps `B` onto the set of
  classes of the simple objects. -/
  iso : {i : A ≃+* TensorCat.GrothendieckRing C //
    i '' B = TensorCat.GrothendieckRing.simpleClasses C}

namespace BraidedCategorification

variable {k : Type w'} [Field k] [IsAlgClosed k] {A : Type w} [Ring A] {B : Set A}

instance instCategory (𝒞 : BraidedCategorification.{w', w, v, u} k B) :
    Category.{v} 𝒞.C := 𝒞.category

instance instAbelian (𝒞 : BraidedCategorification.{w', w, v, u} k B) :
    Abelian 𝒞.C := 𝒞.abelian

instance instLinear (𝒞 : BraidedCategorification.{w', w, v, u} k B) :
    Linear k 𝒞.C := 𝒞.linear

instance instMonoidalCategory (𝒞 : BraidedCategorification.{w', w, v, u} k B) :
    MonoidalCategory 𝒞.C := 𝒞.monoidal

instance instBraidedCategory (𝒞 : BraidedCategorification.{w', w, v, u} k B) :
    BraidedCategory 𝒞.C := 𝒞.braided

end BraidedCategorification

end TubaWenzl

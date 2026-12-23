/-
The split Grothendieck group of a graded bicategory as an idempotented algebra.
-/
import Canon.Bicategory.GradedDecategorification
import Canon.QuantumGroup.IdempotentedAlgebra

/-!
# The idempotented algebra `K₀` of a graded additive 2-category

Let `B` be a graded locally preadditive bicategory.  The split Grothendieck groups `K₀(a, b)` of
its categories of shifted 1-morphisms are the morphism modules of the category
`SplitGrothendieck (Shifted B)`, which is linear over the Laurent polynomials `ℤ[T;T⁻¹]`, the
variable acting by the grading shift.  Here these modules are assembled: `K₀` is their direct
sum over all pairs of objects, with the product that extends the composition maps and vanishes
on pairs of summands whose middle objects differ, and with the classes `[1_a]` of the identity
1-morphisms.  It is a non-unital algebra over `ℤ[T;T⁻¹]` in which the `[1_a]` are pairwise
orthogonal idempotents.  It comes with the sets `[Ḃ]` of classes of indecomposable 1-morphisms,
one class from each orbit of such classes under the grading shifts.

## Main definitions

* `CategoryTheory.Bicategory.SplitGrothendieck.Total B`: the direct sum of the groups
  `K₀(a, b)`.
* `CategoryTheory.Bicategory.SplitGrothendieck.Total.ofHom`: the inclusions of the summands
  `K₀(a, b)`.
* `CategoryTheory.Bicategory.SplitGrothendieck.Total.indecomposableClasses`: the classes of the
  indecomposable 1-morphisms.
* `CategoryTheory.Bicategory.SplitGrothendieck.Total.idempotentedAlgebra`: the product, the
  family of idempotents `[1_a]` and the collection of the sets `[Ḃ]` of the idempotented algebra
  `K₀`.
* `CategoryTheory.Bicategory.SplitGrothendieck.Total.idempotentedAlgebra.nonUnitalRing`: `K₀`
  as a non-unital ring, with that product.
* `CategoryTheory.Bicategory.SplitGrothendieck.Total.idempotentedAlgebra.idem`: the idempotents
  `[1_a]`.
* `CategoryTheory.Bicategory.SplitGrothendieck.Total.idempotentedAlgebra.IsIndecomposableBasis`:
  the condition of being one of the sets `[Ḃ]`.
-/

namespace CategoryTheory.Bicategory

universe w v u

open Bicategory Idempotents KTheory Limits

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

namespace SplitGrothendieck

variable (B : Type u) [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]

/-- The underlying module of the algebra `K₀` of a graded bicategory `B`: the direct sum, over
all pairs of objects `(a, b)`, of the split Grothendieck groups `K₀(a, b)` of the completed
categories of shifted 1-morphisms from `a` to `b`; the first object of the pair is the source
and the second the target of the 1-morphisms of the summand. -/
abbrev Total : Type _ :=
  DirectSum (B × B) fun p =>
    (mk (Shifted.mk p.1) : SplitGrothendieck (Shifted B)) ⟶ mk (Shifted.mk p.2)

namespace Total

/-- The composition maps of the split Grothendieck groups of a graded bicategory, written as
products: the map `K₀(b, c) × K₀(a, b) → K₀(a, c)`, `(x, y) ↦ x y`, bilinear over the Laurent
polynomials, which is induced by composition of 1-morphisms with `y` applied first. -/
noncomputable def comp (a b c : B) :
    ((mk (Shifted.mk b) : SplitGrothendieck (Shifted B)) ⟶ mk (Shifted.mk c))
      →ₗ[LaurentPolynomial ℤ]
        ((mk (Shifted.mk a) : SplitGrothendieck (Shifted B)) ⟶ mk (Shifted.mk b))
          →ₗ[LaurentPolynomial ℤ]
            ((mk (Shifted.mk a) : SplitGrothendieck (Shifted B)) ⟶ mk (Shifted.mk c)) :=
  (Linear.comp (mk (Shifted.mk a) : SplitGrothendieck (Shifted B)) (mk (Shifted.mk b))
    (mk (Shifted.mk c))).flip

variable [DecidableEq B]

/-- The inclusion of the summand `K₀(a, b)` into the algebra `K₀` of a graded bicategory, linear
over the Laurent polynomials. -/
noncomputable def ofHom (a b : B) :
    ((mk (Shifted.mk a) : SplitGrothendieck (Shifted B)) ⟶ mk (Shifted.mk b))
      →ₗ[LaurentPolynomial ℤ] Total B :=
  DirectSum.lof (LaurentPolynomial ℤ) (B × B)
    (fun p : B × B =>
      (mk (Shifted.mk p.1) : SplitGrothendieck (Shifted B)) ⟶ mk (Shifted.mk p.2)) (a, b)

/-- The classes in the algebra `K₀` of a graded locally preadditive bicategory `B` of the
indecomposable 1-morphisms: the elements of the summands `K₀(a, b)` that are the class of an
indecomposable object of the category of shifted 1-morphisms from `a` to `b`, completed by
formal finite direct sums and images of idempotents.  An object is indecomposable when it is
not zero and is not the direct sum of two nonzero objects. -/
def indecomposableClasses : Set (Total B) :=
  {x | ∃ (a b : B) (P : Karoubi (Mat_ ((Shifted.mk a : Shifted B) ⟶ Shifted.mk b))),
    Indecomposable P ∧ x = ofHom B a b (SplitK0.of P)}

/-- The split Grothendieck group `K₀` of a graded locally preadditive bicategory `B` as an
idempotented algebra over the Laurent polynomials `ℤ[T;T⁻¹]` with its sets `[Ḃ]` of classes of
indecomposable 1-morphisms: the triple of its product, its family of idempotents and the
collection of these sets.  The underlying module is the direct sum `K₀ = ⨁ K₀(a, b)`, over all
pairs of objects `(a, b)`, of the split Grothendieck groups of the categories of shifted
1-morphisms from `a` to `b`, completed by formal finite direct sums and images of idempotents;
the variable `T` acts on each summand by the grading shift by one.

The first component is the product, a map `K₀ × K₀ → K₀` that is bilinear over `ℤ[T;T⁻¹]` and
given on the summands as follows.  For `x` in `K₀(b, c)` and `y` in `K₀(a, b')` the product
`x y` is the element of `K₀(a, c)` given by the composition map, which is induced by composition
of 1-morphisms with `y` applied first, when `b' = b`, and it is `0` when `b' ≠ b`.  The second
component is the family of the classes `[1_a]` of the identity 1-morphisms, with no grading
shift, each in its summand `K₀(a, a)`.

The third component is the collection of the sets `[Ḃ]`.  The source takes a set `Ḃ` of
indecomposable 1-morphisms with exactly one representative of each isomorphism class of
indecomposables up to grading shift, and `[Ḃ]` is the set of their classes; it depends on the
choice of the shifts, so that its elements are determined up to powers of `T`.  Accordingly a
set `S` of elements of `K₀` belongs to the collection when its elements are classes of
indecomposable 1-morphisms, and the class of every indecomposable 1-morphism is `T ^ t • s` for
exactly one element `s` of `S` and some integer `t`: the set `S` holds exactly one class from
each orbit of classes of indecomposables under the powers of `T`.  Where the classes of
indecomposable 1-morphisms are not zero and determine them up to isomorphism and grading shift,
as in `U̇`, the set `[Ḃ]` of the classes of the source's representatives is such a set.

The product is associative, so that `K₀` is a non-unital algebra over `ℤ[T;T⁻¹]`
(`CategoryTheory.Bicategory.SplitGrothendieck.Total.idempotentedAlgebra.nonUnitalRing`), and the
`[1_a]` are pairwise orthogonal idempotents, `[1_a] [1_b] = 0` for `a ≠ b`, with `[1_c] x [1_a]` the
component of `x` in `K₀(a, c)`.  The source's case is the graded 2-category `U` of a root datum,
whose objects are the weights and whose completion by grading shifts, finite direct sums and
images of idempotents is `U̇`: there this is the idempotented algebra `K₀(U̇)` with its
idempotents `[1_λ]` and its sets `[Ḃ]`.  That each of these sets is a basis of `K₀(U̇)` is a
theorem of the source about `U̇`, which is not part of this definition.

See more: khovanov-lauda-iii p.42
See more: khovanov-lauda-iii p.43
See more: khovanov-lauda-iii p.4
See more: khovanov-lauda-iii p.43
See more: khovanov-lauda-iii p.42
Convention: for any graded bicategory in place of the `U` completed to `U̇`; triple: product, classes of the `1_λ`, the sets with one class from each orbit of classes of indecomposables under powers of `q`, as the classes of a `Ḃ` are when classes tell these apart; `x y` is `x ∘ y`; being a basis is a theorem. -/
noncomputable def idempotentedAlgebra :
    (Total B →ₗ[LaurentPolynomial ℤ] Total B →ₗ[LaurentPolynomial ℤ] Total B) × (B → Total B) ×
      Set (Set (Total B)) :=
  (QuantumGroup.HomSum.mul (LaurentPolynomial ℤ) (comp B),
    fun a => ofHom B a a (𝟙 (mk (Shifted.mk a) : SplitGrothendieck (Shifted B))),
    {S | S ⊆ indecomposableClasses B ∧ ∀ c ∈ indecomposableClasses B,
      ∃! s, s ∈ S ∧ ∃ t : ℤ, (LaurentPolynomial.T t : LaurentPolynomial ℤ) • s = c})

namespace idempotentedAlgebra

/-- The product of `K₀` as a map on the direct sum of the groups `K₀(a, b)` that is bilinear
over the Laurent polynomials: the first component of the idempotented algebra. -/
noncomputable def mulHom :
    Total B →ₗ[LaurentPolynomial ℤ] Total B →ₗ[LaurentPolynomial ℤ] Total B :=
  (idempotentedAlgebra B).1

/-- The algebra `K₀` of a graded locally preadditive bicategory as a ring without unit: the
direct sum of the groups `K₀(a, b)` with the product of the idempotented algebra, which is
associative because composition is. -/
noncomputable instance nonUnitalRing : NonUnitalRing (Total B) :=
  { (inferInstance : AddCommGroup (Total B)) with
    mul := fun x y => mulHom B x y
    left_distrib := fun x y z => map_add (mulHom B x) y z
    right_distrib := fun x y z => LinearMap.map_add₂ (mulHom B) x y z
    zero_mul := fun x => LinearMap.map_zero₂ (mulHom B) x
    mul_zero := fun x => map_zero (mulHom B x)
    mul_assoc := fun x y z => QuantumGroup.HomSum.mul_assoc (LaurentPolynomial ℤ) (comp B)
      (fun _ _ _ _ x y z => (Category.assoc z y x).symm) x y z }

/-- Laurent polynomials move out of the left factor of a product of `K₀`. -/
instance isScalarTower : IsScalarTower (LaurentPolynomial ℤ) (Total B) (Total B) :=
  ⟨fun p x y => LinearMap.map_smul₂ (mulHom B) p x y⟩

/-- Laurent polynomials move out of the right factor of a product of `K₀`. -/
instance smulCommClass : SMulCommClass (LaurentPolynomial ℤ) (Total B) (Total B) :=
  ⟨fun p x y => (map_smul (mulHom B x) p y).symm⟩

/-- The idempotent `[1_a]` of the algebra `K₀` of a graded locally preadditive bicategory `B`,
for an object `a`: the class of the identity 1-morphism of `a`, with no grading shift, as an
element of the summand `K₀(a, a)`; the member at `a` of the family of idempotents of the
idempotented algebra. -/
noncomputable def idem (a : B) : Total B :=
  (idempotentedAlgebra B).2.1 a

/-- The set `S` of elements of the algebra `K₀` of a graded locally preadditive bicategory `B`
is one of its sets `[Ḃ]` of classes of indecomposable 1-morphisms: it consists of such classes
and holds exactly one class from each of their orbits under the powers of `T`; a member of the
third component of the idempotented algebra.  The source names `[Ḃ]` a basis, which it is for
the 2-category `U̇`; no linear independence is part of this condition. -/
def IsIndecomposableBasis (S : Set (Total B)) : Prop :=
  S ∈ (idempotentedAlgebra B).2.2

end idempotentedAlgebra

end Total

end SplitGrothendieck

end CategoryTheory.Bicategory

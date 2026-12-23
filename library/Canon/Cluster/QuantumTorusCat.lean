/-
The category of quantum torus algebras of feeds (Fock and Goncharov).
-/
import Canon.Lemmas.Cluster.ScaledSkew
import Canon.Lemmas.Cluster.XMutationModel
import Canon.Lemmas.QuantumTorus.AntiInvolution
import Canon.Lemmas.RingTheory.SubtractionFreeClosure
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.CategoryTheory.FintypeCat

/-!
# The category of quantum torus algebras

Fock and Goncharov attach to a feed `i = (I, ε, d)` its quantum torus algebra: the `*`-algebra
over `ℚ` with invertible generators `X k`, for `k` in `I`, and a central invertible
`q ^ (1 / N)`, where `N` is the least common multiple of the `d k`, in which
`q ^ (-ε̂ k l) * X k * X l = q ^ (-ε̂ l k) * X l * X k` for `ε̂ k l = ε k l / d l`. It is an Ore
domain, and the quantum torus algebras are the objects of a category `QTor*` whose morphisms are
the subtraction-free homomorphisms of `*`-algebras between their skew fields of fractions. The
quantum mutations of cluster varieties are isomorphisms of this category.

The quantum torus algebra of a feed is here the quantum torus `Skein.QuantumTorus` of the lattice
`ℤ ^ I`, over the ring `ℚ[T;T⁻¹]` of Laurent polynomials in `T = q ^ (1 / N)`, for the form with
Gram matrix `N * ε̂`.

## Main definitions

* `Cluster.Feed.SkewField i`: the skew field of fractions of the quantum torus algebra of the
  feed `i`, with its elements `Cluster.Feed.SkewField.X i k` and `Cluster.Feed.SkewField.qRoot i`
  and its involution `Cluster.Feed.SkewField.star i`.
* `Cluster.Feed.SkewField.subtractionFree i`: the subtraction-free elements of the skew field.
* `Cluster.Feed.TorusHom i j`: the subtraction-free homomorphisms of `*`-algebras from the
  skew field of the feed `i` to that of the feed `j`.
* `Cluster.QuantumTorusCat`: the feeds, the objects of the category `QTor*`, with the category
  structure `Cluster.QuantumTorusCat.category`; `Cluster.QuantumTorusCat.of i` is the object of
  a feed `i`.
-/

noncomputable section

namespace Cluster

open LaurentPolynomial MulOpposite CategoryTheory

namespace Feed

variable {I J : Type*} [Finite I] [Finite J]

/-- The variable `T` of the ring `ℚ[T;T⁻¹]` of Laurent polynomials with rational coefficients,
as a unit. It stands for the root `q ^ (1 / N)` of the quantum parameter. -/
def laurentRoot : ℚ[T;T⁻¹]ˣ :=
  ⟨T 1, T (-1), by rw [← T_add, add_neg_cancel, T_zero], by rw [← T_add, neg_add_cancel, T_zero]⟩

/-- The form of the feed `i = (I, ε, d)` on the lattice `ℤ ^ I`: the biadditive form whose Gram
matrix in the standard basis has the integer entries `N * ε̂ k l = ε k l * (N / d l)`, where
`ε̂ k l = ε k l / d l` and `N` is the least common multiple of the `d k`. -/
def torusForm (i : Feed I) : (I → ℤ) →+ (I → ℤ) →+ ℤ :=
  @TorusModel.form I (Fintype.ofFinite I) (Matrix.of (QuantumTorus.scaledSkew i))

/-- The form of a feed is alternating, as the matrix `ε̂` is skew-symmetric. -/
theorem torusForm_self (i : Feed I) (x : I → ℤ) : i.torusForm x x = 0 :=
  @XMutationModel.torusForm_self I (Fintype.ofFinite I) _
    (fun k l => QuantumTorus.scaledSkew_antisymm i k l) x

/-- The skew field of fractions of the quantum torus algebra of the feed `i = (I, ε, d)` over
`ℚ`. The quantum torus algebra is the quantum torus of the lattice `ℤ ^ I` with the form
`torusForm i`, over the Laurent polynomials `ℚ[T;T⁻¹]` in `T = q ^ (1 / N)`: its generators
`e a` are a basis over `ℚ[T;T⁻¹]` and `e a * e b = T ^ (torusForm i a b) • e (a + b)`. It is an
Ore domain, and this is its skew field of fractions. -/
abbrev SkewField (i : Feed I) : Type _ :=
  Skein.QuantumTorus.FractionField ℚ[T;T⁻¹] laurentRoot i.torusForm

namespace SkewField

open Classical in
/-- The generator `X k` of the quantum torus algebra of a feed, in its skew field of fractions:
the image of the generator attached to the `k`-th vector of the standard basis of `ℤ ^ I`. -/
def X (i : Feed I) (k : I) : i.SkewField :=
  Skein.QuantumTorus.toFractionField laurentRoot i.torusForm
    (Skein.QuantumTorus.e laurentRoot i.torusForm (Pi.single k 1))

/-- The element `q ^ (1 / N)` of the skew field of fractions of the quantum torus algebra of a
feed: the image of the variable `T`. -/
def qRoot (i : Feed I) : i.SkewField :=
  algebraMap ℚ[T;T⁻¹] i.SkewField (T 1)

/-- The involution `*` of the skew field of fractions of the quantum torus algebra of a feed, as
a ring homomorphism into the opposite ring, so that `*(x * y) = (*y) * (*x)`. It fixes the
generators `e a` of the quantum torus algebra, among them every `X k`, and it acts on the
scalars `ℚ[T;T⁻¹]` by the automorphism sending `T` to `T⁻¹`, so that it sends `q ^ (1 / N)` to
its inverse. -/
def star (i : Feed I) : i.SkewField →+* i.SkewFieldᵐᵒᵖ :=
  Skein.QuantumTorus.FractionField.antiHom
    ((invert : ℚ[T;T⁻¹] ≃ₐ[ℚ] ℚ[T;T⁻¹]) : ℚ[T;T⁻¹] →+* ℚ[T;T⁻¹])
    (invert : ℚ[T;T⁻¹] ≃ₐ[ℚ] ℚ[T;T⁻¹]).injective (invert_T 1) i.torusForm_self

/-- The subtraction-free elements of the skew field of fractions of the quantum torus algebra of
a feed: the elements obtained from the generators `X k` and from `q ^ (1 / N)` by additions,
multiplications and inversions. They form the smallest subset that contains every `X k` and
`q ^ (1 / N)` and is closed under sums, products and inverses. -/
def subtractionFree (i : Feed I) : Set i.SkewField :=
  DivisionRing.subtractionFreeClosure (Set.range (X i) ∪ {qRoot i})

end SkewField

/-- The morphisms of the category `QTor*` from the quantum torus algebra of the feed `i` to that
of the feed `j`: the ring homomorphisms `φ` from the skew field of fractions of the first to
that of the second that commute with the involutions, `φ (*x) = *(φ x)`, and are
subtraction-free, in that they send subtraction-free elements to subtraction-free elements. -/
def TorusHom (i : Feed I) (j : Feed J) : Type _ :=
  {φ : i.SkewField →+* j.SkewField //
    (∀ x, SkewField.star j (φ x) = op (φ (SkewField.star i x).unop)) ∧
      Set.MapsTo φ (SkewField.subtractionFree i) (SkewField.subtractionFree j)}

/-- The ring homomorphism of the skew fields of fractions that underlies a morphism of the
category `QTor*`. -/
def TorusHom.toRingHom {i : Feed I} {j : Feed J} (f : TorusHom i j) :
    i.SkewField →+* j.SkewField :=
  f.1

end Feed

/-- The objects of the category `QTor*`: the feeds `(I, ε, d)`, each with its finite index set
`I`. The feed stands for its quantum torus algebra. -/
def QuantumTorusCat : Type 1 :=
  Σ I : FintypeCat.{0}, Feed I

/-- The object of the category `QTor*` given by a feed on a finite type `I`: its quantum torus
algebra. -/
abbrev QuantumTorusCat.of {I : Type} [Finite I] (i : Feed I) : QuantumTorusCat :=
  ⟨FintypeCat.of I, i⟩

/-- The category `QTor*` of Fock and Goncharov. Its objects are the quantum torus algebras of
the feeds `i = (I, ε, d)`: a finite set `I`, an integer matrix `ε` and positive integers `d k`
such that the matrix `ε̂ k l = ε k l / d l` is skew-symmetric. With `N` the least common multiple
of the `d k`, equal to `1` if `I` is empty, the quantum torus algebra of `i` is the `*`-algebra
over `ℚ` generated by `X k` and `(X k)⁻¹`, for `k` in `I`, and by a central invertible element
`q ^ (1 / N)`, with the relations `q ^ (-ε̂ k l) * X k * X l = q ^ (-ε̂ l k) * X l * X k`, where
`q ^ r` is the power of `q ^ (1 / N)` of exponent `N * r`; its involution `*` reverses products,
fixes every `X k` and sends `q ^ (1 / N)` to its inverse. It is an Ore domain. A morphism from
the quantum torus algebra of `i` to that of `j` is a homomorphism of `*`-algebras over `ℚ` from
the skew field of fractions of the first to that of the second that is subtraction-free: it
sends every element obtained from the generators and from `q ^ (1 / N)` by additions,
multiplications and inversions to such an element. Morphisms are composed as maps.

See more: fock-goncharov-quantum-dilogarithm p.14
Convention: an object is a feed, given with its index set in `Type`; its quantum torus algebra is the quantum torus `Skein.QuantumTorus` of the lattice `ℤ ^ I` over `ℚ[T;T⁻¹]`, with `T` for `q ^ (1 / N)` and the form with Gram matrix `N * ε̂`, so that `X k * X l = T ^ (2 * N * ε̂ k l) • (X l * X k)`; a morphism is a ring homomorphism of the skew fields of fractions, which is linear over `ℚ` and need not fix `q ^ (1 / N)`; the involution is given as a ring homomorphism to the opposite ring. -/
instance QuantumTorusCat.category : Category QuantumTorusCat where
  Hom A B := Feed.TorusHom A.2 B.2
  id A := ⟨RingHom.id _, fun _ => rfl, Set.mapsTo_id _⟩
  comp f g := ⟨g.1.comp f.1, fun x => by
    rw [RingHom.comp_apply, g.2.1, f.2.1, unop_op, RingHom.comp_apply], g.2.2.comp f.2.2⟩

end Cluster

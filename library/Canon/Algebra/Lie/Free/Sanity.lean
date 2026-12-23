import Canon.Algebra.Lie.Free
import Mathlib.Algebra.Polynomial.AlgebraMap
import Canon.Aliases.AlgebraC

namespace FreeLieSanity

open Polynomial

/-- The free associative unital `R`-algebra on a single
generator `x` is the ordinary (commutative) polynomial ring `R[x]`, by an `R`-algebra isomorphism
sending the generator to `X`. -/
theorem freeAlgebra_unit_equiv_polynomial (R : Type*) [CommSemiring R] :
    ∃ e : FreeAlgebra R Unit ≃ₐ[R] R[X], e (FreeAlgebra.ι R ()) = X := by
  refine ⟨AlgEquiv.ofAlgHom (FreeAlgebra.lift R fun _ => (X : R[X]))
    (aeval (FreeAlgebra.ι R ())) ?_ ?_, ?_⟩
  · apply Polynomial.algHom_ext
    simp
  · apply FreeAlgebra.hom_ext
    funext u
    simp
  · simp

/-- Agreement of Mathlib's `FreeAlgebra` with Hazewinkel's `Ass_Y`, by the printed clauses.
(1) Freeness: for every associative `R`-algebra `B` with unit (a `Semiring` with an `R`-algebra
structure) and every map `f : Y → B`, exactly one homomorphism of associative `R`-algebras
`FreeAlgebra R Y →ₐ[R] B` extends `f` along the natural map `FreeAlgebra.ι R`.
(2) The elements are the noncommutative, associative polynomials in the elements of `Y`: an
`R`-algebra isomorphism onto the monoid algebra of the free monoid on `Y` (the free `R`-module on
the associative words) sends each generator to its one-letter word.
Not claimed here: Hazewinkel's presentation `(A ⊕ Al_Y)/J` and the grading by word length. The
ring is any commutative semiring, wider than the source's commutative ring.
See more: Hazewinkel, *Formal groups and applications*, §14.4, (14.4.5)–(14.4.6).
Catalogue: ht-def-free-associative-algebra. -/
theorem freeAlgebra_agrees_hazewinkel (R Y : Type*) [CommSemiring R] :
    (∀ (B : Type*) [Semiring B] [Algebra R B] (f : Y → B),
      ∃! φ : FreeAlgebra R Y →ₐ[R] B, ∀ y, φ (FreeAlgebra.ι R y) = f y) ∧
    ∃ e : FreeAlgebra R Y ≃ₐ[R] MonoidAlgebra R (FreeMonoid Y),
      ∀ y, e (FreeAlgebra.ι R y) = MonoidAlgebra.single (FreeMonoid.of y) 1 := by
  refine ⟨fun B _ _ f => ⟨FreeAlgebra.lift R f, fun y => by simp, fun φ hφ => ?_⟩,
    FreeAlgebra.equivMonoidAlgebraFreeMonoid, fun y => ?_⟩
  · exact (FreeAlgebra.lift_unique (f := f) (g := φ)).mp (funext hφ)
  · simp [FreeAlgebra.equivMonoidAlgebraFreeMonoid]

/-- Agreement of Mathlib's `FreeLieAlgebra` with Hazewinkel's `L_Y = Al_Y / I`, by the printed
clauses. Write `π = FreeLieAlgebra.mk R` for the quotient map from the free non-associative
algebra `Al_Y = FreeNonUnitalNonAssocAlgebra R Y`; it is `R`-linear.
(1) `π` is onto. (2) It turns the product of `Al_Y` into the bracket. (3) It kills every `a · a`.
(4) It kills every Jacobi element `a(bc) + b(ca) + c(ab)`. So its kernel is an ideal of `Al_Y`
that contains Hazewinkel's ideal `I`. (5) It sends each generator of `Al_Y` to the generator
`FreeLieAlgebra.of R y`. (6) Freeness: for every Lie algebra `L` over `R` and every map
`f : Y → L`, exactly one morphism of `R`-Lie algebras extends `f`.
Not claimed here: that the kernel of `π` is exactly `I`. That follows from (2), (5) and (6)
applied to the Lie algebra `Al_Y / I`, but it is not formalised in this theorem.
See more: Hazewinkel, *Formal groups and applications*, §14.4, (14.4.7)–(14.4.8).
Catalogue: ht-def-free-lie-algebra. -/
theorem freeLieAlgebra_agrees_hazewinkel (R Y : Type*) [CommRing R] :
    Function.Surjective (fun a : FreeNonUnitalNonAssocAlgebra R Y =>
      (FreeLieAlgebra.mk R a : FreeLieAlgebra R Y)) ∧
    (∀ a b : FreeNonUnitalNonAssocAlgebra R Y,
      (FreeLieAlgebra.mk R (a * b) : FreeLieAlgebra R Y) =
        ⁅(FreeLieAlgebra.mk R a : FreeLieAlgebra R Y),
          (FreeLieAlgebra.mk R b : FreeLieAlgebra R Y)⁆) ∧
    (∀ a : FreeNonUnitalNonAssocAlgebra R Y,
      (FreeLieAlgebra.mk R (a * a) : FreeLieAlgebra R Y) = 0) ∧
    (∀ a b c : FreeNonUnitalNonAssocAlgebra R Y,
      (FreeLieAlgebra.mk R (a * (b * c) + b * (c * a) + c * (a * b)) : FreeLieAlgebra R Y) = 0) ∧
    (∀ y : Y, (FreeLieAlgebra.mk R (FreeNonUnitalNonAssocAlgebra.of R y) : FreeLieAlgebra R Y) =
      FreeLieAlgebra.of R y) ∧
    ∀ (L : Type*) [LieRing L] [LieAlgebra R L] (f : Y → L),
      ∃! φ : FreeLieAlgebra R Y →ₗ⁅R⁆ L, ∀ y, φ (FreeLieAlgebra.of R y) = f y := by
  have hmul : ∀ a b : FreeNonUnitalNonAssocAlgebra R Y,
      (FreeLieAlgebra.mk R (a * b) : FreeLieAlgebra R Y) =
        ⁅(FreeLieAlgebra.mk R a : FreeLieAlgebra R Y),
          (FreeLieAlgebra.mk R b : FreeLieAlgebra R Y)⁆ :=
    fun _ _ => rfl
  refine ⟨fun q => Quot.mk_surjective q, hmul, fun a => ?_, fun a b c => ?_, fun _ => rfl,
    fun L _ _ f => ⟨FreeLieAlgebra.lift R f, fun y => FreeLieAlgebra.lift_of_apply f y,
      fun φ hφ => (FreeLieAlgebra.lift_unique (f := f) (g := φ)).mp (funext hφ)⟩⟩
  · rw [hmul]
    exact lie_self _
  · exact lie_jacobi (FreeLieAlgebra.mk R a : FreeLieAlgebra R Y)
      (FreeLieAlgebra.mk R b : FreeLieAlgebra R Y) (FreeLieAlgebra.mk R c : FreeLieAlgebra R Y)

end FreeLieSanity

namespace AliasAgreement.AlgebraC
open CategoryTheory
universe u

/-- Agreement with Mathlib, restated from `Canon/Aliases`.
Node: ht-def-free-magma. -/
theorem freeMagma_agreement {X N : Type*} [Mul N] (f : X → N) :
    (∃! φ : FreeMagma X →ₙ* N, ∀ x, φ (FreeMagma.of x) = f x) ∧
    FreeMagma.lift f ∘ FreeMagma.of = f ∧
    (∀ x : X, (FreeMagma.of x).length = 1) ∧
    (∀ u v : FreeMagma X, (u * v).length = u.length + v.length) ∧
    (∀ w : FreeMagma X, 1 < w.length → ∃! p : FreeMagma X × FreeMagma X, p.1 * p.2 = w) := by
  first
  | exact Aliases.AlgebraC.freeMagma_agreement
      (f := f)
  | exact Aliases.AlgebraC.freeMagma_agreement
      (f := f) ..
  | (apply Aliases.AlgebraC.freeMagma_agreement <;> assumption)

end AliasAgreement.AlgebraC

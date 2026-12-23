import Canon.Algebra.Lie.Free

namespace FreeAlgebraWideningProbe

/-- `ℕ` is not a ring: no natural number `n` has `1 + n = 0`. So `ℕ` lies outside the source's
standing assumption of a commutative ring.
Catalogue: ht-def-free-associative-algebra. -/
theorem nat_one_has_no_additive_inverse : ¬ ∃ n : ℕ, 1 + n = 0 := by
  rintro ⟨n, hn⟩
  omega

/-- Over `ℕ`, outside the source's regime, `FreeAlgebra ℕ X` is still free: every map from `X` to
an associative unital `ℕ`-algebra (a semiring) extends uniquely along `FreeAlgebra.ι ℕ`.
Catalogue: ht-def-free-associative-algebra. -/
theorem freeAlgebra_nat_existsUnique_lift {X B : Type*} [Semiring B] (f : X → B) :
    ∃! φ : FreeAlgebra ℕ X →ₐ[ℕ] B, ∀ x, φ (FreeAlgebra.ι ℕ x) = f x := by
  refine ⟨FreeAlgebra.lift ℕ f, fun x => by simp, fun φ hφ => ?_⟩
  exact (FreeAlgebra.lift_unique (f := f) (g := φ)).mp (funext hφ)

/-- Over `ℕ`, outside the source's regime, `FreeAlgebra ℕ X` still has the associative words as
a basis: it is isomorphic to the monoid semiring of the free monoid on `X`, generators to
one-letter words.
Catalogue: ht-def-free-associative-algebra. -/
theorem freeAlgebra_nat_equiv_words (X : Type*) :
    ∃ e : FreeAlgebra ℕ X ≃ₐ[ℕ] MonoidAlgebra ℕ (FreeMonoid X),
      ∀ x, e (FreeAlgebra.ι ℕ x) = MonoidAlgebra.single (FreeMonoid.of x) 1 :=
  ⟨FreeAlgebra.equivMonoidAlgebraFreeMonoid, fun x => by
    simp [FreeAlgebra.equivMonoidAlgebraFreeMonoid]⟩

end FreeAlgebraWideningProbe

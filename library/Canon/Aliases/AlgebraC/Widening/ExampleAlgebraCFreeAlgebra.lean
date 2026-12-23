import Mathlib.Algebra.FreeNonUnitalNonAssocAlgebra

namespace AliasesAlgebraCFreeAlgebra

/-- Over `ℤ` on `Fin 2` there are `x`, `y` (the proof takes `of ℤ 0`, `of ℤ 1`) whose products
differ: the free algebra is not associative, since the basis words `(x y) x` and `x (y x)` of
the free magma are distinct.
Catalogue: ht-def-free-algebra-2. -/
theorem freeNonUnitalNonAssocAlgebra_not_assoc_int :
    ∃ x y : FreeNonUnitalNonAssocAlgebra ℤ (Fin 2), (x * y) * x ≠ x * (y * x) := by
  refine ⟨FreeNonUnitalNonAssocAlgebra.of ℤ 0, FreeNonUnitalNonAssocAlgebra.of ℤ 1, ?_⟩
  change MonoidAlgebra.single (FreeMagma.of 0) (1 : ℤ) * MonoidAlgebra.single (FreeMagma.of 1) 1 *
      MonoidAlgebra.single (FreeMagma.of 0) 1 ≠
    MonoidAlgebra.single (FreeMagma.of 0) 1 *
      (MonoidAlgebra.single (FreeMagma.of 1) 1 * MonoidAlgebra.single (FreeMagma.of 0) 1)
  simp only [MonoidAlgebra.single_mul_single, mul_one]
  rw [Ne, MonoidAlgebra.single_left_inj one_ne_zero]
  decide

/-- Freeness over a ring `A` that need not be commutative: for every set `X`, every non-unital
non-associative `A`-algebra `B` (scalars commuting and associating with the product) and every
map `f : X → B`, there is exactly one non-unital `A`-algebra map from the free algebra on `X` to
`B` that extends `f` along the generators `of A`.
Catalogue: ht-def-free-algebra-2. -/
theorem freeNonUnitalNonAssocAlgebra_existsUnique_lift_ring {A X B : Type*} [Ring A]
    [NonUnitalNonAssocSemiring B] [Module A B] [IsScalarTower A B B] [SMulCommClass A B B]
    (f : X → B) :
    ∃! F : FreeNonUnitalNonAssocAlgebra A X →ₙₐ[A] B,
      ∀ x, F (FreeNonUnitalNonAssocAlgebra.of A x) = f x := by
  refine ⟨FreeNonUnitalNonAssocAlgebra.lift A f,
    FreeNonUnitalNonAssocAlgebra.lift_of_apply A f, fun F hF => ?_⟩
  exact FreeNonUnitalNonAssocAlgebra.hom_ext A fun x => by
    rw [hF, FreeNonUnitalNonAssocAlgebra.lift_of_apply]

end AliasesAlgebraCFreeAlgebra

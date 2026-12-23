import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Module.Submodule.Defs

/-!
# The invariant part of a module over an algebra with a counit

Let `A` be an algebra over a commutative ring `R` with a counit `ε : A → R`, a homomorphism of
`R`-algebras, and let `W` be a left `A`-module.  The invariant part `Inv(W)` of `W` consists of
the elements `w` of `W` on which every `x` in `A` acts as the scalar `ε(x)`.
-/

/-- The invariant part `Inv(W)` of a left module `W` over an `R`-algebra `A` with a counit
`ε : A → R`, a homomorphism of `R`-algebras: the `R`-submodule of the elements `w` of `W` with
`x • w = ε(x) • w` for every `x` in `A`.  For `A = U_h`, the `h`-adic quantized enveloping
algebra over `R = ℚ⟦h⟧` with its counit, this is the invariant part of a left `U_h`-module `W`;
for a subset `X` of `W`, the set `Inv(X)` is the intersection of `Inv(W)` with `X`.
See more: habiro-unified-wrt p.16 -/
def AlgHom.invariantPart {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (ε : A →ₐ[R] R) (W : Type*) [AddCommMonoid W] [Module R W] [Module A W]
    [IsScalarTower R A W] : Submodule R W where
  carrier := {w | ∀ x : A, x • w = ε x • w}
  add_mem' hv hw x := by rw [smul_add, smul_add, hv x, hw x]
  zero_mem' x := by rw [smul_zero, smul_zero]
  smul_mem' r w hw x := by rw [smul_comm x r w, hw x, smul_comm r (ε x) w]

import Canon.KTheory.SplitK0
import Canon.Lemmas.KTheory.SplitK0
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.CategoryTheory.Shift.Basic

/-!
# The action of Laurent polynomials on the split Grothendieck group of a category with shift

For an additive category `C` with a shift by `ℤ` whose shift functors are additive, the split
Grothendieck group `KTheory.SplitK0 C` is a module over the ring `ℤ[T;T⁻¹]` of Laurent
polynomials: `T ^ n • [X] = [X⟦n⟧]`.

## Main definitions

* `KTheory.SplitK0.laurentAction C`: the ring homomorphism from the Laurent polynomials to the
  endomorphisms of `SplitK0 C`.
* the `Module (LaurentPolynomial ℤ) (SplitK0 C)` instance.
-/

universe v u

open CategoryTheory CategoryTheory.Limits

namespace KTheory

variable (C : Type u) [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]

/-- The integers act on the split Grothendieck group through the shift functors: `n` acts by
the homomorphism induced by `⟦n⟧`, which sends `[X]` to `[X⟦n⟧]`. -/
noncomputable def SplitK0.shiftHom : Multiplicative ℤ →* AddMonoid.End (SplitK0 C) where
  toFun n := SplitK0.map (shiftFunctor C n.toAdd)
  map_one' := (SplitK0.map_congr (shiftFunctorZero C ℤ)).trans SplitK0.map_id
  map_mul' m n :=
    (SplitK0.map_congr (shiftFunctorAdd' C n.toAdd m.toAdd (m * n).toAdd (add_comm _ _))).trans
      (SplitK0.map_comp _ _)

/-- The action of the Laurent polynomials with integer coefficients on the split Grothendieck
group of an additive category with a shift by `ℤ`: the ring homomorphism to the endomorphisms
of `SplitK0 C` that sends the variable `T` to the homomorphism induced by the shift `⟦1⟧`, so
that `T ^ n` sends `[X]` to `[X⟦n⟧]`.

Convention: the variable `T` of the Laurent polynomials is the variable `q` of the sources and acts by the shift by `1`; `T ^ n` sends the class of `X` to the class of `X⟦n⟧`.

See more: lauda-intro-diagrammatic-sl2 p.18
See more: khovanov-lauda-i p.26 -/
noncomputable def SplitK0.laurentAction : LaurentPolynomial ℤ →+* AddMonoid.End (SplitK0 C) :=
  (AddMonoidAlgebra.lift ℤ (AddMonoid.End (SplitK0 C)) ℤ (SplitK0.shiftHom C)).toRingHom

noncomputable instance SplitK0.instModule : Module (LaurentPolynomial ℤ) (SplitK0 C) :=
  Module.compHom (SplitK0 C) (SplitK0.laurentAction C)

end KTheory

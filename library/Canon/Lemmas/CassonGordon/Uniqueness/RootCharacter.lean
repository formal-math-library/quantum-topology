/-
Characters of cyclic groups at roots of unity of the circle.
-/
import Canon.Lemmas.CassonGordon.Twisted.RootsOfUnity
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Characters at roots of unity

Let `ζ` be a unit complex number of finite order and `m` positive.  A finite cyclic group has an
injective character whose values on the image of a homomorphism of `ℤ/m × ℤ` are those of the
monomials at `ζ`, and one of its elements goes to `ζ`.

## Main results

* `Knot.CassonGordon.exists_hom_evalMultiplier_eq`.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology SingularSimplex
open scoped LaurentPolynomial

noncomputable section

namespace Knot.CassonGordon

open IsTwistedIntersectionMatrix (monomial)

/-- **The multipliers at a root of unity are a character of a finite cyclic group.** -/
theorem exists_hom_evalMultiplier_eq {m L : ℕ} [NeZero m] [NeZero L] {ζ : Circle}
    (hζ : ζ ^ L = 1) :
    ∃ (α : ZMod m × ℤ →+ ZMod (m * L)) (κ : ZMod (m * L)),
      ZMod.stdAddChar κ = (ζ : ℂ) ∧
      ∀ (X : Type) [TopologicalSpace X] (a : singularCochain X (ZMod m × ℤ) 1),
        evalMultiplier a (Circle.toUnits ζ) =
          charMultiplier ZMod.stdAddChar fun e => α (a e) := by
  obtain ⟨κ, hκ⟩ : ∃ κ : ZMod (m * L), ZMod.stdAddChar κ = (ζ : ℂ) := by
    have h1 : (ζ : ℂ) ^ (m * L) = 1 := by
      rw [mul_comm, pow_mul, ← Circle.coe_pow, hζ, Circle.coe_one, one_pow]
    obtain ⟨i, -, hi⟩ := (Complex.isPrimitiveRoot_exp (m * L) (NeZero.ne _)).eq_pow_of_pow_eq_one h1
    refine ⟨((i : ℤ) : ZMod (m * L)), ?_⟩
    rw [ZMod.stdAddChar_coe, ← hi, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  let f : {f : ℤ →+ ZMod (m * L) // f m = 0} :=
    ⟨(Int.castAddHom (ZMod (m * L))).comp (AddMonoidHom.mulLeft (L : ℤ)), by
      show ((L * m : ℤ) : ZMod (m * L)) = 0
      rw [show (L * m : ℤ) = ((m * L : ℕ) : ℤ) by push_cast; ring, Int.cast_natCast,
        ZMod.natCast_self]⟩
  let α : ZMod m × ℤ →+ ZMod (m * L) :=
    ((ZMod.lift m) f).comp (AddMonoidHom.fst _ _) +
      ((zmultiplesHom (ZMod (m * L))) κ).comp (AddMonoidHom.snd _ _)
  refine ⟨α, κ, hκ, fun X _ a => funext fun e => ?_⟩
  obtain ⟨i, hi⟩ := ZMod.intCast_surjective (a e).1
  show evalUnit (Circle.toUnits ζ) (monomial (a e)) = ZMod.stdAddChar (α (a e))
  rw [monomial_eq, LaurentPolynomial.smul_eq_C_mul, map_mul, evalUnit_C, evalUnit,
    LaurentPolynomial.eval₂_T, Units.val_zpow_eq_zpow_val]
  show _ * (ζ : ℂ) ^ (a e).2 = ZMod.stdAddChar ((ZMod.lift m) f (a e).1 + (a e).2 • κ)
  rw [AddChar.map_add_eq_mul, AddChar.map_zsmul_eq_zpow, hκ, ← hi, ZMod.lift_coe]
  show _ = ZMod.stdAddChar (((L : ℤ) * i : ℤ) : ZMod (m * L)) * _
  refine congrArg (· * _) ?_
  rw [ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  congr 1
  have hL : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne _)
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne _)
  push_cast
  field_simp

end Knot.CassonGordon

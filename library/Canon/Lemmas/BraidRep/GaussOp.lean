/-
Gaussian operators on the functions on `(ℤ/p)ⁿ`: the Weil representation of the braid group.
-/
import Canon.Lemmas.BraidRep.Potts
import Canon.Lemmas.Burau.Basic

/-!
# Gaussian operators on the functions on `(ℤ/p)ⁿ`

For a character `χ` of `ℤ/p`, the Weyl operators `BraidRep.weyl χ a b` act on the complex
functions on `(ℤ/p)ⁿ`.  The operator `u i = BraidRep.shiftClock χ i 1` of the generator `i` shifts
the site `i` and multiplies by the character at the site `i + 1`; neighbouring `u i` commute up to
a value of `χ` and the others commute.  The Gaussian operators `∑ k, χ (q k²) (u i) ^ k` represent
the braid group for `q = ± 1 / 2`: conjugation by them permutes the Weyl operators up to scalars.

## Main definitions

* `BraidRep.shiftClock χ i k`: the power `(u i) ^ k`.
* `BraidRep.gaussOp χ q i`: the Gaussian operator `∑ k, χ (q k²) (u i) ^ k`.
* `BraidRep.sumPow χ i`: the sum `∑ k, (u i) ^ k`, which is `p` times a projection.
* `BraidRep.gaussWord χ w`: the product of the Gaussian operators of the letters of a braid word,
  with `q = 1 / 2` for a generator and `q = -1 / 2` for the inverse of a generator.
* `BraidRep.addSite`: an operator on `n` sites as an operator on `n + 1` sites.
-/

namespace BraidRep

open Finset

variable {p : ℕ} {n : ℕ}

/-- The `k`-th power of the operator `u i` of the generator `i` on `n` sites: the shift by `k` at
the site `i` times the `k`-th power of the clock at the site `i + 1`. -/
noncomputable def shiftClock (χ : AddChar (ZMod p) ℂ) (i : Fin (n - 1)) (k : ZMod p) :
    Module.End ℂ ((Fin n → ZMod p) → ℂ) :=
  weyl χ (k • Pi.single (Burau.lo i) 1) (k • Pi.single (Burau.hi i) 1)

/-- The Gaussian operator `∑ k, χ (q k²) u i ^ k` of the generator `i`. -/
noncomputable def gaussOp [NeZero p] (χ : AddChar (ZMod p) ℂ) (q : ZMod p) (i : Fin (n - 1)) :
    Module.End ℂ ((Fin n → ZMod p) → ℂ) :=
  ∑ k : ZMod p, χ (q * k ^ 2) • shiftClock χ i k

/-- The sum `∑ k, u i ^ k` of the powers of the operator of the generator `i`. -/
noncomputable def sumPow [NeZero p] (χ : AddChar (ZMod p) ℂ) (i : Fin (n - 1)) :
    Module.End ℂ ((Fin n → ZMod p) → ℂ) :=
  ∑ k : ZMod p, shiftClock χ i k

/-- The operator of a braid word: the product of the Gaussian operators of its letters, with
`q = 1 / 2` for a generator and `q = -1 / 2` for the inverse of a generator. -/
noncomputable def gaussWord [NeZero p] (χ : AddChar (ZMod p) ℂ) :
    List (Fin (n - 1) × Bool) → Module.End ℂ ((Fin n → ZMod p) → ℂ)
  | [] => 1
  | a :: w => gaussOp χ (bif a.2 then 2⁻¹ else -2⁻¹) a.1 * gaussWord χ w

/-- An operator on the functions on `(ℤ/p)ⁿ` acts on the functions on `(ℤ/p)ⁿ⁺¹` through the
first `n` coordinates. -/
noncomputable def addSite :
    Module.End ℂ ((Fin n → ZMod p) → ℂ) →ₐ[ℂ] Module.End ℂ ((Fin (n + 1) → ZMod p) → ℂ) where
  toFun X :=
    { toFun := fun f v => X (fun v' => f (Fin.snoc v' (v (Fin.last n)))) (Fin.init v)
      map_add' := fun f g => funext fun v =>
        congrFun (map_add X (fun v' => f (Fin.snoc v' (v (Fin.last n))))
          (fun v' => g (Fin.snoc v' (v (Fin.last n))))) (Fin.init v)
      map_smul' := fun c f => funext fun v =>
        congrFun (map_smul X c (fun v' => f (Fin.snoc v' (v (Fin.last n))))) (Fin.init v) }
  map_one' := by
    refine LinearMap.ext fun f => funext fun v => ?_
    simp
  map_mul' X Y := by
    refine LinearMap.ext fun f => funext fun v => ?_
    simp
  map_zero' := by
    refine LinearMap.ext fun f => funext fun v => ?_
    simp
  map_add' X Y := by
    refine LinearMap.ext fun f => funext fun v => ?_
    simp
  commutes' c := by
    refine LinearMap.ext fun f => funext fun v => ?_
    simp [Algebra.algebraMap_eq_smul_one]

end BraidRep

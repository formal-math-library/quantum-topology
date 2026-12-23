/-
The modular category of the charges of `U(1)`.
-/
import Canon.Lemmas.TensorCat.VecG.Modular
import Canon.TensorCat.LinearRibbonCat
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The modular category of the charges of `U(1)`

For an even number `n` the cyclic group of order `n` with the quadratic form `exp (πi m² / n)` has a
pointed modular category: the charges of `U(1)` at level `n`.

* `ChernSimons.exists_isModular_charge`
-/

open CategoryTheory MonoidalCategory TensorCat groupCohomology groupCohomology.mulAbelianCocycles₃
open scoped Real

namespace ChernSimons

/-- For even `n` the value `exp (πi m² / n)` depends on the residue of `m` modulo `n` alone. -/
theorem exp_sq_emod {n : ℕ} (hn : 0 < n) (he : Even n) (m : ℤ) :
    Complex.exp (π * Complex.I * ((m % n : ℤ) : ℂ) ^ 2 / n) =
      Complex.exp (π * Complex.I * (m : ℂ) ^ 2 / n) := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  obtain ⟨r, hr⟩ := he
  have hm : (m : ℂ) = ((m % n : ℤ) : ℂ) + n * ((m / n : ℤ) : ℂ) := by
    exact_mod_cast (Int.emod_add_mul_ediv m n).symm
  have hnr : (n : ℂ) = 2 * r := by rw [hr]; push_cast; ring
  symm
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨(m % n) * (m / n) + r * (m / n) ^ 2, ?_⟩
  rw [hm, Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  generalize ((m % n : ℤ) : ℂ) = x
  generalize ((m / n : ℤ) : ℂ) = t
  field_simp
  rw [hnr]
  ring

/-- The value `exp (2πi m m' / n)` depends on the residues of `m` and `m'` modulo `n` alone. -/
theorem exp_mul_emod {n : ℕ} (hn : 0 < n) (m m' : ℤ) :
    Complex.exp (2 * π * Complex.I * (((m % n : ℤ) : ℂ) * ((m' % n : ℤ) : ℂ)) / n) =
      Complex.exp (2 * π * Complex.I * ((m : ℂ) * (m' : ℂ)) / n) := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hm (m : ℤ) : (m : ℂ) = ((m % n : ℤ) : ℂ) + n * ((m / n : ℤ) : ℂ) := by
    exact_mod_cast (Int.emod_add_mul_ediv m n).symm
  symm
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨(m % n) * (m' / n) + (m / n) * (m' % n) + n * ((m / n) * (m' / n)), ?_⟩
  rw [hm m, hm m']
  push_cast
  generalize ((m % n : ℤ) : ℂ) = x
  generalize ((m / n : ℤ) : ℂ) = t
  generalize ((m' % n : ℤ) : ℂ) = x'
  generalize ((m' / n : ℤ) : ℂ) = t'
  field_simp
  ring

/-- **The charges of `U(1)`**: for an even number `n > 0` there is a modular category whose simple
objects are labelled by the residues modulo `n`, with dimension `1`, twist `exp (πi m² / n)` and
S-matrix `exp (2πi m m' / n)`. -/
theorem exists_isModular_charge (n : ℕ) (hn : 0 < n) (he : Even n) :
    ∃ (P : LinearRibbonCat.{1, 0} ℂ) (e : ZMod n ≃ SimpleClass P.Obj), IsModular ℂ P.twist ∧
      (∀ m : ℤ, twistScalar ℂ P.twist (e m).out =
        Complex.exp (π * Complex.I * (m : ℂ) ^ 2 / n)) ∧
      (∀ a, ribbonScalarDim ℂ P.twist (e a).out = 1) ∧
      ∀ m m' : ℤ, sMatrix ℂ P.twist (e m) (e m') =
        Complex.exp (2 * π * Complex.I * ((m : ℂ) * (m' : ℂ)) / n) := by
  have : NeZero n := ⟨hn.ne'⟩
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  let ξ : ℂˣ := Units.mk0 (Complex.exp (π * Complex.I / n)) (Complex.exp_ne_zero _)
  have hξ (m : ℕ) : ((ξ ^ m : ℂˣ) : ℂ) = Complex.exp (π * Complex.I * m / n) := by
    rw [Units.val_pow_eq_pow_val, Units.val_mk0, ← Complex.exp_nat_mul]
    congr 1
    ring
  have h₁ : ξ ^ (2 * n) = 1 := Units.ext <| by
    rw [hξ, Units.val_one, Complex.exp_eq_one_iff]
    exact ⟨1, by push_cast; field_simp⟩
  have h₂ : ξ ^ (n * n) = 1 := Units.ext <| by
    obtain ⟨r, hr⟩ := he
    rw [hξ, Units.val_one, Complex.exp_eq_one_iff]
    refine ⟨r, ?_⟩
    have : (n : ℂ) = 2 * r := by rw [hr]; push_cast; ring
    push_cast
    field_simp
    rw [this, mul_comm]
  have hprim : IsPrimitiveRoot (ξ ^ 2) n := by
    refine IsPrimitiveRoot.coe_units_iff.1 ?_
    rw [hξ]
    have := Complex.isPrimitiveRoot_exp n hn.ne'
    convert this using 2
    push_cast
    ring
  let ζ := cyclic (n := n) ξ h₁ h₂
  have hM : IsModular ℂ (VecG.twist ζ) := (VecG.isModular_twist_cyclic_iff ξ h₁ h₂).2 hprim.eq_orderOf.symm
  refine ⟨{ Obj := VecG ℂ (toCocycle ζ), twist := VecG.twist ζ, isRibbon := hM.1.2 },
    Multiplicative.ofAdd.trans (VecG.simpleClassEquiv ℂ (toCocycle ζ)), hM, fun m => ?_,
    fun a => VecG.ribbonScalarDim_twist_out ζ _, fun m m' => ?_⟩
  · refine (VecG.twistScalar_twist_out ζ _).trans ((hξ _).trans ?_)
    rw [← exp_sq_emod hn he m, ← ZMod.val_intCast, Int.cast_natCast, sq, ← Nat.cast_mul]
    rfl
  · refine (VecG.sMatrix_twist ζ _ _).trans ?_
    refine (congrArg Units.val (cyclicBraid_mul_cyclicBraid ξ _ _)).trans ?_
    rw [← pow_mul, hξ, ← exp_mul_emod hn m m', ← ZMod.val_intCast, ← ZMod.val_intCast]
    change Complex.exp (π * Complex.I * ((2 * ((m : ZMod n).val * (m' : ZMod n).val) : ℕ) : ℂ) / n) =
      _
    congr 1
    push_cast
    ring

end ChernSimons

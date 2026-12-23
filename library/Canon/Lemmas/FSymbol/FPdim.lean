/-
Frobenius–Perron dimensions in the Tambara–Yamagami and the Fibonacci categories.
-/
import Canon.Lemmas.Grothendieck.FusionRuleValues
import Canon.Lemmas.TambaraYamagami.Bicharacter
import Canon.Lemmas.TensorCat.FPdimValues
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Frobenius–Perron dimensions in the Tambara–Yamagami and the Fibonacci categories

The values of `Canon.Lemmas.Grothendieck.FusionRuleValues`, read through `TensorCat.FPdim` and
`TensorCat.FPdimCat`.

* `TambaraYamagami.FPdim_X_some`, `TambaraYamagami.FPdim_X_none`,
  `TambaraYamagami.FPdimCat_TY`: in `TY(A, χ, τ)` the objects `a ∈ A` have dimension `1`, the
  object `m` has dimension `√|A|`, and the category has dimension `2 |A|`.
* `TambaraYamagami.not_exists_int_FPdim_X_none`,
  `TambaraYamagami.exists_int_FPdim_of_isSquare`: the dimension of `m` is not an integer when
  `|A|` is not a square (for `A` of order two this is the Ising value `√2`), and every object
  has an integer dimension when `|A|` is a square.
* `TambaraYamagami.nonempty_datum_of_isAlgClosed`: parameters `(χ, τ)` exist on every finite
  abelian group over an algebraically closed field of characteristic zero.
* `FSymbol.Fibonacci.not_exists_int_FPdim_obj_one`,
  `FSymbol.Fibonacci.not_exists_int_FPdimCat_Fib`: in a Fibonacci category neither the
  dimension `(1 + √5) / 2` of the object `τ` nor the dimension `(5 + √5) / 2` of the category
  is an integer.
-/

namespace TambaraYamagami

open CategoryTheory CategoryTheory.Limits MonoidalCategory FSymbol TensorCat
  TensorCat.FrobeniusPerron

universe u v

variable {k : Type v} [Field k] {A : Type u} [CommGroup A] [Fintype A] [DecidableEq A]
  (d : Datum k A)

/-- In `TY(A, χ, τ)` the invertible simple objects `a ∈ A` have Frobenius–Perron
dimension `1`. -/
theorem FPdim_X_some (a : A) : FPdim ((realization d).X (some a)) = 1 :=
  GrothendieckRing.perronEigenvalue_mk_ty_some d a

/-- In `TY(A, χ, τ)` the non-invertible simple object `m` has Frobenius–Perron dimension
`√|A|`. -/
theorem FPdim_X_none : FPdim ((realization d).X none) = Real.sqrt (Fintype.card A) :=
  GrothendieckRing.perronEigenvalue_mk_ty_none d

attribute [local instance] isFusion in
/-- The Frobenius–Perron dimension of `TY(A, χ, τ)` is `2 |A|`. -/
theorem FPdimCat_TY [IsAlgClosed k] : FPdimCat k (TY d).1 = 2 * Fintype.card A :=
  GrothendieckRing.finsum_simpleClass_ty_sq d

/-- In `TY(A, χ, τ)` the Frobenius–Perron dimension of the non-invertible simple object `m`
is not an integer when the order of `A` is not a square. -/
theorem not_exists_int_FPdim_X_none (h : ¬ IsSquare (Fintype.card A)) :
    ¬ ∃ n : ℤ, FPdim ((realization d).X none) = n := by
  rw [FPdim_X_none, GrothendieckRing.exists_int_eq_sqrt_natCast_iff]
  exact h

/-- When the order of `A` is a square, every object of `TY(A, χ, τ)` has an integer
Frobenius–Perron dimension. -/
theorem exists_int_FPdim_of_isSquare (h : IsSquare (Fintype.card A)) (Y : (TY d).1) :
    ∃ n : ℤ, FPdim Y = n :=
  (GrothendieckRing.forall_exists_int_perronEigenvalue_mk_ty_iff d).2 h Y

omit [DecidableEq A] in
/-- Over an algebraically closed field of characteristic zero every finite abelian group
carries parameters `(χ, τ)` of a Tambara–Yamagami category. -/
theorem nonempty_datum_of_isAlgClosed (k : Type v) [Field k] [IsAlgClosed k] [CharZero k]
    (A : Type u) [CommGroup A] [Fintype A] : Nonempty (Datum k A) := by
  obtain ⟨χ, hs, hi⟩ := exists_symm_injective_bicharacter A k
  obtain ⟨τ, hτ⟩ := IsAlgClosed.exists_pow_nat_eq ((Fintype.card A : k)⁻¹) (n := 2) (by norm_num)
  have hc : (Fintype.card A : k) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact ⟨⟨χ, hs, fun a ha => (injective_iff_map_eq_one χ).mp hi a (MonoidHom.ext ha), τ,
    by rw [hτ, inv_mul_cancel₀ hc]⟩⟩

end TambaraYamagami

namespace FSymbol.Fibonacci

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat TensorCat.FrobeniusPerron

universe v

variable {k : Type v} [Field k] (d : Datum k)

/-- The Frobenius–Perron dimension of the object `τ` of a Fibonacci category is not an
integer. -/
theorem not_exists_int_FPdim_obj_one : ¬ ∃ n : ℤ, FPdim (Fib.obj d 1) = n :=
  fun ⟨n, hn⟩ => GrothendieckRing.perronEigenvalue_mk_fib_one_ne_intCast d n hn

attribute [local instance] Fib.isFusion in
/-- The Frobenius–Perron dimension of a Fibonacci category is not an integer. -/
theorem not_exists_int_FPdimCat_Fib [IsAlgClosed k] : ¬ ∃ n : ℤ, FPdimCat k (Fib d) = n :=
  fun ⟨n, hn⟩ => GrothendieckRing.finsum_simpleClass_fib_sq_ne_intCast d n hn

end FSymbol.Fibonacci

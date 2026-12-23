/-
The motivic Donaldson–Thomas invariants of a symmetric quiver.
-/
import Canon.KnotsQuivers.MotivicSeries
import Canon.KnotsQuivers.AdamsExponential
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

/-!
# Motivic Donaldson–Thomas invariants

* `KnotsQuivers.IsMotivicDT C Ω`: the Laurent polynomials `Ω d` factorise the motivic series.
-/

noncomputable section

namespace KnotsQuivers

open scoped LaurentPolynomial

/-- Replacing `q` by `q ^ s`, `s ≥ 1`, takes no nonzero polynomial to zero. -/
theorem nonZeroDivisors_le_comap_expand {s : ℕ} (hs : 0 < s) :
    nonZeroDivisors (Polynomial ℚ) ≤
      (nonZeroDivisors (Polynomial ℚ)).comap (Polynomial.expand ℚ s).toRingHom := fun _ hp =>
  mem_nonZeroDivisors_of_ne_zero
    ((map_ne_zero_iff _ (Polynomial.expand_injective hs)).2 (nonZeroDivisors.ne_zero hp))

/-- The endomorphism `q ↦ q ^ s` of `ℚ(q)` for `s ≥ 1`; for `s = 0`, where there is none, the
identity. -/
def qAdams (s : ℕ) : RatFunc ℚ →+* RatFunc ℚ :=
  if hs : 0 < s then
    RatFunc.mapRingHom (Polynomial.expand ℚ s).toRingHom (nonZeroDivisors_le_comap_expand hs)
  else RingHom.id _

/-- The operation `ψ_s` raises `q` to the power `s`. -/
theorem qAdams_ratFuncX {s : ℕ} (hs : s ≠ 0) : qAdams s RatFunc.X = RatFunc.X ^ s := by
  rw [qAdams, dif_pos (Nat.pos_of_ne_zero hs), ← RatFunc.algebraMap_X, ← map_pow,
    RatFunc.coe_mapRingHom_eq_coe_map,
    ← div_one (algebraMap (Polynomial ℚ) (RatFunc ℚ) Polynomial.X),
    ← map_one (algebraMap (Polynomial ℚ) (RatFunc ℚ)), RatFunc.map_apply_div]
  simp

/-- The indeterminate `q` generates `ℚ(q)` as a field. -/
theorem closure_range_ratFuncX :
    Subfield.closure (Set.range fun _ : Unit => (RatFunc.X : RatFunc ℚ)) = ⊤ := by
  rw [Set.range_const]
  refine eq_top_iff.2 fun x _ => ?_
  have hX : (RatFunc.X : RatFunc ℚ) ∈ Subfield.closure {(RatFunc.X : RatFunc ℚ)} :=
    Subfield.subset_closure rfl
  have hC : ∀ c : ℚ, RatFunc.C c ∈ Subfield.closure {(RatFunc.X : RatFunc ℚ)} := fun c => by
    rw [← c.num_div_den, map_div₀, map_intCast, map_natCast]
    exact div_mem (intCast_mem _ _) (natCast_mem _ _)
  have key : ∀ p : Polynomial ℚ, algebraMap (Polynomial ℚ) (RatFunc ℚ) p ∈
      Subfield.closure {(RatFunc.X : RatFunc ℚ)} := fun p => by
    induction p using Polynomial.induction_on with
    | C c => rw [RatFunc.algebraMap_C]; exact hC c
    | add a b ha hb => rw [map_add]; exact add_mem ha hb
    | monomial n c h =>
      rw [map_mul, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
      exact mul_mem (hC c) (pow_mem hX _)
  rw [← RatFunc.num_div_denom x]
  exact div_mem (key _) (key _)

/-- The indeterminate `q` of `ℚ(q)` is transcendental, so algebraically independent. -/
theorem algebraicIndependent_ratFuncX :
    AlgebraicIndependent ℚ fun _ : Unit => (RatFunc.X : RatFunc ℚ) :=
  algebraicIndependent_unique_type_iff.2 (transcendental_iff_injective.2 (by
    have h : (Polynomial.aeval (RatFunc.X : RatFunc ℚ)).toRingHom =
        algebraMap (Polynomial ℚ) (RatFunc ℚ) :=
      Polynomial.ringHom_ext (fun c => by simp) (by simp)
    intro p p' hp
    exact RatFunc.algebraMap_injective ℚ (by simpa [← h] using hp)))

/-- A Laurent polynomial with integer coefficients as a rational function of `q`. -/
def laurentToRatFunc : ℤ[T;T⁻¹] →+* RatFunc ℚ :=
  LaurentPolynomial.eval₂ (Int.castRingHom _) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)

/-- The Laurent polynomials `Ω d ∈ ℤ[q, q⁻¹]`, `d ≠ 0`, are the motivic Donaldson–Thomas
invariants `Ω_d(q) = ∑_j Ω_{d,j} (-q) ^ j` of the symmetric quiver with `C i j ≥ 0` arrows from
`i` to `j`: its motivic series is `Exp ((q⁻¹ - q)⁻¹ ∑_{d ≠ 0} Ω_d(q) x ^ d)`.

See more: krss-knots-quivers-correspondence p.11
Convention: `Ω d` is the whole polynomial `Ω_d(q)`, so the integer `Ω_{d,j}` is `(-1) ^ j` times its coefficient of `q ^ j`; `Ω 0 = 0`; the matrix is symmetric with entries ≥ 0; the laws of `Exp` govern: `Ω_{d,j}` gives the factor `∏_k (1 - q ^ (j + 2 k + 1) x ^ d)` to the power `-(-1) ^ j Ω_{d,j}`. -/
def IsMotivicDT {σ : Type*} [Fintype σ] (C : Matrix σ σ ℤ) (Ω : (σ →₀ ℕ) → ℤ[T;T⁻¹]) : Prop :=
  C.IsSymm ∧ (∀ i j, 0 ≤ C i j) ∧ Ω 0 = 0 ∧ motivicSeries C =
    adamsExp (fun _ : Unit => RatFunc.X) algebraicIndependent_ratFuncX closure_range_ratFuncX
      fun d => laurentToRatFunc (Ω d) / (RatFunc.X⁻¹ - RatFunc.X)

end KnotsQuivers

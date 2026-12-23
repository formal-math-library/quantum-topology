/-
The LMOV functions and invariants of a generating series of coloured HOMFLY-PT invariants.
-/
import Canon.Homfly.TwoVariableField
import Canon.KnotsQuivers.AdamsExponential

/-!
# LMOV invariants

* `KnotsQuivers.IsLMOVFamily P f`: the functions `f r` factorise the series `P`.
* `KnotsQuivers.IsLMOVInvariants f N`: the numbers `N (i, j)` are the coefficients of `f`.
-/

noncomputable section

namespace KnotsQuivers

open Homfly

/-- The operations `ψ_s` of `ℚ(a, q)` raise both variables to the power `s`. -/
theorem adams_var_pow (s : ℕ) (hs : s ≠ 0) (i : Fin 2) :
    AQField.adams s (AQField.var i : AQField) = (AQField.var i : AQField) ^ s := by
  rw [AQField.adams, dif_pos (Nat.pos_of_ne_zero hs)]
  simp [AQField.powVars, AQField.var, IsFractionRing.map, IsLocalization.map_eq]

/-- The variables `a` and `q` generate `ℚ(a, q)` as a field. -/
theorem closure_range_var :
    Subfield.closure (Set.range fun i => (AQField.var i : AQField)) = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  have key : ∀ p : MvPolynomial (Fin 2) ℚ, algebraMap _ AQField p ∈
      Subfield.closure (Set.range fun i => (AQField.var i : AQField)) := fun p => by
    induction p using MvPolynomial.induction_on with
    | C c =>
      have hc : algebraMap (MvPolynomial (Fin 2) ℚ) AQField (MvPolynomial.C c) = (c : AQField) :=
        eq_ratCast ((algebraMap (MvPolynomial (Fin 2) ℚ) AQField).comp MvPolynomial.C) c
      rw [hc]
      exact SubfieldClass.ratCast_mem _ c
    | add a b ha hb => rw [map_add]; exact add_mem ha hb
    | mul_X a i ha => rw [map_mul]; exact mul_mem ha (Subfield.subset_closure ⟨i, rfl⟩)
  obtain ⟨y, z, -, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial (Fin 2) ℚ) x
  exact div_mem (key y) (key z)

/-- The variables `a` and `q` are algebraically independent. -/
theorem algebraicIndependent_var :
    AlgebraicIndependent ℚ fun i => (AQField.var i : AQField) :=
  (MvPolynomial.algebraicIndependent_X (Fin 2) ℚ).map'
    (f := IsScalarTower.toAlgHom ℚ (MvPolynomial (Fin 2) ℚ) AQField)
    (IsFractionRing.injective _ _)

/-- The functions `f r ∈ ℚ(a, q)`, `r ≥ 1`, are the LMOV functions `f_r` of the generating series
`P = ∑ P_r x ^ r`: `P = exp (∑_{r, n ≥ 1} (1/n) f_r(a ^ n, q ^ n) x ^ (n r))`. For the unreduced
symmetrically coloured HOMFLY-PT invariants of a knot they are those of its LMOV conjecture.

See more: krss-knots-quivers-correspondence p.7
Convention: the value at `r = 0` is fixed as `0`; `P` is any power series over `ℚ(a, q)`, and no family exists unless its constant term is `1`. -/
def IsLMOVFamily (P : PowerSeries AQField) (f : ℕ → AQField) : Prop :=
  f 0 = 0 ∧ P = adamsExp (fun i => (AQField.var i : AQField)) algebraicIndependent_var
    closure_range_var (PowerSeries.mk f)

/-- The numbers `N (i, j)`, almost all zero, are the LMOV invariants `N_{r,i,j}` of the LMOV
function `f = f_r`: `f = (∑ N (i, j) a ^ i q ^ j) / (q - q⁻¹)`. They exist exactly when
`(q - q⁻¹) f` is a Laurent polynomial.

See more: krss-knots-quivers-correspondence p.7
Convention: the numbers are a priori rational, their integrality being the conjecture. -/
def IsLMOVInvariants (f : AQField) (N : ℤ × ℤ →₀ ℚ) : Prop :=
  f = (N.sum fun ij c => c • ((AQField.a ^ ij.1 * AQField.q ^ ij.2 : AQFieldˣ) : AQField)) /
      ((AQField.q : AQField) - (AQField.q : AQField)⁻¹)

end KnotsQuivers

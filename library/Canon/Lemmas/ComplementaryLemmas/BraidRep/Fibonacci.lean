/-
Braids on the Fibonacci object.
-/
import Canon.Lemmas.BraidRep.HomRep
import Canon.Lemmas.FusionMat.Braiding

/-!
# Braids on the Fibonacci object

The Fibonacci category over the complex numbers is a braided fusion category with the simple objects
`𝟙` and `τ` and `τ ⊗ τ = 𝟙 ⊕ τ`.  The generator of the braid group on two strands has two
eigenvalues on `τ ⊗ τ`, and the braid group on three strands has infinite image on `τ ⊗ τ ⊗ τ`.

## Main statements

* `ComplementaryLemmas.FibonacciBraids.comp_rep_two`.
* `ComplementaryLemmas.FibonacciBraids.infinite_range_rep_three`.
-/

namespace ComplementaryLemmas.FibonacciBraids

open CategoryTheory MonoidalCategory BraidRep FSymbol.Fibonacci

/-- The generator of `B_2`, read on `τ ⊗ τ`, acts on the fusion channel `𝟙` by `e^{-4πi/5}` and on
the channel `τ` by `e^{3πi/5}`. -/
theorem comp_rep_two (u : Fin 2) :
    let R := Fib.realization complexDatum
    R.v 1 1 u ≫ R.X 1 ◁ (ρ_ (R.X 1)).inv ≫
        (rep (R.X 1) 2 (Braid.BraidGroup.σ (n := 2) (0 : Fin 1))).hom ≫ R.X 1 ◁ (ρ_ (R.X 1)).hom =
      Complex.exp ((if u = 0 then -4 else 3) * Real.pi * Complex.I / 5) • R.v 1 1 u := by
  intro R
  refine (congrArg (R.v 1 1 u ≫ ·) ((whiskerLeftIso (R.X 1) (ρ_ (R.X 1))).inv_comp_eq.2
    (rep_two_σ_hom (R.X 1)))).trans ?_
  refine (Fib.realization_v_braiding complexDatum zeta zeta_cyclotomic rfl 1 1 u).trans ?_
  congr 1
  fin_cases u
  · change zeta ^ 6 = _
    rw [zeta, ← Complex.exp_nat_mul, Complex.exp_eq_exp_iff_exists_int]
    exact ⟨1, by simp; ring⟩
  · change zeta ^ 3 = _
    rw [zeta, ← Complex.exp_nat_mul]
    congr 1
    simp
    ring

/-- The braid group on three strands has infinite image on `τ ⊗ τ ⊗ τ`. -/
theorem infinite_range_rep_three : (Set.range (rep (Fib.obj complexDatum 1) 3)).Infinite := fun h =>
  BraidRep.Fibonacci.not_finite_range_homRep (Fib.realization complexDatum)
    complexDatum.a_mul_self_add complexDatum.b_mul_self (Fib.realization_fSymbol complexDatum)
    (finite_range_homRep ℂ _ _ 3 h)

end ComplementaryLemmas.FibonacciBraids

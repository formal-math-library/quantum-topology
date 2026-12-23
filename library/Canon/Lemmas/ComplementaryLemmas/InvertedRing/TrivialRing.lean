import Canon.AlgebraicTopology.Spectrum.Orthogonal.Basic

/-!
# Orthogonal ring spectra with trivial structure maps

A discrete monoid with zero `M` is an orthogonal ring spectrum all of whose levels are `M`, with the
trivial action of the orthogonal groups and the product of `M`. The structure maps that raise the
level are zero, so `M` need not be commutative.

## Main definitions

* `ComplementaryLemmas.trivialRing M`: the ring spectrum.
-/

open OnePoint

namespace ComplementaryLemmas

variable (M : Type) [MonoidWithZero M] [TopologicalSpace M] [DiscreteTopology M]

/-- The orthogonal ring spectrum of a discrete monoid with zero, with trivial structure maps. -/
def trivialRing : OrthogonalRingSpectrum.{0} where
  X _ := M
  base _ := 0
  act _ _ a := a
  σ _ m _ _ a v := v.elim 0 fun _ => if m = 0 then a else 0
  act_one _ _ := rfl
  act_mul _ _ _ _ := rfl
  act_base _ _ := rfl
  continuous_act _ := continuous_snd
  continuous_σ _ m _ _ := by
    rcases m with _ | m
    · have : Finite (OnePoint (Fin 0 → ℝ)) := inferInstanceAs (Finite (Option (Fin 0 → ℝ)))
      exact continuous_of_discreteTopology
    · refine (continuous_const (y := (0 : M))).congr fun p => ?_
      induction p.2 using OnePoint.rec <;> rfl
  σ_base _ m _ _ v := by
    induction v using OnePoint.rec
    · rfl
    · exact ite_self _
  σ_infty _ _ _ _ _ := rfl
  σ_zero _ _ := rfl
  σ_assoc _ m p _ _ _ _ a _ _ := by
    rcases m with _ | m <;> rcases p with _ | p <;> rfl
  σ_equivariant _ _ _ _ _ _ _ _ _ v := by
    induction v using OnePoint.rec <;> rfl
  μ _ _ _ _ a b := a * b
  ι := 1
  continuous_μ _ _ _ _ := continuous_of_discreteTopology
  μ_base _ _ _ _ x y := ⟨zero_mul y, mul_zero x⟩
  μ_equivariant _ _ _ _ _ _ _ _ _ _ := rfl
  μ_assoc _ _ _ _ _ _ _ x y z := mul_assoc x y z
  μ_unit _ x := ⟨one_mul x, mul_one x⟩
  σ_eq_μ _ m _ _ a v := by
    induction v using OnePoint.rec
    · exact (mul_zero a).symm
    · rcases m with _ | m
      · exact (mul_one a).symm
      · exact (mul_zero a).symm
  central _ _ _ x t := by
    induction t using OnePoint.rec <;> exact (mul_zero x).trans (zero_mul x).symm

end ComplementaryLemmas

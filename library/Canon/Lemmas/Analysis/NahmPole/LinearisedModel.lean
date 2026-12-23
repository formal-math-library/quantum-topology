/-
The linearised Kapustin-Witten equations at a Nahm pole as the model system.
-/
import Canon.Lemmas.Analysis.NahmPole.ModelOperator

/-!
# The linearisation at a Nahm pole in components

In an orthonormal coframe with indices `0, 1, 2` along the boundary and `3` along `dy`, oriented
as `(0, 1, 2, 3)`, let `φ = r ∑ tₐ eᵃ` with `r = y⁻¹` and `c a = ad tₐ`, `c 3 = 0`.  A pair
`(a, p)` of one-forms with covariant derivatives `da μ ν` of `a ν`, and `dp μ ν` of `p ν`, along
`μ` gives the linearisation `F + ⋆ H` of `F_A - φ ∧ φ + ⋆ d_A φ`, where
`F μ ν = da μ ν - da ν μ - r (c μ (p ν) - c ν (p μ))` and
`H μ ν = dp μ ν - dp ν μ + r (c μ (a ν) - c ν (a μ))`, that of `d_A ⋆ φ`, and the gauge equation
`-∑ (da μ μ + r c μ (p μ))`.  Up to signs and order these eight components are the model system
in the two blocks `(a 0, a 1, a 2, p 3)` and `(p 0, p 1, p 2, a 3)`.

## Main results

* `NahmPole.modelSystem_eq_linearisation`: the components.
-/

noncomputable section

namespace NahmPole

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The model system at a value `z` with derivatives `d μ` along the four vectors of the
coframe. -/
def modelSystem (c : Fin 3 → V →ₗ[ℝ] V) (r : ℝ) (z : (Fin 4 → V) × (Fin 4 → V))
    (d : Fin 4 → (Fin 4 → V) × (Fin 4 → V)) : (Fin 4 → V) × (Fin 4 → V) :=
  d 3 + r • modelPole c z + ∑ j : Fin 3, modelSymbol (Pi.single j 1) (d j.castSucc)

/-- The two blocks of a pair of one-forms. -/
def blocks (a p : Fin 4 → V) : (Fin 4 → V) × (Fin 4 → V) :=
  (![a 0, a 1, a 2, p 3], ![p 0, p 1, p 2, a 3])

variable {c : Fin 3 → V →ₗ[ℝ] V} {r : ℝ} {a p : Fin 4 → V} {da dp : Fin 4 → Fin 4 → V}
  {F H : Fin 4 → Fin 4 → V}

/-- **The linearisation at the pole is the model system**, component by component. -/
theorem modelSystem_eq_linearisation
    (hF : ∀ μ ν, F μ ν = da μ ν - da ν μ -
      r • ((![c 0, c 1, c 2, 0] : Fin 4 → V →ₗ[ℝ] V) μ (p ν) -
        (![c 0, c 1, c 2, 0] : Fin 4 → V →ₗ[ℝ] V) ν (p μ)))
    (hH : ∀ μ ν, H μ ν = dp μ ν - dp ν μ +
      r • ((![c 0, c 1, c 2, 0] : Fin 4 → V →ₗ[ℝ] V) μ (a ν) -
        (![c 0, c 1, c 2, 0] : Fin 4 → V →ₗ[ℝ] V) ν (a μ))) :
    modelSystem c r (blocks a p) (fun μ => blocks (da μ) (dp μ)) =
      (![-(F 0 3 + H 1 2), -(F 1 3 + H 2 0), -(F 2 3 + H 0 1),
          (∑ μ, dp μ μ) - r • (c 0 (a 0) + c 1 (a 1) + c 2 (a 2))],
        ![-(F 1 2 + H 0 3), -(F 2 0 + H 1 3), -(F 0 1 + H 2 3),
          (∑ μ, da μ μ) + r • (c 0 (p 0) + c 1 (p 1) + c 2 (p 2))]) := by
  refine Prod.ext ?_ ?_ <;> funext i <;> fin_cases i <;>
    simp [modelSystem, modelPole, modelSymbol, blockPole, blockSymbol, blocks, hF, hH,
      Fin.sum_univ_three, Fin.sum_univ_four] <;>
    module

end NahmPole

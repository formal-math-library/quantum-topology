import Canon.KZ.ReducedEquation

/-!
# Solutions of the reduced Knizhnik–Zamolodchikov equation on an open set

The reduced Knizhnik–Zamolodchikov equation `dG/dz = (A / z + B / (z - 1)) G` is an ordinary
differential equation on `ℂ ∖ {0, 1}` for a function with values in the algebra `ℂ⟪A, B⟫` of
formal power series in two noncommuting variables, in which a function is differentiated
coefficient by coefficient. Its solutions are considered on any open subset of `ℂ ∖ {0, 1}`.

## Main definition

* `KZ.IsReducedSolutionOn U G`: the function `G` is a solution of the reduced equation on the
  open set `U`.
-/

namespace KZ

/-- The function `G` with values in the algebra `ℂ⟪A, B⟫` of formal power series in two
noncommuting variables is a solution of the **reduced Knizhnik–Zamolodchikov equation**
`dG/dz = (A / z + B / (z - 1)) G` on the open subset `U` of `ℂ ∖ {0, 1}`: at each point `z` of
`U` the coefficient of `G` in every word in `A` and `B` has a complex derivative, so that it is
holomorphic on `U`, and this derivative is the coefficient of the same word in the product
`(A / z + B / (z - 1)) G(z)` of `ℂ⟪A, B⟫`.

See more: cdm-vassiliev-book p.280
Convention: `G` is a function on all of `ℂ`, of which only the values on `U` matter; `A` is the variable of index `0` and `B` the one of index `1`, and a word in `A` and `B` is an element of the free monoid on the two indices. -/
def IsReducedSolutionOn (U : Set ℂ)
    (G : ℂ → GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2))) : Prop :=
  IsOpen U ∧ (0 : ℂ) ∉ U ∧ (1 : ℂ) ∉ U ∧ ∀ z ∈ U, ∀ w : FreeMonoid (Fin 2),
    HasDerivAt (fun t => wordCoeff w (G t))
      (wordCoeff w ((z⁻¹ • gen 0 + (z - 1)⁻¹ • gen 1) * G z)) z

end KZ

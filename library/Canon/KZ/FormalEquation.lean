import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Canon.ChordDiagram.Horizontal
import Canon.Lemmas.ChordDiagram.Horizontal

/-!
# The formal Knizhnik–Zamolodchikov equation

On the space `X` of the points of `ℂⁿ` with pairwise distinct coordinates, the formal
Knizhnik–Zamolodchikov equation is the equation `dI = ω · I` for a function `I` with values in
the completed algebra of horizontal chord diagrams on `n` strands, where
`ω = (2 π i)⁻¹ ∑_{j < k} u_jk d log (z_j - z_k)` and `u_jk` is the diagram with one chord, joining
the strands `j` and `k`.

## Main definitions

* `KZ.IsFormalSolutionOn.chord n j k h`: the diagram `u_jk` in the completed algebra.
* `KZ.IsFormalSolutionOn.form n z`: the value at the point `z` of the form `ω`, a linear map
  from the tangent vectors to the completed algebra.
* `KZ.IsFormalSolutionOn n U I`: the function `I` is a solution of the formal equation on the
  open subset `U` of `X`.
-/

namespace KZ

open ChordDiagram

/-- The diagram `u_jk` with one horizontal chord, joining the distinct strands `j` and `k`, as an
element of the completed algebra of horizontal chord diagrams on `n` strands: the formal sum
whose only term is the generator `u_jk`, in degree `1`. -/
noncomputable def IsFormalSolutionOn.chord (n : ℕ) (j k : Fin n) (h : j ≠ k) :
    GradedCompletion (HorizontalAlgebra.gradedPart ℂ n) :=
  GradedCompletion.ofHomogeneous (HorizontalAlgebra.gradedPart ℂ n) 1
    ⟨HorizontalAlgebra.chord ℂ j k h, HorizontalAlgebra.chord_mem_gradedPart_one j k h⟩

/-- The form `ω = (2 π i)⁻¹ ∑_{j < k} ((dz_j - dz_k) / (z_j - z_k)) u_jk` of the formal
Knizhnik–Zamolodchikov equation, with values in the completed algebra of horizontal chord
diagrams on `n` strands: its value at the point `z` of `ℂⁿ` is the linear map that sends the
tangent vector `v` to `(2 π i)⁻¹ ∑_{j < k} ((v_j - v_k) / (z_j - z_k)) u_jk`, the sum being over
the pairs of strands `j < k`. At a point with two equal coordinates, outside the domain of the
form, the inverse of zero is zero. -/
noncomputable def IsFormalSolutionOn.form (n : ℕ) (z : Fin n → ℂ) :
    (Fin n → ℂ) →ₗ[ℂ] GradedCompletion (HorizontalAlgebra.gradedPart ℂ n) :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
    ∑ j : Fin n, ∑ k : Fin n,
      if h : j < k then
        ((z j - z k)⁻¹ • ((LinearMap.proj j : (Fin n → ℂ) →ₗ[ℂ] ℂ) - LinearMap.proj k)).smulRight
          (IsFormalSolutionOn.chord n j k (ne_of_lt h))
      else 0

/-- The function `I`, with values in the completed algebra `Â^h(n)` of horizontal chord diagrams
on `n` strands over the complex numbers, is a solution on `U` of the **formal
Knizhnik–Zamolodchikov equation** `dI = ω · I`, where
`ω = (2 π i)⁻¹ ∑_{j < k} ((dz_j - dz_k) / (z_j - z_k)) u_jk` and `u_jk` is the diagram with one
chord, joining the strands `j` and `k`. The set `U` is an open set of points `z = (z_1, …, z_n)`
of `ℂⁿ` with pairwise distinct coordinates, and at each point `z` of `U` the differential of
`I` is the map sending a tangent vector `v` to the product `ω(z)(v) * I(z)` in `Â^h(n)`, with
`ω(z)(v)` as the left factor: the term of `I` of each degree, seen through each linear
functional on the algebra of horizontal chord diagrams, is a complex function on `ℂⁿ` with this
derivative at `z`.

See more: cdm-vassiliev-book p.278
See more: cdm-vassiliev-book p.279
See more: cdm-vassiliev-book p.276
See more: cdm-vassiliev-book p.279
Convention: `I` is a function on all of `ℂⁿ` of which only the values on `U` matter, and the source's equation on the space `X` of all points with distinct coordinates is the case `U = X`; a function with values in the completed algebra is differentiated term by term, through every linear functional; the strands are numbered from 0; for `n = 0`, outside the source's `n ≥ 1`, every function is a solution. -/
def IsFormalSolutionOn (n : ℕ) (U : Set (Fin n → ℂ))
    (I : (Fin n → ℂ) → GradedCompletion (HorizontalAlgebra.gradedPart ℂ n)) : Prop :=
  IsOpen U ∧ (∀ z ∈ U, Function.Injective z) ∧
    ∀ z ∈ U, ∀ (d : ℕ) (φ : Module.Dual ℂ (HorizontalAlgebra ℂ n)),
      HasFDerivAt
        (fun w => φ (GradedCompletion.component (HorizontalAlgebra.gradedPart ℂ n) d (I w)))
        (LinearMap.toContinuousLinearMap
          (φ ∘ₗ GradedCompletion.component (HorizontalAlgebra.gradedPart ℂ n) d ∘ₗ
            LinearMap.mulRight ℂ (I z) ∘ₗ IsFormalSolutionOn.form n z)) z

end KZ

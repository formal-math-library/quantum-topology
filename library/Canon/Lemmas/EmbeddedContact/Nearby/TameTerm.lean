/-
Small terms of first order in equations of Cauchy-Riemann type on a punctured surface.
-/
import Canon.Lemmas.FloerApplications.Taubes.SurfaceOperator

/-!
# Small terms of first order

On a punctured surface with a vector field `Y` without zeros we consider the equations
`df(Y) + i df(i Y) = R (z, f(z), df(Y), df(i Y))`.  The first derivatives of `R` are bounded, and it
depends only a little on the derivative of `f`.

## Main definitions

* `EmbeddedContact.IsTameTerm v Y K ε r R`: these functions.
* `EmbeddedContact.IsFullTerm v Y K ε R`: the same for functions of all vectors.
-/

universe u

open Complex Metric Set
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type u} (v : Parametrisation M)

/-- The function `R` of the points of the punctured surface and of small vectors is smooth. Its
first derivatives are bounded by `K`, also those along the fields `Y` and `i Y`; the derivative in
the last two variables is bounded by `ε`, and it is a Lipschitz function of the vectors. -/
structure IsTameTerm (Y : v.Domain → ℂ) (K ε r : ℝ) (R : v.Domain → ℂ × ℂ × ℂ → ℂ) : Prop where
  contMDiffOn : ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ × ℂ × ℂ)) 𝓘(ℝ, ℂ) ∞
    (fun x : v.Domain × ℂ × ℂ × ℂ => R x.1 x.2) (v.interior ×ˢ ball 0 r)
  norm_fderiv_le (z : v.Domain) (q : ℂ × ℂ × ℂ) : z ∈ v.interior → ‖q‖ < r →
    ‖fderiv ℝ (R z) q‖ ≤ K
  norm_fderiv_snd_le (z : v.Domain) (q : ℂ × ℂ × ℂ) (P : ℂ × ℂ) : z ∈ v.interior → ‖q‖ < r →
    ‖fderiv ℝ (R z) q (0, P)‖ ≤ ε * ‖P‖
  norm_sub_le (z : v.Domain) (q q' : ℂ × ℂ × ℂ) (P : ℂ × ℂ) : z ∈ v.interior → ‖q‖ < r → ‖q'‖ < r →
    ‖fderiv ℝ (R z) q (0, P) - fderiv ℝ (R z) q' (0, P)‖ ≤ K * ‖q - q'‖ * ‖P‖
  norm_mfderiv_le (z : v.Domain) (q : ℂ × ℂ × ℂ) : z ∈ v.interior → ‖q‖ < r →
    let dR : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z => R z q) z
    ‖dR (Y z)‖ ≤ K ∧ ‖dR (I * Y z)‖ ≤ K

/-- The function `R` of the points of the punctured surface and of all vectors is smooth. Its first
derivatives in the vectors are bounded by `K`, in the last two variables by `ε`, and those along the
fields `Y` and `i Y` grow at most linearly. -/
structure IsFullTerm (Y : v.Domain → ℂ) (K ε : ℝ) (R : v.Domain → ℂ × ℂ × ℂ → ℂ) : Prop where
  contMDiffOn : ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ × ℂ × ℂ)) 𝓘(ℝ, ℂ) ∞
    (fun x : v.Domain × ℂ × ℂ × ℂ => R x.1 x.2) (v.interior ×ˢ univ)
  norm_fderiv_le (z : v.Domain) (q : ℂ × ℂ × ℂ) : z ∈ v.interior → ‖fderiv ℝ (R z) q‖ ≤ K
  norm_fderiv_snd_le (z : v.Domain) (q : ℂ × ℂ × ℂ) (P : ℂ × ℂ) : z ∈ v.interior →
    ‖fderiv ℝ (R z) q (0, P)‖ ≤ ε * ‖P‖
  norm_mfderiv_le (z : v.Domain) (q : ℂ × ℂ × ℂ) : z ∈ v.interior →
    let dR : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z => R z q) z
    ‖dR (Y z)‖ ≤ K * (1 + ‖q‖) ∧ ‖dR (I * Y z)‖ ≤ K * (1 + ‖q‖)

end EmbeddedContact

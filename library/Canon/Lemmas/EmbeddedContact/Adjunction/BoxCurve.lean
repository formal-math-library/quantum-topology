/-
Holomorphic curves in a flow box of the Reeb flow.
-/
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Complex.Basic

/-!
# Curves in a flow box

Near a point of a contact three-manifold there are coordinates `(t, q)` in `ℝ × ℂ` for which the
contact form is `dt + l_q (dq)` and the Reeb field is `∂/∂t`.  The contact planes are mapped
isomorphically to the plane of `q`, so a complex structure on them is a field `j` of complex
structures on the plane, which depends on `(t, q)`.  A holomorphic curve in the symplectisation
becomes a pair of functions: `W`, with the height as real and `t` as imaginary part, and `Q`.

## Main definitions

* `EmbeddedContact.IsFlowBoxCurve j l W Q ζ₀`: the pair `(W, Q)` is a holomorphic curve near `ζ₀`.
-/

open Complex Filter Topology
open scoped ComplexConjugate ContDiff

namespace EmbeddedContact

/-- Near `ζ₀` the functions `W` and `Q` are a holomorphic curve in the symplectisation of a flow
box, for the contact form `dt + l_q (dq)` and the field `j` of complex structures. -/
structure IsFlowBoxCurve (j : ℝ × ℂ → ℂ →L[ℝ] ℂ) (l : ℂ → ℂ →L[ℝ] ℝ) (W Q : ℂ → ℂ) (ζ₀ : ℂ) :
    Prop where
  contDiffAt : ContDiffAt ℝ ∞ W ζ₀
  contDiffAt_base : ContDiffAt ℝ ∞ Q ζ₀
  contDiffAt_field : ContDiffAt ℝ ∞ j ((W ζ₀).im, Q ζ₀)
  contDiffAt_form : ContDiffAt ℝ ∞ l (Q ζ₀)
  apply_apply : ∀ᶠ p in 𝓝 ((W ζ₀).im, Q ζ₀), ∀ a, j p (j p a) = -a
  pos (a : ℂ) : a ≠ 0 → 0 < (conj a * j ((W ζ₀).im, Q ζ₀) a).im
  equation_base : ∀ᶠ ζ in 𝓝 ζ₀, fderiv ℝ Q ζ I = j ((W ζ).im, Q ζ) (fderiv ℝ Q ζ 1)
  equation : ∀ᶠ ζ in 𝓝 ζ₀, fderiv ℝ W ζ 1 + I * fderiv ℝ W ζ I =
    l (Q ζ) (fderiv ℝ Q ζ I) - I * l (Q ζ) (fderiv ℝ Q ζ 1)

end EmbeddedContact

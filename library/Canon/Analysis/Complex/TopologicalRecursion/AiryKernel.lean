import Canon.Analysis.Complex.TopologicalRecursion.SpectralCurve
import Canon.Analysis.Complex.TopologicalRecursion.Kontsevich
import Canon.Analysis.Complex.TopologicalRecursion.Airy

noncomputable section

open Filter Topology Manifold MeasureTheory
open scoped ContDiff Real

namespace Complex

/-- The Airy function `Ai(z) = (2πi)⁻¹ ∫_{∞e^{-iπ/3}}^{∞e^{iπ/3}} exp(t³/3 - z t) dt`, written as
the Lebesgue integral over `s ∈ (0, ∞)` of the outgoing ray `t = s e^{iπ/3}` minus the ray
`t = s e^{-iπ/3}` (each with its factor `dt = e^{±iπ/3} ds`); absolutely convergent for all `z`.
See more: eynard-orantin-topological-recursion, §10.5, unnumbered (eq. 10-101).
Catalogue: qt-def-airy-kernel. -/
def airyAi (z : ℂ) : ℂ :=
  (2 * π * I)⁻¹ * ∫ s in Set.Ioi (0 : ℝ),
    (exp (π / 3 * I) * exp ((s * exp (π / 3 * I)) ^ 3 / 3 - z * (s * exp (π / 3 * I))) -
      exp (-(π / 3 * I)) *
        exp ((s * exp (-(π / 3 * I))) ^ 3 / 3 - z * (s * exp (-(π / 3 * I)))))

end Complex

namespace RandomMatrix

/-- The Tracy–Widom (Airy) kernel `K(x, x') = (Ai(x) Ai'(x') - Ai'(x) Ai(x')) / (x - x')` for
`x ≠ x'`, extended to the diagonal by its limit `K(x, x) = Ai'(x)² - Ai(x) Ai''(x)`.
See more: eynard-orantin-topological-recursion, §10.5, unnumbered (eq. 10-101).
Catalogue: qt-def-airy-kernel. -/
def airyKernel (x x' : ℂ) : ℂ :=
  if x = x' then deriv Complex.airyAi x ^ 2 - Complex.airyAi x * deriv (deriv Complex.airyAi) x
  else (Complex.airyAi x * deriv Complex.airyAi x' - deriv Complex.airyAi x * Complex.airyAi x') /
    (x - x')

/-- On the diagonal the Airy kernel is `Ai'(x)² - Ai(x) Ai''(x)`.
See more: eynard-orantin-topological-recursion, §10.5, unnumbered (eq. 10-101).
Catalogue: qt-def-airy-kernel. -/
@[simp] theorem airyKernel_self (x : ℂ) :
    airyKernel x x =
      deriv Complex.airyAi x ^ 2 - Complex.airyAi x * deriv (deriv Complex.airyAi) x :=
  if_pos rfl

/-- Off the diagonal the Airy kernel is `(Ai(x) Ai'(x') - Ai'(x) Ai(x')) / (x - x')`.
See more: eynard-orantin-topological-recursion, §10.5, unnumbered (eq. 10-101).
Catalogue: qt-def-airy-kernel. -/
theorem airyKernel_of_ne {x x' : ℂ} (h : x ≠ x') :
    airyKernel x x' =
      (Complex.airyAi x * deriv Complex.airyAi x' - deriv Complex.airyAi x * Complex.airyAi x') /
        (x - x') :=
  if_neg h

end RandomMatrix

namespace TopologicalRecursion.SpectralCurve

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  {ι : Type*} [Fintype ι] (S : SpectralCurve X ι)

/-- The auxiliary quantity `U_k^{(g)}(q, q', p_K) = Σ_{m=0}^{g} Σ_{J ⊆ K}
W_{j+1}^{(m)}(q, p_J) W_{k-j+1}^{(g-m)}(q', p_{K∖J}) + W_{k+2}^{(g-1)}(q, q', p_K)`, `j = |J|`,
built from the correlation functions `W = S.correlator κ`; the last term is `0` for `g = 0`.
See more: eynard-orantin-topological-recursion, Appendix A, unnumbered (eq. A-8), within the proof
of Theorem 4.5.
Catalogue: qt-def-auxiliary-quantity-u-k-g-used-in-the-proof-of-theorem-4-5. -/
def auxiliaryU (κ : Matrix (Fin S.genus) (Fin S.genus) ℂ) (g k : ℕ) (q q' : X) (p : Fin k → X) :
    ℂ :=
  (∑ m : Fin (g + 1), ∑ J : Finset (Fin k),
    S.correlator κ m J.card (Fin.cons q (J.subtuple p)) *
      S.correlator κ (g - m) Jᶜ.card (Fin.cons q' (Jᶜ.subtuple p))) +
    if g = 0 then 0 else S.correlator κ (g - 1) (k + 1) (Fin.cons q (Fin.cons q' p))

end TopologicalRecursion.SpectralCurve

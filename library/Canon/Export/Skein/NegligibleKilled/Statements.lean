/-
Negligible elements inserted in a box are killed: statement.
-/
import Canon.Export.Skein.BoxInsertion
import Canon.TemperleyLieb.MarkovTrace
import Canon.TemperleyLieb.Algebra
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.GroupTheory.OrderOfElement

/-!
# Functionals that vanish on threadings of `S_{r-1}`
-/

open Module
open scoped Manifold ContDiff

namespace Export

universe u

/-- **Negligible elements are killed.**  Let `A⁴` have order `r ≥ 2` in a field `K` in which
`r ≠ 0`, let `δ = -A² - A⁻²` and let `q` be a linear map out of the skein module of an oriented
3-manifold that vanishes on every framed link with one component coloured by `S_{r-1}` and the
others by any polynomials.  Then `q` vanishes on the result of inserting a negligible element `z`
of the Temperley–Lieb algebra on `N` strands in a box, whatever the tangle outside: the sum over
the diagrams `D` of the coefficient of `z` at `D` times the value at the link of `D`.

Catalogue: qt-thm-w-export-negligible-mem-killed
Convention: the framed manifold of the text is an oriented manifold with the skein module of banded links, the framing of the box being the blackboard one; the manifold may have boundary, and a combination of tangles outside is covered by linearity. -/
theorem negligible_mem_killed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace H M]
    [IsManifold I ∞ M] (hE : finrank ℝ E = 3) (o : Manifold.Orientation I M)
    {K : Type u} [Field K] {A : Kˣ} {δ : K} (hδ : δ = -(A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2)
    {r : ℕ} (hr : 2 ≤ r) (hA : orderOf (A ^ 4) = r) (hrK : (r : K) ≠ 0)
    {V : Type*} [AddCommGroup V] [Module K V] (q : Skein.SkeinModule o K A →ₗ[K] V)
    (hq : ∀ (L : Skein.FramedLink I M) (k : ℕ) (b : Fin k → ℝ × ℝ → M),
      IsBandParametrisation L b → ∀ (P : Fin k → Polynomial K) (i : Fin k),
        P i = Polynomial.Chebyshev.S K ((r : ℤ) - 1) → q (colouredLink o A P b) = 0)
    {φ : EuclideanSpace ℝ (Fin 3) → M} {N : ℕ} {x : Fin N → ℝ}
    {L : TemperleyLiebB.Diagram N N → Skein.FramedLink I M} (hL : IsBoxInsertion o φ x x L)
    {z : TemperleyLiebB.TL K δ N} (hz : TemperleyLiebB.IsNegligible K δ (a := N) (b := N) z) :
    ∑ D, (TemperleyLiebB.TL.basis K δ N).repr z D • q (Skein.SkeinModule.mk o K A (L D)) = 0 :=
  sorry

end Export

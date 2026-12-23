/-
The pairing of wheels in the value of the Århus integral of a lens space.
-/
import Canon.Jacobi.FullWheels
import Canon.Jacobi.InnerProduct
import Canon.Jacobi.Truncation
import Canon.Lemmas.Jacobi.Truncation
import Canon.Lemmas.RingTheory.GradedCompletion

/-!
# The pairing of wheels for lens spaces

The formula of Bar-Natan and Lawrence for the invariant of a lens space has as one factor the
pairing of the wheels element with the quotient of its rescaling by itself.

## Main definition

* `Aarhus.lensPairing p`: the series `⟨Ω_x, Ω_x⁻¹ Ω_{x/p}⟩`.
* `Aarhus.thetaExp c`: the series `exp (c θ)`.
-/

noncomputable section

namespace Aarhus

open Jacobi

/-- The wheels element with the variable divided by `p`, that is every diagram with `j` legs
multiplied by `p ^ (-j)`; a product of wheels of degree `d` has `d` legs. -/
def scaledWheels (p : ℕ) : FullOpenSpace.Completed ℂ :=
  GradedCompletion.mk _ fun d =>
    ⟨(p : ℂ)⁻¹ ^ d • GradedCompletion.component _ d (FullOpenSpace.wheels ℂ),
      Submodule.smul_mem _ _ (GradedCompletion.component_mem _ _)⟩

/-- The pairing `⟨Ω_x, Ω_x⁻¹ Ω_{x/p}⟩`, a series of trivalent graphs: `Ω_x` is the wheels
element `exp (∑ b_{2n} ω_{2n})`, `Ω_x⁻¹` is `exp (-∑ b_{2n} ω_{2n})`, `Ω_{x/p}` is `Ω_x` with
every diagram with `j` legs multiplied by `p ^ (-j)`, the product is the disjoint union, and the
pairing `FullOpenSpace.innerProduct`, which glues the legs of the two diagrams in all ways, is
extended bilinearly to the series: the term of degree `n` is the sum, over all pairs of a term of
the first series and a term of the second, of the part with `2 n` vertices of their pairing. Only
finitely many pairs contribute to each degree (`Aarhus.component_lensPairing`). Its product with
`⟨Ω_x, Ω_x⟩` is `⟨Ω_x, Ω_{x/p}⟩` (`Jacobi.lensPairing_mul_wheelsPairing_one`), so for `p = 1` it is
`1`.

See more: ohtsuki-problems-invariants p.155
See more: bar-natan-lawrence-rational-surgery-formula p.10
Convention: only the factor `⟨Ω_x, Ω_x⁻¹ Ω_{x/p}⟩` of the lens value: it depends on `p` alone, `q` entering the other factor (`Aarhus.thetaExp`); `p ≥ 1`, and at `p = 0`, outside the domain, `p⁻¹` is read as `0`; complex coefficients; degree is half the number of vertices. -/
def lensPairing (p : ℕ) : Space.Completed ℂ :=
  ⟨PowerSeries.mk fun n => ∑ᶠ d : ℕ × ℕ, Space.vertexProj ℂ Empty (2 * n)
      (FullOpenSpace.innerProduct ℂ (GradedCompletion.component _ d.1 (FullOpenSpace.wheels ℂ))
        (GradedCompletion.component _ d.2
          (GradedCompletion.exp (-FullOpenSpace.wheelSeries ℂ) * scaledWheels p))),
    fun n => by
      rw [PowerSeries.coeff_mk]
      exact finsum_induction _ (Submodule.zero_mem _) (fun _ _ => Submodule.add_mem _)
        fun _ => Space.vertexProj_mem ℂ (2 * n) _⟩

/-- The series `exp (c θ)` in the completed algebra of trivalent graphs, for the theta graph `θ`,
two vertices joined by three edges and both oriented counterclockwise in the plane; the degree of
`θ` is one. Its term of degree `n` is `cⁿ / n!` times the disjoint union of `n` theta graphs, which
determines it (`Aarhus.eq_thetaExp_iff`). Exponentials multiply,
`exp ((a + b) θ) = exp (a θ) exp (b θ)` (`Aarhus.thetaExp_add`).

See more: ohtsuki-problems-invariants p.155
Convention: the product under the exponential is the disjoint union, and `θ` is `Jacobi.Diagram.theta`. -/
def thetaExp (c : ℂ) : Space.Completed ℂ :=
  GradedCompletion.exp (GradedCompletion.ofHomogeneous _ 1
    ⟨c • Diagram.theta.cls ℂ,
      Submodule.smul_mem _ _ (Space.cls_mem_trivalentPart ℂ Diagram.theta)⟩)

end Aarhus

end

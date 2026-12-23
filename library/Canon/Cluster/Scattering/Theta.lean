import Canon.Cluster.Scattering.BrokenLine

/-!
# Theta functions of a scattering diagram

The theta function `ϑ_{Q, m₀}` of a scattering diagram in the sense of Gross, Hacking, Keel and
Kontsevich: the formal sum of the final monomials of the broken lines for the exponent `m₀`
that end at the point `Q`. The broken lines are those of `Canon.Cluster.Scattering.BrokenLine`
for the quantum parameter `1`, at which a line that carries the monomial `c z ^ m` and bends at
a point `x` takes a term of `c z ^ m * ∏ f ^ |⟨n₀, m⟩|`, the product over the walls through
`x`: the rule of the source.

## Main definitions

* `Cluster.BrokenLine`: the broken lines of a scattering diagram.
* `Cluster.ScatteringDiagram.theta`: the coefficients of the theta function `ϑ_{Q, m₀}`.
-/

namespace Cluster

variable {ι : Type*} [Fintype ι] {ex : Finset ι}
variable {B : Matrix ι ex ℤ} {k : Type*} [CommRing k]

/-- A *broken line* of the scattering diagram `𝔇` for an exponent `m₀ ≠ 0` with end point `Q`
off the support: a piecewise linear path on `(-∞, 0]` that avoids the singular locus, ends at
`Q`, moves with velocity minus the exponent of the monomial `c z ^ m` that it carries, starts
with `z ^ m₀`, and bends only where this monomial becomes a term, of another exponent, of
`c z ^ m * ∏ f ^ |⟨n₀, m⟩|`, the product over the walls through the bend point. It is a quantum
broken line for the quantum parameter `1`, given by the times and new monomials of its bends.

See more: ghkk-canonical-bases-cluster p.39
Convention: a path is given by its bends, so its domains of linearity are the intervals between them; `n₀` is the normal in `N⁺` and the power is the absolute value of `⟨n₀, m⟩`, as for the normal oriented positively on `m`; at a bend the exponent changes; `k` may be any commutative ring. -/
abbrev BrokenLine (𝔇 : ScatteringDiagram B k) (m₀ : ι → ℤ) (Q : ι → ℝ) :=
  QuantumBrokenLine 𝔇 1 m₀ Q

/-- The *theta function* `ϑ_{Q, m₀}` of a scattering diagram `𝔇`, for an exponent `m₀` and an
end point `Q`: the formal sum `∑ γ, c(γ) z ^ F(γ)` over the broken lines `γ` of `𝔇` with
initial monomial `z ^ m₀` and end point `Q`, where `c(γ) z ^ F(γ)` is the final monomial of
`γ`, the monomial that the line carries on its last segment, which ends at `Q` at the time `0`.
The sum is given as the function that sends an exponent `a` to the coefficient of `z ^ a`: the
sum of the final coefficients `c(γ)` of the broken lines whose final exponent `F(γ)` is `a`.
For `m₀ = 0` the theta function is `1`.

The broken lines are those of `Cluster.BrokenLine`. There
a line that carries the monomial `c z ^ m` and bends at a point `x` goes on with a term, of
another exponent, of `c z ^ m * ∏ f ^ |⟨n₀, m⟩|`, the product over the walls through `x`, with
normal `n₀` and wall functions `f`: this is the rule of Gross, Hacking, Keel and Kontsevich.

See more: ghkk-canonical-bases-cluster p.40
See more: ghkk-canonical-bases-cluster p.39
Convention: coefficients give the sum, no completed ring; for `Q` on a wall and `m₀ ≠ 0` every coefficient is `0`, outside the source's domain; diagram and walls are those of `Cluster.ScatteringDiagram`, normals positive in the basis `ex`, `p*` injective, so finitely many lines share a final exponent. -/
noncomputable def ScatteringDiagram.theta (𝔇 : ScatteringDiagram B k) (Q : ι → ℝ) (m₀ : ι → ℤ)
    (a : ι → ℤ) : k :=
  if m₀ = 0 then (if a = 0 then 1 else 0)
  else ∑ᶠ γ : BrokenLine 𝔇 m₀ Q, if γ.finalExponent = a then γ.finalCoeff else 0

end Cluster

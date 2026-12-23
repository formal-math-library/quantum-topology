import Canon.AlgebraicTopology.StableHomotopy.SignTwist

/-!
# The twists `X^δ` and `X^γ` of a `ℤ/2`-spectrum

Freed–Hopkins attach to a `ℤ/2`-spectrum `X` its two twists `X^δ = S^δ ∧ X` and
`X^γ = S^γ ∧ X` by the virtual representations `δ = σ - 1` and `γ = 1 - σ` of `ℤ/2`, where `σ` is
the real sign representation. The two twists are `GSpectrum.deltaTwist` and
`GSpectrum.gammaTwist`; this file joins them in one pair.

## Main definitions

* `GSpectrum.signTwists X`: the pair `(X^δ, X^γ)`.
-/

namespace GSpectrum

/-- The twists `X^δ = S^δ ∧ X` and `X^γ = S^γ ∧ X` of a `ℤ/2`-spectrum `X` by the virtual
representations `δ = σ - 1` and `γ = 1 - σ`, where `σ` is the real sign representation of `ℤ/2`
and `1` the trivial one-dimensional representation, as the pair `(X^δ, X^γ)`.

See more: freed-hopkins-reflection-positivity-invertible-phases p.47
See more: freed-hopkins-reflection-positivity-invertible-phases p.47
Convention: the first component is `X^δ`, the second `X^γ`; `ℤ/2` is `ℤˣ`, a `ℤ/2`-spectrum is a naive one; `S^δ ∧ X` and `S^γ ∧ X` are taken in `ho Sh_{ℤ/2}`, modelled for every `X` by `Ω (X ∧ S^σ)` and by `Ω^σ (X ∧ S¹)`, the pointed maps from `S^σ` into the suspension. -/
def signTwists (X : GSpectrum.{0} ℤˣ) : GSpectrum.{0} ℤˣ × GSpectrum.{0} ℤˣ :=
  (X.deltaTwist, X.gammaTwist)

end GSpectrum

import Canon.AlgebraicTopology.StableHomotopy.Smash

/-!
# The suspension of a spectrum

The suspension `ΣX = X ∧ S¹` of a sequential spectrum `X`, the smash product of `X` with the
circle `S¹ = I/{0, 1}`. Its homotopy groups are those of `X` shifted by one (Freed–Hopkins
§6.1.3), and the `k`-fold suspension `Σ^k X` is the `k`-th iterate.

## Main definitions

* `SequentialSpectrum.suspension X`: the suspension `ΣX = X ∧ S¹`.
* `SequentialSpectrum.suspensionMk X n`: the quotient map `X_n × I → X_n ∧ S¹`.
-/

universe u

open scoped unitInterval

namespace SequentialSpectrum

variable (X : SequentialSpectrum.{u})

/-- The suspension `ΣX = X ∧ S¹` of a sequential spectrum: the smash product of `X` with the
pointed space `Z = S¹`, in the sense of Freed–Hopkins §6.1.1. Its `n`-th space is `X_n ∧ S¹`, the
circle being the interval `I` with its two ends collapsed to the base point, and its structure
maps are induced by those of `X`: with the structure circle on the left, as in a spectrum,
`s_n (t, [x, r]) = [s_n (t, x), r]`. By §6.1.3 it shifts the homotopy groups up by one, and the
`k`-fold suspension `Σ^k X` is its `k`-th iterate.

See more: freed-hopkins-reflection-positivity-invertible-phases p.40
See more: freed-hopkins-reflection-positivity-invertible-phases p.42
Convention: the circle `S¹` is modelled as `I/{0, 1}`, based at the class of the ends, the model of the circle in the structure maps of a spectrum -/
def suspension : SequentialSpectrum.{u} :=
  X.smashPair I {0, 1} 0

/-- The quotient map `X_n × I → X_n ∧ S¹`, sending a point `(x, t)` to its class `[x, t]`. -/
def suspensionMk (n : ℕ) : C(X.space n × I, X.suspension.space n) :=
  ⟨Quot.mk _, continuous_quot_mk⟩

end SequentialSpectrum

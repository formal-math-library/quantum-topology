/-
Galois conjugates and complex volumes of Neumann–Zagier data.
-/
import Canon.Analysis.SpecialFunctions.Dilogarithm.Core
import Canon.KnotResurgence.NeumannZagier
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Galois conjugates and complex volumes of Neumann–Zagier data

An embedding of the shape field sends a solution of the gluing equations to another one.  A
solution has a complex volume `S₀`, given by dilogarithms, a choice of logarithms of
the shapes that solves the logarithmic equations, and the combinatorial flattening; it is taken
modulo `π² / 6`.

## Main definitions

* `NeumannZagierDatum.conjugate`: the datum at the conjugate shapes.
* `NeumannZagierDatum.IsComplexVolume`: the complex volumes of a datum.
-/

noncomputable section

open Finset

open scoped Real

namespace NeumannZagierDatum

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (D : NeumannZagierDatum ι)

/-- The **Galois conjugate** of a datum by a ring endomorphism `σ` of `ℂ`: the same matrices and
flattening at the shapes `σ (z j)`. Each embedding in `ℂ` of the field of the shapes gives exactly
one conjugate (theorem `NeumannZagierDatum.existsUnique_conjugate`), whose perturbative series has
the images of the coefficients (theorem `NeumannZagierDatum.normalisedSeries_conjugate_eq_map`).

See more: standard textbooks
Convention: `σ` stands for its restriction to the field of the shapes, an arbitrary embedding. -/
def conjugate (σ : ℂ →+* ℂ) : NeumannZagierDatum ι where
  A := D.A
  B := D.B
  ν := D.ν
  z j := σ (D.z j)
  f := D.f
  f'' := D.f''
  attached := D.attached
  z_ne j := ⟨(map_ne_zero σ).2 (D.z_ne j).1,
    fun h => (D.z_ne j).2 (σ.injective (h.trans (map_one σ).symm))⟩
  equation i := by
    have h := congrArg σ (D.equation i)
    simpa [map_prod, map_zpow₀, map_div₀] using h
  flattening := D.flattening

/-- `V` is `m π² / 6` more than **the leading exponent of the state integral at a critical point**
over the shapes: for some logarithms `Z`, `Z''` of `z`, `z'' = 1 - 1/z` with `A Z + B Z'' = π i ν`
it is `m π² / 6` plus the sum over the shapes of `L(Z) - (Z - π i f) (Z'' + π i f'') / 2`, where
`L(Z) = Li₂(1/z) + (Z'' - log z'') Z` is the branch of `Li₂(e^(-Z))` whose derivative is `Z''`. -/
def IsLeadingValue (m : ℤ) (V : ℂ) : Prop :=
  ∃ Z Z'' : ι → ℂ,
    (∀ j, Complex.exp (Z j) = D.z j ∧ Complex.exp (Z'' j) = 1 - 1 / D.z j) ∧
    (∀ i, ∑ j, ((D.A i j : ℂ) * Z j + (D.B i j : ℂ) * Z'' j) = π * Complex.I * D.ν i) ∧
    V = (m : ℂ) * (π ^ 2 / 6 : ℝ) +
      ∑ j, (Complex.dilog (1 / D.z j) + (Z'' j - Complex.log (1 - 1 / D.z j)) * Z j -
        (Z j - π * Complex.I * D.f j) * (Z'' j + π * Complex.I * D.f'' j) / 2)

/-- `V` is a **complex volume** of the datum at its shapes, the value `S₀` of Dimofte–Garoufalidis:
it is congruent modulo `π² / 6` to the leading exponent of the state integral at a critical point
over the shapes. At the shapes of the complete hyperbolic structure its imaginary part is minus the
volume of the manifold (`NeumannZagierDatum.IsComplexVolume.im_eq_neg_volume`).

See more: dimofte-garoufalidis-quantum-content-gluing p.27 ; dimofte-garoufalidis-quantum-content-gluing p.28
Convention: the printed formula for `S₀`; at the shapes `e^(π i/3)` of the figure-eight knot it is `-i Vol`, so `e^(S₀/ħ)` is `e^(Vol/(2 π τ))` at `ħ = -2 π i τ`; `log` and `Li₂` are principal, and modulo `π² / 6` the value is independent of the logarithms chosen. -/
def IsComplexVolume (V : ℂ) : Prop :=
  ∃ m : ℤ, D.IsLeadingValue m V

end NeumannZagierDatum

end

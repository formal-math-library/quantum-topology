import Canon.Algebra.Vertex.Virasoro.Basic
import Canon.NumberTheory.ModularForms.LevelOne.Discriminant

open Complex
open scoped Real UpperHalfPlane

noncomputable section

namespace VirasoroAlgebra

/-- A complex weight `h` is degenerate at central charge `c = 1` if `h = n²/4` for some
`n ∈ ℕ`, i.e. `h` lies in the `c = 1` Kac table `h_{r,s} = (r - s)²/4`. The index `n ≥ 0` is
determined by `h`. The source's `n ∈ ℤ` is read as `|n|`: for negative `n` the formula (6.7),
as we read it, would subtract a different vector. These are the weights at which the `c = 1` Verma module has a
null state; the first one is at level `n + 1`.
See more: Dijkgraaf thesis, A geometrical approach to two-dimensional conformal field theory, §6.1,
eq. (6.7), p. 91.
Catalogue: qt-def-virasoro-character-at-c-1. -/
def IsDegenerateWeightCOne (h : ℂ) : Prop :=
  ∃ n : ℕ, h = (n : ℂ) ^ 2 / 4

open Classical in
/-- The Virasoro character at central charge `c = 1` of weight `h ∈ ℂ`, as a function of
`τ ∈ ℍ`, `q = e^{2πiτ}`, with `q^a = e^{2πiaτ}`:
`χ_h^{Vir}(q) = η(q)⁻¹ (q^{n²/4} - q^{(n+2)²/4})` if `h = n²/4` with `n ∈ ℕ`, where the null
vector at level `n + 1` is subtracted, and `χ_h^{Vir}(q) = η(q)⁻¹ q^h` (the Verma-module
character) otherwise. Here `η = ModularForm.eta` includes `q^{1/24}`, so this is
`tr q^{L₀ - c/24}` at `c = 1`. The weight `h = 0` gives the vacuum character `η⁻¹ (1 - q)`.
See more: Dijkgraaf thesis, A geometrical approach to two-dimensional conformal field theory, §6.1,
eq. (6.7), p. 91.
Catalogue: qt-def-virasoro-character-at-c-1. -/
def characterCOne (h : ℂ) (τ : ℍ) : ℂ :=
  if hd : IsDegenerateWeightCOne h then
    (cexp (2 * π * I * h * τ) - cexp (2 * π * I * (((hd.choose : ℂ) + 2) ^ 2 / 4) * τ)) /
      ModularForm.eta τ
  else
    cexp (2 * π * I * h * τ) / ModularForm.eta τ

end VirasoroAlgebra

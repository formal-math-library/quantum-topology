import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic

noncomputable section

universe w u

open scoped UpperHalfPlane ComplexConjugate

namespace CFT

/-- The field content of the edge theory of an anyon model with sector labels `L`. For each
sector `a` (the anyon emerging on the surface) it gives the space `H_a` of fields of the
two-dimensional theory, with the commuting operators `L₀`, `L̄₀` whose joint generalized weight
spaces are finite-dimensional and span `H_a`. It also gives the central charges `c`, `c̄` and the
vacuum sector, which holds the fields of trivial monodromy.
See more: kitaev-anyons, footnote 16, p. 63.
Catalogue: qt-def-vacuum-character-and-sector-character-of-edge-excitations. -/
structure EdgeTheory (L : Type u) where
  /-- The vacuum sector `1`: fields with trivial monodromy. -/
  vacuum : L
  /-- The space `H_a` of fields in sector `a`. -/
  space : L → ModuleCat.{w} ℂ
  /-- The holomorphic weight operator `L₀` on `H_a`. -/
  weight (a : L) : Module.End ℂ (space a)
  /-- The antiholomorphic weight operator `L̄₀` on `H_a`. -/
  weightBar (a : L) : Module.End ℂ (space a)
  /-- `L₀` and `L̄₀` commute. -/
  commute_weight (a : L) : Commute (weight a) (weightBar a)
  /-- Each joint generalized weight space `H_a(h, h̄)` is finite-dimensional. -/
  finiteDimensional_weightSpace (a : L) (h hbar : ℂ) :
    FiniteDimensional ℂ ↥((weight a).maxGenEigenspace h ⊓ (weightBar a).maxGenEigenspace hbar)
  /-- `H_a` is spanned by its joint generalized weight spaces `H_a(h, h̄)`. -/
  iSup_weightSpace_eq_top (a : L) :
    ⨆ (h : ℂ) (hbar : ℂ), (weight a).maxGenEigenspace h ⊓ (weightBar a).maxGenEigenspace hbar = ⊤
  /-- The holomorphic central charge `c`. -/
  centralCharge : ℝ
  /-- The antiholomorphic central charge `c̄` (`c₋ = c - c̄` is the chiral central charge). -/
  centralChargeBar : ℝ

namespace EdgeTheory

variable {L : Type u} (E : EdgeTheory.{w, u} L)

/-- The joint generalized weight space `H_a(h, h̄)` of `L₀`, `L̄₀` on the fields of sector `a`.
See more: kitaev-anyons, footnote 16, p. 63.
Catalogue: qt-def-vacuum-character-and-sector-character-of-edge-excitations. -/
def weightSpace (a : L) (h hbar : ℂ) : Submodule ℂ (E.space a) :=
  (E.weight a).maxGenEigenspace h ⊓ (E.weightBar a).maxGenEigenspace hbar

/-- The sector character `χ_a(τ) = Tr_{H_a} q^{L₀ - c/24} q̄^{L̄₀ - c̄/24}`, `q = e^{2πiτ}`. It sums
over the fields of the sector `a`: each pair of weights `(h, h̄)` contributes with multiplicity
the dimension of the corresponding weight space of sector `a`.
See more: kitaev-anyons, footnote 16, p. 63.
Catalogue: qt-def-vacuum-character-and-sector-character-of-edge-excitations. -/
def sectorCharacter (a : L) (τ : ℍ) : ℂ :=
  ∑' p : ℂ × ℂ, (Module.finrank ℂ (E.weightSpace a p.1 p.2) : ℂ) *
    Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ) * (p.1 - E.centralCharge / 24)) *
    Complex.exp (-(2 * Real.pi * Complex.I * conj (τ : ℂ) * (p.2 - E.centralChargeBar / 24)))

/-- The vacuum character `χ₁`: the sum over the fields with trivial monodromy, i.e. the sector
character of the vacuum sector.
See more: kitaev-anyons, footnote 16, p. 63.
Catalogue: qt-def-vacuum-character-and-sector-character-of-edge-excitations. -/
def vacuumCharacter (τ : ℍ) : ℂ := E.sectorCharacter E.vacuum τ

end EdgeTheory

end CFT

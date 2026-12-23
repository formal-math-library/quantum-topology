import Canon.Geometry.Manifold.RiemannSurface.Differential
import Mathlib.Analysis.Meromorphic.TrailingCoefficient

open scoped LinearAlgebra.Projectivization

namespace RiemannSurface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

open scoped Classical in
/-- Homogeneous coordinates `(f_0(P), …, f_n(P))` of the canonical map at `P`, for differentials
`ω_i = f_i dz` in the chart `z` at `P`: after multiplying every `f_i` by `(z - z(P))^{-m}`,
`m = min_i ord_P(ω_i)`, the value at `P`, i.e. the trailing (leading Laurent) coefficient of `f_i`
at `z(P)` when `ord_P(ω_i) = m` and `0` when `ord_P(ω_i) > m`.
Original citation: Milne, Modular Functions and Modular Forms, p. 23.
See more: McMullen, Riemann Surfaces (Math 213b course notes), §13, before Theorem 13.1.
Catalogue: nt-con-canonical-map. -/
noncomputable def canonicalMapCoords {n : ℕ} (ω : Fin (n + 1) → MeromorphicOneForm X) (P : X) :
    Fin (n + 1) → ℂ :=
  fun i =>
    if (ω i).order P = Finset.univ.inf fun j => (ω j).order P then
      meromorphicTrailingCoeffAt ((ω i).localForm ⟨chartAt ℂ P, chart_mem_atlas ℂ P⟩).coeff
        (chartAt ℂ P P)
    else 0

open scoped Classical in
/-- The canonical map `φ : X → ℙⁿ(ℂ)`, `P ↦ (f_0(P) : … : f_n(P))`, of a compact Riemann surface
`X` of genus `g ≥ 2`, not hyperelliptic, attached to a basis `ω_0, …, ω_n` (`n = g - 1`) of its
holomorphic differentials, `ω_i = f_i dz` near `P`, the `f_i` first multiplied by one meromorphic
function making them holomorphic at `P` and not all zero there (`canonicalMapCoords`). Defined for
any family of meromorphic differentials; the junk value `(1 : 0 : … : 0)` is taken at points near
which every `ω_i` vanishes identically.
Original citation: Milne, Modular Functions and Modular Forms, p. 23.
See more: McMullen, Riemann Surfaces (Math 213b course notes), §13, before Theorem 13.1.
Catalogue: nt-con-canonical-map. -/
noncomputable def canonicalMap {n : ℕ} (ω : Fin (n + 1) → MeromorphicOneForm X) (P : X) :
    ℙ ℂ (Fin (n + 1) → ℂ) :=
  if h : canonicalMapCoords ω P ≠ 0 then Projectivization.mk ℂ _ h
  else Projectivization.mk ℂ (Pi.single 0 1) fun h => one_ne_zero (Pi.single_eq_zero_iff.1 h)

end RiemannSurface

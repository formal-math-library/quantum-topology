import Canon.YangLee.StringNet
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# Statements: the spectrum of the doubled Yang-Lee model

The Levin-Wen Hamiltonians of the doubled Yang-Lee and the doubled Fibonacci model on a honeycomb
torus have the same spectrum.
-/

open Module.End YangLee.StringNet

namespace FurtherTheorems

/-- **The doubled Yang-Lee and the doubled Fibonacci model have the same spectrum.** On the
honeycomb torus of `P = L²` plaquettes, `L ≥ 3`, let `H t = -∑_p B_p` be the Levin-Wen Hamiltonian
with the parameter `t`: the doubled Yang-Lee one for `t = s` with `s² = -1/φ`, and the doubled
Fibonacci one for `t = r` with `r² = φ`. Then `H s` and `H r` have the same eigenvalues, with the
same algebraic and the same geometric multiplicities. In both models the energy counts fluxes: the
eigenspace for `μ` is spanned by the states for which there is a set `S` of plaquettes with
`μ = -P + |S|` such that the flux is `τ` through the members of `S`, that is `B_p = 0`, and trivial
through all other plaquettes, that is `B_p = 1`.

Catalogue: qt-thm-w-part-galois-conjugate-phases-1
See more: fghttw-galois-conjugates-topological p.7
Convention: the energy is the source's at unit coupling minus the number `P` of plaquettes; both square roots of `-1/φ` and of `φ` are allowed as parameters. -/
theorem doubledYangLee_spectrum_eq_doubledFibonacci (L : ℕ) [NeZero L] (hL : 3 ≤ L) (s r : ℂ)
    (hs : s ^ 2 = -(Real.goldenRatio : ℂ)⁻¹) (hr : r ^ 2 = Real.goldenRatio) :
    let H : ℂ → Module.End ℂ (EuclideanSpace ℂ (Labelling L)) :=
      fun t => hamiltonian 1 t - ((L : ℂ) ^ 2) • 1
    (H s).charpoly = (H r).charpoly ∧
      (∀ μ : ℂ, Module.finrank ℂ (eigenspace (H s) μ) = Module.finrank ℂ (eigenspace (H r) μ)) ∧
      ∀ t ∈ ({s, r} : Set ℂ), ∀ μ : ℂ, eigenspace (H t) μ =
        ⨆ S ∈ {S : Finset (ZMod L × ZMod L) | μ = -(L : ℂ) ^ 2 + S.card},
          ⨅ p, eigenspace (plaquetteOperator t p) (if p ∈ S then 0 else 1) := sorry

end FurtherTheorems

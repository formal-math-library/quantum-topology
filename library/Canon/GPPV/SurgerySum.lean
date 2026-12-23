import Canon.GukovManolescu.Plumbing
import Canon.LinearAlgebra.Matrix.Inertia
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# The quantum invariant of a plumbed manifold

The surgery formula of Reshetikhin and Turaev on the link of a plumbing tree is an explicit
finite sum.

## Main definitions

* `Plumbing.qNumber k x`: `[x] = (ζ^{x/2} - ζ^{-x/2}) / (ζ^{1/2} - ζ^{-1/2})` at `ζ = exp (2πi/k)`.
* `Plumbing.Graph.surgerySum Γ k`: the sum `F(Γ)` over the colourings.
* `Plumbing.Graph.wrtValue Γ k`: the quotient of the surgery formula, which is the invariant `τ_k`
  of the plumbed manifold when the linking matrix is invertible.
-/

open Complex

namespace Plumbing

/-- The quantum integer `[x] = (ζ^{x/2} - ζ^{-x/2}) / (ζ^{1/2} - ζ^{-1/2})` at
`ζ = exp (2πi/k)`, a power `ζ^y` standing for `exp (2πiy/k)`. -/
noncomputable def qNumber (k : ℕ) (x : ℤ) : ℂ :=
  (exp (Real.pi * I * x / k) - exp (-(Real.pi * I * x / k))) /
    (exp (Real.pi * I / k) - exp (-(Real.pi * I / k)))

open Classical in
/-- The sum `F(Γ)` over the colourings `n` of the vertices by `1, …, k - 1` of the product of
`[n_v]^{2 - deg v} ζ^{m_v (n_v² - 1)/4}` over the vertices and of `[n_u n_v]` over the edges, at
`ζ = exp (2πi/k)`; each edge is counted once, at its smaller end.

See more: gppv-bps-spectra-3 p.54
Convention: the coloured Jones polynomial of the plumbing link times the quantum dimensions, with the constant and the factors `2i` cancelled as the graph is a tree; meant for trees and `k ≥ 2` (edgeless graphs give products of one-vertex sums); `ζ^y` is `exp (2πiy/k)`; this sum at `+1` is minus the closed value printed in the source, that at `-1` is the printed one. -/
noncomputable def Graph.surgerySum {s : ℕ} (Γ : Graph s) (k : ℕ) : ℂ :=
  ∑ n ∈ Fintype.piFinset fun _ : Fin s => Finset.Icc 1 (k - 1),
    (∏ v, qNumber k (n v) ^ (2 - (Γ.degree v : ℤ)) *
        exp (2 * Real.pi * I * (Γ.weight v * ((n v : ℤ) ^ 2 - 1) : ℤ) / (4 * k))) *
      ∏ u, ∏ v, if u < v ∧ Γ.graph.Adj u v then qNumber k (n u * n v) else 1

/-- The one-vertex plumbing graph of weight `w`, the unknot with framing `w`. -/
def singleVertex (w : ℤ) : Graph 1 where
  graph := ⊥
  weight _ := w

/-- The quotient `F(Γ) / (F(+1)^{b₊} F(-1)^{b₋})` of the surgery formula, where `±1` are the
one-vertex graphs and `b₊`, `b₋` count the positive and the negative eigenvalues of the linking
matrix.  For a tree `Γ` with invertible linking matrix it is the `SU(2)`
**Witten–Reshetikhin–Turaev invariant** `τ_k` of the plumbed rational homology sphere, normalised
to be `1` on the 3-sphere, and `√(2/k) sin(π/k) τ_k` is its Chern–Simons partition function.

See more: gppv-bps-spectra-3 p.54
Convention: a function of the graph and `k`, at `ζ = exp (2πi/k)`; the domain is trees with invertible linking matrix and `k ≥ 2`; for a singular matrix the same quotient is the value, not claimed to be `τ_k`: it is `k / (2 sin² (π/k))` at the vertex `0`, that is `S² × S¹`, where `Z = 1` needs one more factor `√(2/k) sin(π/k)`. -/
noncomputable def Graph.wrtValue {s : ℕ} (Γ : Graph s) (k : ℕ) : ℂ :=
  Γ.surgerySum k /
    ((singleVertex 1).surgerySum k ^ (Γ.linkingMatrix.map (Int.cast : ℤ → ℝ)).posInertia *
      (singleVertex (-1)).surgerySum k ^ (Γ.linkingMatrix.map (Int.cast : ℤ → ℝ)).negInertia)

end Plumbing

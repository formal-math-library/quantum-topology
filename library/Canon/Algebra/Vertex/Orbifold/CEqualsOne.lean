import Canon.Algebra.Vertex.FreeBoson.Basic

noncomputable section

namespace FreeBoson

/-- The special radius `R_N = √2/N` at which the gaussian model is the `SU(2)/ℤ_N` orbifold; by
`R ↦ 2/R` it is the radius `N√2`, `N` times the self-dual radius `√2`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §6.2, unnumbered, prose, p. 100.
Catalogue: qt-not-notation-z-n-for-su-2-g-orbifold-partition-functions. -/
def specialRadius (N : ℕ+) : ℝ := Real.sqrt 2 / (N : ℕ)

/-- The gaussian partition function `Z_N = Z_{R = √2/N}` of the `c = 1` classification, as a
function of the modular parameter `τ`: `Z_1` is the `SU(2)` point, `Z_2` the Kosterlitz–Thouless
point, and `Z_N` the partition function of `SU(2)/ℤ_N`.
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §6.2, unnumbered, prose, p. 100.
Catalogue: qt-not-notation-z-n-for-su-2-g-orbifold-partition-functions. -/
def specialPartitionFunction (N : ℕ+) (τ : ℂ) : ℂ :=
  partitionFunction (specialRadius N) τ

/-- The linear combination `Σ_N a_N Z_N` of the gaussian partition functions `Z_N` with finitely
many nonzero real coefficients `a_N`: the form of every `SU(2)/G` orbifold partition function
(eq. (6.42)) and the class of partition functions classified in (6.43).
See more: dijkgraaf-thesis-geometrical-approach-2d-cft, §6.2, unnumbered, prose, p. 100.
Catalogue: qt-not-notation-z-n-for-su-2-g-orbifold-partition-functions. -/
def specialCombination (a : ℕ+ →₀ ℝ) (τ : ℂ) : ℂ :=
  a.sum fun N c => (c : ℂ) * specialPartitionFunction N τ

end FreeBoson

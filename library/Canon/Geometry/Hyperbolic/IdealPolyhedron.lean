import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Canon.Geometry.Hyperbolic.IdealTetrahedron
import Canon.Geometry.Hyperbolic.Mostow

noncomputable section

open scoped OnePoint Real

namespace UpperHalfSpace

/-- The height `h = 2 arsinh (sin (π/k))` of the regular ideal drum on `k` vertices: the hyperbolic
distance between the centres of its two `k`-gon faces, fixed by the requirement that reflection
through a diagonal of each rectangular side be an isometry of the drum (equivalently, a
condition on horospheres at the ideal vertices). It makes each side the harmonic ideal
quadrilateral, `(e^h - 1)² = 4 e^h sin² (π/k)`.
See more: thurston-gt3m-notes, p. 145–147.
Catalogue: qt-con-regular-hyperbolic-drum-built-from-a-regular-ideal-k-gon. -/
def regularDrumHeight (k : ℕ) : ℝ := 2 * Real.arsinh (Real.sin (π / k))

/-- The ideal vertices of the regular drum on `k` vertices: `e^{2πij/k}` on the bottom face
(`l = 0`, the regular ideal `k`-gon on the unit hemisphere) and `e^h e^{2πij/k}` on the top face
(`l = 1`, its translate by `h = regularDrumHeight k` along the axis `0∞`, without twist).
See more: thurston-gt3m-notes, p. 145–147, prose.
Catalogue: qt-con-regular-hyperbolic-drum-built-from-a-regular-ideal-k-gon. -/
def regularDrumVertex (k : ℕ) (l : Fin 2) (j : Fin k) : ℂ :=
  ((Real.exp (regularDrumHeight k) ^ (l : ℕ) : ℝ) : ℂ) *
    Complex.exp (2 * π * Complex.I / k) ^ (j : ℕ)

/-- The regular hyperbolic drum on `k` ideal vertices: the hyperbolic convex hull of the regular
ideal `k`-gon `P` and its translate `P'` at height `regularDrumHeight k`, i.e. the points of `H³`
whose Hermitian matrix is a nonnegative combination of the null matrices of the `2k` vertices. For
`k ≥ 3` it is the drum of the source, with dihedral angles `α = arccos (cos (π/k) / √2)` along the
edges of `P` and `P'` and `β = π - 2α` along the lateral edges.
See more: thurston-gt3m-notes, p. 145–147, prose.
Catalogue: qt-con-regular-hyperbolic-drum-built-from-a-regular-ideal-k-gon. -/
def regularDrum (k : ℕ) : Set UpperHalfSpace :=
  {p | ∃ c : Fin 2 × Fin k → ℝ, (∀ i, 0 ≤ c i) ∧
    hermitianMatrix p = ∑ i, c i • idealPointMatrix ((regularDrumVertex k i.1 i.2 : ℂ) : OnePoint ℂ)}

/-- The right-angled simplex `S_{α, π/2 - α, γ}` in Thurston's normalisation: the points above the
unit hemisphere (`x² + y² + z² ≥ 1`) over the Euclidean triangle with vertices `0`, `cos γ` and
`(cos γ / cos α) e^{iα}`. For `0 < α ≤ γ < π/2` it is the tetrahedron with one vertex at `∞`, three
right dihedral angles (along the vertical edge over `cos γ` and the two base edges through
`(0, 0, 1)`) and dihedral angles `α`, `π/2 - α`, `γ` along the vertical edges over `0` and over
`(cos γ / cos α) e^{iα}` and along the base edge over `x = cos γ`; for `γ = α` it has a second ideal
vertex `e^{iα}`.
See more: thurston-gt3m-notes, §7.2, unnumbered (introducing S_{α,β,γ}).
Catalogue: qt-con-right-angled-hyperbolic-simplex-s. -/
def rightAngledSimplex (α γ : ℝ) : Set UpperHalfSpace :=
  {p | (⟨p.1 0, p.1 1⟩ : ℂ) ∈ convexHull ℝ {0, (Real.cos γ : ℂ),
      ((Real.cos γ / Real.cos α : ℝ) : ℂ) * Complex.exp (α * Complex.I)} ∧
    1 ≤ p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2}

/-- The piece `(i, j)` of the decomposition of the ideal simplex with vertices `∞, v 0, v 1, v 2`
(`v i` on the unit circle, so the base lies on the unit hemisphere): the infinite cone from `∞`
on the hyperbolic triangle, in the base, with vertices the foot `(0, 0, 1)` of the perpendicular
from `∞`, the foot of the perpendicular from it to the base edge `v (i+1) v (i+2)` (over the
midpoint of the chord) and the endpoint `v (i+1+j)` of that edge. Each piece is a simplex with two
ideal vertices and three right dihedral angles, congruent to `rightAngledSimplex θ θ` with `θ` the
dihedral angle of the ideal simplex along the edge from `∞` to `v i`.
See more: thurston-gt3m-notes, §7.2, unnumbered (figures (A), (B), pp. 162-163).
Catalogue: qt-con-decomposition-of-an-ideal-simplex-into-six-right-angled-sub. -/
def idealSimplexPiece (v : Fin 3 → Circle) (i : Fin 3) (j : Fin 2) : Set UpperHalfSpace :=
  {p | (⟨p.1 0, p.1 1⟩ : ℂ) ∈ convexHull ℝ {0, ((v (i + 1) : ℂ) + v (i + 2)) / 2,
      (v (i + 1 + Fin.castSucc j) : ℂ)} ∧
    1 ≤ p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2}

end UpperHalfSpace

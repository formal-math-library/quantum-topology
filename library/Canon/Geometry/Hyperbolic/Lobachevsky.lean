import Canon.Analysis.SpecialFunctions.Dilogarithm
import Canon.Geometry.Hyperbolic.IdealTetrahedron
import Canon.Geometry.Hyperbolic.IdealPolyhedron

noncomputable section

open scoped OnePoint Real

namespace Real

/-- `f(α, θ) = Λ(α + θ) - Λ(α - θ) + (2/3) Λ(θ) - (2/3) Λ(2θ)`. With `α = 2kπ/r` and `θ = 2jπ/r`,
`-(r/2π)(f(α,θ) + f(β,θ) + f(γ,θ))` estimates the log of the `j`-th term of Habiro's sum for the
Borromean rings (the link treated by `borromeanTermExponent`).
See more: detcherry-kalfagianni-yang-tv-volume, p. 17, prose (just before Lemma 4.4).
Catalogue: qt-con-auxiliary-function-f-alpha-theta-built-from-the-lobachevsky. -/
def borromeanTermExponent (α θ : ℝ) : ℝ :=
  lobachevsky (α + θ) - lobachevsky (α - θ) + 2 / 3 * lobachevsky θ - 2 / 3 * lobachevsky (2 * θ)

/-- `g_i(j) = ∏_{k=1}^{j} 4 sin (2π(i - k)/r) sin (2π(i + k)/r)`, the real form used to bound the
terms of the Habiro–Lê sum for the figure-eight knot at `t = e^{4πi/r}`. The source's other
form `∏ (t^{(i-k)/2} - t^{-(i-k)/2})(t^{(i+k)/2} - t^{-(i+k)/2})` equals `(-1)^j g_i(j)`, so both
have the same absolute value. `g_i(0) = 1`, and `g_i(j) = 0` for `1 ≤ i ≤ j`. The source takes
`r = 2m + 1`; here `r` is any natural number.
See more: detcherry-kalfagianni-yang-tv-volume, p. 15, prose (proof of Theorem 4.1).
Catalogue: qt-con-auxiliary-function-g-i-j-bounding-terms-of-the-figure-eight. -/
def figureEightTermBound (r i j : ℕ) : ℝ :=
  ∏ k ∈ Finset.Icc 1 j, 4 * sin (2 * π * ((i : ℝ) - k) / r) * sin (2 * π * ((i : ℝ) + k) / r)

/-- `g(Z, A_i) = ∑_{i=1}^{4} Λ(Z - U_i) + ∑_{j=1}^{3} Λ(V_j - Z) - Λ(Z)`, where `U_i = 2πT_i/r` and
`V_j = 2πQ_j/r` come from the triangle sums `T_i` and quadrilateral sums `Q_j` of the quantum
6j-symbol `A₁, …, A₄`. The arguments are `U`, `V` and `Z`.
See more: detcherry-kalfagianni-gromov-norm, p. 14, prose (proof of Proposition 4.2).
Catalogue: qt-def-the-function-g-z-a-i. -/
def quantumSixjExponent (U : Fin 4 → ℝ) (V : Fin 3 → ℝ) (Z : ℝ) : ℝ :=
  ∑ i, lobachevsky (Z - U i) + ∑ j, lobachevsky (V j - Z) - lobachevsky Z

/-- `v(α, β, γ) = (1/2)(Λ(α+β+γ) - Λ(β+γ-α) - Λ(α+γ-β) - Λ(α+β-γ))`.
See more: detcherry-kalfagianni-gromov-norm, p. 13, prose (proof of Proposition 4.2).
Catalogue: qt-def-the-function-v-alpha-beta-gamma. -/
def quantumSixjVolumeTerm (α β γ : ℝ) : ℝ :=
  (lobachevsky (α + β + γ) - lobachevsky (β + γ - α) - lobachevsky (α + γ - β) -
    lobachevsky (α + β - γ)) / 2

end Real

namespace UpperHalfSpace

/-- The hyperbolic convex hull of finitely many points of `H³ ∪ ∂H³`, each given by its
future-directed Minkowski vector: `hermitianMatrix p` for `p ∈ H³`, `idealPointMatrix v` for
`v ∈ ∂H³`. It is the set of points whose Hermitian matrix is a nonnegative combination of the `m i`.
See more: thurston-gt3m-notes, §7.2, unnumbered (introducing Σ_{α1,...,αn}, before Theorem 7.2.3).
Catalogue: qt-con-infinite-cone-on-an-ideal-planar-n-gon. -/
def hyperbolicHull {ι : Type*} [Fintype ι] (m : ι → Matrix (Fin 2) (Fin 2) ℂ) :
    Set UpperHalfSpace :=
  {p | ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ hermitianMatrix p = ∑ i, c i • m i}

/-- The link `L(v)` of an ideal vertex `v` of a region `P ⊆ H³`, defined as the set of rays through
`v`. A ray is recorded by the other endpoint `w ≠ v` of its geodesic. `w ∈ L(v)` when the points
`a v + b w` of the geodesic with `a ≥ R b`, for some `R`, all lie in `P`. For `v = ∞` these are the
points of the vertical line over `w` above height `√R`.
See more: thurston-gt3m-notes, §3.10, unnumbered.
Catalogue: qt-def-link-of-an-ideal-vertex. -/
def linkOfIdealVertex (P : Set UpperHalfSpace) (v : OnePoint ℂ) : Set (OnePoint ℂ) :=
  {w | w ≠ v ∧ ∃ R : ℝ, ∀ (p : UpperHalfSpace) (a b : ℝ), 0 < b → R * b ≤ a →
    hermitianMatrix p = a • idealPointMatrix v + b • idealPointMatrix w → p ∈ P}

/-- The `k`-th vertex `e^{2i(α₀ + ⋯ + α_{k-1})}` of the base of `Σ_α`, on the unit circle. The
chord from vertex `k` to vertex `k + 1` subtends the arc `2αₖ`.
See more: thurston-gt3m-notes, §7.2, unnumbered (introducing Σ_{α1,...,αn}, before Theorem 7.2.3).
Catalogue: qt-con-infinite-cone-on-an-ideal-planar-n-gon. -/
def idealPolygonVertex {n : ℕ} (α : Fin n → ℝ) (k : Fin n) : ℂ :=
  Complex.exp ((2 * ∑ j ∈ Finset.Iio k, α j : ℝ) * Complex.I)

/-- `Σ_{α₁,…,αₙ}`: the infinite cone from `∞` on the ideal planar `n`-gon on the unit hemisphere
with vertices `idealPolygonVertex α`, i.e. the hull of `∞` and the vertices. Its triangular face
over the `k`-th side meets the base plane at dihedral angle `αₖ`. For `n = 3` it is the ideal
simplex `Σ_{α,β,γ}`. Every such cone is isometric to one of these. It is meant for `αₖ > 0`,
`∑ αₖ = π`.
See more: thurston-gt3m-notes, §7.2, unnumbered (introducing Σ_{α1,...,αn}, before Theorem 7.2.3).
Catalogue: qt-con-infinite-cone-on-an-ideal-planar-n-gon. -/
def idealPolygonalCone {n : ℕ} (α : Fin n → ℝ) : Set UpperHalfSpace :=
  hyperbolicHull fun o : Option (Fin n) =>
    o.elim (idealPointMatrix ∞) fun k => idealPointMatrix (idealPolygonVertex α k : ℂ)

/-- The height `h` of `N_{α,β}`: the distance between its two regular ideal `n`-gons, given by
`sinh (h/2) = sin (π/n) cos α / √(cos² (π/n) - cos² α)`. At this height the side faces meet the
bases at angle `α`.
See more: thurston-gt3m-notes, §7.3, unnumbered (construction due to Thurston).
Catalogue: qt-con-polyhedron-n-from-two-parallel-ideal-n-gons. -/
def parallelPolygonsHeight (n : ℕ) (α : ℝ) : ℝ :=
  2 * Real.arsinh (Real.sin (π / n) * Real.cos α / √(Real.cos (π / n) ^ 2 - Real.cos α ^ 2))

/-- The ideal vertices of `N_{α,β}`. The bottom ones (`l = 0`) are `e^{2πij/n}`, the top ones
(`l = 1`) are `e^h e^{2πij/n}` with `h = parallelPolygonsHeight n α`.
See more: thurston-gt3m-notes, §7.3, unnumbered (construction due to Thurston).
Catalogue: qt-con-polyhedron-n-from-two-parallel-ideal-n-gons. -/
def parallelPolygonsVertex (n : ℕ) (α : ℝ) (l : Fin 2) (j : Fin n) : ℂ :=
  ((Real.exp (parallelPolygonsHeight n α) ^ (l : ℕ) : ℝ) : ℂ) *
    Complex.exp (2 * π * Complex.I / n) ^ (j : ℕ)

/-- `N_{α,β}`, `β = π - 2α`: the hull of two parallel regular ideal `n`-gons, joined vertex to
vertex by geodesics. Its rectangular sides meet each other at angle `β` and the bases at angle `α`.
At `n = 4`, `α = π/3` it is `regularDrum 4`.
See more: thurston-gt3m-notes, §7.3, unnumbered (construction due to Thurston).
Catalogue: qt-con-polyhedron-n-from-two-parallel-ideal-n-gons. -/
def parallelIdealPolygons (n : ℕ) (α : ℝ) : Set UpperHalfSpace :=
  hyperbolicHull fun i : Fin 2 × Fin n => idealPointMatrix (parallelPolygonsVertex n α i.1 i.2 : ℂ)

/-- The infinite cone from `∞` on the triangle with vertices the axis point `(0, 0, s)` and the
ideal points `s`, `s e^{2πi/n}`. For `s = 1` this is `C₁`, the cone on the lower triangle `T₁` of
a sector of `N_{α,β}`. For `s = e^h` it is `C₂`, the cone on the upper triangle `T₂`.
See more: thurston-gt3m-notes, §7.3, unnumbered.
Catalogue: qt-con-sector-decomposition-of-n-and-the-quadrilateral-cone-q. -/
def sectorCone (n : ℕ) (s : ℝ) : Set UpperHalfSpace :=
  hyperbolicHull ![idealPointMatrix ∞, !![(s : ℂ), 0; 0, ((s⁻¹ : ℝ) : ℂ)], idealPointMatrix (s : ℂ),
    idealPointMatrix ((s : ℂ) * Complex.exp (2 * π * Complex.I / n) : ℂ)]

/-- The sector `S_{α,β}`, one of the `n` congruent pieces of `N_{α,β}`. It is the hull of the
lower triangle `T₁` (centre `(0, 0, 1)`, ideal vertices `1`, `ω = e^{2πi/n}`) and the upper
triangle `T₂ = e^h T₁`.
See more: thurston-gt3m-notes, §7.3, unnumbered.
Catalogue: qt-con-sector-decomposition-of-n-and-the-quadrilateral-cone-q. -/
def sectorOfParallelPolygons (n : ℕ) (α : ℝ) : Set UpperHalfSpace :=
  let t := Real.exp (parallelPolygonsHeight n α)
  let ω := Complex.exp (2 * π * Complex.I / n)
  hyperbolicHull ![!![1, 0; 0, 1], !![(t : ℂ), 0; 0, ((t⁻¹ : ℝ) : ℂ)], idealPointMatrix (1 : ℂ),
    idealPointMatrix ω, idealPointMatrix (t : ℂ), idealPointMatrix ((t : ℂ) * ω : ℂ)]

/-- Thurston's `Q = (S_{α,β} ∪ C₂) - C₁`. It has the volume of `S_{α,β}`, and it is the infinite
cone on the quadrilateral `1, ω, e^h ω, e^h`.
See more: thurston-gt3m-notes, §7.3, unnumbered.
Catalogue: qt-con-sector-decomposition-of-n-and-the-quadrilateral-cone-q. -/
def quadrilateralCone (n : ℕ) (α : ℝ) : Set UpperHalfSpace :=
  (sectorOfParallelPolygons n α ∪ sectorCone n (Real.exp (parallelPolygonsHeight n α))) \
    sectorCone n 1

end UpperHalfSpace

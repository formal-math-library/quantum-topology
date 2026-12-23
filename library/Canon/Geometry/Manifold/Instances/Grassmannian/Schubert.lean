import Canon.Geometry.Manifold.Instances.Grassmannian
import Canon.Geometry.Manifold.Instances.Stiefel

open Module Set
open scoped RealInnerProductSpace

noncomputable section

namespace EuclideanSpace

variable (𝕜 : Type*) [RCLike 𝕜] (m : ℕ)

/-- The *standard flag* `𝕜⁰ ⊂ 𝕜¹ ⊂ ⋯ ⊂ 𝕜ᵐ`: `standardFlag 𝕜 m k` is `𝕜ᵏ`, the vectors
`(v₁, …, vₖ, 0, …, 0)`, i.e. those whose coordinates `x i` vanish for `k ≤ i` (Lean indices
start at `0`). It is `0` for `k = 0` and all of `𝕜ᵐ` for `k ≥ m`.
Original citation: Milnor, Stasheff, Characteristic Classes, §6.
See more: Miller, Lectures on Algebraic Topology; Kirillov, Introduction to Lie Groups and Lie
Algebras.
Catalogue: ht-not-standard-coordinate-flag. -/
def standardFlag (k : ℕ) : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin m)) :=
  ⨅ (i : Fin m) (_ : k ≤ (i : ℕ)),
    LinearMap.ker (EuclideanSpace.projₗ i : EuclideanSpace 𝕜 (Fin m) →ₗ[𝕜] 𝕜)

/-- The *open half-space* `Hᵏ ⊆ 𝕜ᵏ ⊆ 𝕜ᵐ`: the `x = (ξ₁, …, ξₖ, 0, …, 0)` with `ξₖ > 0`, where for
`𝕜 = ℂ` this means `ξₖ` is real and positive. Empty for `k = 0` and for `k > m` (no `ξₖ`).
Original citation: Milnor, Stasheff, Characteristic Classes, §6.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297; Randal-Williams,
Characteristic classes and K-theory.
Catalogue: ht-not-open-half-space. -/
def openHalfSpace (k : ℕ) : Set (EuclideanSpace 𝕜 (Fin m)) :=
  {x | x ∈ standardFlag 𝕜 m k ∧
    ∃ i : Fin m, (i : ℕ) + 1 = k ∧ 0 < RCLike.re (x i) ∧ RCLike.im (x i) = 0}

/-- The *closed half-space* `H̄ᵏ ⊆ 𝕜ᵏ`: the `x = (ξ₁, …, ξₖ, 0, …, 0)` with `ξₖ` real and `≥ 0`.
For `1 ≤ k ≤ m` it is the closure of `Hᵏ`; it is empty for `k = 0` and for `k > m`.
Original citation: Milnor, Stasheff, Characteristic Classes, §6.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297; Randal-Williams,
Characteristic classes and K-theory.
Catalogue: ht-not-open-half-space. -/
def closedHalfSpace (k : ℕ) : Set (EuclideanSpace 𝕜 (Fin m)) :=
  {x | x ∈ standardFlag 𝕜 m k ∧
    ∃ i : Fin m, (i : ℕ) + 1 = k ∧ 0 ≤ RCLike.re (x i) ∧ RCLike.im (x i) = 0}

/-- Hatcher's *hemisphere* `Hᵢ` for `s = σᵢ`: the unit vectors of `ℂˢ` whose last (`s`-th)
coordinate is real and nonnegative, i.e. `S^{2s-1} ∩ H̄ˢ`. It is a closed ball of dimension
`2s - 2`; `s = 0` gives `∅`.
Original citation: Hatcher, Vector Bundles and K-Theory, §1.2.
See more: Quick, Math 231b, Lecture 14, Proposition 14.2 (real case).
Catalogue: ht-def-hemisphere-h-complex-grassmannian-construction. -/
def complexHemisphere (s : ℕ) : Set (EuclideanSpace ℂ (Fin s)) :=
  Metric.sphere 0 1 ∩ closedHalfSpace ℂ s s

end EuclideanSpace

namespace Grassmannian

/-- A *Schubert symbol* `a = (a₁, …, aₙ)`: integers `0 < a₁ < a₂ < ⋯ < aₙ`, the indices at which
`k ↦ dim(X ∩ ℝᵏ)` jumps for an `n`-plane `X`. Hatcher's `σ = (σ₁, …, σₙ)`, the pivot columns of
the echelon form, is the same notion. There is no upper bound: in `G_n(ℝᵐ)` only `aₙ ≤ m` occur.
`SchubertSymbol 0` has exactly one element, the empty symbol.
Original citation: Milnor, Stasheff, Characteristic Classes, §6.
See more: Bauer, Characteristic classes in topology, geometry, and algebra, 3.4.
Catalogue: ht-def-schubert-symbol-2. -/
def SchubertSymbol (n : ℕ) : Type :=
  {a : Fin n → ℕ // StrictMono a ∧ ∀ i, 0 < a i}

/-- The dimension `d(a) = (a₁ - 1) + (a₂ - 2) + ⋯ + (aₙ - n)` of the Schubert cell `e(a)` (its
real dimension over `ℝ`; over `ℂ` the real dimension is `2 d(a)`). Lean's `i : Fin n` is the
source's index `i + 1`.
Original citation: Milnor, Stasheff, Characteristic Classes, §6.
See more: Bauer, Characteristic classes in topology, geometry, and algebra, Example 3.4.7; Etingof,
Lie groups and Lie algebras, arXiv:2201.09397.
Original citation: Hatcher, Vector Bundles and K-Theory, §1.2.
See more: Miller, Lectures on Algebraic Topology, Theorem 15.6; Bauer, Characteristic classes in
topology, geometry, and algebra, 3.4.
Catalogue: ht-def-schubert-cell. -/
def SchubertSymbol.cellDim {n : ℕ} (a : SchubertSymbol n) : ℕ :=
  ∑ i : Fin n, (a.1 i - ((i : ℕ) + 1))

variable (𝕜 : Type*) [RCLike 𝕜] (m : ℕ) {n : ℕ}

/-- The *Schubert cell* `e(a) ⊆ G_n(𝕜ᵐ)`: the `n`-planes `X` with `dim(X ∩ 𝕜^{aᵢ}) = i` and
`dim(X ∩ 𝕜^{aᵢ - 1}) = i - 1` for `i = 1, …, n` (Lean's `i : Fin n` is the source's `i + 1`),
dimensions over `𝕜`. For `𝕜 = ℝ` this is Milnor–Stasheff's and Hatcher's real cell, of dimension
`d(a)`; for `𝕜 = ℂ` it is Hatcher's complex cell `e(σ)`, of real dimension `2 d(σ)`. It is empty
when `aₙ > m`.
Original citation: Milnor, Stasheff, Characteristic Classes, §6.
See more: Bauer, Characteristic classes in topology, geometry, and algebra, Example 3.4.7; Etingof,
Lie groups and Lie algebras, arXiv:2201.09397.
See more: Miller, Lectures on Algebraic Topology, Theorem 15.6; Bauer, Characteristic classes in
topology, geometry, and algebra, 3.4.
Original citation: Hatcher, Vector Bundles and K-Theory, §1.2.
See more: Quick, Math 231b, Lecture 14, Proposition 14.2 (real case).
Catalogue: ht-def-schubert-cell, ht-def-schubert-cell-2. -/
def schubertCell (a : SchubertSymbol n) : Set (Grassmannian 𝕜 (EuclideanSpace 𝕜 (Fin m)) n) :=
  {X | ∀ i : Fin n,
    finrank 𝕜 ↥(X.1 ⊓ EuclideanSpace.standardFlag 𝕜 m (a.1 i)) = (i : ℕ) + 1 ∧
    finrank 𝕜 ↥(X.1 ⊓ EuclideanSpace.standardFlag 𝕜 m (a.1 i - 1)) = (i : ℕ)}

/-- The *Schubert variety* `ē(a)`: the closure of the Schubert cell `e(a)` in the Grassmann
manifold `G_n(𝕜ᵐ)` (with its quotient topology from the Stiefel manifold).
Original citation: Milnor, Stasheff, Characteristic Classes, §6.
See more: Perrin, Introduction to Kac-Moody groups and Lie algebras, Theorem 24.3.4.
Catalogue: ht-def-schubert-variety. -/
def schubertVariety (a : SchubertSymbol n) : Set (Grassmannian 𝕜 (EuclideanSpace 𝕜 (Fin m)) n) :=
  closure (schubertCell 𝕜 m a)

end Grassmannian

namespace OrthonormalStiefelManifold

variable (𝕜 : Type*) [RCLike 𝕜] (m : ℕ) {n : ℕ}

/-- The *frame-level Schubert cell* `e'(a) = V_n(𝕜ᵐ) ∩ (H^{a₁} × ⋯ × H^{aₙ})`: the orthonormal
`n`-frames `(x₁, …, xₙ)` with each `xᵢ` in the open half-space `H^{aᵢ}`.
Original citation: Milnor, Stasheff, Characteristic Classes, §6.
See more: Quick, Math 231b, Lecture 14, Lemma 14.1 (DEFINITION of e'(a) and its closure).
Catalogue: ht-def-frame-level-schubert-cell-e-a-and-its-closure-in-the-stiefel. -/
def schubertCell (a : Grassmannian.SchubertSymbol n) :
    Set (OrthonormalStiefelManifold 𝕜 (EuclideanSpace 𝕜 (Fin m)) n) :=
  {x | ∀ i, x.1 i ∈ EuclideanSpace.openHalfSpace 𝕜 m (a.1 i)}

/-- The set `ē'(a)` of orthonormal `n`-frames `(x₁, …, xₙ)` with each `xᵢ` in the closed
half-space `H̄^{aᵢ}`; it contains `e'(a)`.
Original citation: Milnor, Stasheff, Characteristic Classes, §6.
See more: Quick, Math 231b, Lecture 14, Lemma 14.1 (DEFINITION of e'(a) and its closure).
Catalogue: ht-def-frame-level-schubert-cell-e-a-and-its-closure-in-the-stiefel. -/
def closedSchubertCell (a : Grassmannian.SchubertSymbol n) :
    Set (OrthonormalStiefelManifold 𝕜 (EuclideanSpace 𝕜 (Fin m)) n) :=
  {x | ∀ i, x.1 i ∈ EuclideanSpace.closedHalfSpace 𝕜 m (a.1 i)}

end OrthonormalStiefelManifold

namespace InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The rotation `T(u, v)` carrying the unit vector `u` to the unit vector `v ≠ -u` and fixing
everything orthogonal to both:
`T(u, v) x = x - ((u + v)·x / (1 + u·v)) (u + v) + 2 (u·x) v`, as a continuous linear map of the
real inner-product space `E` (usually `E = ℝᵐ`). For `v = -u` the formula has `1 + u·v = 0`
and Lean's `0⁻¹ = 0` gives `x ↦ x + 2 (u·x) v`; the usual definition leaves this case undefined.
Original citation: Milnor, Stasheff, Characteristic Classes, §6.
See more: Quick, Math 231b, Lecture 14, proof of Proposition 14.2.
Catalogue: ht-con-the-rotation-t-u-v-carrying-u-to-v. -/
def simpleRotation (u v : E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - (1 + ⟪u, v⟫)⁻¹ • (innerSL ℝ (u + v)).smulRight (u + v) +
    (2 : ℝ) • (innerSL ℝ u).smulRight v

end InnerProductSpace

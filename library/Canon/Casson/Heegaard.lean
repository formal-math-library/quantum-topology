/-
Casson's orientation conventions for the representation spaces of a Heegaard splitting.
-/
import Canon.FundamentalGroup.FreeLoop
import Canon.Manifold3.Heegaard
import Canon.Manifold3.HomologySphere
import Canon.SU2Rep.TraceCharts
import Canon.SU2Rep.Cohomology
import Canon.SU2Rep.SymplecticVolume
import Canon.Lemmas.Casson.SplittingTraceCharts
import Canon.Lemmas.SU2Rep.Coordinates
import Canon.Lemmas.SU2Rep.TraceFrame
import Canon.Manifold.Orientation.Euclidean
import Mathlib.Analysis.Complex.Circle
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.GroupTheory.FreeGroup.IsFreeGroup

/-!
# Casson's orientation conventions

Let `(H₁, H₂)` be a Heegaard splitting of genus `g` of an oriented integral homology 3-sphere
`M`, with Heegaard surface `H₁ ∩ H₂` and a base point `x₀` on it.  The irreducible loci of the
`SU(2)`-representation spaces of the two handlebodies are smooth manifolds of dimension
`3 g - 3`, that of the surface is a smooth manifold of dimension `6 g - 6`; here the smooth
structures are those in which trace functions serve as coordinates, built from the splitting
(`Manifold3.IsHeegaardSplitting.hasTraceCharts_inter` and its two companions), and the
orientations of `Casson.IsCassonOrientation` refer to these.  Casson's formula counts, with
signs, the intersection points of the first two inside the third; the signs depend on
orientations of the three manifolds, which Casson's conventions tie to the orientation of `M`.

The locus of the surface carries the symplectic form `ω (u, v) = -tr (u ∪ v) [Σ]`, Goldman's form
(`SU2Rep.goldmanPairing`), and it is oriented by the top power of this form.  The cup product is
the one without a sign, front face times back face: in this convention the Kronecker duals `α`, `β`
of two curves with intersection number `+1` on the torus have `(α ∪ β) [Σ] = 1`.  The form is
computed from standard generators of the surface group, and it changes sign with the orientation of
the surface, which here is that of the boundary of `H₁`.  So when the two handlebodies trade places
the orientation of the locus of the surface is reversed if the genus is even, and it stays the same
if the genus is odd.
The loci of the handlebodies are oriented through free generators of their groups: the locus is
the quotient of an open subset of a product of copies of `SU(2)` by conjugation.

The orientation of `M` enters through markings.  The fundamental group of the surface minus an
open disc is free of rank `2 g`; it has standard bases, in which the boundary circle of the disc
is the product of the commutators of consecutive basis elements, and their images are standard
generators of the surface group.  A marking consists of a chart of `M` adapted to the splitting,
such a basis for the boundary circle of the disc of the chart, run in the direction fixed by the
chart, and free bases of the groups of the handlebodies, positively related to it in homology.
The marking is auxiliary: the conventions are required of all markings, so they determine the
orientation of the locus of the surface, and those of the loci of the two handlebodies up to
reversing both.

The basis of a marking is fixed by a word in the order of travel.  The Heegaard surface is
oriented as the boundary of `H₁`, outward normal first, which is counterclockwise in the first
two coordinates of an adapted chart; the circle of the disc, run counterclockwise, is freely
homotopic to the boundary of a polygon (`Casson.IsCassonOrientation.polygonLoop`), which runs, for
`i = 0, …, g - 1` in turn, counterclockwise round a square with the horizontal sides `c (2 i)`, run
to the right, and the vertical sides `c (2 i + 1)`, run upwards
(`Casson.IsCassonOrientation.squareLoop`).  So each pair `c (2 i)`, `c (2 i + 1)` crosses with
intersection number `+1`, as the two coordinate circles of the torus `ℝ² / ℤ²` do: there the circle
of a disc in the unit square, run counterclockwise, is homotopic to the boundary of the square.  In
Mathlib's fundamental group, where `p * q` is the loop `q` followed by `p`, the same condition
says that the product of commutators `⁅c 0, c 1⁆ ⋯ ⁅c (2 g - 2), c (2 g - 1)⁆` is the circle run
clockwise, with the punctured surface on its left.

## The orientation induced by a presentation

Let a group `Γ` be presented by `m` free generators and `k` relators.  A representation of `Γ`
in `SU(2)` is then a point of `SU(2)ᵐ` at which the `k` relators take the value `1`, and the
irreducible locus of the representation space of `Γ` is the quotient of the irreducible part of
this level set by conjugation.  When the relators are independent there, the irreducible locus is
a manifold of dimension `3 m - 3 k - 3` and the presentation orients it: `SU(2)ᵐ` carries the
product orientation, the level set is oriented so that its orientation followed by that of the
normal directions (which the relators map to the tangent space of `SU(2)` at `1`) gives the
orientation of `SU(2)ᵐ`, and the quotient is oriented so that the orientation of the orbits of
conjugation followed by that of the quotient gives the orientation of the level set.  The
conventions use it for the free groups of the handlebodies, with no relator.

Tangent vectors are written as crossed homomorphisms with values in `su(2)`: a curve of
representations `t ↦ exp (t f γ + o(t)) * ρ γ` through `ρ` has the tangent vector `f`.

## Main definitions

* `Casson.IsCassonOrientation.IsDiscChart o H₁ H₂ ψ`: the map `ψ : ℝ³ → M` is a coordinate chart
  of `M`, compatible with the orientation, in which the Heegaard surface is the plane `v 2 = 0`.
* `Casson.IsCassonOrientation.puncturedSurface H₁ H₂ ψ`: the Heegaard surface minus the open unit
  disc of the chart.
* `Casson.IsCassonOrientation.commutatorWord c`: the product of the commutators
  `⁅c 0, c 1⁆ ⋯ ⁅c (2 g - 2), c (2 g - 1)⁆`.
* `Casson.IsCassonOrientation.IsPositiveBasis c x₁ x₂ j₁ j₂`: the basis `c` of the first homology
  of the punctured surface is positively related to the bases `x₁`, `x₂` of the first homology
  of the two handlebodies.
* `Casson.IsCassonOrientation.traceDeriv ρ δ f`: the derivative of the trace function of `δ` at
  `ρ` along the crossed homomorphism `f`.
* `Casson.IsCassonOrientation.IsPositiveTraceFrame c r p ρ γ`: the trace functions of
  `γ 0, …, γ (n - 1)` form a positively oriented coordinate system at the class of `ρ`, for the
  presentation with generators `c` and relators `r`.
* `Casson.IsCassonOrientation.IsPresentationOrientation c r p o`: the orientation `o` of the
  irreducible locus is the one induced by the presentation.
* `Casson.IsCassonOrientation.IsPositiveSymplecticFrame hab ρ γ`: the trace functions of
  `γ 0, …, γ (n - 1)` form a positively oriented coordinate system at the class of `ρ`, for the
  orientation of the symplectic form.
* `Casson.IsCassonOrientation.IsSymplecticOrientation a b o`: the orientation `o` of the
  irreducible locus of a surface group with standard generators `a`, `b` is the one of the top
  power of the symplectic form.
* `Casson.IsCassonOrientation.boundaryLoop ψ`: the boundary circle of the unit disc of the chart
  `ψ`, run as the boundary of the surface minus the disc.
* `Casson.IsCassonOrientation.squareLoop a b`: the boundary of the unit square with horizontal
  sides `a` and vertical sides `b`, run counterclockwise.
* `Casson.IsCassonOrientation.polygonLoop c`: the boundary of the `4 g`-gon of the loops
  `c 0, …, c (2 g - 1)`, run counterclockwise.
* `Casson.IsCassonOrientation.IsMarking o H₁ H₂ x₀ hx₀ ψ hψ ℓ c x₁ x₂`: an adapted chart, the
  boundary circle of its disc and standard bases of the three fundamental groups.
* `Casson.IsCassonOrientation g o H₁ H₂ x₀ hx₀ hs o₁ o₂ oS`: the orientations `o₁`, `o₂`, `oS` of
  the irreducible loci of the two handlebodies and of the Heegaard surface follow Casson's
  conventions.
-/

open Matrix
open scoped Manifold ContDiff

namespace Casson

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

namespace IsCassonOrientation

/-- The map `ψ : ℝ³ → M` is a chart of the oriented 3-manifold `M` adapted to the pair
`(H₁, H₂)`: it is a homeomorphism onto an open subset of `M`, the points of `H₁` are those with
third coordinate `≤ 0` and the points of `H₂` those with third coordinate `≥ 0`, and on the open
lower half space `ψ` is smooth and preserves orientation, from the standard orientation of `ℝ³`
to the orientation `o` of `M`.  So the Heegaard surface `H₁ ∩ H₂` is the plane `v 2 = 0` in the
chart, and the third coordinate vector points out of `H₁`. -/
def IsDiscChart (o : Manifold.Orientation (𝓡 3) M) (H₁ H₂ : Set M)
    (ψ : EuclideanSpace ℝ (Fin 3) → M) : Prop :=
  Topology.IsOpenEmbedding ψ ∧ (∀ v, ψ v ∈ H₁ ↔ v 2 ≤ 0) ∧ (∀ v, ψ v ∈ H₂ ↔ 0 ≤ v 2) ∧
    ∀ v, v 2 < 0 →
      ContMDiffAt (𝓡 3) (𝓡 3) ∞ ψ v ∧ (Manifold.Orientation.euclidean 3).PreservesAt o ψ v

/-- The Heegaard surface `H₁ ∩ H₂` minus the open unit disc of the chart `ψ`: the points of the
surface that are not of the form `ψ v` with `v 2 = 0` and `‖v‖ < 1`. -/
def puncturedSurface (H₁ H₂ : Set M) (ψ : EuclideanSpace ℝ (Fin 3) → M) : Set M :=
  (H₁ ∩ H₂) \ ψ '' {v | v 2 = 0 ∧ ‖v‖ < 1}

/-- The exponent sums of an element `γ` of a free group with respect to a free basis `x`: the
image of `γ` in the free abelian group on the basis, as a vector of integers. -/
noncomputable def exponentSum {g : ℕ} {G : Type*} [Group G] (x : FreeGroupBasis (Fin g) G)
    (γ : G) : Fin g → ℤ :=
  Multiplicative.toAdd
    (FreeGroup.lift (fun j : Fin g => Multiplicative.ofAdd (Pi.single j (1 : ℤ))) (x.repr γ))

/-- The matrix of the map from the first homology of the punctured surface to the direct sum of
the first homology groups of the two handlebodies, in this order, with respect to elements
`c 0, …, c (2 g - 1)` of the group `F` of the punctured surface and free bases `x₁`, `x₂` of the
groups of the handlebodies: the column of `c s` lists the exponent sums of its image `j₁ (c s)`
with respect to `x₁`, followed by the exponent sums of `j₂ (c s)` with respect to `x₂`. -/
noncomputable def homologyMatrix {g : ℕ} {F G₁ G₂ : Type*} [Group F] [Group G₁] [Group G₂]
    (c : Fin (2 * g) → F) (x₁ : FreeGroupBasis (Fin g) G₁) (x₂ : FreeGroupBasis (Fin g) G₂)
    (j₁ : F →* G₁) (j₂ : F →* G₂) : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ :=
  Matrix.of fun q s =>
    if h : (q : ℕ) < g then exponentSum x₁ (j₁ (c s)) ⟨q, h⟩
    else exponentSum x₂ (j₂ (c s)) ⟨q - g, by omega⟩

/-- The elements `c 0, …, c (2 g - 1)` of the group `F` of the punctured surface are positively
related to the free bases `x₁`, `x₂` of the groups of the two handlebodies: the matrix of the map
from the first homology of the punctured surface to the direct sum of the first homology groups
of the handlebodies, the first handlebody before the second, has positive determinant. -/
def IsPositiveBasis {g : ℕ} {F G₁ G₂ : Type*} [Group F] [Group G₁] [Group G₂]
    (c : Fin (2 * g) → F) (x₁ : FreeGroupBasis (Fin g) G₁) (x₂ : FreeGroupBasis (Fin g) G₂)
    (j₁ : F →* G₁) (j₂ : F →* G₂) : Prop :=
  0 < (homologyMatrix c x₁ x₂ j₁ j₂).det

/-- The product `⁅c 0, c 1⁆ * ⁅c 2, c 3⁆ * ⋯ * ⁅c (2 g - 2), c (2 g - 1)⁆` of the commutators
`⁅a, b⁆ = a * b * a⁻¹ * b⁻¹` of consecutive pairs of the elements `c 0, …, c (2 g - 1)` of a
group.  In Mathlib's fundamental group the product `p * q` is the loop `q` followed by `p`, so
for loops this word runs the last commutator first, and `⁅a, b⁆` is the loop `b⁻¹`, `a⁻¹`, `b`,
`a`. -/
def commutatorWord {g : ℕ} {F : Type*} [Group F] (c : Fin (2 * g) → F) : F :=
  (List.ofFn fun i : Fin g =>
    let a := c ⟨2 * i, by omega⟩
    let b := c ⟨2 * i + 1, by omega⟩
    a * b * a⁻¹ * b⁻¹).prod

/-- The basis of `su(2)` whose coordinates are the standard basis of `ℝ³`: the matrices
`!![i, 0; 0, -i]`, `!![0, 1; -1, 0]` and `!![0, i; i, 0]`, which multiply like the quaternion
units. -/
def su2Basis (e : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  ![SU2Rep.su2Mat 1 0 0, SU2Rep.su2Mat 0 1 0, SU2Rep.su2Mat 0 0 1] e

/-- The tangent vector at `ρ` to the orbit of conjugation in the direction of the basis vector
`su2Basis e` of `su(2)`: the derivative at `t = 0` of the curve of representations
`γ ↦ exp (t X) * ρ γ * exp (-t X)`, `X = su2Basis e`, which is the crossed homomorphism
`γ ↦ X - ρ γ * X * (ρ γ)⁻¹`. -/
def orbitCocycle {Γ : Type*} [Group Γ] (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (e : Fin 3) :
    Γ → Matrix (Fin 2) (Fin 2) ℂ :=
  fun γ => su2Basis e - (ρ γ).1 * su2Basis e * (ρ γ)⁻¹.1

/-- The derivative at `ρ` of the trace function of `δ` along the crossed homomorphism `f`: the
derivative at `t = 0` of the trace of `exp (t f δ) * ρ δ`, which is the trace of
`f δ * ρ δ`. -/
def traceDeriv {Γ : Type*} [Group Γ] (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (δ : Γ)
    (f : Γ → Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  (Matrix.trace (f δ * (ρ δ).1)).re

/-- The coordinates of a crossed homomorphism `f` of `F` with respect to elements
`c 0, …, c (m - 1)`: the three coordinates of `f (c 0)`, then those of `f (c 1)`, and so on.
When the `c i` are free generators of `F`, these `3 m` numbers determine `f`, and they identify
the tangent space of `SU(2)ᵐ` with `ℝ³ᵐ` compatibly with the product orientation. -/
def cocycleCoord {F : Type*} {m : ℕ} (c : Fin m → F) (f : F → Matrix (Fin 2) (Fin 2) ℂ) :
    Fin (m * 3) → ℝ :=
  fun s => SU2Rep.su2Coord (f (c (finProdFinEquiv.symm s).1)) (finProdFinEquiv.symm s).2

/-- The frame of crossed homomorphisms of `F` built from `n` tangent vectors `f j` and, for
every relator `i`, three normal vectors `ν i 0`, `ν i 1`, `ν i 2`: first the three orbit
directions, then the `f j`, then the normal vectors, relator by relator. -/
def presentationFrame {F : Type*} [Group F] {n k : ℕ}
    (σ : F →* specialUnitaryGroup (Fin 2) ℂ) (f : Fin n → F → Matrix (Fin 2) (Fin 2) ℂ)
    (ν : Fin k → Fin 3 → F → Matrix (Fin 2) (Fin 2) ℂ) :
    Fin (3 + (n + k * 3)) → F → Matrix (Fin 2) (Fin 2) ℂ :=
  Fin.append (orbitCocycle σ)
    (Fin.append f fun q => ν (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2)

/-- The trace functions of `γ 0, …, γ (n - 1)` form a positively oriented system of coordinates
at the class of the representation `ρ` of `Γ`, for the orientation induced by the presentation
of `Γ` with generators `c 0, …, c (m - 1)` of `F`, relators `r 0, …, r (k - 1)` in `F` and
quotient map `p : F →* Γ`.

This means that `3 + n + 3 k = 3 m` and that there are crossed homomorphisms `f 0, …, f (n - 1)`
of `Γ` for `ρ` (tangent vectors at `ρ`) and crossed homomorphisms `ν i e` of `F` for `ρ ∘ p`
(normal vectors) with `ν i e (r i) = su2Basis e` and `ν i e (r i') = 0` for `i' ≠ i`, such that
* the frame made of the three orbit directions, the `f j ∘ p` and the `ν i e`, in this order,
  has positive determinant in the coordinates `cocycleCoord c`, and
* the matrix of the derivatives of the trace function of `γ i` along `f j` has positive
  determinant. -/
def IsPositiveTraceFrame {Γ F : Type*} [Group Γ] [Group F] {m k n : ℕ} (c : Fin m → F)
    (r : Fin k → F) (p : F →* Γ) (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (γ : Fin n → Γ) :
    Prop :=
  ∃ (h : 3 + (n + k * 3) = m * 3) (f : Fin n → Γ → Matrix (Fin 2) (Fin 2) ℂ)
    (ν : Fin k → Fin 3 → F → Matrix (Fin 2) (Fin 2) ℂ),
    (∀ j, f j ∈ SU2Rep.cocycles ρ) ∧ (∀ i e, ν i e ∈ SU2Rep.cocycles (ρ.comp p)) ∧
      (∀ i e i', ν i e (r i') = if i = i' then su2Basis e else 0) ∧
      0 < Matrix.det (Matrix.of fun q s : Fin (m * 3) =>
        cocycleCoord c (presentationFrame (ρ.comp p) (fun j => f j ∘ p) ν (Fin.cast h.symm q)) s) ∧
      0 < Matrix.det (Matrix.of fun i j : Fin n => traceDeriv ρ (γ i) (f j))

/-- The orientation `o` of the irreducible locus of the representation space of `Γ`, a manifold
of dimension `n` in trace coordinates, is the orientation induced by a presentation of `Γ`: free
generators `c 0, …, c (m - 1)` of a group `F`, relators `r 0, …, r (k - 1)` in `F`, and a
surjection `p : F →* Γ` whose kernel is the normal subgroup generated by the relators.

The induced orientation is described as follows.  Representations of `Γ` are the points of
`SU(2)ᵐ` (the values on the generators) where all relators take the value `1`.  Give `SU(2)ᵐ` the
product orientation, the orientation of `SU(2)` being that of the basis `su2Basis` of `su(2)`.
Orient the set of representations so that its orientation, followed by the normal directions
that the relators map to this basis of the tangent space of `SU(2)` at `1` (relator by
relator), gives the orientation of `SU(2)ᵐ`.  Orient the quotient by conjugation so that the
orbit directions (the derivative of `g ↦ g ρ g⁻¹` applied to the same basis), followed by the
orientation of the quotient, give the orientation of the set of representations.

The predicate says that at every class of irreducible representations some `n` trace functions
are a positively oriented coordinate system for this rule (so `n = 3 m - 3 k - 3` and the relators
are independent there, unless there is no irreducible representation), and that whenever `n`
trace functions are such a system at a class, the map they define to `ℝⁿ` preserves orientation
there, from `o` to the standard orientation of `ℝⁿ`. -/
def IsPresentationOrientation {Γ F : Type*} [Group Γ] [Group F] {m k n : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) (SU2Rep.irreducibleLocus Γ)]
    [IsManifold (𝓡 n) ∞ (SU2Rep.irreducibleLocus Γ)]
    (c : FreeGroupBasis (Fin m) F) (r : Fin k → F) (p : F →* Γ)
    (o : Manifold.Orientation (𝓡 n) (SU2Rep.irreducibleLocus Γ)) : Prop :=
  Function.Surjective p ∧ p.ker = Subgroup.normalClosure (Set.range r) ∧
    ∀ (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ)
      (hρ : SU2Rep.RepSpace.mk ρ ∈ SU2Rep.irreducibleLocus Γ),
      (∃ γ : Fin n → Γ, IsPositiveTraceFrame c r p ρ γ) ∧
        ∀ γ : Fin n → Γ, IsPositiveTraceFrame c r p ρ γ →
          o.PreservesAt (Manifold.Orientation.euclidean n) (SU2Rep.traceCoord γ)
            ⟨SU2Rep.RepSpace.mk ρ, hρ⟩

/-- The elements `c 0, c 2, …, c (2 g - 2)` of a family of `2 g` elements: the first members
of its consecutive pairs. -/
def evenTerms {g : ℕ} {F : Type*} (c : Fin (2 * g) → F) (i : Fin g) : F :=
  c ⟨2 * i, by omega⟩

/-- The elements `c 1, c 3, …, c (2 g - 1)` of a family of `2 g` elements: the second members
of its consecutive pairs. -/
def oddTerms {g : ℕ} {F : Type*} (c : Fin (2 * g) → F) (i : Fin g) : F :=
  c ⟨2 * i + 1, by omega⟩

/-- The matrix of a skew form in a symplectic basis `e₀, f₀, e₁, f₁, …` written with the two
members of each pair in consecutive places: the entry at `(2 k, 2 k + 1)` is `1`, the entry at
`(2 k + 1, 2 k)` is `-1`, and all other entries are `0`.  When the values `ω (v i) (v j)` of a
skew form on vectors `v 0, …, v (2 m - 1)` are the entries of this matrix, the top power
`ω ∧ ⋯ ∧ ω` (`m` factors) is positive on `v 0, …, v (2 m - 1)`. -/
def symplecticMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    if (i : ℕ) % 2 = 0 ∧ (j : ℕ) = i + 1 then 1
    else if (j : ℕ) % 2 = 0 ∧ (i : ℕ) = j + 1 then -1 else 0

/-- The trace functions of `γ 0, …, γ (n - 1)` form a positively oriented system of coordinates
at the class of the representation `ρ` of the surface group `Γ`, for the orientation of the top
power of the symplectic form `ω` at `ρ`, the Goldman pairing formed with the standard generators
`a`, `b` of `Γ`.

This means that there are crossed homomorphisms `f 0, …, f (n - 1)` of `Γ` for `ρ` (tangent
vectors at `ρ`) which form a symplectic basis, `ω (f (2 k)) (f (2 k + 1)) = 1` and the other
pairings of two different ones vanish (the matrix `ω (f i) (f j)` is `symplecticMatrix n`), such
that the matrix of the derivatives of the trace function of `γ i` along `f j` has positive
determinant.  The top power of `ω` is positive on a symplectic basis. -/
def IsPositiveSymplecticFrame {Γ : Type*} [Group Γ] {g n : ℕ} {a b : Fin g → Γ}
    (hab : SU2Rep.IsStandardGenerators a b) (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ)
    (γ : Fin n → Γ) : Prop :=
  ∃ f : Fin n → SU2Rep.cocycles ρ,
    (Matrix.of fun i j : Fin n => SU2Rep.goldmanPairing hab ρ (f i) (f j)) = symplecticMatrix n ∧
      0 < Matrix.det (Matrix.of fun i j : Fin n => traceDeriv ρ (γ i) (f j))

/-- The orientation `o` of the irreducible locus of the representation space of `Γ`, a manifold
of dimension `n` in trace coordinates, is the symplectic orientation: `a`, `b` are standard
generators of `Γ`, which is thus the group of a closed oriented surface, and `o` is the
orientation of the top power of the symplectic form `ω (u, v) = -tr (u ∪ v) [Σ]` formed with
them, the Goldman pairing.

The predicate says that at every class of irreducible representations some `n` trace functions
are a positively oriented coordinate system for this rule (`IsPositiveSymplecticFrame`; so the
form is nondegenerate there and `n` is the dimension of the first cohomology, unless there is no
irreducible representation), and that whenever `n` trace functions are such a system at a class,
the map they define to `ℝⁿ` preserves orientation there, from `o` to the standard orientation of
`ℝⁿ`. -/
def IsSymplecticOrientation {Γ : Type*} [Group Γ] {g n : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) (SU2Rep.irreducibleLocus Γ)]
    [IsManifold (𝓡 n) ∞ (SU2Rep.irreducibleLocus Γ)]
    (a b : Fin g → Γ) (o : Manifold.Orientation (𝓡 n) (SU2Rep.irreducibleLocus Γ)) : Prop :=
  ∃ hab : SU2Rep.IsStandardGenerators a b,
    ∀ (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ)
      (hρ : SU2Rep.RepSpace.mk ρ ∈ SU2Rep.irreducibleLocus Γ),
      (∃ γ : Fin n → Γ, IsPositiveSymplecticFrame hab ρ γ) ∧
        ∀ γ : Fin n → Γ, IsPositiveSymplecticFrame hab ρ γ →
          o.PreservesAt (Manifold.Orientation.euclidean n) (SU2Rep.traceCoord γ)
            ⟨SU2Rep.RepSpace.mk ρ, hρ⟩

/-- The boundary circle of the unit disc of the chart `ψ` on the Heegaard surface, as a map from
the unit circle of `ℂ`: the point `z` goes to `ψ (Re z, -Im z, 0)`.  In the first two coordinates
of the chart, in which the third coordinate vector points out of `H₁`, the loop runs clockwise:
it is the boundary of the surface minus the disc, which lies on its left, for the orientation of
the surface as the boundary of `H₁`, outward normal first. -/
def boundaryLoop (ψ : EuclideanSpace ℝ (Fin 3) → M) (z : Circle) : M :=
  ψ !₂[(z : ℂ).re, -(z : ℂ).im, 0]

/-- The boundary of the unit square, run counterclockwise from the upper right corner, when the
horizontal sides are the loop `a`, run from left to right, and the vertical sides are the loop `b`,
run upwards: the loop runs along `a` backwards, `b` backwards, `a` and `b`.  For the coordinate
circles `a` and `b` of the torus `ℝ² / ℤ²` it is the boundary of `[0, 1]²`. -/
noncomputable def squareLoop {X : Type*} [TopologicalSpace X] {x : X}
    (a b : FundamentalGroup X x) : Path.Homotopic.Quotient x x :=
  let rightwards := a.toPath
  let leftwards := a.toPath.symm
  let upwards := b.toPath
  let downwards := b.toPath.symm
  ((leftwards.trans downwards).trans rightwards).trans upwards

/-- The boundary of the `4 g`-gon of the classes `c 0, …, c (2 g - 1)` of loops at `x`, run
counterclockwise: for `i = 0, …, g - 1` in turn the loop runs round the square with the horizontal
sides `c (2 i)` and the vertical sides `c (2 i + 1)`.  It is the inverse of `commutatorWord c`,
whose product is Mathlib's. -/
noncomputable def polygonLoop {g : ℕ} {X : Type*} [TopologicalSpace X] {x : X}
    (c : Fin (2 * g) → FundamentalGroup X x) : Path.Homotopic.Quotient x x :=
  (List.ofFn fun i : Fin g => squareLoop (evenTerms c i) (oddTerms c i)).foldl
    Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.refl x)

/-- The chart `ψ`, the loop `ℓ` and the free bases `c`, `x₁`, `x₂` form a marking of the pair
`(H₁, H₂)` in `M`, oriented by `o`, with base point `x₀` on the surface `H₁ ∩ H₂`:
* `ψ` is a chart of `M` adapted to `(H₁, H₂)` and `o` (`IsDiscChart`); the base point lies on the
  punctured surface, the surface minus the open unit disc of the chart (the assumption `hψ`);
* `ℓ` is the boundary circle of this disc (`boundaryLoop`), a loop in the punctured surface
  which has the punctured surface on its left;
* `c` is a free basis with `2 g` elements of the fundamental group at `x₀` of the punctured
  surface, and `ℓ` is freely homotopic to the loop `polygonLoop c` run backwards: the circle of
  the disc, run counterclockwise in the chart, as the boundary of the disc in `∂H₁`, reads
  `(c 0)⁻¹`, `(c 1)⁻¹`, `c 0`, `c 1`, `(c 2)⁻¹`, … in the order of travel, so that `c (2 i)`
  meets `c (2 i + 1)` with intersection number `+1`;
* `x₁`, `x₂` are free bases with `g` elements of the fundamental groups at `x₀` of `H₁`, `H₂`,
  and the map from the first homology of the punctured surface to the direct sum of the first
  homology groups of `H₁` and `H₂` has positive determinant in the bases `c` and `x₁`, `x₂`. -/
def IsMarking {g : ℕ} (o : Manifold.Orientation (𝓡 3) M) (H₁ H₂ : Set M) (x₀ : M)
    (hx₀ : x₀ ∈ H₁ ∩ H₂) (ψ : EuclideanSpace ℝ (Fin 3) → M)
    (hψ : x₀ ∈ puncturedSurface H₁ H₂ ψ) (ℓ : C(Circle, ↥(puncturedSurface H₁ H₂ ψ)))
    (c : FreeGroupBasis (Fin (2 * g)) (FundamentalGroup ↥(puncturedSurface H₁ H₂ ψ) ⟨x₀, hψ⟩))
    (x₁ : FreeGroupBasis (Fin g) (FundamentalGroup ↥H₁ ⟨x₀, hx₀.1⟩))
    (x₂ : FreeGroupBasis (Fin g) (FundamentalGroup ↥H₂ ⟨x₀, hx₀.2⟩)) : Prop :=
  IsDiscChart o H₁ H₂ ψ ∧ (∀ z : Circle, (ℓ z : M) = boundaryLoop ψ z) ∧
    FundamentalGroup.RepresentsLoop (FundamentalGroup.fromPath (polygonLoop c).symm) ℓ ∧
    IsPositiveBasis c x₁ x₂
      (FundamentalGroup.map
        ⟨Set.inclusion fun _ hy => hy.1.1, continuous_inclusion fun _ hy => hy.1.1⟩ ⟨x₀, hψ⟩)
      (FundamentalGroup.map
        ⟨Set.inclusion fun _ hy => hy.1.2, continuous_inclusion fun _ hy => hy.1.2⟩ ⟨x₀, hψ⟩)

end IsCassonOrientation

/-- The orientations `o₁`, `o₂`, `oS` of the irreducible loci of the `SU(2)`-representation spaces
of `H₁`, `H₂` and of the surface `H₁ ∩ H₂` follow Casson's conventions for the Heegaard splitting
`(H₁, H₂)` of genus `g` of the integral homology sphere `M`, oriented by `o`, with base point `x₀`
on the surface.

See more: standard textbooks
Convention: ∪ without a sign, front face times back face: (u∪v)(x,y)=u(x)·x v(y). a·b=+1 on Σ=∂H₁: the CCW square round the disc has a=→, b=↑, as in ℝ²/ℤ² (π₁: p*q runs q first). All markings; o₁,o₂ to joint sign; SU(2) by i,j,k; g≤1: empty; not ℤHS: false.

The three loci are smooth manifolds, of dimension `3 g - 3` for `H₁` and `H₂` and `6 g - 6` for
the surface, in trace coordinates: this is proved from the splitting `hs`
(`Manifold3.IsHeegaardSplitting.hasTraceCharts_fst`, `hasTraceCharts_snd`, `hasTraceCharts_inter`)
and gives the structures to which the orientations refer.

A marking (`IsCassonOrientation.IsMarking`) consists of
* a chart `ψ` of `M` adapted to `(H₁, H₂)` and `o`, whose unit disc on the surface misses `x₀`;
* a free basis `c` of the group `F` of the surface minus this disc, whose pairs `c (2 i)`,
  `c (2 i + 1)` meet with intersection number `+1` in `Σ = ∂H₁`: the circle of the disc, run
  counterclockwise in the chart, reads `IsCassonOrientation.polygonLoop c`;
* free bases `x₁`, `x₂` of the groups of `H₁`, `H₂`, with `H₁(F) → H₁(H₁) ⊕ H₁(H₂)` of positive
  determinant in the bases `c` and `x₁`, `x₂`.

It holds when `M` is an integral homology sphere (`Manifold3.IsIntegralHomologySphere`), a
marking exists, and for every marking
* the images `a i` of `c (2 i)` and `b i` of `c (2 i + 1)` in the group of the surface are
  standard generators of it, and `oS` is the orientation of the top power of the symplectic form
  `ω (u, v) = -tr (u ∪ v) [Σ]` formed with them (`IsCassonOrientation.IsSymplecticOrientation`);
* `o₁`, `o₂` are the orientations induced by the free bases `x₁`, `x₂`: the product orientation
  of the copies of `SU(2)`, then the quotient by conjugation with the orbit directions first
  (`IsCassonOrientation.IsPresentationOrientation` with no relator); or `-o₁`, `-o₂` are.

When `M` is not an integral homology sphere the predicate is false.  That every splitting of an
integral homology sphere has such orientations, in other words that all its markings agree, is
part of Casson's theorem (`Casson.heegaard_formula`). -/
def IsCassonOrientation [T2Space M] (g : ℕ) (o : Manifold.Orientation (𝓡 3) M) (H₁ H₂ : Set M)
    (x₀ : M) (hx₀ : x₀ ∈ H₁ ∩ H₂) (hs : Manifold3.IsHeegaardSplitting g H₁ H₂)
    (o₁ : haveI := hs.hasTraceCharts_fst hx₀.1
      Manifold.Orientation (𝓡 (3 * g - 3))
        (SU2Rep.irreducibleLocus (FundamentalGroup ↥H₁ ⟨x₀, hx₀.1⟩)))
    (o₂ : haveI := hs.hasTraceCharts_snd hx₀.2
      Manifold.Orientation (𝓡 (3 * g - 3))
        (SU2Rep.irreducibleLocus (FundamentalGroup ↥H₂ ⟨x₀, hx₀.2⟩)))
    (oS : haveI := hs.hasTraceCharts_inter hx₀
      Manifold.Orientation (𝓡 (6 * g - 6))
        (SU2Rep.irreducibleLocus (FundamentalGroup ↥(H₁ ∩ H₂) ⟨x₀, hx₀⟩))) : Prop :=
  haveI := hs.hasTraceCharts_fst hx₀.1
  haveI := hs.hasTraceCharts_snd hx₀.2
  haveI := hs.hasTraceCharts_inter hx₀
  Manifold3.IsIntegralHomologySphere (𝓡 3) M ∧
      (∃ (ψ : EuclideanSpace ℝ (Fin 3) → M)
          (hψ : x₀ ∈ IsCassonOrientation.puncturedSurface H₁ H₂ ψ)
          (ℓ : C(Circle, ↥(IsCassonOrientation.puncturedSurface H₁ H₂ ψ)))
          (c : FreeGroupBasis (Fin (2 * g))
            (FundamentalGroup ↥(IsCassonOrientation.puncturedSurface H₁ H₂ ψ) ⟨x₀, hψ⟩))
          (x₁ : FreeGroupBasis (Fin g) (FundamentalGroup ↥H₁ ⟨x₀, hx₀.1⟩))
          (x₂ : FreeGroupBasis (Fin g) (FundamentalGroup ↥H₂ ⟨x₀, hx₀.2⟩)),
          IsCassonOrientation.IsMarking o H₁ H₂ x₀ hx₀ ψ hψ ℓ c x₁ x₂) ∧
      ∀ (ψ : EuclideanSpace ℝ (Fin 3) → M)
        (hψ : x₀ ∈ IsCassonOrientation.puncturedSurface H₁ H₂ ψ)
        (ℓ : C(Circle, ↥(IsCassonOrientation.puncturedSurface H₁ H₂ ψ)))
        (c : FreeGroupBasis (Fin (2 * g))
          (FundamentalGroup ↥(IsCassonOrientation.puncturedSurface H₁ H₂ ψ) ⟨x₀, hψ⟩))
        (x₁ : FreeGroupBasis (Fin g) (FundamentalGroup ↥H₁ ⟨x₀, hx₀.1⟩))
        (x₂ : FreeGroupBasis (Fin g) (FundamentalGroup ↥H₂ ⟨x₀, hx₀.2⟩)),
        IsCassonOrientation.IsMarking o H₁ H₂ x₀ hx₀ ψ hψ ℓ c x₁ x₂ →
          (IsCassonOrientation.IsPresentationOrientation x₁ (fun i : Fin 0 => i.elim0)
                (MonoidHom.id _) o₁ ∧
              IsCassonOrientation.IsPresentationOrientation x₂ (fun i : Fin 0 => i.elim0)
                (MonoidHom.id _) o₂ ∨
            IsCassonOrientation.IsPresentationOrientation x₁ (fun i : Fin 0 => i.elim0)
                (MonoidHom.id _) (-o₁) ∧
              IsCassonOrientation.IsPresentationOrientation x₂ (fun i : Fin 0 => i.elim0)
                (MonoidHom.id _) (-o₂)) ∧
            IsCassonOrientation.IsSymplecticOrientation
              (fun i => FundamentalGroup.map
                ⟨Set.inclusion fun _ hy => hy.1, continuous_inclusion fun _ hy => hy.1⟩ ⟨x₀, hψ⟩
                (IsCassonOrientation.evenTerms c i))
              (fun i => FundamentalGroup.map
                ⟨Set.inclusion fun _ hy => hy.1, continuous_inclusion fun _ hy => hy.1⟩ ⟨x₀, hψ⟩
                (IsCassonOrientation.oddTerms c i))
              oS

end Casson

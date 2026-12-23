import Canon.AlgebraicTopology.Manifold.IntersectionForm
import Canon.AlgebraicTopology.Manifold.RationalHomology
import Canon.Lemmas.SimplicialComplex.SimplexBoundaryChains
import Canon.Published2.SimplicialCup.Basic
import Canon.Topology.PiecewiseLinear.PiecewiseLinearManifold
import Canon.Topology.PiecewiseLinear.PiecewiseLinearMap
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.LinearAlgebra.QuadraticForm.Signature

open Geometry

namespace LinearMap.BilinForm

/-- The Gram matrix of the `E₈` form: `2` on the diagonal, `1` at the pairs `(i, i + 1)` for
`i = 0, …, 5` and at `(4, 7)` (Davis–Kirk's entries `(5, 8)`), and `0` elsewhere.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, p. 76.
See more: Friedl, Algebraic topology I–VI, Theorem 101.5.
See more: Zagier, Elliptic modular forms and their applications, §3.2, unnumbered.
Catalogue: ht-con-e8-lattice. -/
def e8Matrix : Matrix (Fin 8) (Fin 8) ℤ :=
  !![2, 1, 0, 0, 0, 0, 0, 0;
     1, 2, 1, 0, 0, 0, 0, 0;
     0, 1, 2, 1, 0, 0, 0, 0;
     0, 0, 1, 2, 1, 0, 0, 0;
     0, 0, 0, 1, 2, 1, 0, 1;
     0, 0, 0, 0, 1, 2, 1, 0;
     0, 0, 0, 0, 0, 1, 2, 0;
     0, 0, 0, 0, 1, 0, 0, 2]

/-- The `E₈` form: the lattice `ℤ⁸` with the bilinear form `x · y = xᵀ E₈ y` of Gram matrix
`e8Matrix` in the standard basis.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, p. 76.
See more: Friedl, Algebraic Topology I–VI (lecture notes), Theorem 101.5; Massuyeau, Spin Borromean
surgeries, arXiv:math/0104065.
See more: Zagier, Elliptic modular forms and their applications, §3.2, unnumbered.
Catalogue: ht-con-e8-lattice. -/
def e8 : LinearMap.BilinForm ℤ (Fin 8 → ℤ) :=
  Matrix.toLinearMap₂' ℤ e8Matrix

end LinearMap.BilinForm

namespace ComplementaryLemmas

variable {E : Type} [AddCommGroup E] [Module ℝ E]

/-- The boundary `Σʳ` of the standard `(r + 1)`-simplex, as a simplicial complex in `ℝʳ⁺²` whose
vertices are the basis vectors: a triangulated `r`-sphere.
Original citation: Milnor, Stasheff, Characteristic Classes, §20.
See more: Friedl, Algebraic topology I-VI, Chapter 64, example before Proposition 64.10; §41.1.
Catalogue: ht-not-f-the-common-signature-value. -/
noncomputable abbrev simplexSphereComplex (r : ℕ) : SimplicialComplex ℝ (Fin (r + 2) → ℝ) :=
  SimplicialComplex.standardRealization
    (AbstractSimplicialComplex.simplexSphere r).toPreAbstractSimplicialComplex

/-- The frame `v` of the directions of an oriented `n`-simplex `s` has the sign `ε`: it is obtained
from the edges `v₁ - v₀, …, vₙ - v₀` of `s`, its vertices taken in increasing order, by a matrix
whose determinant has the sign of `ε` times the orientation of `s`.
Original citation: Milnor, Stasheff, Characteristic Classes, §20.
See more: Mukherjee–Pramanik–Rakshit, An effective Mayer-Vietoris theorem for discrete Morse homology,
arXiv:2603.13143; Friedman, Singular intersection homology (2019 manuscript).
Catalogue: ht-not-f-the-common-signature-value. -/
def HasFrameSign {K : SimplicialComplex ℝ E} [LinearOrder K.vertices] {n : ℕ}
    (o : K.CycleOrientation n) (s : K.abstractComplex.Simplex n) (v : Fin n → E) (ε : ℤˣ) : Prop :=
  ∃ A : Matrix (Fin n) (Fin n) ℝ,
    (∀ j, v j = ∑ k : Fin n, A j k • ((s.vertex k.succ : E) - s.vertex 0)) ∧
      0 < (((ε * o.sign s : ℤˣ) : ℤ) : ℝ) * A.det

/-- The signature of a compact oriented complex `L` of dimension `2 p`: that of the quadratic form
`a ↦ ⟨a ∪ a, μ⟩` on the cohomology `Hᵖ(L; ℝ)`, where `μ` is the sum of the oriented `2 p`-simplices,
taken here on the simplicial cocycles, where it has the same signature.
Original citation: Milnor, Stasheff, Characteristic Classes, §20.
See more: Mukherjee–Pramanik–Rakshit, An effective Mayer-Vietoris theorem for discrete Morse homology,
arXiv:2603.13143; Friedman, Singular intersection homology (2019 manuscript).
Catalogue: ht-not-f-the-common-signature-value. -/
noncomputable def complexSignature {L : SimplicialComplex ℝ E} [LinearOrder L.vertices] {p : ℕ}
    (o : L.CycleOrientation (p + p)) : ℤ :=
  let μ : L.abstractComplex.Simplex (p + p) →₀ ℝ :=
    (L.signedSum (p + p) o.sign).mapRange ((↑) : ℤ → ℝ) Int.cast_zero
  let Z := Published2.SimplicialCohomology.cocycles L.abstractComplex ℝ ℝ p
  let Q : QuadraticForm ℝ Z := Published2.SimplicialCup.cupForm p μ
  (sigPos (M := Z) Q : ℤ) - (sigNeg (M := Z) Q : ℤ)

end ComplementaryLemmas

namespace AlgebraicTopology

open ComplementaryLemmas Topology

/-- A set `S` of points of a real vector space is lower-dimensional, with respect to dimension `r`:
it lies in the union of finitely many simplices with at most `r` vertices, that is of dimension at
most `r - 1`. A property holds for almost all points of `Σʳ` when it fails on a lower-dimensional
set only.
Original citation: Milnor, Stasheff, Characteristic Classes, §20.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297; Randal-Williams,
Characteristic classes and K-theory.
Catalogue: ht-not-f-the-common-signature-value. -/
def IsLowerDimensional {F : Type*} [AddCommGroup F] [Module ℝ F] (r : ℕ) (S : Set F) : Prop :=
  ∃ T : Finset (Finset F), (∀ t ∈ T, t.card ≤ r) ∧ S ⊆ ⋃ t ∈ T, convexHull ℝ (t : Set F)

variable {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] [T2Space E]

/-- A map whose fibres have a signature: a piecewise linear map `f : K → Σʳ` from a compact oriented
rational homology manifold `K` of dimension `n` to the boundary `Σʳ` of the standard
`(r + 1)`-simplex, oriented as well, where `n - r = 4 i`.
Original citation: Milnor, Stasheff, Characteristic Classes, §20.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297; Randal-Williams,
Characteristic classes and K-theory.
Catalogue: ht-not-f-the-common-signature-value. -/
structure FibreSignature (K : SimplicialComplex ℝ E) [LinearOrder K.vertices] (r i : ℕ)
    [LinearOrder (simplexSphereComplex r).vertices] where
  /-- `K` is a rational homology manifold of dimension `r + 4 i`. -/
  isManifold : K.IsRationalHomologyManifold (r + (2 * i + 2 * i))
  /-- The orientation of `K`, which is compact. -/
  orientation : K.CycleOrientation (r + (2 * i + 2 * i))
  /-- The orientation of the sphere `Σʳ`. -/
  sphereOrientation : (simplexSphereComplex r).CycleOrientation r
  /-- The map `f`. -/
  toFun : K.space → (simplexSphereComplex r).space
  /-- The map `f` is piecewise linear. -/
  isPiecewiseLinear : K.IsPiecewiseLinear (simplexSphereComplex r) toFun

namespace FibreSignature

variable {K : SimplicialComplex ℝ E} [LinearOrder K.vertices] {r i : ℕ}
  [LinearOrder (simplexSphereComplex r).vertices] (F : FibreSignature K r i)

/-- The fibre `f⁻¹(y)` as an oriented rational homology `4 i`-manifold: a simplicial complex with
this polyhedron and an orientation of it, which is the one induced by the orientations of `K` and
`Σʳ`. The last condition is stated for each `4 i`-simplex `t` of the fibre at one of its points `x`,
near which `K` is an `n`-simplex `s` and `f` is linear with the linear part `g`: if `w` are
directions in `s` that `g` takes to a frame of sign `δ` of an `r`-simplex of `Σʳ` at `y`, and `v` is
a frame of sign `ε` of `t`, then the frame `(w, v)` of `s` has the sign `δ ε`. (As `4 i` is even, it
does not matter whether `w` or `v` comes first.)
Original citation: Milnor, Stasheff, Characteristic Classes, §20.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297; Randal-Williams,
Characteristic classes and K-theory.
Catalogue: ht-not-f-the-common-signature-value. -/
structure OrientedFibre (y : Fin (r + 2) → ℝ) where
  /-- The complex. -/
  complex : SimplicialComplex ℝ E
  /-- The order of its vertices. -/
  [order : LinearOrder complex.vertices]
  /-- Its polyhedron is the fibre over `y`. -/
  space_eq : complex.space = Subtype.val '' {x | (F.toFun x : Fin (r + 2) → ℝ) = y}
  /-- It is a rational homology manifold of dimension `4 i`. -/
  isManifold : complex.IsRationalHomologyManifold (2 * i + 2 * i)
  /-- Its orientation. -/
  orientation : complex.CycleOrientation (2 * i + 2 * i)
  /-- The orientation is induced by those of `K` and `Σʳ`. -/
  isInduced : ∀ t : complex.abstractComplex.Simplex (2 * i + 2 * i),
    ∃ (x : K.space) (s : K.abstractComplex.Simplex (r + (2 * i + 2 * i)))
      (u : (simplexSphereComplex r).abstractComplex.Simplex r) (g : E →ₗ[ℝ] Fin (r + 2) → ℝ)
      (w : Fin r → E) (v : Fin (2 * i + 2 * i) → E) (δ ε : ℤˣ),
      (x : E) ∈ convexHull ℝ (Set.range fun k => (t.vertex k : E)) ∧
      (∀ᶠ p : K.space in 𝓝 x, (p : E) ∈ convexHull ℝ (Set.range fun k => (s.vertex k : E)) ∧
        (F.toFun p : Fin (r + 2) → ℝ) = F.toFun x + g (p - x)) ∧
      y ∈ convexHull ℝ (Set.range fun k => (u.vertex k : Fin (r + 2) → ℝ)) ∧
      HasFrameSign F.sphereOrientation u (g ∘ w) δ ∧ HasFrameSign orientation t v ε ∧
      HasFrameSign F.orientation s (Fin.append w v) (δ * ε)

/-- The signature of an oriented fibre. -/
noncomputable def OrientedFibre.signature {F : FibreSignature K r i} {y : Fin (r + 2) → ℝ}
    (L : F.OrientedFibre y) : ℤ :=
  letI := L.order
  complexSignature L.orientation

/-- `c` is the common value of the signatures `σ(f⁻¹(y))` for almost all `y ∈ Σʳ`: off a
lower-dimensional set, the fibre is an oriented rational homology manifold, and its signature, for
any triangulation, is `c`. By Lemma 20.3 there is such a `c` if `r ≥ 1` (not proved here).
Original citation: Milnor, Stasheff, Characteristic Classes, §20.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297; Randal-Williams,
Characteristic classes and K-theory.
Catalogue: ht-not-f-the-common-signature-value. -/
def IsCommonSignature (c : ℤ) : Prop :=
  IsLowerDimensional r {y | y ∈ (simplexSphereComplex r).space ∧
    ¬ (Nonempty (F.OrientedFibre y) ∧ ∀ L : F.OrientedFibre y, L.signature = c)}

open Classical in
/-- `σ(f)`: the common value of the signatures `σ(f⁻¹(y))` for almost all `y ∈ Σʳ`. It is unique
since a lower-dimensional set does not cover `Σʳ`. If there were no common value, `σ(f)` would be
`0`.
Original citation: Milnor, Stasheff, Characteristic Classes, §20.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297; Randal-Williams,
Characteristic classes and K-theory.
Catalogue: ht-not-f-the-common-signature-value. -/
noncomputable def signature : ℤ :=
  if h : ∃ c, F.IsCommonSignature c then h.choose else 0

end FibreSignature

end AlgebraicTopology

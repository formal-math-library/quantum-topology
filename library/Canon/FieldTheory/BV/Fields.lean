/-
Spaces of fields for the Batalin–Vilkovisky formalism: graded bundles, kernels on powers of the
manifold, differential operators and densities.
-/
import Mathlib.Data.Matrix.Mul
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.Defs
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Fields of a perturbative field theory

A graded bundle of fields on a manifold `M` is the image of a smooth orthogonal projector in a
trivial graded bundle `M × ℝ^N`.  A section of the external power `E^{⊠ k}` over `M^k` is then an
array of functions on `M^k`, one for each word of `k` indices in `Fin N`, fixed by the projector
in every argument.

## Main definitions

* `BVTheory.FieldBundle`: graded bundles of fields.
* `BVTheory.IsSmoothKernel`, `BVTheory.IsTestKernel`: smooth and compactly supported smooth
  arrays on `M^k`.
* `BVTheory.IsDiffOpOfOrder`: linear differential operators, by commutators with functions.
* `BVTheory.IsEllipticComplex`, `BVTheory.IsGeneralisedLaplacian`: elliptic complexes of fields and
  generalised Laplacians.
* `BVTheory.IsSmoothPositiveDensity`: smooth positive densities, as measures.
-/

open scoped Manifold ContDiff Matrix
open MeasureTheory

noncomputable section

universe u

namespace BVTheory

/-- A **graded bundle of fields** of finite rank on a smooth `n`-manifold `M`: a subbundle
`E ⊆ M × ℝ^N` of the trivial bundle whose standard basis vector `a` has degree `degree a`,
given by the smooth orthogonal projector `proj x` onto the fibre `E_x`, which preserves the
degree.  The fibre is the range of `proj x` and a section is a map `u : M → ℝ^N` fixed by it.

See more: costello-gwilliam-factorization-algebra p.12
Original citation: Costello, Renormalization and effective field theory.
See more: standard notion (Elliott, Williams, Yoo, Asymptotic freedom in the BV formalism, arXiv:1702.05973,
Definition 2.2; Costello, Renormalisation and the Batalin-Vilkovisky formalism, arXiv:0706.1533, §1;
Serre–Swan)
Convention: finite rank graded real vector bundles are taken with an embedding in a trivial graded bundle and the orthogonal projector for the standard inner product; every such bundle on a second countable Hausdorff manifold has one. -/
structure FieldBundle (n : ℕ) (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] where
  /-- The rank of the trivial bundle that contains the fields. -/
  size : ℕ
  /-- The cohomological degree of each standard basis vector. -/
  degree : Fin size → ℤ
  /-- The orthogonal projector onto the fibre at a point. -/
  proj : M → Matrix (Fin size) (Fin size) ℝ
  /-- The projector depends smoothly on the point. -/
  contMDiff_proj : ∀ a b, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun x => proj x a b
  /-- It is idempotent. -/
  proj_mul_proj : ∀ x, proj x * proj x = proj x
  /-- It is orthogonal. -/
  proj_transpose : ∀ x, (proj x)ᵀ = proj x
  /-- It preserves the degree. -/
  proj_eq_zero : ∀ x a b, degree a ≠ degree b → proj x a b = 0

/-- The model with corners of the power `M^k` of an `n`-manifold.

See more: standard notion (product of finitely many smooth manifolds) -/
abbrev powModel (n k : ℕ) : ModelWithCorners ℝ (Fin k → EuclideanSpace ℝ (Fin n))
    (ModelPi fun _ : Fin k => EuclideanSpace ℝ (Fin n)) :=
  ModelWithCorners.pi fun _ : Fin k => 𝓡 n

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

/-- An array on `M^k`: a value for every `k`-tuple of points and every word of `k` basis indices.
Smooth arrays fixed by the projector in each argument are the sections of `E^{⊠ k}`.

See more: standard notion (sections of an external tensor power, written in a global frame of a vector bundle that contains the bundle as a summand)
Convention: neither smoothness nor invariance under the projector is part of the type: `BVTheory.IsTestKernel` asks for smoothness, and `BVTheory.IsDistribution` asks a functional to depend only on the projection. -/
abbrev Kernel (E : FieldBundle n M) (k : ℕ) : Type u :=
  (Fin k → M) → (Fin k → Fin E.size) → ℝ

namespace FieldBundle

variable (E : FieldBundle n M)

/-- The projection of an array to the sections of `E^{⊠ k}`: the projector of `E` at the `i`-th
point, applied to the `i`-th index, for all `i`. -/
def projectKernel {k : ℕ} (s : Kernel E k) : Kernel E k :=
  fun x α => ∑ β : Fin k → Fin E.size, (∏ i, E.proj (x i) (α i) (β i)) * s x β

/-- The projection of a map to `ℝ^N` to the sections of `E`. -/
def projectField (u : M → Fin E.size → ℝ) : M → Fin E.size → ℝ :=
  fun x => (E.proj x).mulVec (u x)

/-- The degree of the basis word `α` of the external power. -/
def wordDegree {k : ℕ} (α : Fin k → Fin E.size) : ℤ :=
  ∑ i, E.degree (α i)

end FieldBundle

/-- A smooth array on `M^k`. -/
def IsSmoothKernel {E : FieldBundle n M} {k : ℕ} (s : Kernel E k) : Prop :=
  ContMDiff (powModel n k) 𝓘(ℝ, (Fin k → Fin E.size) → ℝ) ∞ s

/-- A **test kernel**: a smooth array on `M^k` with compact support.

See more: standard notion (test sections of a trivial bundle on a power of a manifold)
Convention: invariance under the projectors is not asked, so these are test sections of the ambient trivial bundle; their projections are the test sections of `E^{⊠ k}`, on which alone a distribution depends. -/
def IsTestKernel {E : FieldBundle n M} {k : ℕ} (s : Kernel E k) : Prop :=
  IsSmoothKernel s ∧ HasCompactSupport s

section DiffOp

variable {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] {HX : Type*}
  [TopologicalSpace HX] (IX : ModelWithCorners ℝ EX HX) {X : Type*} [TopologicalSpace X]
  [ChartedSpace HX X] {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The commutator `[A, f]` of an operator with the multiplication by a function. -/
def commutator (f : X → ℝ) (A : (X → V) → X → W) : (X → V) → X → W :=
  fun u => A (f • u) - f • A u

/-- The iterated commutators of an operator with a list of functions. -/
def iteratedCommutator (fs : List (X → ℝ)) (A : (X → V) → X → W) : (X → V) → X → W :=
  fs.foldr commutator A

/-- `A` is a **linear differential operator of order at most `r`** from maps `X → V` to maps
`X → W`: it takes smooth maps to smooth maps, is linear on them, and every iterated commutator
of `A` with `r + 1` smooth functions vanishes on smooth maps.

Original citation: Nestruev, Smooth manifolds and observables.
See more: standard notion (Grothendieck, EGA IV 16.8; Stacks Project, Tag 09CH; Etingof, Lie groups and Lie
algebras, arXiv:2201.09397, Definition 12.11; Etingof, Introduction to algebraic D-modules, 1.1)
Convention: only the values on smooth maps count. -/
structure IsDiffOpOfOrder (r : ℕ) (A : (X → V) → X → W) : Prop where
  /-- Smooth maps go to smooth maps. -/
  contMDiff_apply : ∀ u, ContMDiff IX 𝓘(ℝ, V) ∞ u → ContMDiff IX 𝓘(ℝ, W) ∞ (A u)
  /-- The operator is additive. -/
  map_add : ∀ u v, ContMDiff IX 𝓘(ℝ, V) ∞ u → ContMDiff IX 𝓘(ℝ, V) ∞ v →
    A (u + v) = A u + A v
  /-- The operator commutes with constant scalars. -/
  map_smul : ∀ (c : ℝ) u, ContMDiff IX 𝓘(ℝ, V) ∞ u → A (c • u) = c • A u
  /-- The commutators with `r + 1` functions vanish. -/
  iteratedCommutator_eq_zero : ∀ fs : List (X → ℝ), fs.length = r + 1 →
    (∀ f ∈ fs, ContMDiff IX 𝓘(ℝ, ℝ) ∞ f) →
      ∀ u, ContMDiff IX 𝓘(ℝ, V) ∞ u → iteratedCommutator fs A u = 0

end DiffOp

/-- An operator on the maps `M → ℝ^N` that contain the fields. -/
abbrev FieldOp (E : FieldBundle n M) : Type u :=
  (M → Fin E.size → ℝ) → M → Fin E.size → ℝ

variable {E : FieldBundle n M}

/-- `A` is a **differential operator of degree `d` on the fields**: a differential operator of
some finite order on `M → ℝ^N` which sees only the projection of its argument to `E`, has values
in `E`, and takes the components of degree `p` to components of degree `p + d`.

See more: standard notion (Costello, Renormalization and effective field theory, 5.1)
Convention: an operator on the fields is extended by zero on the orthogonal complement of the bundle. -/
structure IsFieldOperator (d : ℤ) (A : FieldOp E) : Prop where
  /-- It is a differential operator. -/
  isDiffOp : ∃ r, IsDiffOpOfOrder (𝓡 n) r A
  /-- It sees only the fields. -/
  apply_projectField : ∀ u, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u →
    A (E.projectField u) = A u
  /-- Its values are fields. -/
  projectField_apply : ∀ u, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u →
    E.projectField (A u) = A u
  /-- It has degree `d`. -/
  apply_eq_zero : ∀ u : M → Fin E.size → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → ∀ a x,
    (∀ y c, E.degree c + d = E.degree a → u y c = 0) → A u x a = 0

/-- The operator restricted to the components of degree `p`. -/
def FieldOp.onDegree (A : FieldOp E) (p : ℤ) : FieldOp E :=
  fun u => A fun x a => if E.degree a = p then u x a else 0

/-- The symbol of order `r` at `df_x`, up to the factor `r!`: the `r`-fold commutator with `f`,
applied to the constant map with value `v` and evaluated at `x`. -/
def FieldOp.symbol (A : FieldOp E) (r : ℕ) (f : M → ℝ) (x : M) (v : Fin E.size → ℝ) :
    Fin E.size → ℝ :=
  iteratedCommutator (List.replicate r f) A (fun _ => v) x

/-- A degree `1` operator `Q` makes the fields an **elliptic complex**: `Q² = 0`, and there are
orders `r p`, one for each degree, such that the part of `Q` on degree `p` has order at most
`r p` and the sequence of principal symbols of these orders is exact at every nonzero covector
`df_x`.

See more: standard notion (Nicolaescu, Lectures on the Geometry of Manifolds, Definition 10.4.28 (after Atiyah,
Bott, 1967))
Convention: the operators of an elliptic complex may have different orders in different degrees. -/
structure IsEllipticComplex (Q : FieldOp E) : Prop where
  /-- It is a differential operator of degree `1` on the fields. -/
  isFieldOperator : IsFieldOperator 1 Q
  /-- It squares to zero. -/
  apply_apply : ∀ u, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → Q (Q u) = 0
  /-- The symbols are exact off the zero covectors. -/
  exists_orders : ∃ r : ℤ → ℕ, (∀ p, IsDiffOpOfOrder (𝓡 n) (r p) (Q.onDegree p)) ∧
    ∀ (x : M) (f : M → ℝ), ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f → mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f x ≠ 0 →
      ∀ (p : ℤ) (v : Fin E.size → ℝ), (E.proj x).mulVec v = v →
        (∀ a, E.degree a ≠ p → v a = 0) → (Q.onDegree p).symbol (r p) f x v = 0 →
          ∃ w : Fin E.size → ℝ, (Q.onDegree (p - 1)).symbol (r (p - 1)) f x w = v

/-- `D` is a **generalised Laplacian** on the fields: an operator of degree `0` on the sections
of `E`, of order at most two, such that for inner products `g x` on the cotangent spaces
`[[D, f], f]` is `-2 g(df, df)` times the projector to `E`.

Original citation: Berline, Getzler, Vergne, Heat kernels and Dirac operators.
See more: standard notion (Nicolaescu, Lectures on the geometry of manifolds, Definition 10.1.23)
Convention: the sign is that of minus the sum of second derivatives, a nonnegative operator; an operator on `E` is one on the maps `M → ℝ^N` that factors through the projector and has values in the fields. -/
structure IsGeneralisedLaplacian (D : FieldOp E) : Prop where
  /-- It is an operator of degree `0` on the fields. -/
  isFieldOperator : IsFieldOperator 0 D
  /-- It has order at most two. -/
  isDiffOp : IsDiffOpOfOrder (𝓡 n) 2 D
  /-- Its symbol is an inner product on covectors. -/
  exists_metric : ∀ x : M, ∃ g : QuadraticForm ℝ (TangentSpace (𝓡 n) x →L[ℝ] ℝ), g.PosDef ∧
    ∀ f : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f → ∀ v : Fin E.size → ℝ,
      D.symbol 2 f x v = (-2 * g (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f x)) • (E.proj x).mulVec v

variable [MeasurableSpace M]

/-- `μ` is a **smooth positive density** on `M`: a measure on the Borel sets which in the preferred
chart at every point has a smooth positive density with respect to Lebesgue measure.

See more: standard notion (Nicolaescu, Lectures on the geometry of manifolds, §3.4.1 and §9.1.1; Michor, Topics
in Differential Geometry)
Convention: `M` need not be a smooth manifold: smoothness is asked in the preferred charts, as for `ContMDiff`; on a smooth manifold all charts give the same measures. The σ-algebra must be the Borel one, as for another one the image measures of `Measure.map` may take their default value zero. Densities are measured against one of these, so that a pairing with values in densities is a real form on the fibres. -/
def IsSmoothPositiveDensity (n : ℕ) {M : Type u} [TopologicalSpace M] [MeasurableSpace M]
    [BorelSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (μ : Measure M) : Prop :=
  ∀ x₀ : M, ∃ ρ : EuclideanSpace ℝ (Fin n) → ℝ,
    ContDiffOn ℝ ∞ ρ (extChartAt (𝓡 n) x₀).target ∧
      (∀ y ∈ (extChartAt (𝓡 n) x₀).target, 0 < ρ y) ∧
        μ.restrict (extChartAt (𝓡 n) x₀).source =
          Measure.map (extChartAt (𝓡 n) x₀).symm
            ((volume.restrict (extChartAt (𝓡 n) x₀).target).withDensity
              fun y => ENNReal.ofReal (ρ y))

end BVTheory

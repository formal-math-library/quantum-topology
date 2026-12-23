/-
Reidemeister torsion of a flat connection on the trivial principal bundle.
-/
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Canon.Gauge.TwistedCohomology
import Canon.Triangulation.Basic

/-!
# Reidemeister torsion of a flat connection

Let `A` be a connection on the trivial principal `G`-bundle over a manifold `M`
(`Gauge.Connection`).  It acts on functions with values in the Lie algebra by
`d_A s = ds + [A, s]`, and the functions `s` with `d_A s = 0` are the parallel sections of the
adjoint bundle.  When `A` is flat they form a local system on `M`.

The Reidemeister torsion of a flat connection `A` is computed from a triangulation of `M`.  The
simplicial cochain complex of the local system has, for each face `σ` of the triangulation, one
copy of the space of parallel sections over the open star of `σ`, and its coboundary is the
alternating sum of the restriction maps.  It is based by frames of parallel sections that are
orthonormal for an invariant inner product of the Lie algebra, and its cohomology is the
cohomology `H^q(M, d_A)` of the covariant derivative complex (`Gauge.Connection.twistedCohomology`):
the open stars of the vertices cover `M`, the cochains are the Čech cochains of this cover with
coefficients in the parallel sections, and a closed form is carried to a cocycle by solving
`d_A θ = η` on the open stars, degree by degree.

The torsion is an element of the line `⊗_q (det H^q(M, d_A)) ^ ((-1) ^ q)`, up to sign.  Bases
`h q` of the spaces `H^q(M, d_A)` give a generator of this line, and the torsion is a positive
multiple of it: the predicate `Gauge.IsReidemeisterTorsion A B h t` says that `t` is this
multiple, computed on a triangulation.  The group is a compact group of unitary matrices and the
invariant inner product `B` of its Lie algebra is a datum; the form `-Re tr (X Y)` is one.  The
torsion is written in the form of Ray and Singer.  Let the columns of `Z q` be the cocycles
that represent the classes `h q j` and are orthogonal to the coboundaries.  Then
`t = ∏_q det (Δ_q + Z_q Z_qᵀ) ^ ((-1) ^ (q + 1) q / 2) *
  det (Z_qᵀ Z_q) ^ ((-1) ^ (q + 1) (1 - q) / 2)`,
where `Δ_q` is the combinatorial Laplacian.  When all `H^q(M, d_A)` vanish the bases are empty,
the torsion is a number and `t` is this number, `∏_q (det Δ_q) ^ ((-1) ^ (q + 1) q / 2)`.

This is the normalisation of the analytic torsion: a complex `ℝ → ℝ` from degree `0` to degree
`1` with differential `a ≠ 0` has torsion `|a|`, and with differential `0` and the bases `x` and
`y` of its cohomology it has torsion `|y| / |x|`.  When the cohomology vanishes it is the inverse
of the absolute value of the torsion of the based complex in the normalisation of Turaev
(`Torsion.acyclicTorsion`).

## Main definitions

* `Gauge.IsReidemeisterTorsion.parallelSections A U`: the parallel sections of the adjoint bundle
  over `U`.
* `Gauge.IsReidemeisterTorsion.value F g Z`: the torsion of a local system on a finite simplicial
  complex, given by its transition matrices, for the basis of its cohomology given by `Z`.
* `Gauge.IsReidemeisterTorsion.IsInvariantInnerProduct G B`: the form `B` is an invariant inner
  product on the Lie algebra of the group `G` of unitary matrices.
* `Gauge.IsReidemeisterTorsion.IsFrameSystem A B T e g`: orthonormal frames of the parallel
  sections over the open stars of the triangulation `T`, with their transition matrices.
* `Gauge.IsReidemeisterTorsion.IsDeRhamCocycle A T e p q η c`: the cocycle `c` of the
  triangulation corresponds to the closed forms `η` of degree `p` on the open stars of the faces
  of dimension `q`.
* `Gauge.IsReidemeisterTorsion A B h t`: the number `t` is the torsion of the flat connection
  `A` of a compact group of unitary matrices, for the invariant inner product `B` of its Lie
  algebra, read in the bases `h` of the cohomology.
-/

open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

namespace IsReidemeisterTorsion

section ParallelSections

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}

/-- The real vector space of **parallel sections of the adjoint bundle** over a set `U` of `M`,
for a connection `A` on the trivial principal `G`-bundle: the functions `s` from `M` to the
algebra `𝔸` that vanish outside `U` and such that, at every point `x` of `U`, the value `s x`
lies in the Lie algebra of `G` (the real span of `Gauge.lieAlgebra G`), `s` is differentiable,
and `d_A s = ds + [A, s] = 0`, that is, `ds (v) = s x * A x (v) - A x (v) * s x` for every
tangent vector `v` at `x`.  It is meant for open sets `U`. -/
def parallelSections (A : Connection I M G) (U : Set M) : Submodule ℝ (M → 𝔸) where
  carrier := {s | ∀ x, (x ∉ U → s x = 0) ∧ (x ∈ U →
    s x ∈ Submodule.span ℝ (lieAlgebra G) ∧ MDifferentiableAt I 𝓘(ℝ, 𝔸) s x ∧
    ∀ v : TangentSpace I x, NormedSpace.fromTangentSpace (s x) (mfderiv I 𝓘(ℝ, 𝔸) s x v) =
      s x * A x ![v] - A x ![v] * s x)}
  add_mem' := by
    intro s t hs ht x
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · simp [(hs x).1 hx, (ht x).1 hx]
    · obtain ⟨h1, h2, h3⟩ := (hs x).2 hx
      obtain ⟨k1, k2, k3⟩ := (ht x).2 hx
      refine ⟨Submodule.add_mem _ h1 k1, h2.add k2, fun v => ?_⟩
      rw [mfderiv_add h2 k2]
      refine (congrArg₂ (fun a b : 𝔸 => a + b) (h3 v) (k3 v)).trans ?_
      simp only [Pi.add_apply, mul_add, add_mul]
      abel
  zero_mem' := by
    intro x
    refine ⟨fun _ => rfl, fun _ => ⟨Submodule.zero_mem _, mdifferentiableAt_const, fun v => ?_⟩⟩
    have : (0 : M → 𝔸) = fun _ => (0 : 𝔸) := rfl
    rw [this, mfderiv_const]
    simp
  smul_mem' := by
    intro c s hs x
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · simp [(hs x).1 hx]
    · obtain ⟨h1, h2, h3⟩ := (hs x).2 hx
      refine ⟨Submodule.smul_mem _ c h1, h2.const_smul c, fun v => ?_⟩
      rw [const_smul_mfderiv h2]
      refine (congrArg (fun a : 𝔸 => c • a) (h3 v)).trans ?_
      simp only [Pi.smul_apply, smul_sub, smul_mul_assoc, mul_smul_comm]

end ParallelSections

variable {N r : ℕ} {R : Type*} [CommRing R]

/-- The faces of dimension `q` in a finite set `F` of faces: those with `q + 1` vertices. -/
def Face (F : Finset (Finset (Fin N))) (q : ℕ) : Type :=
  {s : Finset (Fin N) // s ∈ F ∧ s.card = q + 1}

instance (F : Finset (Finset (Fin N))) (q : ℕ) : DecidableEq (Face F q) := by
  unfold Face; infer_instance

instance (F : Finset (Finset (Fin N))) (q : ℕ) : Fintype (Face F q) := by
  unfold Face; infer_instance

/-- The matrix of the coboundary of the simplicial cochain complex with coefficients in a local
system of rank `r` given by transition matrices: `g s s'` is the matrix of the restriction from
the face `s` to a face `s'` containing it, in the chosen frames.  The entry at a face `s'` of
dimension `p` and a face `s` of dimension `q` is `(-1) ^ k * g s s'` if `s` is `s'` without its
`k`-th vertex (counted from `0` in the order of the vertices), and zero otherwise; the matrix is
zero unless `p = q + 1`. -/
def coboundary (F : Finset (Finset (Fin N)))
    (g : Finset (Fin N) → Finset (Fin N) → Matrix (Fin r) (Fin r) R) (p q : ℕ) :
    Matrix (Face F p × Fin r) (Face F q × Fin r) R :=
  fun a b => ∑ v ∈ a.1.1, if b.1.1 = a.1.1.erase v then
    (-1) ^ (a.1.1.filter (· < v)).card * g b.1.1 a.1.1 a.2 b.2 else 0

/-- The combinatorial Laplacian `Δ_q = dᵀ d + d dᵀ` on the cochains of degree `q`, as a matrix in
the chosen frames.  In degree zero the second term is zero. -/
def laplacian (F : Finset (Finset (Fin N)))
    (g : Finset (Fin N) → Finset (Fin N) → Matrix (Fin r) (Fin r) R) (q : ℕ) :
    Matrix (Face F q × Fin r) (Face F q × Fin r) R :=
  (coboundary F g (q + 1) q)ᵀ * coboundary F g (q + 1) q +
    coboundary F g q (q - 1) * (coboundary F g q (q - 1))ᵀ

/-- Twice the exponent of the Laplacian of degree `q` in the torsion: the integer
`(-1) ^ (q + 1) * q`. -/
def exponent (q : ℕ) : ℤ :=
  (-1) ^ (q + 1) * q

/-- The torsion of the simplicial cochain complex with coefficients in the local system with
transition matrices `g`, for the standard basis of the cochains and the basis of the cohomology
given by the columns of the matrices `Z q`, in the form of Ray and Singer: the product over the
degrees `q` of
`det (Δ_q + Z_q Z_qᵀ) ^ ((-1) ^ (q + 1) * q / 2) * det (Z_qᵀ Z_q) ^ ((-1) ^ (q + 1) * (1 - q) / 2)`.
It is meant for orthonormal frames and for columns of `Z q` that are cocycles, orthogonal to the
coboundaries, whose classes are a basis of the cohomology of degree `q`.  Then
`det (Δ_q + Z_q Z_qᵀ)` is the product of the non-zero eigenvalues of `Δ_q` and of the Gram
determinant `det (Z_qᵀ Z_q)`, the square of the volume of the basis.  When the complex is
acyclic the matrices `Z q` have no columns and the value is the product of the
`(det Δ_q) ^ ((-1) ^ (q + 1) * q / 2)`. -/
def value {k : ℕ → ℕ} (F : Finset (Finset (Fin N)))
    (g : Finset (Fin N) → Finset (Fin N) → Matrix (Fin r) (Fin r) ℝ)
    (Z : ∀ q, Matrix (Face F q × Fin r) (Fin (k q)) ℝ) : ℝ :=
  ∏ q ∈ Finset.range N,
    (laplacian F g q + Z q * (Z q)ᵀ).det ^ ((exponent q : ℝ) / 2) *
      ((Z q)ᵀ * Z q).det ^ (((-1 : ℝ) ^ (q + 1) - exponent q) / 2)

variable {M : Type*} [TopologicalSpace M]

/-- The finite set of the faces of a triangulation. -/
def faces (T : TriangulationB M) : Finset (Finset (Fin T.numVertices)) :=
  (Set.toFinite T.complex.faces).toFinset

/-- The open star of a set `s` of vertices of a triangulation of `M`: the points of `M` whose
barycentric coordinates at the vertices of `s` are all non-zero.  For a face `s` it is the union
of the open simplices of the faces containing `s`, and the intersection of the open stars of
the vertices of `s`. -/
def openStarB (T : TriangulationB M) (s : Finset (Fin T.numVertices)) : Set M :=
  T.toHomeomorph '' {x | ∀ v ∈ s, x.1 v ≠ 0}

/-- The bilinear form `-Re tr (X Y)` on the complex matrices of size `n`, as a real bilinear
form.  On the skew-Hermitian matrices, the Lie algebra of the unitary group, it is the inner
product `tr (X Xᴴ)`, invariant under conjugation. -/
def traceForm (n : ℕ) : LinearMap.BilinForm ℝ (Matrix (Fin n) (Fin n) ℂ) :=
  -(LinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℂ)).compr₂
    (Complex.reLm ∘ₗ Matrix.traceLinearMap (Fin n) ℝ ℂ)

end IsReidemeisterTorsion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ}

section General

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸} {r : ℕ}

open IsReidemeisterTorsion in
/-- The functions `e` and the matrices `g` are a **system of frames** for the connection `A` on
the triangulation `T` of `M`, orthonormal for the bilinear form `B`: for every face `s` of `T`,
the `r` functions `e s j` are a basis of the space of the parallel sections of the adjoint bundle
over the open star of `s` (`Gauge.IsReidemeisterTorsion.parallelSections`), orthonormal for `B`
at every point of the open star; and `g` are the transition matrices:
`e s j = ∑ i, g s s' i j • e s' i` on the open star of a face `s'` containing `s`. -/
def IsReidemeisterTorsion.IsFrameSystem (A : Connection I M G) (B : LinearMap.BilinForm ℝ 𝔸)
    (T : TriangulationB M) (e : Finset (Fin T.numVertices) → Fin r → M → 𝔸)
    (g : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → Matrix (Fin r) (Fin r) ℝ) :
    Prop :=
  (∀ s ∈ faces T, LinearIndependent ℝ (e s) ∧
    Submodule.span ℝ (Set.range (e s)) = parallelSections A (openStarB T s) ∧
    ∀ x ∈ openStarB T s, ∀ i j, B (e s i x) (e s j x) = if i = j then 1 else 0) ∧
  ∀ s ∈ faces T, ∀ s' ∈ faces T, s ⊆ s' → ∀ x ∈ openStarB T s', ∀ j,
    e s j x = ∑ i, g s s' i j • e s' i x

open IsReidemeisterTorsion in
/-- The comparison of the covariant derivative complex of `A` with the simplicial cochain complex
of the triangulation `T`, with coefficients in the parallel sections and frames `e`: the cochain
`c`, of degree `p + q`, **corresponds** to the family `η` of forms of degree `p`, one form
`η s` on the open star of each face `s` of dimension `q`.

For `p = 0` the forms are functions and `c` is the cochain of their coefficients:
`η s = ∑ j, c s j • e s j` on the open star of every face `s` of dimension `q`.  For `p + 1`
there are forms `θ s` of degree `p` on the open stars of the faces `s` of dimension `q`, smooth
and with values in the Lie algebra, such that `d_A (θ s) = η s` there, and `c` corresponds to
the family of the alternating sums `∑ (-1) ^ k • θ (s without its k-th vertex)` on the open
stars of the faces `s` of dimension `q + 1`.

The open stars of the faces of dimension `q` are the intersections of `q + 1` of the open stars
of the vertices, which cover `M`, so this is the zigzag from the forms to the Čech cochains of
that cover with coefficients in the parallel sections: for `q = 0` and a closed form `η` on `M`
the cochains `c` are the cocycles in the class that the de Rham isomorphism gives to the class
of `η`, up to the sign. -/
def IsReidemeisterTorsion.IsDeRhamCocycle (A : Connection I M G) (T : TriangulationB M)
    (e : Finset (Fin T.numVertices) → Fin r → M → 𝔸) :
    (p q : ℕ) → (Finset (Fin T.numVertices) → (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] 𝔸) →
      (Finset (Fin T.numVertices) → Fin r → ℝ) → Prop
  | 0, q, η, c => ∀ s ∈ faces T, s.card = q + 1 → ∀ x ∈ openStarB T s,
      η s x 0 = ∑ j, c s j • e s j x
  | p + 1, q, η, c =>
      ∃ θ : Finset (Fin T.numVertices) → (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] 𝔸,
        (∀ s ∈ faces T, s.card = q + 1 → ∀ x ∈ openStarB T s,
          ContDiffWithinAt ℝ ∞ (Manifold.formInChartB I x (θ s)) (Set.range I)
            (extChartAt I x x) ∧
          (∀ v, θ s x v ∈ Submodule.span ℝ (lieAlgebra G)) ∧
          A.covariantExtDeriv (θ s) x = η s x) ∧
        IsDeRhamCocycle A T e p (q + 1)
          (fun s => ∑ v ∈ s, (-1 : ℝ) ^ (s.filter (· < v)).card • θ (s.erase v)) c

open IsReidemeisterTorsion in
/-- The columns of the matrices `Z q` are the **harmonic cocycles** of the classes of the bases
`h q` of the cohomology `H^q(M, d_A)`, on the triangulation `T` with the system of frames `e`,
`g`: the column `j` of `Z q` is a cocycle (every coboundary matrix out of the degree `q` kills
it), it is orthogonal to the coboundaries (the transpose of every coboundary matrix into the
degree `q` kills it), and it corresponds to a closed form of the class `h q j`
(`Gauge.IsReidemeisterTorsion.IsDeRhamCocycle`). -/
def IsReidemeisterTorsion.IsHarmonicBasis (A : Connection I M G) (T : TriangulationB M)
    (e : Finset (Fin T.numVertices) → Fin r → M → 𝔸)
    (g : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → Matrix (Fin r) (Fin r) ℝ)
    {k : ℕ → ℕ} (h : ∀ q, Module.Basis (Fin (k q)) ℝ (A.twistedCohomology q))
    (Z : ∀ q, Matrix (Face (faces T) q × Fin r) (Fin (k q)) ℝ) : Prop :=
  ∀ q, (∀ p, coboundary (faces T) g p q * Z q = 0 ∧ (coboundary (faces T) g q p)ᵀ * Z q = 0) ∧
    ∀ j, ∃ η : LinearMap.ker (A.covariantExtDerivLinear q),
      (Submodule.Quotient.mk η : A.twistedCohomology q) = h q j ∧
      IsDeRhamCocycle A T e q 0 (fun _ => η.1.1)
        (fun s i => if hs : s ∈ faces T ∧ s.card = q + 1 then Z q (⟨s, hs⟩, i) j else 0)

end General

/-- The bilinear form `B` is an **invariant inner product** on the Lie algebra of the group `G`
of unitary matrices: on the real span of `Gauge.lieAlgebra G` it is symmetric and positive
definite, and the conjugation `X ↦ a X a⁻¹` by every element `a` of `G` preserves it, where
`a⁻¹` is `star a`, the conjugate transpose.  On the Lie algebra of a group of unitary matrices
the form `-Re tr (X Y)` is one (`traceForm`), and on the Lie algebra of `SU(2)` every one is a
positive multiple of it. -/
def IsReidemeisterTorsion.IsInvariantInnerProduct (G : Submonoid (Matrix (Fin n) (Fin n) ℂ))
    (B : LinearMap.BilinForm ℝ (Matrix (Fin n) (Fin n) ℂ)) : Prop :=
  (∀ X ∈ Submodule.span ℝ (lieAlgebra G), ∀ Y ∈ Submodule.span ℝ (lieAlgebra G),
    B X Y = B Y X) ∧
  (∀ X ∈ Submodule.span ℝ (lieAlgebra G), X ≠ 0 → 0 < B X X) ∧
  ∀ a ∈ G, ∀ X ∈ Submodule.span ℝ (lieAlgebra G), ∀ Y ∈ Submodule.span ℝ (lieAlgebra G),
    B (a * X * star a) (a * Y * star a) = B X Y

open IsReidemeisterTorsion in
/-- The positive number `t` is the **Reidemeister torsion** `τ_M(A)` of the flat connection `A` on
the trivial `G`-bundle over `M`, up to sign, read in the bases `h q` of `H^q(M, d_A)`.

Let `K` be a smooth triangulation of a closed connected 3-manifold `M`.  Then this holds exactly
when `t` is Milnor's torsion of the cochains of `K` with coefficients in the flat bundle of the Lie
algebra, based by lifted simplices paired with a `B`-orthonormal basis of the Lie algebra and read
in the bases `h` by integrals over simplices.  `Gauge.isReidemeisterTorsion_iff_eq_prod_lifted`
writes this out with determinants, and `Gauge.isReidemeisterTorsion_iff_isMilnorTorsion` says it
with the torsion of a based complex.

See more: ohtsuki-problems-invariants p.103
See more: freed-remarks-chern-simons p.24
See more: standard textbooks
Convention: trivial bundle; G a compact group of unitary matrices (every compact Lie group is one); the invariant inner product B is a datum; a relation: ±t times the generator of ⊗(det H^q)^((-1)^q) given by the bases h is the torsion on some triangulation, t > 0; Ray-Singer normalisation: a circle has |c-1|.

The bundle is that of the sources (Ohtsuki p.99, Freed p.5), and the inner product is fixed as in
the sources: `B` is symmetric, positive definite and invariant under conjugation by `G` on the Lie
algebra (`IsInvariantInnerProduct`).  With empty bases `t` is a number; in general `± t` times the
generator `⊗_q (h q 1 ∧ ⋯ ∧ h q (k q)) ^ ((-1) ^ q)` of the line `⊗_q (det H^q(M, d_A)) ^ ((-1) ^ q)`
is the torsion.

The torsion is computed on a triangulation `T` of `M`: `t` is the torsion `value` of the cochain
complex of `T` with coefficients in the parallel sections of the adjoint bundle, based by frames
that are orthonormal for `B` (`IsFrameSystem`), in the basis of the cohomology given by the harmonic
cocycles of the classes `h q j` (`IsHarmonicBasis`), which are independent and span the harmonic
cochains.  The notion is a relation: `t` is the value on some triangulation of `M`, with some
orthonormal frames and these cocycles; on a closed connected 3-manifold every triangulation and all
frames give the same `t` (`Gauge.isReidemeisterTorsion_iff_of_isFrameSystem`).
-/
def IsReidemeisterTorsion {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)} (A : Connection I M G)
    (B : LinearMap.BilinForm ℝ (Matrix (Fin n) (Fin n) ℂ)) {k : ℕ → ℕ}
    (h : ∀ q, Module.Basis (Fin (k q)) ℝ (A.twistedCohomology q)) (t : ℝ) : Prop :=
  G ≤ Matrix.unitaryGroup (Fin n) ℂ ∧ IsCompact (G : Set (Matrix (Fin n) (Fin n) ℂ)) ∧
    IsInvariantInnerProduct G B ∧ A.IsFlat ∧
    ∃ (r : ℕ) (T : TriangulationB M)
      (e : Finset (Fin T.numVertices) → Fin r → M → Matrix (Fin n) (Fin n) ℂ)
      (g : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → Matrix (Fin r) (Fin r) ℝ)
      (Z : ∀ q, Matrix (Face (faces T) q × Fin r) (Fin (k q)) ℝ),
      IsFrameSystem A B T e g ∧ IsHarmonicBasis A T e g h Z ∧
        (∀ q, (laplacian (faces T) g q + Z q * (Z q)ᵀ).det ≠ 0 ∧ ((Z q)ᵀ * Z q).det ≠ 0) ∧
        t = value (faces T) g Z

end Gauge

/-
Tests for the Reidemeister torsion of a flat connection.
-/
import Canon.Gauge.ReidemeisterTorsion
import Canon.Lemmas.Gauge.ReidemeisterTorsion.Acyclic
import Canon.Lemmas.Gauge.ReidemeisterTorsion.Line
import Canon.Lemmas.Gauge.ReidemeisterTorsion.PointTorsion
import Canon.Lemmas.Gauge.ReidemeisterTorsion.CircleComparison
import Canon.Lemmas.Gauge.ReidemeisterTorsion.CircleTorsion
import Canon.Lemmas.Gauge.ReidemeisterTorsion.CircleIndependence
import Canon.Lemmas.Gauge.ReidemeisterTorsion.CircleRotationCohomology
import Canon.Lemmas.Gauge.ReidemeisterTorsion.CircleRotationGauge
import Canon.Lemmas.Gauge.ReidemeisterTorsion.Positivity
import Canon.Lemmas.Gauge.ReidemeisterTorsion.InnerProduct
import Canon.Lemmas.Gauge.ReidemeisterTorsion.DiagonalTorus
import Canon.Lemmas.Gauge.ReidemeisterTorsion.SphereThree
import Canon.Lemmas.Gauge.ReidemeisterTorsion.SphereTorsion
import Canon.Lemmas.Gauge.ReidemeisterTorsion.Ball
import Canon.Gauge.ReidemeisterTorsion.SanityExamples

/-!
# Tests for the Reidemeister torsion

The torsion of a flat connection for an invariant inner product of the Lie algebra, in bases of
its cohomology (`Gauge.IsReidemeisterTorsion`): its first properties, the torsion of a point and
of a circle, where the cohomology does not vanish, connections without a torsion, gauge
invariance, the compact groups of unitary matrices and their inner products, the link with the
torsion of a based acyclic complex; then the pieces of the definition, one by one.  The examples
are read for the inner product `-Re tr (X Y)`.

The inner product is a datum.  The tests on it: the form `-Re tr (X Y)` is an invariant inner
product for every group of unitary matrices; the zero form and an inner product that is not
invariant are refused; scaling the form by `c > 0` is scaling the bases of the cohomology by
`√c`, so that the torsion is multiplied by a power of `c` that is `1` when the cohomology
vanishes; on the Lie algebra of `SU(2)` the invariant inner product is unique up to scale, so
that the torsion of an `SU(2)`-connection with vanishing cohomology does not depend on it; on
the point, where the cohomology does not vanish, the torsion is the inverse of the volume of
the basis measured by the form.

The torsion is a value computed on a triangulation, with orthonormal frames.  The tests of the
independence of these choices: on the point the torsion is the same on every triangulation; on
a fixed triangulation every system of frames has harmonic cocycles with the same torsion of
the cochain complex; on the circle every polygon gives the same torsion of a local system, and
for the trivial `SU(2)`-connection every triangulation, every system of frames and every choice
of harmonic cocycles gives the same torsion in bases of the cohomology, so that the torsion of
the circle is one number.

A connection with holonomy.  The `SU(2)`-connection `diag (i θ / 2, -i θ / 2) dt` on the circle
is flat and it is not the trivial connection in any frames: its parallel frames turn by the
angle `θ` once round the circle.  The tests give these frames, the system of frames that they
make on the triangle, whose transition matrices carry the holonomy, and show that no system of
frames of this connection has identity transition matrices, so that no gauge transformation
carries it to the trivial connection.  When `cos θ ≠ 1` its cohomology
has rank one in the degrees zero and one, with bases given by the axis of the holonomy, and its
torsion in these bases is `(2 - 2 cos θ) |b| / |a|`: the cochain complex is the sum of the
complex of the axis, with constant coefficients, and of the acyclic complex of the plane turned
by the holonomy, and the torsion is multiplicative.  For the half turn it is `4`.

The sphere of dimension three.  The unit sphere of `ℝ⁴` is triangulated by the boundary of the
simplex of dimension four.  With constant coefficients the Laplacians of the degrees one and two
of this triangulation are invertible, its harmonic cochains are found in the degrees zero and
three, and the torsion of its cochain complex in these cochains is the quotient of the volumes
of the two bases, `1` in the integral bases: here the weights of all the degrees up to three
enter.  The constant frames are a system of frames of the trivial `SU(2)`-connection on this
triangulation, so that this is its cochain complex in rank three.  The open stars of this
triangulation have primitives of closed forms, so the comparison with the forms is an
isomorphism: the cohomology of the trivial `SU(2)`-connection has the ranks `3, 0, 0, 3`, its
torsion is `|det b| / |det a|` in the bases of the matrices `a` and `b`, it exists in all bases,
and every system of frames and harmonic cocycles on this triangulation gives the same value.
For the trivial group the torsion of the sphere is `1`.  The full tetrahedron, a triangulated ball of dimension three, has
the torsion of the point.

The proofs are in the files under `Canon/Lemmas/Gauge/ReidemeisterTorsion`; the statements are
repeated here.
-/

namespace Gauge.ReidemeisterTorsionSanity

open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator

open IsReidemeisterTorsion

set_option maxSynthPendingDepth 3

/-! ### First properties of the torsion -/

section Properties

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n r : ℕ}
  {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)} {A : Connection I M G}
  {B : LinearMap.BilinForm ℝ (Matrix (Fin n) (Fin n) ℂ)} {k : ℕ → ℕ}
  {h : ∀ q, Module.Basis (Fin (k q)) ℝ (A.twistedCohomology q)} {t : ℝ}

/-- A connection with a torsion is flat. -/
theorem isFlat_of_isReidemeisterTorsion (ht : IsReidemeisterTorsion A B h t) : A.IsFlat :=
  ht.isFlat

/-- The torsion, read in bases of the cohomology, is a positive number: the sign of the
generator is not defined. -/
theorem isReidemeisterTorsion_pos (ht : IsReidemeisterTorsion A B h t) : 0 < t :=
  ht.pos

/-- **The torsion is an element of the line `⊗_q (det H^q) ^ ((-1) ^ q)`.**  In other bases `h'`
of the cohomology the coefficient `t` is multiplied by the product of the
`|det P_q| ^ ((-1) ^ (q + 1))`, where `P_q` is the matrix of `h' q` in the basis `h q`: the
generator of the line given by `h'` is the product of the `(det P_q) ^ ((-1) ^ q)` times the one
given by `h`. -/
theorem isReidemeisterTorsion_basis_change (ht : IsReidemeisterTorsion A B h t)
    (h' : ∀ q, Module.Basis (Fin (k q)) ℝ (A.twistedCohomology q)) :
    IsReidemeisterTorsion A B h'
      (t * ∏ᶠ q, |((h q).toMatrix (h' q)).det| ^ ((-1 : ℤ) ^ (q + 1))) :=
  ht.basis_change h'

/-- **When the cohomology vanishes, the torsion is a number.**  The bases are empty, and `t` is
a torsion for the form `B` exactly when the group is a compact group of unitary matrices, `B` is
an invariant inner product on its Lie algebra, `A` is flat, and on some triangulation with a
system of frames orthonormal for `B` the Laplacians are invertible and
`t = ∏_q (det Δ_q) ^ ((-1) ^ (q + 1) q / 2)`. -/
theorem isReidemeisterTorsion_iff_of_fin_zero
    (h : ∀ q, Module.Basis (Fin 0) ℝ (A.twistedCohomology q)) {t : ℝ} :
    IsReidemeisterTorsion A B h t ↔ G ≤ Matrix.unitaryGroup (Fin n) ℂ ∧
      IsCompact (G : Set (Matrix (Fin n) (Fin n) ℂ)) ∧ IsInvariantInnerProduct G B ∧ A.IsFlat ∧
      ∃ (r : ℕ) (T : TriangulationB M)
        (e : Finset (Fin T.numVertices) → Fin r → M → Matrix (Fin n) (Fin n) ℂ)
        (g : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → Matrix (Fin r) (Fin r) ℝ),
        IsFrameSystem A B T e g ∧ (∀ q, (laplacian (faces T) g q).det ≠ 0) ∧
          t = ∏ q ∈ Finset.range T.numVertices,
            (laplacian (faces T) g q).det ^ ((exponent q : ℝ) / 2) :=
  Gauge.isReidemeisterTorsion_iff h

/-- **Independence of the frames on a fixed triangulation.**  When the cohomology vanishes, two
systems of frames on the same triangulation, orthonormal for the same form, give the same
torsion of the cochain complex. -/
theorem value_eq_of_isFrameSystem {T : TriangulationB M}
    {e e' : Finset (Fin T.numVertices) → Fin r → M → Matrix (Fin n) (Fin n) ℂ}
    {g g' : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → Matrix (Fin r) (Fin r) ℝ}
    (hFS : IsFrameSystem A B T e g) (hFS' : IsFrameSystem A B T e' g') :
    value (k := 0) (faces T) g' 0 = value (k := 0) (faces T) g 0 := by
  rw [value_zero, value_zero]
  exact Finset.prod_congr rfl fun q _ => by rw [hFS.det_laplacian_eq hFS' q]

/-- **Independence of the frames on a fixed triangulation, in any bases.**  Let `Z` be the
harmonic cocycles of the bases `h` of the cohomology for a system of frames on a triangulation,
orthonormal for a form `B`.  Every system of frames on that triangulation that is orthonormal
for `B` has harmonic cocycles
of the bases `h` with the same determinants `det (Δ_q + Z_q Z_qᵀ)` and `det (Z_qᵀ Z_q)`, and so
with the same torsion of the cochain complex. -/
theorem exists_isHarmonicBasis_of_isFrameSystem {T : TriangulationB M}
    {e e' : Finset (Fin T.numVertices) → Fin r → M → Matrix (Fin n) (Fin n) ℂ}
    {g g' : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → Matrix (Fin r) (Fin r) ℝ}
    (hFS : IsFrameSystem A B T e g) (hFS' : IsFrameSystem A B T e' g')
    {Z : ∀ q, Matrix (Face (faces T) q × Fin r) (Fin (k q)) ℝ}
    (hZ : IsHarmonicBasis A T e g h Z) :
    ∃ Z' : ∀ q, Matrix (Face (faces T) q × Fin r) (Fin (k q)) ℝ,
      IsHarmonicBasis A T e' g' h Z' ∧
      (∀ q, (laplacian (faces T) g' q + Z' q * (Z' q)ᵀ).det =
          (laplacian (faces T) g q + Z q * (Z q)ᵀ).det ∧
        ((Z' q)ᵀ * Z' q).det = ((Z q)ᵀ * Z q).det) ∧
      value (faces T) g' Z' = value (faces T) g Z :=
  hFS.exists_isHarmonicBasis hFS' hZ

end Properties

section Torsion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ}
  {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)}

/-- **The torsion lives on compact manifolds.**  A manifold that carries a connection with a
Reidemeister torsion, in some bases of the cohomology, is compact, as the closed manifolds of
the sources are: it has a finite triangulation. -/
theorem compactSpace_of_isReidemeisterTorsion (A : Connection I M G)
    (B : LinearMap.BilinForm ℝ (Matrix (Fin n) (Fin n) ℂ)) {k : ℕ → ℕ}
    (h : ∀ q, Module.Basis (Fin (k q)) ℝ (A.twistedCohomology q)) (t : ℝ)
    (ht : IsReidemeisterTorsion A B h t) : CompactSpace M :=
  ht.compactSpace

end Torsion

/-! ### The torsion of a point -/

section Point

/-- The trivial `SU(2)`-connection on the one-point manifold `Fin 0 → ℝ`. -/
noncomputable abbrev pointConnection :
    Connection 𝓘(ℝ, Fin 0 → ℝ) (Fin 0 → ℝ) (Matrix.specialUnitaryGroup (Fin 2) ℂ) :=
  Connection.trivial 𝓘(ℝ, Fin 0 → ℝ) (Fin 0 → ℝ) (Matrix.specialUnitaryGroup (Fin 2) ℂ)

/-- A basis of the Lie algebra of `SU(2)`, orthonormal for `-Re tr (X Y)`: the matrices
`i σ₃ / √2`, `i σ₂ / √2` and `i σ₁ / √2`, where `σ₁`, `σ₂`, `σ₃` are the Pauli matrices. -/
noncomputable def suTwoFrame : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![invSqrtTwo * Complex.I, 0; 0, -(invSqrtTwo * Complex.I)], !![0, invSqrtTwo; -invSqrtTwo, 0],
    !![0, invSqrtTwo * Complex.I; invSqrtTwo * Complex.I, 0]]

/-- The frame `suTwoFrame` lies in the Lie algebra of `SU(2)` and is orthonormal for the form
`-Re tr (X Y)`. -/
theorem traceForm_suTwoFrame (i j : Fin 3) :
    suTwoFrame i ∈ lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
      traceForm 2 (suTwoFrame i) (suTwoFrame j) = if i = j then 1 else 0 :=
  ⟨Gauge.suTwoFrame_mem_lieAlgebra i,
    traceForm_eq_ite_of_neg_trace_eq Gauge.suTwoFrame_orthonormal i j⟩

/-- **The torsion of a point.**  On the one-point manifold, let `h` be bases of the cohomology
of the trivial `SU(2)`-connection and let the closed functions `η j` represent the basis `h 0` of
the cohomology of degree zero.  Then the connection has a torsion in the bases `h` for the
inner product `-Re tr (X Y)`, and only one: `(det Γ) ^ (-1 / 2)` for the Gram matrix `Γ` of the
values of the `η j` for this form, the inverse of the volume of the basis `h 0`.  It is the same
on every triangulation of the point, with every system of frames. -/
theorem isReidemeisterTorsion_pointConnection_iff {k : ℕ → ℕ}
    (h : ∀ q, Module.Basis (Fin (k q)) ℝ (pointConnection.twistedCohomology q))
    (η : Fin (k 0) → LinearMap.ker (pointConnection.covariantExtDerivLinear 0))
    (hη : ∀ j, (Submodule.Quotient.mk (η j) : pointConnection.twistedCohomology 0) = h 0 j)
    (t : ℝ) :
    IsReidemeisterTorsion pointConnection (traceForm 2) h t ↔
      t = (Matrix.of fun i j => traceForm 2 ((η i).1.1 0 0) ((η j).1.1 0 0)).det ^
        (-(1 / 2) : ℝ) :=
  Gauge.isReidemeisterTorsion_pointConnection_iff h η hη t

/-- **A basis of the cohomology of the point and its torsion.**  For non-zero real numbers
`a 0`, `a 1`, `a 2` the classes of the constant functions `a j • suTwoFrame j` are a basis of the
cohomology of degree zero of the trivial `SU(2)`-connection on the point, and in this basis the
torsion for `-Re tr (X Y)` is `1 / |a 0 * a 1 * a 2|`: it is `1` for the orthonormal basis, and
it is divided by `|c|` when a vector of the basis is multiplied by `c`. -/
theorem exists_isReidemeisterTorsion_pointConnection (a : Fin 3 → ℝ) (ha : ∀ j, a j ≠ 0) :
    ∃ h : ∀ q, Module.Basis (Fin (if q = 0 then 3 else 0)) ℝ
        (pointConnection.twistedCohomology q),
      (∀ j : Fin 3, ∃ η : LinearMap.ker (pointConnection.covariantExtDerivLinear 0),
        (Submodule.Quotient.mk η : pointConnection.twistedCohomology 0) = h 0 j ∧
          η.1.1 0 0 = a j • suTwoFrame j) ∧
      IsReidemeisterTorsion pointConnection (traceForm 2) h |a 0 * a 1 * a 2|⁻¹ :=
  Gauge.exists_isReidemeisterTorsion_pointConnection a ha

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ}
  {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)}

/-- On the empty manifold every connection of a compact group of unitary matrices has the
torsion `1`, for every invariant inner product of the Lie algebra, in the empty bases of its
cohomology, and no other: the cochain complex is zero. -/
theorem isReidemeisterTorsion_iff_of_isEmpty [IsEmpty M]
    (hG : G ≤ Matrix.unitaryGroup (Fin n) ℂ)
    (hc : IsCompact (G : Set (Matrix (Fin n) (Fin n) ℂ)))
    {B : LinearMap.BilinForm ℝ (Matrix (Fin n) (Fin n) ℂ)} (hB : IsInvariantInnerProduct G B)
    (A : Connection I M G) {k : ℕ → ℕ}
    (h : ∀ q, Module.Basis (Fin (k q)) ℝ (A.twistedCohomology q)) (t : ℝ) :
    IsReidemeisterTorsion A B h t ↔ t = 1 :=
  Gauge.isReidemeisterTorsion_iff_of_isEmpty hG hc hB A h t

/-- For `n = 1` the Lie algebra of `SU(1)` is zero, the adjoint bundle has rank zero and every
connection on a triangulated manifold has the torsion `1`, and no other, for every bilinear
form: on the zero Lie algebra each one is an invariant inner product. -/
theorem isReidemeisterTorsion_one_iff (T : TriangulationB M)
    (A : Connection I M (Matrix.specialUnitaryGroup (Fin 1) ℂ))
    (B : LinearMap.BilinForm ℝ (Matrix (Fin 1) (Fin 1) ℂ)) {k : ℕ → ℕ}
    (h : ∀ q, Module.Basis (Fin (k q)) ℝ (A.twistedCohomology q)) (t : ℝ) :
    IsReidemeisterTorsion A B h t ↔ t = 1 :=
  Gauge.isReidemeisterTorsion_one_iff T A B h t

end Point

/-! ### The torsion of a circle -/

section Circle

/-- The trivial `SU(2)`-connection on the circle `ℝ / ℤ`. -/
noncomputable abbrev circleConnection :
    Connection (𝓡 1) (Manifold.FlatTorus 1) (Matrix.specialUnitaryGroup (Fin 2) ℂ) :=
  Connection.trivial (𝓡 1) (Manifold.FlatTorus 1) (Matrix.specialUnitaryGroup (Fin 2) ℂ)

/-- The bases `h` of the cohomology of the trivial `SU(2)`-connection on the circle have the
coordinates `a` and `b` in the frame `suTwoFrame`: the basis of degree zero consists of the
classes of the constant functions `∑ i, a i j • suTwoFrame i`, and the basis of degree one of
the classes of the forms `(∑ i, b i j • suTwoFrame i) dt`. -/
def IsCircleBases
    (h : ∀ q, Module.Basis (Fin (circleBetti 3 q)) ℝ (circleConnection.twistedCohomology q))
    (a b : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  (∀ j : Fin 3, ∃ η : LinearMap.ker (circleConnection.covariantExtDerivLinear 0),
    (Submodule.Quotient.mk η : circleConnection.twistedCohomology 0) = h 0 j ∧
      ∀ x, η.1.1 x 0 = ∑ i, a i j • suTwoFrame i) ∧
  ∀ j : Fin 3, ∃ η : LinearMap.ker (circleConnection.covariantExtDerivLinear 1),
    (Submodule.Quotient.mk η : circleConnection.twistedCohomology 1) = h 1 j ∧
      η.1.1 = circleForm (∑ i, b i j • suTwoFrame i)

/-- **The torsion of the circle.**  For the trivial `SU(2)`-connection on the circle `ℝ / ℤ` the
cohomology has rank three in the degrees zero and one.  Let the basis of degree zero be the
classes of the constant functions with the coordinates `a` in the frame `suTwoFrame`, and the
basis of degree one the classes of the forms `X_j dt` with the coordinates `b`, for invertible
matrices `a` and `b`.  Then `|det b| / |det a|` is a torsion for the inner product
`-Re tr (X Y)`: the quotient of the volumes, as for an element of the line
`det H^0 ⊗ (det H^1)⁻¹`.  It is computed on the triangulation by the boundary of a triangle,
where the harmonic cocycles are found from the classes. -/
theorem isReidemeisterTorsion_circleConnection
    {h : ∀ q, Module.Basis (Fin (circleBetti 3 q)) ℝ (circleConnection.twistedCohomology q)}
    {a b : Matrix (Fin 3) (Fin 3) ℝ}
    (hab : IsCircleBases h a b) (ha : a.det ≠ 0) (hb : b.det ≠ 0) :
    IsReidemeisterTorsion circleConnection (traceForm 2) h (|b.det| / |a.det|) :=
  Gauge.isReidemeisterTorsion_circle_specialUnitaryGroup ConnectionSanity.isFlat_trivial hab.1
    hab.2 ha hb

/-- **Bases of the cohomology of the circle.**  For invertible matrices `a` and `b` the classes
of the constant functions with the coordinates `a` in the frame `suTwoFrame` and the classes of
the forms `X_j dt` with the coordinates `b` are bases of the cohomology of the trivial
`SU(2)`-connection on the circle, in the degrees zero and one; in these bases
`|det b| / |det a|` is a torsion for the inner product `-Re tr (X Y)`. -/
theorem exists_basis_isReidemeisterTorsion_circleConnection
    (a b : Matrix (Fin 3) (Fin 3) ℝ) (ha : a.det ≠ 0) (hb : b.det ≠ 0) :
    ∃ h : ∀ q, Module.Basis (Fin (circleBetti 3 q)) ℝ (circleConnection.twistedCohomology q),
      IsCircleBases h a b ∧
        IsReidemeisterTorsion circleConnection (traceForm 2) h (|b.det| / |a.det|) := by
  obtain ⟨h, h0, h1, ht⟩ :=
    Gauge.exists_basis_isReidemeisterTorsion_circle ConnectionSanity.isFlat_trivial a b ha hb
  exact ⟨h, ⟨h0, h1⟩, ht⟩

/-- **On the triangle the torsion of the circle is determined.**  On the circle triangulated by
the boundary of a triangle, with the constant frames `suTwoFrame`, every family of harmonic
cocycles of the classes of these bases gives the torsion `|det b| / |det a|` of the cochain
complex. -/
theorem value_eq_of_isHarmonicBasis_circleConnection
    {h : ∀ q, Module.Basis (Fin (circleBetti 3 q)) ℝ (circleConnection.twistedCohomology q)}
    {a b : Matrix (Fin 3) (Fin 3) ℝ}
    (hab : IsCircleBases h a b) (ha : a.det ≠ 0) (hb : b.det ≠ 0)
    {Z : ∀ q, Matrix (Face (faces circleTriangulation) q × Fin 3) (Fin (circleBetti 3 q)) ℝ}
    (hZ : IsHarmonicBasis circleConnection circleTriangulation
      (fun s j => (openStarB circleTriangulation s).indicator fun _ => suTwoFrame j)
      (fun _ _ => 1) h Z) :
    value (faces circleTriangulation) (fun _ _ => (1 : Matrix (Fin 3) (Fin 3) ℝ)) Z =
      |b.det| / |a.det| :=
  hZ.value_circle (fun j => Submodule.subset_span (Gauge.suTwoFrame_mem_lieAlgebra j))
    Gauge.linearIndependent_suTwoFrame hab.1 hab.2 ha hb

/-- **On the triangle the torsion of the circle does not depend on the frames.**  On the circle
triangulated by the boundary of a triangle, every system of frames of the trivial
`SU(2)`-connection that is orthonormal for `-Re tr (X Y)`, with every family of harmonic
cocycles of the classes of these bases, gives the torsion `|det b| / |det a|` of the cochain
complex. -/
theorem value_eq_of_isFrameSystem_circleConnection
    {h : ∀ q, Module.Basis (Fin (circleBetti 3 q)) ℝ (circleConnection.twistedCohomology q)}
    {a b : Matrix (Fin 3) (Fin 3) ℝ}
    (hab : IsCircleBases h a b) (ha : a.det ≠ 0) (hb : b.det ≠ 0)
    {e : Finset (Fin circleTriangulation.numVertices) → Fin 3 → Manifold.FlatTorus 1 →
      Matrix (Fin 2) (Fin 2) ℂ}
    {g : Finset (Fin circleTriangulation.numVertices) →
      Finset (Fin circleTriangulation.numVertices) → Matrix (Fin 3) (Fin 3) ℝ}
    (hFS : IsFrameSystem circleConnection (traceForm 2) circleTriangulation e g)
    {Z : ∀ q, Matrix (Face (faces circleTriangulation) q × Fin 3) (Fin (circleBetti 3 q)) ℝ}
    (hZ : IsHarmonicBasis circleConnection circleTriangulation e g h Z) :
    value (faces circleTriangulation) g Z = |b.det| / |a.det| :=
  hZ.value_circle_of_isFrameSystem
    (fun j => Submodule.subset_span (Gauge.suTwoFrame_mem_lieAlgebra j))
    Gauge.linearIndependent_suTwoFrame Gauge.isFrameSystem_circle_specialUnitaryGroup hab.1
    hab.2 ha hb hFS

/-- **Independence of the triangulation.**  For the trivial `SU(2)`-connection on the circle, in
the bases of the cohomology with the coordinates `a` and `b`, the number `|det b| / |det a|` is
the only torsion for `-Re tr (X Y)`: every triangulation of the circle, whatever the number and
the numbering of its vertices, with every system of orthonormal frames and every family of
harmonic cocycles of these classes gives this number. -/
theorem isReidemeisterTorsion_circleConnection_iff
    {h : ∀ q, Module.Basis (Fin (circleBetti 3 q)) ℝ (circleConnection.twistedCohomology q)}
    {a b : Matrix (Fin 3) (Fin 3) ℝ}
    (hab : IsCircleBases h a b) (ha : a.det ≠ 0) (hb : b.det ≠ 0) (t : ℝ) :
    IsReidemeisterTorsion circleConnection (traceForm 2) h t ↔ t = |b.det| / |a.det| :=
  Gauge.isReidemeisterTorsion_circle_specialUnitaryGroup_iff ConnectionSanity.isFlat_trivial
    hab.1 hab.2 ha hb t

/-- **The shape of a triangulated circle.**  A triangulation of the circle has at least two
vertices and no face with more than two of them. -/
theorem two_le_numVertices_of_triangulation_circle (T : TriangulationB (Manifold.FlatTorus 1)) :
    2 ≤ T.numVertices ∧ ∀ s ∈ faces T, s.card ≤ 2 :=
  ⟨(Gauge.exists_cyclic_order T).1, (Gauge.exists_cyclic_order T).2.1⟩

end Circle

/-! ### A flat connection with holonomy on the circle -/

section Holonomy

/-- The `SU(2)`-connection `diag (i θ / 2, -i θ / 2) dt` on the circle `ℝ / ℤ`: its value on the
tangent vector `v` is `v` times the matrix `diag (i θ / 2, -i θ / 2)` of the Lie algebra. -/
theorem circleRotationConnection_apply (θ : ℝ) (q : Manifold.FlatTorus 1)
    (v : EuclideanSpace ℝ (Fin 1)) :
    circleRotationConnection θ q ![v] = v 0 • (θ / 2) • !![Complex.I, 0; 0, -Complex.I] :=
  Gauge.circleRotationConnection_apply θ q v

/-- The connection `diag (i θ / 2, -i θ / 2) dt` is flat, as is every connection on the
circle. -/
theorem isFlat_circleRotationConnection (θ : ℝ) : (circleRotationConnection θ).IsFlat :=
  Gauge.isFlat_circle _

/-- **The parallel frame.**  Over the circle cut open at the angle `c`, the frame
`rotatingFrame θ c` of the adjoint bundle has, at the point of angle `t` in `[c, c + 1)`, the
values `suTwoFrame 0`, `cos (θ t) suTwoFrame 1 - sin (θ t) suTwoFrame 2` and
`sin (θ t) suTwoFrame 1 + cos (θ t) suTwoFrame 2`: the frame `suTwoFrame` turned by the angle
`-θ t` about its first vector, the direction of the connection. -/
theorem rotatingFrame_angle (θ : ℝ) {c t : ℝ} (h1 : c ≤ t) (h2 : t < c + 1) :
    rotatingFrame θ c 0 (Manifold.FlatTorus.angle t) = suTwoFrame 0 ∧
    rotatingFrame θ c 1 (Manifold.FlatTorus.angle t) =
      Real.cos (θ * t) • suTwoFrame 1 + (-Real.sin (θ * t)) • suTwoFrame 2 ∧
    rotatingFrame θ c 2 (Manifold.FlatTorus.angle t) =
      Real.sin (θ * t) • suTwoFrame 1 + Real.cos (θ * t) • suTwoFrame 2 :=
  ⟨(Gauge.rotatingFrame_angle θ h1 h2 0).trans (turnedFrame_zero θ t),
    (Gauge.rotatingFrame_angle θ h1 h2 1).trans (turnedFrame_one θ t),
    (Gauge.rotatingFrame_angle θ h1 h2 2).trans (turnedFrame_two θ t)⟩

/-- The frame is parallel: off the point at which the circle is cut, the sections
`rotatingFrame θ c j` are differentiable and `ds = s A - A s`, that is `d_A s = 0`, for the
connection `A = diag (i θ / 2, -i θ / 2) dt`. -/
theorem mfderiv_rotatingFrame (θ c : ℝ) (j : Fin 3) {q : Manifold.FlatTorus 1}
    (hq : q ≠ Manifold.FlatTorus.angle c) (v : EuclideanSpace ℝ (Fin 1)) :
    MDifferentiableAt (𝓡 1) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) (rotatingFrame θ c j) q ∧
      mfderiv (𝓡 1) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) (rotatingFrame θ c j) q v =
        rotatingFrame θ c j q * circleRotationConnection θ q ![v] -
          circleRotationConnection θ q ![v] * rotatingFrame θ c j q := by
  obtain ⟨h1, h2⟩ := Gauge.mdifferentiableAt_rotatingFrame θ c j hq
  refine ⟨h1, (h2 v).trans ?_⟩
  rw [Gauge.circleRotationConnection_apply]
  simp only [smul_sub, Matrix.mul_smul, Matrix.smul_mul]
  rfl

/-- **A system of frames with holonomy.**  On the circle triangulated by the boundary of a
triangle, the connection `diag (i θ / 2, -i θ / 2) dt` has a system of frames that is
orthonormal for `-Re tr (X Y)`: the parallel frames `rotatingFrame θ (circleCut s)` over the
open stars, where the circle is cut open at the angle `-1 / 2` for the vertex `0` and at the
angle `0` for the other faces.  The transition matrices are the identity, except from the vertex
`0` to the edge `{0, 2}`, across which the angle jumps by a full turn: there it is the rotation
of angle `θ` about the first axis, the holonomy of the connection in the adjoint
representation. -/
theorem isFrameSystem_circleRotationConnection (θ : ℝ) :
    IsFrameSystem (circleRotationConnection θ) (traceForm 2) circleTriangulation
      (fun s j => (openStarB circleTriangulation s).indicator (rotatingFrame θ (circleCut s) j))
      (fun s s' => if s = {0} ∧ s' = {0, 2} then
        !![1, 0, 0; 0, Real.cos θ, -Real.sin θ; 0, Real.sin θ, Real.cos θ] else 1) :=
  Gauge.isFrameSystem_circleRotationConnection θ

/-- **The connection has holonomy.**  When `cos θ ≠ 1`, no system of frames of the connection
`diag (i θ / 2, -i θ / 2) dt` on the triangulated circle has identity transition matrices, as
the constant frames of the trivial connection have: the connection is not trivial in any
frames. -/
theorem not_isFrameSystem_circleRotationConnection_one {θ : ℝ} (hθ : Real.cos θ ≠ 1)
    (e : Finset (Fin circleTriangulation.numVertices) → Fin 3 → Manifold.FlatTorus 1 →
      Matrix (Fin 2) (Fin 2) ℂ) :
    ¬ IsFrameSystem (circleRotationConnection θ) (traceForm 2) circleTriangulation e
      (fun _ _ => 1) :=
  Gauge.not_isFrameSystem_circleRotationConnection_one hθ e

/-- **The connection with holonomy is not the trivial one.**  When `cos θ ≠ 1`, the connection
`diag (i θ / 2, -i θ / 2) dt` on the circle is not gauge equivalent to the trivial connection,
either way round: a gauge transformation conjugates parallel frames, and so it would give this
connection the identity transition matrices of the constant frames. -/
theorem not_gaugeEquivalent_circleRotationConnection {θ : ℝ} (hθ : Real.cos θ ≠ 1) :
    ¬ GaugeEquivalent (Connection.trivial (𝓡 1) (Manifold.FlatTorus 1)
        (Matrix.specialUnitaryGroup (Fin 2) ℂ)) (circleRotationConnection θ) ∧
      ¬ GaugeEquivalent (circleRotationConnection θ) (Connection.trivial (𝓡 1)
        (Manifold.FlatTorus 1) (Matrix.specialUnitaryGroup (Fin 2) ℂ)) :=
  ⟨Gauge.not_gaugeEquivalent_trivial_circleRotationConnection hθ,
    Gauge.not_gaugeEquivalent_circleRotationConnection_trivial hθ⟩

/-- The bases `h` of the cohomology of the connection `diag (i θ / 2, -i θ / 2) dt` on the
circle consist of the class of the constant function `a • suTwoFrame 0` in degree zero and of
the class of the form `b • suTwoFrame 0 dt` in degree one: the vector `suTwoFrame 0` spans the
axis of the holonomy, the direction of the connection. -/
def IsRotationBases (θ : ℝ)
    (h : ∀ q, Module.Basis (Fin (circleBetti 1 q)) ℝ
      ((circleRotationConnection θ).twistedCohomology q)) (a b : ℝ) : Prop :=
  (∃ η : LinearMap.ker ((circleRotationConnection θ).covariantExtDerivLinear 0),
    (Submodule.Quotient.mk η : (circleRotationConnection θ).twistedCohomology 0) =
        h 0 (0 : Fin 1) ∧
      ∀ x, η.1.1 x 0 = a • suTwoFrame 0) ∧
  ∃ η : LinearMap.ker ((circleRotationConnection θ).covariantExtDerivLinear 1),
    (Submodule.Quotient.mk η : (circleRotationConnection θ).twistedCohomology 1) =
        h 1 (0 : Fin 1) ∧
      η.1.1 = circleForm (b • suTwoFrame 0)

/-- **The torsion of a flat connection with holonomy.**  For the connection
`diag (i θ / 2, -i θ / 2) dt` on the circle, with `cos θ ≠ 1`, in the bases of the cohomology
given by the class of the constant function `a • suTwoFrame 0` and by the class of the form
`b • suTwoFrame 0 dt`, the number `(2 - 2 cos θ) |b| / |a|` is a torsion for the inner product
`-Re tr (X Y)`.  The adjoint bundle is the sum of the trivial line of the axis of the holonomy,
whose torsion in these bases is `|b| / |a|`, and of the plane bundle that the holonomy turns by
the angle `θ`, which has no cohomology and the torsion `2 - 2 cos θ = |e ^ (i θ) - 1| ^ 2`.  It
is computed on the triangle, in the system of frames above. -/
theorem isReidemeisterTorsion_circleRotationConnection {θ : ℝ} (hθ : Real.cos θ ≠ 1) {a b : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0)
    {h : ∀ q, Module.Basis (Fin (circleBetti 1 q)) ℝ
      ((circleRotationConnection θ).twistedCohomology q)}
    (hab : IsRotationBases θ h a b) :
    IsReidemeisterTorsion (circleRotationConnection θ) (traceForm 2) h
      ((2 - 2 * Real.cos θ) * |b| / |a|) :=
  Gauge.isReidemeisterTorsion_circleRotationConnection hθ ha hb hab.1 hab.2

/-- **The cohomology of the connection with holonomy.**  When `cos θ ≠ 1` the closed functions
are the constant multiples of `suTwoFrame 0`, the axis of the holonomy: a parallel section of
the adjoint bundle over the whole circle is fixed by the holonomy. -/
theorem exists_eq_smul_of_mem_ker_circleRotationConnection {θ : ℝ} (hθ : Real.cos θ ≠ 1)
    (η : LinearMap.ker ((circleRotationConnection θ).covariantExtDerivLinear 0)) :
    ∃ c : ℝ, ∀ x, η.1.1 x 0 = c • suTwoFrame 0 :=
  Gauge.exists_eq_smul_of_mem_ker_circleRotationConnection hθ η

/-- When `cos θ ≠ 1`, every smooth form of degree one with values in the Lie algebra is the sum
of a form `b • suTwoFrame 0 dt` and of a covariant derivative, and the form
`b • suTwoFrame 0 dt` is a covariant derivative only for `b = 0`: the cohomology of degree one
has rank one. -/
theorem exists_covariantExtDeriv_eq_sub_circleForm {θ : ℝ} (hθ : Real.cos θ ≠ 1)
    {η : (x : Manifold.FlatTorus 1) →
      TangentSpace (𝓡 1) x [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ}
    (hη : η ∈ lieAlgebraForms (𝓡 1) (Manifold.FlatTorus 1)
      (Matrix.specialUnitaryGroup (Fin 2) ℂ) 1) :
    (∃ b : ℝ, ∃ ζ ∈ lieAlgebraForms (𝓡 1) (Manifold.FlatTorus 1)
        (Matrix.specialUnitaryGroup (Fin 2) ℂ) 0,
      (circleRotationConnection θ).covariantExtDeriv ζ = η - circleForm (b • suTwoFrame 0)) ∧
    ∀ b : ℝ, ∀ ζ ∈ lieAlgebraForms (𝓡 1) (Manifold.FlatTorus 1)
        (Matrix.specialUnitaryGroup (Fin 2) ℂ) 0,
      (circleRotationConnection θ).covariantExtDeriv ζ = circleForm (b • suTwoFrame 0) → b = 0 :=
  ⟨Gauge.exists_covariantExtDeriv_eq_sub_circleForm hθ hη,
    fun _ _ hζ h => Gauge.eq_zero_of_covariantExtDeriv_eq_circleForm θ hζ h⟩

/-- **The torsion of a flat connection with holonomy, with its bases.**  When `cos θ ≠ 1`, the
cohomology of the connection `diag (i θ / 2, -i θ / 2) dt` on the circle has rank one in the
degrees zero and one, against rank three for the trivial connection: for `a ≠ 0` and `b ≠ 0`
the class of the constant function `a • suTwoFrame 0` and the class of the form
`b • suTwoFrame 0 dt` are bases, and in these bases `(2 - 2 cos θ) |b| / |a|` is a torsion for
the inner product `-Re tr (X Y)`. -/
theorem exists_basis_isReidemeisterTorsion_circleRotationConnection {θ : ℝ}
    (hθ : Real.cos θ ≠ 1) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ h : ∀ q, Module.Basis (Fin (circleBetti 1 q)) ℝ
        ((circleRotationConnection θ).twistedCohomology q),
      IsRotationBases θ h a b ∧
        IsReidemeisterTorsion (circleRotationConnection θ) (traceForm 2) h
          ((2 - 2 * Real.cos θ) * |b| / |a|) := by
  have H := Gauge.exists_basis_isReidemeisterTorsion_circleRotationConnection hθ ha hb
  cases H with | intro h hh =>
  exact ⟨h, ⟨hh.1, hh.2.1⟩, hh.2.2⟩

/-- **The half turn.**  For the connection `diag (i π / 2, -i π / 2) dt`, whose holonomy is the
half turn about the axis `suTwoFrame 0`, the torsion in the bases of the classes of
`suTwoFrame 0` and of `suTwoFrame 0 dt` is `4`; for the trivial connection the torsion in the
bases of the classes of the frame `suTwoFrame` and of the forms `suTwoFrame j dt` is `1`. -/
theorem exists_basis_isReidemeisterTorsion_circleRotationConnection_pi :
    ∃ h : ∀ q, Module.Basis (Fin (circleBetti 1 q)) ℝ
        ((circleRotationConnection Real.pi).twistedCohomology q),
      IsRotationBases Real.pi h 1 1 ∧
        IsReidemeisterTorsion (circleRotationConnection Real.pi) (traceForm 2) h 4 := by
  have hθ : Real.cos Real.pi ≠ 1 := by
    rw [Real.cos_pi]
    norm_num
  have H := exists_basis_isReidemeisterTorsion_circleRotationConnection hθ
    (one_ne_zero : (1 : ℝ) ≠ 0) (one_ne_zero : (1 : ℝ) ≠ 0)
  cases H with | intro h hh =>
  refine ⟨h, hh.1, ?_⟩
  have e : (2 - 2 * Real.cos Real.pi) * |(1 : ℝ)| / |(1 : ℝ)| = 4 := by
    rw [Real.cos_pi, abs_one]
    norm_num
  rw [← e]
  exact hh.2

end Holonomy

/-! ### Connections without a torsion -/

section NoTorsion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ}

/-- **A parallel section is an obstruction to a torsion number.**  If the adjoint bundle of a
connection has a non-zero parallel section over the whole manifold, every torsion of the
connection is read in bases of the cohomology that are not empty in degree zero: the cochain
complex has a non-zero cocycle of degree zero, and the torsion is not a number.  So it is for
the trivial connection on the point and on the circle, whose torsions are read above in bases
of three elements. -/
theorem basis_ne_zero_of_mem_parallelSections
    {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)} {A : Connection I M G}
    {B : LinearMap.BilinForm ℝ (Matrix (Fin n) (Fin n) ℂ)}
    {s : M → Matrix (Fin n) (Fin n) ℂ} (hs : s ∈ parallelSections A Set.univ) (hs0 : s ≠ 0)
    {k : ℕ → ℕ} {h : ∀ q, Module.Basis (Fin (k q)) ℝ (A.twistedCohomology q)} {t : ℝ}
    (ht : IsReidemeisterTorsion A B h t) : k 0 ≠ 0 :=
  ht.ne_zero_of_mem_parallelSections hs hs0

/-- On the unit sphere of `ℝ⁴` the `SU(2)`-connection `J dx₁ + K dx₂`, which is not flat, has no
torsion, for any form and in any bases of its cohomology; here `J` is the diagonal matrix of
entries `i`, `-i` and `K` is the rotation matrix. -/
theorem exists_connection_sphere_not_isFlat_not_isReidemeisterTorsion :
    ∃ A : Connection (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (Matrix.specialUnitaryGroup (Fin 2) ℂ),
      (∀ x v, A x ![v] =
        mvfderiv (𝓡 3) (Subtype.val :
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) x v 1 •
            (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) +
        mvfderiv (𝓡 3) (Subtype.val :
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) x v 2 •
            (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ)) ∧
      ∀ (B : LinearMap.BilinForm ℝ (Matrix (Fin 2) (Fin 2) ℂ)) (k : ℕ → ℕ)
        (b : ∀ q, Module.Basis (Fin (k q)) ℝ (A.twistedCohomology q)) (t : ℝ),
        ¬ IsReidemeisterTorsion A B b t :=
  Gauge.exists_connection_sphere_not_isFlat_not_isReidemeisterTorsion

end NoTorsion

/-! ### Gauge invariance -/

section GaugeInvariance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ}

/-- **Gauge invariance.**  If a gauge transformation `g` carries the connection `A` to the flat
connection `A'` and `t` is the torsion of `A` for the invariant inner product `B`, in the bases
`b` of its cohomology, then `t` is the torsion of `A'` for `B` in the images of these bases
under the isomorphism `H^q(M, d_A) ≃ H^q(M, d_{A'})` induced by `η ↦ g⁻¹ η g`; for every group
of matrices.  The conjugate frames are orthonormal as `B` is invariant. -/
theorem isReidemeisterTorsion_of_carries {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)}
    {A A' : Connection I M G} {B : LinearMap.BilinForm ℝ (Matrix (Fin n) (Fin n) ℂ)} {k : ℕ → ℕ}
    {b : ∀ q, Module.Basis (Fin (k q)) ℝ (A.twistedCohomology q)} {t : ℝ}
    (hG : ∀ a ∈ G, IsUnit a ∧ Ring.inverse a ∈ G)
    {g : GaugeTransformation I M G} (hg : g.Carries A A') (hflat : A'.IsFlat)
    (ht : IsReidemeisterTorsion A B b t) :
    IsReidemeisterTorsion A' B (fun q => (b q).map (g.twistedCohomologyEquiv hG hg q)) t :=
  ht.of_carries hG hg hflat

/-- **Gauge invariance, when the cohomology vanishes.**  Gauge equivalent `SU(n)`-connections
have the same torsion in empty bases, for the same form. -/
theorem isReidemeisterTorsion_iff_of_gaugeEquivalent
    {A A' : Connection I M (Matrix.specialUnitaryGroup (Fin n) ℂ)} (h : GaugeEquivalent A A')
    (B : LinearMap.BilinForm ℝ (Matrix (Fin n) (Fin n) ℂ))
    (b : ∀ q, Module.Basis (Fin 0) ℝ (A.twistedCohomology q))
    (b' : ∀ q, Module.Basis (Fin 0) ℝ (A'.twistedCohomology q)) (t : ℝ) :
    IsReidemeisterTorsion A B b t ↔ IsReidemeisterTorsion A' B b' t :=
  Gauge.isReidemeisterTorsion_iff_of_gaugeEquivalent h B b b' t

/-- The form `-Re tr (X Y)` is invariant under conjugation. -/
theorem traceForm_conj {a c : Matrix (Fin n) (Fin n) ℂ} (hca : c * a = 1)
    (X Y : Matrix (Fin n) (Fin n) ℂ) : traceForm n (a * X * c) (a * Y * c) = traceForm n X Y :=
  IsReidemeisterTorsion.traceForm_conj hca X Y

end GaugeInvariance

/-! ### The inner product of the Lie algebra -/

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ}

/-- **An inner product for the groups of unitary matrices.**  On the Lie algebra of a group of
unitary matrices, such as `SU(n)`, the form `-Re tr (X Y)`, which is invariant under
conjugation, is positive definite. -/
theorem traceForm_self_pos {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)}
    (hG : G ≤ Matrix.unitaryGroup (Fin n) ℂ) {X : Matrix (Fin n) (Fin n) ℂ}
    (hX : X ∈ Submodule.span ℝ (lieAlgebra G)) (h0 : X ≠ 0) : 0 < traceForm n X X :=
  Gauge.traceForm_self_pos hG hX h0

/-- **The inner product of a connection with a torsion.**  On the Lie algebra of the group of
a connection with a torsion, the form of the torsion is positive definite. -/
theorem bilin_self_pos_of_isReidemeisterTorsion {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)}
    {A : Connection I M G} {B : LinearMap.BilinForm ℝ (Matrix (Fin n) (Fin n) ℂ)} {k : ℕ → ℕ}
    {h : ∀ q, Module.Basis (Fin (k q)) ℝ (A.twistedCohomology q)} {t : ℝ}
    (ht : IsReidemeisterTorsion A B h t) {X : Matrix (Fin n) (Fin n) ℂ}
    (hX : X ∈ Submodule.span ℝ (lieAlgebra G)) (h0 : X ≠ 0) : 0 < B X X :=
  ht.bilin_self_pos hX h0

/-- **The torsion depends only on the inner product of the Lie algebra.**  If the forms `B` and
`B'` agree on the Lie algebra of the group, the torsions of a connection for `B` are its
torsions for `B'`: the values of the form outside the Lie algebra play no role. -/
theorem isReidemeisterTorsion_congr {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)}
    {B B' : LinearMap.BilinForm ℝ (Matrix (Fin n) (Fin n) ℂ)} {A : Connection I M G} {k : ℕ → ℕ}
    {h : ∀ q, Module.Basis (Fin (k q)) ℝ (A.twistedCohomology q)} {t : ℝ}
    (hBB' : ∀ X ∈ Submodule.span ℝ (lieAlgebra G), ∀ Y ∈ Submodule.span ℝ (lieAlgebra G),
      B X Y = B' X Y) : IsReidemeisterTorsion A B h t ↔ IsReidemeisterTorsion A B' h t :=
  Gauge.isReidemeisterTorsion_congr hBB'

/-- **The group of a connection with a torsion is closed and bounded.**  It is a closed set of
matrices whose entries have absolute value at most `1`. -/
theorem isClosed_of_isReidemeisterTorsion {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)}
    {A : Connection I M G} {B : LinearMap.BilinForm ℝ (Matrix (Fin n) (Fin n) ℂ)} {k : ℕ → ℕ}
    {h : ∀ q, Module.Basis (Fin (k q)) ℝ (A.twistedCohomology q)} {t : ℝ}
    (ht : IsReidemeisterTorsion A B h t) :
    IsClosed (G : Set (Matrix (Fin n) (Fin n) ℂ)) ∧ ∀ U ∈ G, ∀ i j, ‖U i j‖ ≤ 1 :=
  ⟨ht.isCompact.isClosed, fun _ hU i j => entry_norm_bound_of_unitary (ht.le_unitaryGroup hU) i j⟩

/-- **The group of a connection with a torsion is a group.**  It contains the inverse `star U`
of each of its elements `U`: a compact set of unitary matrices that is closed under products
and contains the identity matrix is a group, as the compact groups of the sources are. -/
theorem star_mem_of_isReidemeisterTorsion {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)}
    {A : Connection I M G} {B : LinearMap.BilinForm ℝ (Matrix (Fin n) (Fin n) ℂ)} {k : ℕ → ℕ}
    {h : ∀ q, Module.Basis (Fin (k q)) ℝ (A.twistedCohomology q)} {t : ℝ}
    (ht : IsReidemeisterTorsion A B h t) : ∀ U ∈ G, star U ∈ G ∧ star U * U = 1 :=
  fun _ hU => ⟨Gauge.conjTranspose_mem_of_isCompact ht.le_unitaryGroup ht.isCompact hU,
    Matrix.mem_unitaryGroup_iff'.1 (ht.le_unitaryGroup hU)⟩

/-- **No torsion without an inner product.**  A connection with a parallel section on which
the form `B` takes a negative value has no torsion for `B`, in any bases of its cohomology: it
has no orthonormal frames. -/
theorem not_isReidemeisterTorsion_of_bilin_neg {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)}
    {A : Connection I M G} {B : LinearMap.BilinForm ℝ (Matrix (Fin n) (Fin n) ℂ)}
    {f : M → Matrix (Fin n) (Fin n) ℂ}
    (hf : f ∈ parallelSections A Set.univ) {x : M} (hx : B (f x) (f x) < 0)
    {k : ℕ → ℕ} (h : ∀ q, Module.Basis (Fin (k q)) ℝ (A.twistedCohomology q)) (t : ℝ) :
    ¬ IsReidemeisterTorsion A B h t :=
  Gauge.not_isReidemeisterTorsion_of_bilin_neg hf hx h t

/-- **A group that is not compact.**  For the group `GL(n, ℂ)` of all invertible matrices,
`n ≥ 1`, no connection has a torsion, for any form and in any bases of its cohomology: it is
not a group of unitary matrices, and the form `-Re tr (X Y)` is not an inner product on its Lie
algebra, since `-Re tr (1 * 1) = -n` is negative. -/
theorem not_isReidemeisterTorsion_isUnit (hn : 1 ≤ n)
    (A : Connection I M (IsUnit.submonoid (Matrix (Fin n) (Fin n) ℂ)))
    (B : LinearMap.BilinForm ℝ (Matrix (Fin n) (Fin n) ℂ)) {k : ℕ → ℕ}
    (h : ∀ q, Module.Basis (Fin (k q)) ℝ (A.twistedCohomology q)) (t : ℝ) :
    (1 : Matrix (Fin n) (Fin n) ℂ) ∈ lieAlgebra (IsUnit.submonoid (Matrix (Fin n) (Fin n) ℂ)) ∧
      traceForm n (1 : Matrix (Fin n) (Fin n) ℂ) 1 < 0 ∧ ¬ IsReidemeisterTorsion A B h t :=
  ⟨Gauge.one_mem_lieAlgebra_isUnit n, Gauge.traceForm_one_neg hn,
    Gauge.not_isReidemeisterTorsion_isUnit hn A B h t⟩

/-- **The groups `SU(n)` are compact groups of unitary matrices.**  So are the groups of the
connections of the examples above. -/
theorem isCompact_specialUnitaryGroup (n : ℕ) :
    Matrix.specialUnitaryGroup (Fin n) ℂ ≤ Matrix.unitaryGroup (Fin n) ℂ ∧
      IsCompact (Matrix.specialUnitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ)) :=
  ⟨Gauge.specialUnitaryGroup_le_unitaryGroup n, Gauge.isCompact_specialUnitaryGroup n⟩

end InnerProduct

/-! ### The invariant inner product, a datum of the torsion -/

section Datum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ}
  {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)} {A : Connection I M G}
  {B : LinearMap.BilinForm ℝ (Matrix (Fin n) (Fin n) ℂ)} {k : ℕ → ℕ}
  {h : ∀ q, Module.Basis (Fin (k q)) ℝ (A.twistedCohomology q)} {t : ℝ}

/-- The form `traceForm n` of the examples: its value on the matrices `X` and `Y` is
`-Re tr (X Y)`. -/
theorem traceForm_apply (X Y : Matrix (Fin n) (Fin n) ℂ) :
    traceForm n X Y = -(X * Y).trace.re :=
  rfl

/-- **An invariant inner product.**  On the Lie algebra of every group of unitary matrices the
form `-Re tr (X Y)` is symmetric, positive definite and invariant under conjugation by the
group: it can be taken for the datum `B` of the torsion. -/
theorem isInvariantInnerProduct_traceForm (hG : G ≤ Matrix.unitaryGroup (Fin n) ℂ) :
    IsInvariantInnerProduct G (traceForm n) :=
  Gauge.isInvariantInnerProduct_traceForm hG

/-- Non-example: the zero form is not an inner product on the Lie algebra of `SU(2)`, and no
`SU(2)`-connection has a torsion for it. -/
theorem not_isInvariantInnerProduct_zero :
    ¬ IsInvariantInnerProduct (Matrix.specialUnitaryGroup (Fin 2) ℂ)
      (0 : LinearMap.BilinForm ℝ (Matrix (Fin 2) (Fin 2) ℂ)) :=
  Gauge.not_isInvariantInnerProduct_zero

/-- Non-example: an inner product that is not invariant.  On the Lie algebra of `SU(2)`, whose
elements have the rows `a i, b + c i` and `-b + c i, -a i`, the form
`-Re tr (X Y) + Im X₀₀ Im Y₀₀` is `3 a a' + 2 b b' + 2 c c'`: symmetric and positive definite.
It is not an invariant inner product: conjugation by a matrix of `SU(2)` carries the matrix with
`(a, b, c) = (1, 0, 0)`, of square length `3`, to the one with `(0, 1, 0)`, of square length
`2`. -/
theorem symm_pos_not_isInvariantInnerProduct :
    ∀ B : LinearMap.BilinForm ℝ (Matrix (Fin 2) (Fin 2) ℂ),
      B = traceForm 2 + LinearMap.BilinForm.linMulLin
        (Complex.imLm ∘ₗ Matrix.entryLinearMap ℝ ℂ (0 : Fin 2) (0 : Fin 2))
        (Complex.imLm ∘ₗ Matrix.entryLinearMap ℝ ℂ (0 : Fin 2) (0 : Fin 2)) →
      (∀ X ∈ Submodule.span ℝ (lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ)),
        ∀ Y ∈ Submodule.span ℝ (lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ)),
          B X Y = B Y X) ∧
      (∀ X ∈ Submodule.span ℝ (lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ)), X ≠ 0 →
        0 < B X X) ∧
      ¬ IsInvariantInnerProduct (Matrix.specialUnitaryGroup (Fin 2) ℂ) B := by
  rintro B rfl
  exact ⟨Gauge.stretchedForm_symm_pos.1, Gauge.stretchedForm_symm_pos.2,
    Gauge.not_isInvariantInnerProduct_stretchedForm⟩

/-- **The torsion needs an invariant inner product.**  An `SU(2)`-connection has no torsion, in
any bases of its cohomology, for the zero form or for the inner product
`-Re tr (X Y) + Im X₀₀ Im Y₀₀`, which is not invariant. -/
theorem not_isReidemeisterTorsion_of_not_isInvariantInnerProduct
    (A : Connection I M (Matrix.specialUnitaryGroup (Fin 2) ℂ)) {k : ℕ → ℕ}
    (h : ∀ q, Module.Basis (Fin (k q)) ℝ (A.twistedCohomology q)) (t : ℝ) :
    ¬ IsReidemeisterTorsion A (0 : LinearMap.BilinForm ℝ (Matrix (Fin 2) (Fin 2) ℂ)) h t ∧
      ¬ IsReidemeisterTorsion A (traceForm 2 + LinearMap.BilinForm.linMulLin
        (Complex.imLm ∘ₗ Matrix.entryLinearMap ℝ ℂ (0 : Fin 2) (0 : Fin 2))
        (Complex.imLm ∘ₗ Matrix.entryLinearMap ℝ ℂ (0 : Fin 2) (0 : Fin 2))) h t :=
  ⟨fun ht => not_isInvariantInnerProduct_zero ht.2.2.1,
    fun ht => (symm_pos_not_isInvariantInnerProduct _ rfl).2.2 ht.2.2.1⟩

/-- **Scaling the inner product is scaling the bases of the cohomology.**  For `c > 0` the
number `t` is a torsion for the form `c • B` in the bases `h` exactly when it is a torsion for
the form `B` in the bases `√c • h`: the frames orthonormal for `c • B` are the frames
orthonormal for `B` divided by `√c`, with the same transition matrices. -/
theorem isReidemeisterTorsion_smul_iff_unitsSMul {c : ℝ} (hc : 0 < c) :
    IsReidemeisterTorsion A (c • B) h t ↔
      IsReidemeisterTorsion A B (fun q => (h q).unitsSMul fun _ =>
        Units.mk0 (Real.sqrt c) (Real.sqrt_ne_zero'.2 hc)) t :=
  Gauge.isReidemeisterTorsion_smul_iff_unitsSMul hc

/-- **How the torsion depends on the inner product.**  A torsion `t` for the form `B` gives the
torsion for the form `c • B`, `c > 0`, in the same bases: `t` times the product of the
`(√c ^ k q) ^ ((-1) ^ (q + 1))`, that is `t * c ^ (-χ / 2)` with `χ = ∑ (-1) ^ q * k q`, where
`k q` is the dimension of `H^q(M, d_A)`.  The torsion does not change when `χ = 0`, as on the
closed 3-manifolds of the sources, by Poincaré duality. -/
theorem isReidemeisterTorsion_smul (ht : IsReidemeisterTorsion A B h t) {c : ℝ} (hc : 0 < c) :
    IsReidemeisterTorsion A (c • B) h
      (t * ∏ᶠ q, (Real.sqrt c ^ k q) ^ ((-1 : ℤ) ^ (q + 1))) :=
  ht.smul_form hc

/-- **When the cohomology vanishes the scale of the inner product does not matter**: in empty
bases the torsions for the form `c • B`, `c > 0`, are the torsions for the form `B`. -/
theorem isReidemeisterTorsion_smul_iff (h : ∀ q, Module.Basis (Fin 0) ℝ (A.twistedCohomology q))
    (t : ℝ) {c : ℝ} (hc : 0 < c) :
    IsReidemeisterTorsion A (c • B) h t ↔ IsReidemeisterTorsion A B h t :=
  Gauge.isReidemeisterTorsion_smul_iff h t hc

/-- **On the Lie algebra of `SU(2)` the invariant inner product is unique up to scale**: every
invariant inner product is a positive multiple of `-Re tr (X Y)` there. -/
theorem exists_pos_forall_eq_mul_traceForm
    {B : LinearMap.BilinForm ℝ (Matrix (Fin 2) (Fin 2) ℂ)}
    (hB : IsInvariantInnerProduct (Matrix.specialUnitaryGroup (Fin 2) ℂ) B) :
    ∃ c : ℝ, 0 < c ∧
      ∀ X ∈ Submodule.span ℝ (lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ)),
      ∀ Y ∈ Submodule.span ℝ (lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ)),
        B X Y = c * traceForm 2 X Y :=
  Gauge.exists_pos_forall_eq_mul_traceForm hB

/-- **For `SU(2)` and vanishing cohomology the torsion does not depend on the inner product.**
In empty bases of the cohomology, `t` is a torsion of the `SU(2)`-connection `A` for the form
`B` exactly when `B` is an invariant inner product and `t` is a torsion of `A` for the form
`-Re tr (X Y)`: the number is the same for every invariant inner product. -/
theorem isReidemeisterTorsion_specialUnitaryGroup_two_iff
    {A : Connection I M (Matrix.specialUnitaryGroup (Fin 2) ℂ)}
    {B : LinearMap.BilinForm ℝ (Matrix (Fin 2) (Fin 2) ℂ)}
    (h : ∀ q, Module.Basis (Fin 0) ℝ (A.twistedCohomology q)) (t : ℝ) :
    IsReidemeisterTorsion A B h t ↔
      IsInvariantInnerProduct (Matrix.specialUnitaryGroup (Fin 2) ℂ) B ∧
        IsReidemeisterTorsion A (traceForm 2) h t :=
  Gauge.isReidemeisterTorsion_specialUnitaryGroup_two_iff h t

/-- **The torsion of a point for an invariant inner product.**  Let `B` be an invariant inner
product of the Lie algebra of `SU(2)`, let `h` be bases of the cohomology of the trivial
`SU(2)`-connection on the point, and let the closed functions `η j` represent the basis `h 0` of
the cohomology of degree zero.  Then the connection has one torsion in the bases `h` for `B`:
`(det Γ) ^ (-1 / 2)` for the Gram matrix `Γ` of the values of the `η j` for the form `B`, the
inverse of the volume of the basis `h 0` measured by `B`.  Here the cohomology does not vanish,
and the torsion for `c • B` is `c ^ (-3 / 2)` times the torsion for `B`. -/
theorem isReidemeisterTorsion_pointConnection_bilin_iff
    {B : LinearMap.BilinForm ℝ (Matrix (Fin 2) (Fin 2) ℂ)}
    (hB : IsInvariantInnerProduct (Matrix.specialUnitaryGroup (Fin 2) ℂ) B) {k : ℕ → ℕ}
    (h : ∀ q, Module.Basis (Fin (k q)) ℝ (pointConnection.twistedCohomology q))
    (η : Fin (k 0) → LinearMap.ker (pointConnection.covariantExtDerivLinear 0))
    (hη : ∀ j, (Submodule.Quotient.mk (η j) : pointConnection.twistedCohomology 0) = h 0 j)
    (t : ℝ) :
    IsReidemeisterTorsion pointConnection B h t ↔
      t = (Matrix.of fun i j => B ((η i).1.1 0 0) ((η j).1.1 0 0)).det ^ (-(1 / 2) : ℝ) :=
  Gauge.isReidemeisterTorsion_pointConnection_bilin_iff hB h η hη t

/-- Non-example: a positive definite invariant form that is not symmetric.  Let `G` be the torus
of the diagonal unitary matrices of size two.  Its Lie algebra consists of the diagonal matrices
with entries `x₀ i`, `x₁ i`, and conjugation by `G` is the identity on it.  There the form
`x₀ y₀ + x₁ y₁ + x₀ y₁ - x₁ y₀` is positive definite, of square length `x₀ ^ 2 + x₁ ^ 2`, and
invariant, but it is not symmetric, so it is not an invariant inner product. -/
theorem pos_invariant_not_isInvariantInnerProduct :
    ∀ G : Submonoid (Matrix (Fin 2) (Fin 2) ℂ),
      (∀ U, U ∈ G ↔ U ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧ U 0 1 = 0 ∧ U 1 0 = 0) →
    ∀ B : LinearMap.BilinForm ℝ (Matrix (Fin 2) (Fin 2) ℂ),
      (∀ X Y, B X Y = (X 0 0).im * (Y 0 0).im + (X 1 1).im * (Y 1 1).im +
        (X 0 0).im * (Y 1 1).im - (X 1 1).im * (Y 0 0).im) →
      (∀ X ∈ Submodule.span ℝ (lieAlgebra G), X ≠ 0 → 0 < B X X) ∧
      (∀ a ∈ G, ∀ X ∈ Submodule.span ℝ (lieAlgebra G), ∀ Y ∈ Submodule.span ℝ (lieAlgebra G),
        B (a * X * star a) (a * Y * star a) = B X Y) ∧
      ¬ IsInvariantInnerProduct G B := by
  intro G hG B hB
  obtain rfl : G = diagonalTorus := SetLike.ext hG
  obtain rfl : B = skewForm := LinearMap.ext₂ hB
  refine ⟨fun X hX h0 => skewForm_self_pos hX h0, fun a ha X hX Y hY => skewForm_conj ha hX hY,
    fun hInv => ?_⟩
  obtain ⟨X, hX, Y, hY, hne⟩ := exists_skewForm_ne
  exact hne (hInv.1 X hX Y hY)

end Datum

/-! ### The torsion of a based acyclic complex -/

section Turaev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n r : ℕ}
  {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)} {A : Connection I M G}
  {B : LinearMap.BilinForm ℝ (Matrix (Fin n) (Fin n) ℂ)}
  {h : ∀ q, Module.Basis (Fin 0) ℝ (A.twistedCohomology q)}

/-- **The torsion of the based cochain complex.**  When the cohomology vanishes, a torsion `t`
is computed on a triangulation with a system of frames for which the cochain complex, as a chain
complex with the degrees reversed and based by the frames, is acyclic, and `t` is the inverse of
the absolute value of its torsion in the normalisation of Turaev (`Torsion.acyclicTorsion`), in
any order of the bases. -/
theorem exists_eq_inv_abs_acyclicTorsion_of_isReidemeisterTorsion {t : ℝ}
    (ht : IsReidemeisterTorsion A B h t) :
    ∃ (r : ℕ) (T : TriangulationB M)
      (e : Finset (Fin T.numVertices) → Fin r → M → Matrix (Fin n) (Fin n) ℂ)
      (g : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → Matrix (Fin r) (Fin r) ℝ)
      (hFS : IsFrameSystem A B T e g),
      (chainComplex (faces T) g hFS.coboundary_mul_coboundary).Acyclic ∧
        ∀ (K : ℕ → ℕ) (ε : ∀ q, Face (faces T) q × Fin r ≃ Fin (K q)),
          t = |Torsion.acyclicTorsion (chainComplex (faces T) g hFS.coboundary_mul_coboundary)
            (chainBasis (faces T) g hFS.coboundary_mul_coboundary ε)|⁻¹ :=
  ht.exists_eq_inv_abs_acyclicTorsion

/-- **The torsion of a based acyclic complex is a torsion of the connection.**  For a flat
connection of a compact group of unitary matrices whose cohomology vanishes and an invariant
inner product of the Lie algebra, if on some triangulation with a system of orthonormal frames
the cochain complex, as a chain complex with the degrees
reversed and based by the frames, is acyclic, then the inverse of the absolute value of its
torsion (`Torsion.acyclicTorsion`) is a torsion of the connection. -/
theorem isReidemeisterTorsion_inv_abs_acyclicTorsion (hG : G ≤ Matrix.unitaryGroup (Fin n) ℂ)
    (hc : IsCompact (G : Set (Matrix (Fin n) (Fin n) ℂ))) (hB : IsInvariantInnerProduct G B)
    (hflat : A.IsFlat)
    {T : TriangulationB M}
    {e : Finset (Fin T.numVertices) → Fin r → M → Matrix (Fin n) (Fin n) ℂ}
    {g : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → Matrix (Fin r) (Fin r) ℝ}
    (hFS : IsFrameSystem A B T e g)
    (hac : (chainComplex (faces T) g hFS.coboundary_mul_coboundary).Acyclic) {K : ℕ → ℕ}
    (ε : ∀ q, Face (faces T) q × Fin r ≃ Fin (K q)) :
    IsReidemeisterTorsion A B h
      |Torsion.acyclicTorsion (chainComplex (faces T) g hFS.coboundary_mul_coboundary)
        (chainBasis (faces T) g hFS.coboundary_mul_coboundary ε)|⁻¹ :=
  Gauge.isReidemeisterTorsion_inv_abs_acyclicTorsion hG hc hB hflat hFS hac ε

/-- **The torsion of the triangulation twisted by the holonomy.**  For a flat connection of a
compact group of unitary matrices whose cohomology vanishes and an invariant inner product of
the Lie algebra, if the transition matrices of a system of orthonormal frames on a
triangulation are those of a representation `ρ` of the fundamental group
and the twisted chain complex of the triangulation is acyclic, then `|τ|⁻¹` is a torsion of the
connection, for a torsion `τ` of the manifold twisted by `ρ`
(`TriangulationB.IsSimplicialTorsion`). -/
theorem exists_isSimplicialTorsion_isReidemeisterTorsion
    (hG : G ≤ Matrix.unitaryGroup (Fin n) ℂ)
    (hc : IsCompact (G : Set (Matrix (Fin n) (Fin n) ℂ))) (hB : IsInvariantInnerProduct G B)
    (hflat : A.IsFlat)
    {T : TriangulationB M}
    {e : Finset (Fin T.numVertices) → Fin r → M → Matrix (Fin n) (Fin n) ℂ} {x₀ : M}
    (ρ : FundamentalGroup M x₀ →* Matrix.GeneralLinearGroup (Fin r) ℝ)
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x)
    (hFS : IsFrameSystem A B T e (twistRepresentation T ρ γ))
    (hac : (T.twistedChainComplex ρ γ).Acyclic) :
    ∃ τ : ℝ, TriangulationB.IsSimplicialTorsion x₀ ρ τ ∧ IsReidemeisterTorsion A B h |τ|⁻¹ :=
  Gauge.exists_isSimplicialTorsion_isReidemeisterTorsion hG hc hB hflat ρ γ hFS hac

/-- When the cohomology vanishes, a torsion is computed on a triangulation with a system of
frames which has Euler characteristic zero when the adjoint bundle has positive rank. -/
theorem exists_sum_neg_one_pow_card_face_of_isReidemeisterTorsion {t : ℝ}
    (ht : IsReidemeisterTorsion A B h t) :
    ∃ (r : ℕ) (T : TriangulationB M)
      (e : Finset (Fin T.numVertices) → Fin r → M → Matrix (Fin n) (Fin n) ℂ)
      (g : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → Matrix (Fin r) (Fin r) ℝ),
      IsFrameSystem A B T e g ∧ t = value (k := 0) (faces T) g 0 ∧
        (r ≠ 0 → ∑ q ∈ Finset.range (T.numVertices + 1),
          (-1 : ℤ) ^ q * (Fintype.card (Face (faces T) q) : ℤ) = 0) :=
  ht.exists_sum_neg_one_pow_card_face

end Turaev

/-! ### Systems of frames -/

section Frames

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸} {r : ℕ}
  {A : Connection I M G} {B : LinearMap.BilinForm ℝ 𝔸} {T : TriangulationB M}
  {e e' : Finset (Fin T.numVertices) → Fin r → M → 𝔸}
  {g g' : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → Matrix (Fin r) (Fin r) ℝ}

/-- **A system of frames for the trivial connection.**  On every triangulation the trivial
`SU(2)`-connection has a system of frames: over the open star of a face `s` the constant
sections whose values are the frame `suTwoFrame` rotated by an orthogonal matrix `P s`, with the
transition matrices `(P s')ᵀ * P s`. -/
theorem isFrameSystem_trivial (T : TriangulationB M)
    (P : Finset (Fin T.numVertices) → Matrix (Fin 3) (Fin 3) ℝ) (hP : ∀ s, (P s)ᵀ * P s = 1) :
    IsFrameSystem (Connection.trivial I M (Matrix.specialUnitaryGroup (Fin 2) ℂ)) (traceForm 2) T
      (fun s j => (openStarB T s).indicator fun _ => ∑ i, P s i j • suTwoFrame i)
      (fun s s' => (P s')ᵀ * P s) :=
  Gauge.isFrameSystem_trivial T P hP

/-- The sections of a system of frames are parallel over the open stars and vanish outside. -/
theorem mem_parallelSections_of_isFrameSystem (hFS : IsFrameSystem A B T e g)
    {s : Finset (Fin T.numVertices)} (hs : s ∈ faces T) (i : Fin r) :
    e s i ∈ parallelSections A (openStarB T s) :=
  hFS.mem_parallelSections hs i

/-- **The rank of a system of frames.**  Two systems of frames on the same triangulation have
the same rank, when the triangulation has a face: the rank of the adjoint bundle. -/
theorem rank_eq_of_isFrameSystem {r' : ℕ} {e₁ : Finset (Fin T.numVertices) → Fin r' → M → 𝔸}
    {g₁ : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → Matrix (Fin r') (Fin r') ℝ}
    (hFS : IsFrameSystem A B T e g) (hFS' : IsFrameSystem A B T e₁ g₁)
    {s : Finset (Fin T.numVertices)} (hs : s ∈ faces T) : r = r' :=
  hFS.rank_eq hFS' hs

/-- **Two systems of frames differ by orthogonal matrices.**  The frames of two systems on the
same triangulation are related by orthogonal matrices `P s`, and the transition matrices by
`g' s s' = (P s')ᵀ * g s s' * P s`. -/
theorem exists_orthogonal_change_of_isFrameSystem (hFS : IsFrameSystem A B T e g)
    (hFS' : IsFrameSystem A B T e' g') :
    ∃ P : Finset (Fin T.numVertices) → Matrix (Fin r) (Fin r) ℝ,
      (∀ s ∈ faces T, ∀ j, e' s j = ∑ i, P s i j • e s i) ∧
      (∀ s ∈ faces T, (P s)ᵀ * P s = 1) ∧
      ∀ s ∈ faces T, ∀ s' ∈ faces T, s ⊆ s' → g' s s' = (P s')ᵀ * g s s' * P s :=
  hFS.exists_orthogonal_change hFS'

/-- **The torsion does not depend on the frames.**  Two systems of frames on the same
triangulation give Laplacians with the same determinants. -/
theorem det_laplacian_eq_of_isFrameSystem (hFS : IsFrameSystem A B T e g)
    (hFS' : IsFrameSystem A B T e' g') (q : ℕ) :
    (laplacian (faces T) g' q).det = (laplacian (faces T) g q).det :=
  hFS.det_laplacian_eq hFS' q

/-- The transition matrices of a system of frames are those of a local system: the restrictions
compose. -/
theorem mul_eq_of_isFrameSystem (hFS : IsFrameSystem A B T e g)
    {s s' s'' : Finset (Fin T.numVertices)} (hs : s ∈ faces T) (hs' : s' ∈ faces T)
    (hs'' : s'' ∈ faces T) (h : s ⊆ s') (h' : s' ⊆ s'') : g s' s'' * g s s' = g s s'' :=
  hFS.mul_eq hs hs' hs'' h h'

/-- With the transition matrices of a system of frames the coboundary squares to zero. -/
theorem coboundary_mul_coboundary_of_isFrameSystem (hFS : IsFrameSystem A B T e g) (q : ℕ) :
    coboundary (faces T) g (q + 2) (q + 1) * coboundary (faces T) g (q + 1) q = 0 :=
  hFS.coboundary_mul_coboundary q

/-- In a system of frames on a triangulation, a non-zero parallel section over the whole
manifold gives a non-zero cocycle of degree zero: the Laplacian of degree zero is not
invertible. -/
theorem det_laplacian_zero_eq_zero_of_isFrameSystem (hFS : IsFrameSystem A B T e g)
    {s : M → 𝔸} (hs : s ∈ parallelSections A Set.univ) (hs0 : s ≠ 0) :
    (laplacian (faces T) g 0).det = 0 :=
  hFS.det_laplacian_zero_eq_zero hs hs0

end Frames

/-! ### The comparison with the covariant derivative complex -/

section Comparison

/-- **Degree zero on a point.**  On the one-point manifold with its triangulation by one vertex,
a cochain corresponds to a function exactly when it is the vector of the coefficients of the
value of the function in the frame. -/
theorem isDeRhamCocycle_zero_pointTriangulation {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    {G : Submonoid 𝔸} {r : ℕ} (A : Connection 𝓘(ℝ, Fin 0 → ℝ) (Fin 0 → ℝ) G)
    (e : Finset (Fin 1) → Fin r → (Fin 0 → ℝ) → 𝔸)
    (η : Finset (Fin 1) → (x : Fin 0 → ℝ) → TangentSpace 𝓘(ℝ, Fin 0 → ℝ) x [⋀^Fin 0]→L[ℝ] 𝔸)
    (c : Finset (Fin 1) → Fin r → ℝ) :
    IsDeRhamCocycle A pointTriangulation e 0 0 η c ↔ η {0} 0 0 = ∑ j, c {0} j • e {0} j 0 := by
  refine isDeRhamCocycle_zero_iff.trans ⟨fun h => ?_, fun h s _ hs x _ => ?_⟩
  · refine h ({0} : Finset (Fin 1)) (mem_faces.2 ?_) rfl 0 ?_
    · exact Finset.singleton_nonempty (0 : Fin 1)
    · rw [openStar_pointTriangulation]
      exact Set.mem_univ _
  · have hs0 : s = ({0} : Finset (Fin 1)) := by
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hs
      exact congrArg _ (Subsingleton.elim (α := Fin 1) a 0)
    rw [hs0, Subsingleton.elim x 0]
    exact h

/-- **Degree one on the circle.**  On the circle `ℝ / ℤ`, triangulated by the boundary of a
triangle, take the trivial connection and the frames with the constant values `u j` over the open
stars.  A cochain `c` corresponds to the closed form `X dt` exactly when
`c {0, 1} + c {1, 2} - c {0, 2} = -X`, the cochains being read as elements of the Lie algebra in
the frame `u`.  The left side is the value of the cochain on the circle, run once through the
vertices `0`, `1`, `2`; the form `X dt` has the integral `X`: this is the isomorphism of
de Rham in degree one, up to the sign. -/
theorem isDeRhamCocycle_circleForm_iff {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    {G : Submonoid 𝔸} {r : ℕ} {u : Fin r → 𝔸}
    (hu : ∀ j, u j ∈ Submodule.span ℝ (lieAlgebra G)) {X : 𝔸}
    (hX : X ∈ Submodule.span ℝ (lieAlgebra G)) (c : Finset (Fin 3) → Fin r → ℝ) :
    IsDeRhamCocycle (Connection.trivial (𝓡 1) (Manifold.FlatTorus 1) G) circleTriangulation
        (fun s j => (openStarB circleTriangulation s).indicator fun _ => u j) 1 0
        (fun _ => circleForm X) c ↔
      ∑ j, (c {0, 1} j + c {1, 2} j - c {0, 2} j) • u j = -X :=
  Gauge.isDeRhamCocycle_circleForm_iff hu hX c

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸} {r : ℕ} {k : ℕ → ℕ}
  {A : Connection I M G} {T : TriangulationB M}
  {e : Finset (Fin T.numVertices) → Fin r → M → 𝔸}
  {g : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → Matrix (Fin r) (Fin r) ℝ}

/-- **Exact forms give the zero class.**  The zero cochain corresponds to the form `d_A ζ`, for
every function `ζ` with values in the Lie algebra: the comparison is defined on the cohomology
classes. -/
theorem isDeRhamCocycle_covariantExtDeriv (A : Connection I M G) (T : TriangulationB M)
    (e : Finset (Fin T.numVertices) → Fin r → M → 𝔸)
    {ζ : (x : M) → TangentSpace I x [⋀^Fin 0]→L[ℝ] 𝔸} (hζ : ζ ∈ lieAlgebraForms I M G 0) :
    IsDeRhamCocycle A T e 1 0 (fun _ => A.covariantExtDeriv ζ) 0 :=
  IsReidemeisterTorsion.isDeRhamCocycle_covariantExtDeriv A T e hζ

/-- The comparison is additive. -/
theorem isDeRhamCocycle_add {p q : ℕ}
    {η η' : Finset (Fin T.numVertices) → (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] 𝔸}
    {c c' : Finset (Fin T.numVertices) → Fin r → ℝ} (h : IsDeRhamCocycle A T e p q η c)
    (h' : IsDeRhamCocycle A T e p q η' c') : IsDeRhamCocycle A T e p q (η + η') (c + c') :=
  h.add h'

/-- The comparison is homogeneous. -/
theorem isDeRhamCocycle_smul {p q : ℕ}
    {η : Finset (Fin T.numVertices) → (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] 𝔸}
    {c : Finset (Fin T.numVertices) → Fin r → ℝ} (a : ℝ) (h : IsDeRhamCocycle A T e p q η c) :
    IsDeRhamCocycle A T e p q (a • η) (a • c) :=
  h.smul a

/-- **Harmonic cocycles are harmonic.**  The columns of the matrices of harmonic cocycles are
in the kernel of the Laplacian. -/
theorem laplacian_mul_of_isHarmonicBasis
    {h : ∀ q, Module.Basis (Fin (k q)) ℝ (A.twistedCohomology q)}
    {Z : ∀ q, Matrix (Face (faces T) q × Fin r) (Fin (k q)) ℝ}
    (hZ : IsHarmonicBasis A T e g h Z) (q : ℕ) : laplacian (faces T) g q * Z q = 0 :=
  hZ.laplacian_mul q

/-- **Harmonic cocycles in other bases.**  If `Z` are the harmonic cocycles of the bases `h`,
those of the bases `h'` are the products of `Z` with the matrices of `h'` in the bases `h`. -/
theorem isHarmonicBasis_mul_toMatrix
    {h : ∀ q, Module.Basis (Fin (k q)) ℝ (A.twistedCohomology q)}
    {Z : ∀ q, Matrix (Face (faces T) q × Fin r) (Fin (k q)) ℝ}
    (hZ : IsHarmonicBasis A T e g h Z)
    (h' : ∀ q, Module.Basis (Fin (k q)) ℝ (A.twistedCohomology q)) :
    IsHarmonicBasis A T e g h' (fun q => Z q * (h q).toMatrix (h' q)) :=
  hZ.mul_toMatrix h'

/-- **The harmonic cocycles of the circle.**  For the trivial `SU(2)`-connection on the circle
`ℝ / ℤ`, triangulated by the boundary of a triangle, with the constant frame `suTwoFrame` and the
transition matrices `1`, let the basis of degree zero be the classes of the constant functions
with the coordinates `a` and the basis of degree one the classes of the forms `X_j dt` with the
coordinates `b`.  The harmonic cocycles are the constant cochains `a` on the vertices and the
cochains `-b / 3` on the edges run through in the order `0`, `1`, `2`: the integral of `X dt`
spread evenly over the three edges. -/
theorem isHarmonicBasis_circleCochains_iff
    {h : ∀ q, Module.Basis (Fin (circleBetti 3 q)) ℝ (circleConnection.twistedCohomology q)}
    {a b : Matrix (Fin 3) (Fin 3) ℝ}
    (hab : IsCircleBases h a b)
    (Z : ∀ q, Matrix (Face (faces circleTriangulation) q × Fin 3) (Fin (circleBetti 3 q)) ℝ) :
    IsHarmonicBasis circleConnection circleTriangulation
        (fun s j => (openStarB circleTriangulation s).indicator fun _ => suTwoFrame j) 1 h Z ↔
      Z = circleCochains (faces circleTriangulation) a (-(3 : ℝ)⁻¹ • b) := by
  rw [← one_div (3 : ℝ)]
  exact ⟨fun hZ => hZ.eq_circleCochains
      (fun j => Submodule.subset_span (Gauge.suTwoFrame_mem_lieAlgebra j))
      Gauge.linearIndependent_suTwoFrame hab.1 hab.2,
    fun hZ => hZ ▸ IsReidemeisterTorsion.isHarmonicBasis_circleCochains
      (fun j => Submodule.subset_span (Gauge.suTwoFrame_mem_lieAlgebra j)) hab.1 hab.2⟩

end Comparison

/-! ### The simplicial cochain complex of a local system -/

section Complex

/-- The faces of the boundary of a triangle, a triangulated circle: three vertices and three
edges. -/
def circleFaces : Finset (Finset (Fin 3)) :=
  {{0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}}

/-- The transition matrices of the local system of rank one on the triangulated circle with
holonomy `c`: every restriction is the identity, except that from the vertex `0` to the edge
`{0, 2}`, which is multiplication by `c`. -/
def twist {R : Type*} [CommRing R] (c : R) :
    Finset (Fin 3) → Finset (Fin 3) → Matrix (Fin 1) (Fin 1) R :=
  fun s s' => if s = {0} ∧ s' = {0, 2} then Matrix.of (fun _ _ => c) else 1

/-- The triangulated circle has three vertices, three edges and no triangle. -/
theorem card_face_circleFaces :
    Fintype.card (Face circleFaces 0) = 3 ∧ Fintype.card (Face circleFaces 1) = 3 ∧
      Fintype.card (Face circleFaces 2) = 0 :=
  ⟨IsReidemeisterTorsion.card_face_circleFaces_zero,
    IsReidemeisterTorsion.card_face_circleFaces_one,
    IsReidemeisterTorsion.card_face_circleFaces_two⟩

/-- The coboundary of a cochain `c` at the edge `{0, 1}` is `c 1 - c 0` or its opposite: the
coefficients of the two end points are opposite, and each of them is `1` or `-1`.  Which end
point has the coefficient `1` is the orientation of the edge, on which neither the Laplacians nor
the torsion depend. -/
theorem coboundary_circleFaces_ends :
    coboundary circleFaces (twist (5 : ℤ)) 1 0 (⟨{0, 1}, by decide⟩, 0) (⟨{0}, by decide⟩, 0) +
        coboundary circleFaces (twist (5 : ℤ)) 1 0 (⟨{0, 1}, by decide⟩, 0) (⟨{1}, by decide⟩, 0) =
      0 ∧
    coboundary circleFaces (twist (5 : ℤ)) 1 0 (⟨{0, 1}, by decide⟩, 0) (⟨{1}, by decide⟩, 0) ^ 2 =
      1 :=
  IsReidemeisterTorsion.coboundary_circleFaces_ends

/-- The Laplacian in degree zero of the circle with holonomy `5` has determinant
`(5 - 1) ^ 2`. -/
theorem det_laplacian_circleFaces_zero :
    (laplacian circleFaces (twist (5 : ℤ)) 0).det = 16 :=
  IsReidemeisterTorsion.det_laplacian_circleFaces_zero

/-- The Laplacian in degree one of the circle with holonomy `5` has determinant
`(5 - 1) ^ 2`: both terms `dᵀ d` and `d dᵀ` are needed, the first vanishes in degree one. -/
theorem det_laplacian_circleFaces_one :
    (laplacian circleFaces (twist (5 : ℤ)) 1).det = 16 :=
  IsReidemeisterTorsion.det_laplacian_circleFaces_one

/-- The exponents of `det Δ_q` in the torsion are `0`, `1 / 2`, `-1`, `3 / 2` in the degrees
`0`, `1`, `2`, `3`: the values of `exponent` are twice these. -/
theorem exponent_values :
    exponent 0 = 0 ∧ exponent 1 = 1 ∧ exponent 2 = -2 ∧ exponent 3 = 3 :=
  IsReidemeisterTorsion.exponent_values

/-- The torsion of the circle with a local system of rank one and holonomy `5` is `4`: the
cohomology vanishes, there are no harmonic cocycles, and
`(det Δ_0) ^ 0 * (det Δ_1) ^ (1 / 2) = 16 ^ (1 / 2)`. -/
theorem value_circleFaces_five : value (k := 0) circleFaces (twist (5 : ℝ)) 0 = 4 :=
  IsReidemeisterTorsion.value_circleFaces_five

/-- **The torsion of a point with cohomology of rank one.**  The complex with one vertex and
coefficients of rank one has the cohomology `ℝ` in degree zero.  For the basis `a` of it the
torsion is `1 / |a|`: the torsion is an element of `det H^0`, and its coefficient in the
generator `a` is the inverse of the volume of `a`. -/
theorem value_point (a : ℝ) :
    value (k := fun q => if q = 0 then 1 else 0) ({{0}} : Finset (Finset (Fin 1)))
      (fun _ _ => (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ => Matrix.of fun _ _ => a) = |a|⁻¹ := by
  have hu : Unique (Face ({{0}} : Finset (Finset (Fin 1))) 0 × Fin 1) :=
    ⟨⟨(⟨{0}, by decide⟩, 0)⟩, by decide⟩
  have hv : Unique (Fin (if (0 : ℕ) = 0 then 1 else 0)) := ⟨⟨⟨0, by decide⟩⟩, by decide⟩
  rw [value_of_isEmpty_face Nat.one_pos, Matrix.det_unique, Matrix.mul_apply,
    Fintype.sum_unique]
  · simp only [Matrix.transpose_apply, Matrix.of_apply]
    rw [Real.rpow_neg (mul_self_nonneg a), ← Real.sqrt_eq_rpow, Real.sqrt_mul_self_eq_abs]
  · intro q hq
    refine ⟨fun s => ?_⟩
    have h1 := Finset.card_le_univ s.1
    have h2 := s.2.2
    rw [Fintype.card_fin] at h1
    omega
  · intro q hq
    rw [if_neg (Nat.pos_iff_ne_zero.1 hq)]
    infer_instance

variable {N r : ℕ}

/-- **The circle with holonomy `c`.**  The torsion of the triangulated circle with a local
system of rank one and holonomy `c` is `|c - 1|`. -/
theorem value_circleFaces (c : ℝ) : value (k := 0) circleFaces (twist c) 0 = |c - 1| :=
  IsReidemeisterTorsion.value_circleFaces c

/-- The faces of the boundary of a polygon with `m + 3` vertices, a triangulated circle: the
vertices `{i}` and the edges `{i, i + 1}`, the last vertex being joined to the vertex `0`. -/
def polygonFaces (m : ℕ) : Finset (Finset (Fin (m + 3))) :=
  Finset.univ.image (fun i => {i}) ∪ Finset.univ.image (fun i => {i, i + 1})

/-- The transition matrices of the local system of rank `r` on the boundary of the polygon with
holonomy `S`: every restriction is the identity, except that from the vertex `0` to the edge
that joins it to the last vertex, which is the matrix `S`. -/
def twistPolygon (m : ℕ) {R : Type*} [CommRing R] (S : Matrix (Fin r) (Fin r) R) :
    Finset (Fin (m + 3)) → Finset (Fin (m + 3)) → Matrix (Fin r) (Fin r) R :=
  fun s s' => if s = {0} ∧ s' = {0, Fin.last (m + 2)} then S else 1

/-- **Invariance under subdivision of the circle.**  The torsion of the circle with a local
system of rank `r` and holonomy `S` is `|det (1 - S)|` on the boundary of every polygon: it does
not depend on the number of the vertices. -/
theorem value_polygonFaces (m : ℕ) (S : Matrix (Fin r) (Fin r) ℝ) :
    value (k := 0) (polygonFaces m) (twistPolygon m S) 0 = |(1 - S).det| :=
  value_polygonFaces_matrix m S

/-- The circle with a local system of rank two whose holonomy is the rotation of angle `θ`: the
torsion is `2 - 2 cos θ`, on the boundary of every polygon. -/
theorem value_polygonFaces_rotation (m : ℕ) (θ : ℝ) :
    value (k := 0) (polygonFaces m)
        (twistPolygon m !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ]) 0 =
      2 - 2 * Real.cos θ :=
  IsReidemeisterTorsion.value_polygonFaces_rotation m θ

/-- On the circle the Laplacians are invertible exactly when `1` is not an eigenvalue of the
holonomy: the cohomology vanishes. -/
theorem det_laplacian_polygonFaces_ne_zero_iff (m : ℕ) (S : Matrix (Fin r) (Fin r) ℝ) :
    (∀ q, (laplacian (polygonFaces m) (twistPolygon m S) q).det ≠ 0) ↔ (1 - S).det ≠ 0 :=
  det_laplacian_polygonFaces_matrix_ne_zero_iff m S

/-- The faces of a complex of dimension two that collapses onto a circle: the boundary of the
triangle `{0, 1, 2}` together with the full triangle `{0, 1, 3}`, glued on along the edge
`{0, 1}`. -/
def kiteFaces : Finset (Finset (Fin 4)) :=
  {{0}, {1}, {2}, {3}, {0, 1}, {1, 2}, {0, 2}, {0, 3}, {1, 3}, {0, 1, 3}}

/-- The transition matrices of the local system of rank one on the complex `kiteFaces` with
holonomy `c` around the circle: every restriction is the identity, except that from the vertex
`0` to the edge `{0, 2}`, which is multiplication by `c`. -/
def twistKite {R : Type*} [CommRing R] (c : R) :
    Finset (Fin 4) → Finset (Fin 4) → Matrix (Fin 1) (Fin 1) R :=
  fun s s' => if s = {0} ∧ s' = {0, 2} then Matrix.of (fun _ _ => c) else 1

/-- **A complex of dimension two.**  The torsion of the complex `kiteFaces`, which collapses
onto the circle, with holonomy `5` is `4`, that of the circle: here the Laplacian of degree two
enters, with the exponent `-1`. -/
theorem value_kiteFaces_five : value (k := 0) kiteFaces (twistKite (5 : ℝ)) 0 = 4 :=
  IsReidemeisterTorsion.value_kiteFaces_five

/-- **Invariance under a change of frames.**  The torsion does not change when the frames are
changed by orthogonal matrices `P s`. -/
theorem value_frameChange (F : Finset (Finset (Fin N)))
    (g g' : Finset (Fin N) → Finset (Fin N) → Matrix (Fin r) (Fin r) ℝ)
    (P : Finset (Fin N) → Matrix (Fin r) (Fin r) ℝ) (hP : ∀ s ∈ F, (P s)ᵀ * P s = 1)
    (hg : ∀ s ∈ F, ∀ s' ∈ F, s ⊆ s' → g' s s' = (P s')ᵀ * g s s' * P s) :
    value (k := 0) F g' 0 = value (k := 0) F g 0 :=
  IsReidemeisterTorsion.value_frameChange F g g' P hP hg

/-- **The rule for a change of the basis of the cohomology.**  If the columns of `Z q` are
harmonic and independent, then multiplying them by invertible matrices `P q` multiplies the
torsion by the product of the `|det P_q| ^ ((-1) ^ (q + 1))`. -/
theorem value_mul {k : ℕ → ℕ} (F : Finset (Finset (Fin N)))
    (g : Finset (Fin N) → Finset (Fin N) → Matrix (Fin r) (Fin r) ℝ)
    (Z : ∀ q, Matrix (Face F q × Fin r) (Fin (k q)) ℝ)
    (P : ∀ q, Matrix (Fin (k q)) (Fin (k q)) ℝ) (hZ : ∀ q, laplacian F g q * Z q = 0)
    (hG : ∀ q, ((Z q)ᵀ * Z q).det ≠ 0) (hP : ∀ q, (P q).det ≠ 0) :
    value F g (fun q => Z q * P q) =
      value F g Z * ∏ q ∈ Finset.range N, |(P q).det| ^ ((-1 : ℤ) ^ (q + 1)) :=
  IsReidemeisterTorsion.value_mul F g Z P hZ hG hP

/-- **The circle with constant coefficients.**  On the triangulated circle with constant
coefficients of rank `r` the harmonic cochains are the constant cochains, with a matrix `a` of
coefficients, in degree zero, and in degree one the cochains with a matrix `c` of coefficients
at the edges `{0, 1}` and `{1, 2}` and `-c` at the edge `{0, 2}`.  In these bases the torsion is
`3 ^ r * |det c| / |det a|`. -/
theorem value_circleCochains (a c : Matrix (Fin r) (Fin r) ℝ) (ha : a.det ≠ 0)
    (hc : c.det ≠ 0) :
    (∀ (s : Face circleFaces 0) (i j : Fin r), circleCochains circleFaces a c 0 (s, i) j = a i j) ∧
      (∀ (s : Face circleFaces 1) (i j : Fin r), circleCochains circleFaces a c 1 (s, i) j =
        (if s.1 = {0, 2} then -1 else 1) * c i j) ∧
      value circleFaces (fun _ _ => (1 : Matrix (Fin r) (Fin r) ℝ))
        (circleCochains circleFaces a c) = 3 ^ r * |c.det| / |a.det| :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, IsReidemeisterTorsion.value_circleCochains rfl a c ha hc⟩

/-- The Laplacian plus the projector on the harmonic cochains is positive semi-definite, and so
is the Gram matrix: the real powers in the torsion are powers of non-negative numbers. -/
theorem posSemidef_laplacian_add {k : ℕ} (F : Finset (Finset (Fin N)))
    (g : Finset (Fin N) → Finset (Fin N) → Matrix (Fin r) (Fin r) ℝ) (q : ℕ)
    (Z : Matrix (Face F q × Fin r) (Fin k) ℝ) :
    (laplacian F g q + Z * Zᵀ).PosSemidef ∧ (Zᵀ * Z).PosSemidef :=
  ⟨IsReidemeisterTorsion.posSemidef_laplacian_add F g q Z, posSemidef_transpose_mul_self Z⟩

/-- The torsion of a complex is positive when the determinants in it do not vanish. -/
theorem value_pos_of_det_ne_zero {k : ℕ → ℕ} (F : Finset (Finset (Fin N)))
    (g : Finset (Fin N) → Finset (Fin N) → Matrix (Fin r) (Fin r) ℝ)
    (Z : ∀ q, Matrix (Face F q × Fin r) (Fin (k q)) ℝ)
    (h : ∀ q, (laplacian F g q + Z q * (Z q)ᵀ).det ≠ 0 ∧ ((Z q)ᵀ * Z q).det ≠ 0) :
    0 < value F g Z :=
  IsReidemeisterTorsion.value_pos_of_det_ne_zero F g Z h

/-- **The coboundary squares to zero.**  On a simplicial complex, with transition matrices that
compose, the coboundary of the coboundary is zero. -/
theorem coboundary_mul_coboundary {R : Type*} [CommRing R] (F : Finset (Finset (Fin N)))
    (g : Finset (Fin N) → Finset (Fin N) → Matrix (Fin r) (Fin r) R)
    (hF : ∀ s ∈ F, ∀ t : Finset (Fin N), t ⊆ s → t.Nonempty → t ∈ F)
    (hg : ∀ s ∈ F, ∀ s' ∈ F, ∀ s'' ∈ F, s ⊆ s' → s' ⊆ s'' → g s' s'' * g s s' = g s s'')
    (q : ℕ) : coboundary F g (q + 2) (q + 1) * coboundary F g (q + 1) q = 0 :=
  IsReidemeisterTorsion.coboundary_mul_coboundary F g hF hg q

/-- **The normalisation, against the torsion of a based acyclic complex.**  When the Laplacians
are invertible, the cochain complex, as a chain complex with the degrees reversed and with its
standard basis, is acyclic and the torsion is the inverse of the absolute value of its torsion
in the normalisation of Turaev. -/
theorem value_eq_inv_abs_acyclicTorsion (F : Finset (Finset (Fin N)))
    (g : Finset (Fin N) → Finset (Fin N) → Matrix (Fin r) (Fin r) ℝ)
    (hd : ∀ q, coboundary F g (q + 2) (q + 1) * coboundary F g (q + 1) q = 0)
    (hdet : ∀ q, (laplacian F g q).det ≠ 0) {K : ℕ → ℕ}
    (e : ∀ q, Face F q × Fin r ≃ Fin (K q)) :
    (chainComplex F g hd).Acyclic ∧ value (k := 0) F g 0 =
      |Torsion.acyclicTorsion (chainComplex F g hd) (chainBasis F g hd e)|⁻¹ :=
  ⟨(acyclic_chainComplex_iff F g hd).2 hdet,
    IsReidemeisterTorsion.value_eq_inv_abs_acyclicTorsion F g hd hdet e⟩

/-- The faces of the full tetrahedron, a triangulated ball of dimension three: four vertices,
six edges, four triangles and the tetrahedron itself. -/
def tetrahedronFaces : Finset (Finset (Fin 4)) :=
  {{0}, {1}, {2}, {3}, {0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}, {0, 1, 2}, {0, 1, 3},
    {0, 2, 3}, {1, 2, 3}, {0, 1, 2, 3}}

/-- On the full tetrahedron, with constant coefficients of rank one, the Laplacians of the
degrees one, two and three are four times the identity, on six edges, four triangles and one
tetrahedron: their determinants are `4 ^ 6`, `4 ^ 4` and `4`. -/
theorem det_laplacian_tetrahedronFaces :
    (laplacian tetrahedronFaces (fun _ _ => (1 : Matrix (Fin 1) (Fin 1) ℤ)) 1).det = 4 ^ 6 ∧
      (laplacian tetrahedronFaces (fun _ _ => (1 : Matrix (Fin 1) (Fin 1) ℤ)) 2).det = 4 ^ 4 ∧
      (laplacian tetrahedronFaces (fun _ _ => (1 : Matrix (Fin 1) (Fin 1) ℤ)) 3).det = 4 :=
  IsReidemeisterTorsion.det_laplacian_tetrahedronFaces

/-- **A complex of dimension three.**  The full tetrahedron collapses onto a point, and its
torsion, for the basis `a` of the cohomology of degree zero, is `1 / |a|`, the torsion of the
point: `(4 a²) ^ (-1 / 2) * (4 ^ 6) ^ (1 / 2) * (4 ^ 4) ^ (-1) * 4 ^ (3 / 2)`.  Here the
Laplacians of the degrees two and three enter, with the exponents `-1` and `3 / 2`. -/
theorem value_tetrahedronFaces (a : ℝ) :
    value (k := fun q => if q = 0 then 1 else 0) tetrahedronFaces
      (fun _ _ => (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ => Matrix.of fun _ _ => a) = |a|⁻¹ :=
  IsReidemeisterTorsion.value_tetrahedronFaces a

/-- **The torsion of a direct sum.**  Let the transition matrices `g` of a local system be block
diagonal, with the blocks `g₁` and `g₂`: the local system is a direct sum.  Take cocycles `Z₁`
with coefficients in the first summand, extended by zero on the second summand
(`sumCochains`).  Then the torsion is the product of the torsion of the first summand in the
cocycles `Z₁` and of the torsion of the second summand, taken without cohomology. -/
theorem value_sumCochains {r₁ r₂ : ℕ} (ε : Fin r₁ ⊕ Fin r₂ ≃ Fin r)
    (F : Finset (Finset (Fin N)))
    {g : Finset (Fin N) → Finset (Fin N) → Matrix (Fin r) (Fin r) ℝ}
    {g₁ : Finset (Fin N) → Finset (Fin N) → Matrix (Fin r₁) (Fin r₁) ℝ}
    {g₂ : Finset (Fin N) → Finset (Fin N) → Matrix (Fin r₂) (Fin r₂) ℝ}
    (hg : ∀ s s', (g s s').submatrix ε ε = Matrix.fromBlocks (g₁ s s') 0 0 (g₂ s s'))
    {k : ℕ → ℕ} (Z₁ : ∀ q, Matrix (Face F q × Fin r₁) (Fin (k q)) ℝ) :
    (∀ q s i j, sumCochains ε F Z₁ q (s, ε (Sum.inl i)) j = Z₁ q (s, i) j) ∧
      (∀ q s i j, sumCochains ε F Z₁ q (s, ε (Sum.inr i)) j = 0) ∧
      value F g (sumCochains ε F Z₁) = value F g₁ Z₁ * value (k := 0) F g₂ 0 :=
  ⟨sumCochains_apply_inl ε F Z₁, sumCochains_apply_inr ε F Z₁,
    IsReidemeisterTorsion.value_sumCochains ε F hg Z₁⟩

/-- **A circle with cohomology and holonomy.**  On the triangulated circle take the local system
of rank three whose holonomy is the rotation of angle `θ` about the first axis.  Its harmonic
cochains lie along the axis: the constant cochain with the coefficient `a` in degree zero and,
in degree one, the cochain with the coefficient `-b / 3` on the edges `{0, 1}` and `{1, 2}` and
`b / 3` on the edge `{0, 2}`.  In these cocycles the torsion is `(2 - 2 cos θ) |b| / |a|`: the
torsion `|b| / |a|` of the constant coefficients along the axis times the torsion
`2 - 2 cos θ` of the plane turned by the holonomy. -/
theorem value_circleFaces_axisRotation (θ : ℝ) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (∀ (p : Face circleFaces 0) (j : Fin 1), circleRotationCochains circleFaces a b 0 (p, 0) j = a ∧
      circleRotationCochains circleFaces a b 0 (p, 1) j = 0 ∧
      circleRotationCochains circleFaces a b 0 (p, 2) j = 0) ∧
    (∀ (p : Face circleFaces 1) (j : Fin 1),
      circleRotationCochains circleFaces a b 1 (p, 0) j =
        (if p.1 = {0, 2} then -1 else 1) * (-(1 / 3) * b) ∧
      circleRotationCochains circleFaces a b 1 (p, 1) j = 0 ∧
      circleRotationCochains circleFaces a b 1 (p, 2) j = 0) ∧
    value circleFaces (fun s s' => if s = {0} ∧ s' = {0, 2} then
        !![1, 0, 0; 0, Real.cos θ, -Real.sin θ; 0, Real.sin θ, Real.cos θ] else 1)
      (circleRotationCochains circleFaces a b) = (2 - 2 * Real.cos θ) * |b| / |a| :=
  ⟨circleRotationCochains_zero_apply circleFaces a b,
    circleRotationCochains_one_apply circleFaces a b,
    value_circleRotationCochains IsReidemeisterTorsion.polygonFaces_zero.symm θ ha hb⟩

end Complex

/-! ### The sphere of dimension three -/

section Sphere

variable {r : ℕ}

/-- The faces of the boundary of the simplex of dimension four, a triangulated sphere of
dimension three: the non-empty proper sets of the five vertices. -/
def sphereFaces : Finset (Finset (Fin 5)) :=
  Finset.univ.filter fun s => s.Nonempty ∧ s ≠ Finset.univ

/-- **A triangulated sphere of dimension three.**  The unit sphere of `ℝ⁴` is triangulated by
the boundary of the simplex of dimension four (`Manifold.sphereTriangulation 3`).  The faces of
this triangulation are the complex `sphereFaces`: `5` vertices, `10` edges, `10` triangles and
`5` tetrahedra, and no face of dimension four. -/
theorem faces_sphereTriangulation :
    faces (Manifold.sphereTriangulation 3) = sphereFaces ∧
      Fintype.card (Face sphereFaces 0) = 5 ∧ Fintype.card (Face sphereFaces 1) = 10 ∧
      Fintype.card (Face sphereFaces 2) = 10 ∧ Fintype.card (Face sphereFaces 3) = 5 ∧
      Fintype.card (Face sphereFaces 4) = 0 :=
  ⟨Gauge.faces_sphereTriangulation, card_face_sphereFaces⟩

/-- On the triangulated sphere of dimension three, with constant coefficients of rank one, the
Laplacians of the degrees one and two are `5` times the identity; with constant coefficients
of rank `r` their determinants are `5 ^ (10 r)`.  They are invertible: there is no harmonic
cochain in the degrees one and two. -/
theorem det_laplacian_sphereFaces :
    laplacian sphereFaces (fun _ _ => (1 : Matrix (Fin 1) (Fin 1) ℤ)) 1 = (5 : ℤ) • 1 ∧
      laplacian sphereFaces (fun _ _ => (1 : Matrix (Fin 1) (Fin 1) ℤ)) 2 = (5 : ℤ) • 1 ∧
      (laplacian sphereFaces (fun _ _ => (1 : Matrix (Fin r) (Fin r) ℝ)) 1).det = (5 ^ 10) ^ r ∧
      (laplacian sphereFaces (fun _ _ => (1 : Matrix (Fin r) (Fin r) ℝ)) 2).det = (5 ^ 10) ^ r :=
  ⟨laplacian_sphereFaces_eq_smul.1, laplacian_sphereFaces_eq_smul.2,
    IsReidemeisterTorsion.det_laplacian_sphereFaces.1,
    IsReidemeisterTorsion.det_laplacian_sphereFaces.2⟩

/-- **The harmonic cochains of the sphere of dimension three.**  With constant coefficients of
rank `r` the cochains `sphereCochains sphereFaces a b` are, in degree zero, the constant
cochains with the matrix `a` of coefficients and, in degree three, the cochains with the
coefficients `(-1) ^ v / 5 * b` at the tetrahedron opposite the vertex `v`; the sign `(-1) ^ v`
is the parity of the sum of the four vertices of the tetrahedron.  The values of the latter on
the fundamental cycle, the sum of the five tetrahedra with the signs `(-1) ^ v`, are the entries
of `b`.  These cochains are cocycles and they are orthogonal to the coboundaries. -/
theorem coboundary_mul_sphereCochains (a b : Matrix (Fin r) (Fin r) ℝ) (p q : ℕ) :
    (∀ (s : Face sphereFaces 0) (i j : Fin r),
        sphereCochains sphereFaces a b 0 (s, i) j = a i j) ∧
      (∀ (s : Face sphereFaces 3) (i j : Fin r),
        sphereCochains sphereFaces a b 3 (s, i) j = (-1) ^ (∑ v ∈ s.1, (v : ℕ)) / 5 * b i j) ∧
      coboundary sphereFaces (fun _ _ => (1 : Matrix (Fin r) (Fin r) ℝ)) p q *
        sphereCochains sphereFaces a b q = 0 ∧
      (coboundary sphereFaces (fun _ _ => (1 : Matrix (Fin r) (Fin r) ℝ)) q p)ᵀ *
        sphereCochains sphereFaces a b q = 0 :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => rfl,
    IsReidemeisterTorsion.coboundary_mul_sphereCochains rfl a b p q⟩

/-- **The torsion of the sphere of dimension three.**  On the sphere triangulated by the
boundary of the simplex of dimension four, with constant coefficients of rank `r` and the
harmonic cochains `sphereCochains a b` for invertible matrices `a` and `b`, the determinants in
the torsion do not vanish and the torsion is `|det b| / |det a|`: the volume of the basis of
degree three, measured on the fundamental cycle, over the volume of the basis of degree zero;
it is `1` in the integral bases.  All the weights enter: `(det Δ_1) ^ (1 / 2) = 5 ^ (5 r)` and
`(det Δ_2) ^ (-1) = 5 ^ (-10 r)`; in degree three
`det (Δ_3 + Z_3 Z_3ᵀ) ^ (3 / 2) * det (Z_3ᵀ Z_3) ^ (-1)`, with the determinants
`5 ^ (3 r) (det b) ^ 2` and `5 ^ (-r) (det b) ^ 2`; in degree zero
`det (Z_0ᵀ Z_0) ^ (-1 / 2)`, with the determinant `5 ^ r (det a) ^ 2`. -/
theorem value_sphereCochains (a b : Matrix (Fin r) (Fin r) ℝ) (ha : a.det ≠ 0)
    (hb : b.det ≠ 0) :
    (∀ q, (laplacian sphereFaces (fun _ _ => (1 : Matrix (Fin r) (Fin r) ℝ)) q +
        sphereCochains sphereFaces a b q * (sphereCochains sphereFaces a b q)ᵀ).det ≠ 0 ∧
      ((sphereCochains sphereFaces a b q)ᵀ * sphereCochains sphereFaces a b q).det ≠ 0) ∧
      value sphereFaces (fun _ _ => (1 : Matrix (Fin r) (Fin r) ℝ))
        (sphereCochains sphereFaces a b) = |b.det| / |a.det| ∧
      value (faces (Manifold.sphereTriangulation 3)) (fun _ _ => (1 : Matrix (Fin r) (Fin r) ℝ))
        (sphereCochains (faces (Manifold.sphereTriangulation 3)) a b) = |b.det| / |a.det| :=
  ⟨IsReidemeisterTorsion.det_sphereCochains_ne_zero rfl a b ha hb,
    IsReidemeisterTorsion.value_sphereCochains rfl a b ha hb,
    IsReidemeisterTorsion.value_sphereCochains Gauge.faces_sphereTriangulation a b ha hb⟩

/-- **The trivial connection on the sphere of dimension three.**  On the unit sphere of `ℝ⁴`,
triangulated by the boundary of the simplex of dimension four, the constant frames `suTwoFrame`
are a system of frames of the trivial `SU(2)`-connection, orthonormal for `-Re tr (X Y)`, with
the identity as transition matrices: the cochain complex of this connection is that of the
triangulated sphere with constant coefficients of rank three, with the Laplacians and the
torsion of `det_laplacian_sphereFaces` and `value_sphereCochains`. -/
theorem isFrameSystem_sphereTriangulation :
    IsFrameSystem (Connection.trivial (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (Matrix.specialUnitaryGroup (Fin 2) ℂ)) (traceForm 2) (Manifold.sphereTriangulation 3)
      (fun s j => (openStarB (Manifold.sphereTriangulation 3) s).indicator fun _ => suTwoFrame j)
      (fun _ _ => 1) :=
  Gauge.isFrameSystem_sphere_specialUnitaryGroup

/-- The trivial `SU(2)`-connection on the unit sphere of `ℝ⁴`, a closed manifold of dimension
three. -/
noncomputable abbrev sphereConnection :
    Connection (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (Matrix.specialUnitaryGroup (Fin 2) ℂ) :=
  Connection.trivial (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (Matrix.specialUnitaryGroup (Fin 2) ℂ)

/-- **The torsion of `S³` for `SU(2)`.**  For all invertible matrices `a` and `b` the cohomology
of the trivial `SU(2)`-connection on the unit sphere of `ℝ⁴` has bases of the lengths `3, 0, 0, 3`
in which `|det b| / |det a|` is a torsion for `-Re tr (X Y)`: in degree zero the classes of the
constant functions `∑ i, a i j • suTwoFrame i`, in degree three the classes whose cocycles on the
triangulation take the values `b i j` on the fundamental cycle.  In the integral bases it is
`1`. -/
theorem exists_isReidemeisterTorsion_sphereConnection (a b : Matrix (Fin 3) (Fin 3) ℝ)
    (ha : a.det ≠ 0) (hb : b.det ≠ 0) :
    ∃ h : ∀ q, Module.Basis (Fin (sphereBetti 3 q)) ℝ (sphereConnection.twistedCohomology q),
      (∀ j : Fin 3, ∃ η : LinearMap.ker (sphereConnection.covariantExtDerivLinear 0),
        (Submodule.Quotient.mk η : sphereConnection.twistedCohomology 0) = h 0 j ∧
          ∀ x, η.1.1 x 0 = ∑ i, a i j • suTwoFrame i) ∧
      IsHarmonicBasis sphereConnection (Manifold.sphereTriangulation 3)
        (fun s j => (openStarB (Manifold.sphereTriangulation 3) s).indicator fun _ => suTwoFrame j)
        (fun _ _ => 1) h (sphereCochains (faces (Manifold.sphereTriangulation 3)) a b) ∧
      IsReidemeisterTorsion sphereConnection (traceForm 2) h (|b.det| / |a.det|) :=
  Gauge.exists_basis_isReidemeisterTorsion_sphere ConnectionSanity.isFlat_trivial a b ha hb

/-- **A torsion in every bases on `S³`.**  Bases of the cohomology of the trivial
`SU(2)`-connection on the sphere of dimension three have the lengths `3, 0, 0, 3`, and in any
such bases the connection has a torsion: the relation is not empty. -/
theorem exists_isReidemeisterTorsion_sphereConnection_of_basis {k : ℕ → ℕ}
    (h : ∀ q, Module.Basis (Fin (k q)) ℝ (sphereConnection.twistedCohomology q)) :
    k = sphereBetti 3 ∧ ∃ t, IsReidemeisterTorsion sphereConnection (traceForm 2) h t :=
  Gauge.eq_sphereBetti_and_exists_isReidemeisterTorsion ConnectionSanity.isFlat_trivial h

/-- **No choice on the triangulated sphere.**  For the trivial connection on `S³` and bases `h`
of its cohomology, two systems of frames on the triangulation by the boundary of a simplex,
whatever their ranks, and two choices of harmonic cocycles of the classes `h q j`, whatever the
primitives used to find them, give the same torsion of the cochain complex. -/
theorem value_eq_on_sphereTriangulation {k : ℕ → ℕ}
    {h : ∀ q, Module.Basis (Fin (k q)) ℝ (sphereConnection.twistedCohomology q)}
    {r' : ℕ} {e : Finset (Fin (Manifold.sphereTriangulation 3).numVertices) → Fin r →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → Matrix (Fin 2) (Fin 2) ℂ}
    {g : Finset (Fin (Manifold.sphereTriangulation 3).numVertices) →
      Finset (Fin (Manifold.sphereTriangulation 3).numVertices) → Matrix (Fin r) (Fin r) ℝ}
    {e' : Finset (Fin (Manifold.sphereTriangulation 3).numVertices) → Fin r' →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → Matrix (Fin 2) (Fin 2) ℂ}
    {g' : Finset (Fin (Manifold.sphereTriangulation 3).numVertices) →
      Finset (Fin (Manifold.sphereTriangulation 3).numVertices) → Matrix (Fin r') (Fin r') ℝ}
    {Z : ∀ q, Matrix (Face (faces (Manifold.sphereTriangulation 3)) q × Fin r) (Fin (k q)) ℝ}
    {Z' : ∀ q, Matrix (Face (faces (Manifold.sphereTriangulation 3)) q × Fin r') (Fin (k q)) ℝ}
    (hFS : IsFrameSystem sphereConnection (traceForm 2) (Manifold.sphereTriangulation 3) e g)
    (hFS' : IsFrameSystem sphereConnection (traceForm 2) (Manifold.sphereTriangulation 3) e' g')
    (hZ : IsHarmonicBasis sphereConnection (Manifold.sphereTriangulation 3) e g h Z)
    (hZ' : IsHarmonicBasis sphereConnection (Manifold.sphereTriangulation 3) e' g' h Z') :
    value (faces (Manifold.sphereTriangulation 3)) g' Z' =
      value (faces (Manifold.sphereTriangulation 3)) g Z :=
  Gauge.value_eq_value_sphereTriangulation hFS hFS' hZ hZ'

/-- **The trivial group on the sphere of dimension three.**  On the unit sphere of `ℝ⁴` the
connection on the trivial `SU(1)`-bundle has the torsion `1`, and no other, for every bilinear
form and in the bases of its cohomology.  This is the degenerate case: the group is trivial,
the adjoint bundle has rank zero and the cochain complex of the triangulation is zero. -/
theorem isReidemeisterTorsion_sphere_one_iff
    (A : Connection (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (Matrix.specialUnitaryGroup (Fin 1) ℂ))
    (B : LinearMap.BilinForm ℝ (Matrix (Fin 1) (Fin 1) ℂ)) {k : ℕ → ℕ}
    (h : ∀ q, Module.Basis (Fin (k q)) ℝ (A.twistedCohomology q)) (t : ℝ) :
    IsReidemeisterTorsion A B h t ↔ t = 1 :=
  Gauge.isReidemeisterTorsion_one_iff (Manifold.sphereTriangulation 3) A B h t

end Sphere

/-! ### Parallel sections, open stars and the inner product -/

section Pieces

/-- A parallel section for a flat `SU(2)`-connection that is not trivial: on the real line with
the connection `X dt`, `X` diagonal with entries `i` and `-i`, the function with the
off-diagonal entries `exp (-2 i t)` and `-exp (2 i t)` is parallel.  This fixes the sign of the
bracket in `d_A s = ds + [A, s]`. -/
theorem mem_parallelSections_lineConnection_diagonal :
    (fun t : ℝ => !![0, Complex.exp (-2 * Complex.I * t); -Complex.exp (2 * Complex.I * t), 0]) ∈
      parallelSections (lineConnection !![Complex.I, 0; 0, -Complex.I]
        diagonal_mem_lieAlgebra_specialUnitaryGroup) Set.univ :=
  Gauge.mem_parallelSections_lineConnection_diagonal

/-- The open star of a larger set of vertices is smaller: the open star of a face is contained
in the open stars of its vertices. -/
theorem openStarB_anti {M : Type*} [TopologicalSpace M] (T : TriangulationB M)
    {s s' : Finset (Fin T.numVertices)} (h : s ⊆ s') : openStarB T s' ⊆ openStarB T s :=
  openStar_anti T h

/-- The form `-Re tr (X Y)` is positive on the Lie algebra of `SU(2)`: the diagonal matrix with
the entries `i` and `-i` has the square norm `2`. -/
theorem traceForm_diagonal :
    traceForm 2 !![Complex.I, 0; 0, -Complex.I] !![Complex.I, 0; 0, -Complex.I] = 2 := by
  rw [traceForm_apply]
  simp [Matrix.trace_fin_two]
  norm_num

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}

/-- For the trivial connection the constant functions with values in the Lie algebra are
parallel sections. -/
theorem const_mem_parallelSections_trivial {X : 𝔸}
    (hX : X ∈ Submodule.span ℝ (lieAlgebra G)) :
    (fun _ : M => X) ∈ parallelSections (Connection.trivial I M G) Set.univ :=
  IsReidemeisterTorsion.const_mem_parallelSections_trivial hX

/-- For the trivial connection a parallel section over a connected open set is constant on
it. -/
theorem eq_of_mem_parallelSections_trivial {U : Set M} (hU : IsOpen U) (hc : IsPreconnected U)
    {s : M → 𝔸} (hs : s ∈ parallelSections (Connection.trivial I M G) U) {x y : M} (hx : x ∈ U)
    (hy : y ∈ U) : s x = s y :=
  IsReidemeisterTorsion.eq_of_mem_parallelSections_trivial hU hc hs hx hy

/-- A differentiable function with values in the Lie algebra is a parallel section over the
whole manifold exactly when its covariant derivative `d_A s` vanishes. -/
theorem mem_parallelSections_univ_iff (A : Connection I M G) (s : M → 𝔸)
    (hs : ∀ x, MDifferentiableAt I 𝓘(ℝ, 𝔸) s x)
    (hval : ∀ x, s x ∈ Submodule.span ℝ (lieAlgebra G)) :
    s ∈ parallelSections A Set.univ ↔
      A.covariantExtDeriv
        (fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I y) (Fin 0) (s y)) =
        0 :=
  IsReidemeisterTorsion.mem_parallelSections_univ_iff A s hs hval

/-- The open stars of the faces of a triangulation are open, connected and not empty, and the
open stars of the vertices cover the space. -/
theorem isOpen_openStarB {M : Type*} [TopologicalSpace M] (T : TriangulationB M)
    {s : Finset (Fin T.numVertices)} (hs : s ∈ faces T) :
    IsOpen (openStarB T s) ∧ IsPreconnected (openStarB T s) ∧ (openStarB T s).Nonempty ∧
      ∀ x : M, ∃ v, x ∈ openStarB T {v} :=
  ⟨isOpen_openStar T s, isPreconnected_openStar T hs, openStar_nonempty T hs,
    exists_mem_openStar_singleton T⟩

/-- The faces of the triangulation of the circle `ℝ / ℤ` by the boundary of a triangle, and of
the triangulation of the point. -/
theorem faces_circleTriangulation :
    faces circleTriangulation = {{0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}} ∧
      ∀ s : Finset (Fin 1), s ∈ faces pointTriangulation ↔ s = {0} :=
  ⟨Gauge.faces_circleTriangulation.trans (by decide), fun s =>
    mem_faces.trans ((by decide : ∀ s : Finset (Fin 1), s.Nonempty ↔ s = {0}) s)⟩

end Pieces

end Gauge.ReidemeisterTorsionSanity

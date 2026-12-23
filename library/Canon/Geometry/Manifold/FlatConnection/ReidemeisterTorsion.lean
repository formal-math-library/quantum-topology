import Canon.Geometry.Manifold.FlatConnection.Torsion
import Canon.Geometry.Manifold.ChernSimons.Functional
import Canon.Topology.ThreeManifold.ReshetikhinTuraev.Spin

/-!
# Reidemeister torsion of a flat connection on a smooth Δ-complex

An older version of the notion, on which `LieGroup.IsTorsionNumber` still rests. Use
`Gauge.IsReidemeisterTorsion` instead: it takes triangulations and orthonormal frames of parallel
sections. What is weaker here is said at each definition.
-/

open MeasureTheory Set
open scoped Manifold ContDiff TensorProduct Matrix

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I (minSmoothness ℝ 3) G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H')
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [CompactSpace M] [T2Space M]

namespace SmoothDeltaComplex

/-- The affine map of `Δᵏ` onto the face of `Δᵏ⁺¹` that misses the `i`-th vertex, in the
coordinates where vertex `0` is the origin and vertex `j + 1` is the `j`-th basis vector. -/
def faceMap {k : ℕ} (i : Fin (k + 2)) (x : Fin k → ℝ) : Fin (k + 1) → ℝ :=
  Fin.cases (motive := fun _ ↦ Fin (k + 1) → ℝ) (Fin.cons (1 - ∑ j, x j) x)
    (fun j ↦ Fin.insertNth j 0 x) i

end SmoothDeltaComplex

variable (M) in
/-- A smooth Δ-complex structure on the manifold `M`: `c k` ordered `k`-cells
(none above `dim M`), each a `C^∞` map `Δᵏ → M`; the `i`-th face of a `(k + 1)`-cell is a `k`-cell,
agreeing with it on `Δᵏ` through `SmoothDeltaComplex.faceMap i`; every point of `M` is the image of exactly
one point of exactly one open cell. For compact Hausdorff `M` the realisation is then
homeomorphic to `M`: a continuous bijection from a compact space onto a Hausdorff one.

This is weaker than a smooth triangulation, which the source means: the cells need not be
immersions, and a closed cell need not be embedded, since its faces may coincide. The library's
triangulations are `TriangulationB`.
See more: ohtsuki-problems-invariants, §7.2, unnumbered.
Catalogue: qt-con-reidemeister-torsion. -/
structure SmoothDeltaComplex where
  /-- The number of `k`-cells. -/
  c : ℕ → ℕ
  c_eq_zero (k : ℕ) : Module.finrank ℝ E' < k → c k = 0
  /-- The `s`-th `k`-cell, read on `Δᵏ`. -/
  simplex (k : ℕ) : Fin (c k) → (Fin k → ℝ) → M
  contMDiff_simplex (k : ℕ) (s : Fin (c k)) : ContMDiff 𝓘(ℝ, Fin k → ℝ) I' ∞ (simplex k s)
  /-- The `i`-th face of the `s`-th `(k + 1)`-cell. -/
  faceCell (k : ℕ) : Fin (c (k + 1)) → Fin (k + 2) → Fin (c k)
  simplex_faceCell (k : ℕ) (s : Fin (c (k + 1))) (i : Fin (k + 2)) (x : Fin k → ℝ) :
    (∀ j, 0 ≤ x j) → ∑ j, x j ≤ 1 →
      simplex k (faceCell k s i) x = simplex (k + 1) s (SmoothDeltaComplex.faceMap i x)
  existsUnique_cell (p : M) : ∃! q : Σ k, Fin (c k) × (Fin k → ℝ),
    ((∀ j, 0 < q.2.2 j) ∧ ∑ j, q.2.2 j < 1) ∧ simplex q.1 q.2.1 q.2.2 = p

namespace LieGroup

/-- A flat frame along the simplex `σ` for the connection `A` on the trivial bundle: `u(0) = id`
and `∂ⱼu(x) = u(x) ∘ ad(A(∂ⱼσ(x)))` on `Δᵏ`, i.e. `du = u · ad A`. For a `d_A`-flat section `f`,
`u · f` is then constant, so `u(x)` transports the fibre at `σ(x)` to the fibre at the vertex
`σ(0)`.
See more: ohtsuki-problems-invariants, §7.2, unnumbered.
Catalogue: qt-con-reidemeister-torsion. -/
def IsFlatFrame (A : ∀ x : M, TangentSpace I' x →L[ℝ] GroupLieAlgebra I G) {k : ℕ}
    (σ : (Fin k → ℝ) → M) (u : (Fin k → ℝ) → E →L[ℝ] E) : Prop :=
  u 0 = ContinuousLinearMap.id ℝ E ∧ ∀ x : Fin k → ℝ, (∀ j, 0 ≤ x j) → ∑ j, x j ≤ 1 →
    HasFDerivWithinAt u (∑ j, (ContinuousLinearMap.proj j : (Fin k → ℝ) →L[ℝ] ℝ).smulRight
      ((u x).comp (lieBracketL I G (A (σ x) (mfderiv 𝓘(ℝ, Fin k → ℝ) I' σ x (Pi.single j 1))))))
      {x : Fin k → ℝ | (∀ j, 0 ≤ x j) ∧ ∑ j, x j ≤ 1} x

end LieGroup

namespace SmoothDeltaComplex

variable {I'}

/-- The coboundary `Cᵏ → Cᵏ⁺¹` of cochains `Cᵏ = Fin (c k) → E` with local coefficients, for frames
`U` (one per cell): `(δφ)(s) = U_s(e₀)(φ(∂₀s)) + ∑_{i ≥ 1} (-1)^i φ(∂ᵢs)`. Values sit at the first
vertex; only face `0` misses the vertex `v₀ = 0`, and its first vertex is `v₁ = e₀`.
See more: ohtsuki-problems-invariants, §7.2, unnumbered.
Catalogue: qt-con-reidemeister-torsion. -/
def coboundary (T : SmoothDeltaComplex I' M) (U : ∀ k, Fin (T.c k) → (Fin k → ℝ) → E →L[ℝ] E)
    (k : ℕ) (φ : Fin (T.c k) → E) : Fin (T.c (k + 1)) → E :=
  fun s ↦ U (k + 1) s (Pi.single 0 1) (φ (T.faceCell k s 0)) +
    ∑ i : Fin (k + 1), (-1 : ℝ) ^ ((i : ℕ) + 1) • φ (T.faceCell k s i.succ)

/-- The de Rham map `Ωᵏ(M; E) → Cᵏ`: `R(η)(s) = ∫_{Δᵏ} U_s(x)(η_{σ x}(∂₀σ(x), …, ∂_{k-1}σ(x))) dx`,
the integral over the simplices with the frame transporting values to the first vertex.
See more: ohtsuki-problems-invariants, §7.2, unnumbered.
Catalogue: qt-con-reidemeister-torsion. -/
def deRhamMap (T : SmoothDeltaComplex I' M) (U : ∀ k, Fin (T.c k) → (Fin k → ℝ) → E →L[ℝ] E)
    (k : ℕ) (η : M → E' [⋀^Fin k]→L[ℝ] E) : Fin (T.c k) → E :=
  fun s ↦ ∫ x in {x : Fin k → ℝ | (∀ j, 0 ≤ x j) ∧ ∑ j, x j ≤ 1},
    U k s x (η (T.simplex k s x) fun j ↦
      mfderiv 𝓘(ℝ, Fin k → ℝ) I' (T.simplex k s) x (Pi.single j 1))

/-- The matrix of the coboundary `Cᵏ → Cᵏ⁺¹` in the coordinates `(s, a) ↦ b.repr (φ s) a` from a
basis `b` of `E`, indexed by `Fin (c k * m)` through `finProdFinEquiv`.
See more: ohtsuki-problems-invariants, §7.2, unnumbered.
Catalogue: qt-con-reidemeister-torsion. -/
def coboundaryMatrix (T : SmoothDeltaComplex I' M)
    (U : ∀ k, Fin (T.c k) → (Fin k → ℝ) → E →L[ℝ] E) {m : ℕ} (b : Module.Basis (Fin m) ℝ E)
    (k : ℕ) : Matrix (Fin (T.c (k + 1) * m)) (Fin (T.c k * m)) ℝ :=
  fun r t ↦ b.repr (T.coboundary U k (Pi.single (finProdFinEquiv.symm t).1
    (b (finProdFinEquiv.symm t).2)) (finProdFinEquiv.symm r).1) (finProdFinEquiv.symm r).2

end SmoothDeltaComplex

namespace LieGroup

variable [IsManifold I' ∞ M] [LieGroup I ∞ G]

/-- A model computing `τ_M(A)`: `A` flat, a smooth Δ-complex `T` with flat frames `U`, a basis `b`
of `𝔤`, bases `h i` of `H^i(M, d_A)` (so each `H^i` is finite-dimensional) with `d_A`-closed
representatives `rep i`, and cycles `z i` of the dual chain complex `(Cᵢ, δᵀ)` in coordinates whose
classes span its homology and pair with the cochains `R(rep i)` by `δ_{ab}` (the de Rham
comparison); `f` is the functional with `f(⨂_{i odd} det h_i) = 1`, unique as the odd factor
is a line.

That the coboundary squares to zero and that the de Rham map carries closed forms to cocycles are
fields here, where they should be lemmas; and `b` is any basis of `𝔤`, while the source means one
that is orthonormal for an invariant inner product. `Gauge.IsReidemeisterTorsion` has such bases.
See more: ohtsuki-problems-invariants, §7.2, unnumbered.
Catalogue: qt-con-reidemeister-torsion. -/
structure TorsionModel (A : ∀ x : M, TangentSpace I' x →L[ℝ] GroupLieAlgebra I G) where
  isFlatConnection : IsSmoothForm I' (fun x ↦
      ContinuousAlternatingMap.ofSubsingleton ℝ E' E (0 : Fin 1) (A x : E' →L[ℝ] E)) ∧
    ∀ x v w, curvatureForm I I' A x v w = 0
  /-- The smooth Δ-complex. -/
  T : SmoothDeltaComplex I' M
  /-- The flat frame of each cell. -/
  U : ∀ k, Fin (T.c k) → (Fin k → ℝ) → E →L[ℝ] E
  isFlatFrame (k : ℕ) (s : Fin (T.c k)) : IsFlatFrame I I' A (T.simplex k s) (U k s)
  /-- The basis of `𝔤`. -/
  b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E
  /-- The basis of `H^i(M, d_A)`. -/
  h (i : ℕ) : Module.Basis (Fin (Module.finrank ℝ (twistedCohomology I I' A i))) ℝ
    (twistedCohomology I I' A i)
  /-- Closed representatives of the basis classes. -/
  rep (i : ℕ) : Fin (Module.finrank ℝ (twistedCohomology I I' A i)) → twistedCocycles I I' A i
  mk_rep (i : ℕ) (a : Fin (Module.finrank ℝ (twistedCohomology I I' A i))) :
    (Submodule.Quotient.mk (rep i a) : twistedCohomology I I' A i) = h i a
  /-- The cycles of the dual chain complex, in coordinates. -/
  z (i : ℕ) : Fin (Module.finrank ℝ (twistedCohomology I I' A i)) →
    Fin (T.c i * Module.finrank ℝ E) → ℝ
  transpose_mul_transpose (k : ℕ) :
    (T.coboundaryMatrix U b k)ᵀ * (T.coboundaryMatrix U b (k + 1))ᵀ = 0
  span_zero : Submodule.span ℝ (range (z 0)) ⊔
    LinearMap.range (T.coboundaryMatrix U b 0)ᵀ.mulVecLin = ⊤
  span_succ (i : ℕ) : Submodule.span ℝ (range (z (i + 1))) ⊔
    LinearMap.range (T.coboundaryMatrix U b (i + 1))ᵀ.mulVecLin =
      LinearMap.ker (T.coboundaryMatrix U b i)ᵀ.mulVecLin
  coboundary_deRhamMap (i : ℕ) (a : Fin (Module.finrank ℝ (twistedCohomology I I' A i))) :
    T.coboundary U i (T.deRhamMap U i (rep i a : M → E' [⋀^Fin i]→L[ℝ] E)) = 0
  pairing (i : ℕ) (a a' : Fin (Module.finrank ℝ (twistedCohomology I I' A i))) :
    ∑ r, z i a r * b.repr (T.deRhamMap U i (rep i a' : M → E' [⋀^Fin i]→L[ℝ] E)
      (finProdFinEquiv.symm r).1) (finProdFinEquiv.symm r).2 = if a = a' then 1 else 0
  /-- The functional on the odd factor, `1` on `⨂_{i odd} det h_i`. -/
  f : Module.Dual ℝ (⨂[ℝ] i : {i : Fin (Module.finrank ℝ E' + 1) // ¬ Even (i : ℕ)},
    Module.detLine ℝ (twistedCohomology I I' A i.1))
  f_tprod : f (⨂ₜ[ℝ] i, (exteriorPower.ιMulti ℝ _ (h i.1) :
    Module.detLine ℝ (twistedCohomology I I' A i.1))) = 1

variable {I I'} in
/-- The torsion of a model: `τ⁻¹ • ((⨂_{i even} det h_i) ⊗ f)`, `τ = Matrix.chainTorsion` of the
dual chain complex with the cycles `z`. The inverse is forced: rescaling `h i` by `a` rescales both
`τ` and the line element by `a^{(-1)^i}`, so only the quotient is independent of `h`.
See more: ohtsuki-problems-invariants, §7.2, unnumbered.
Catalogue: qt-con-reidemeister-torsion. -/
def TorsionModel.torsion {A : ∀ x : M, TangentSpace I' x →L[ℝ] GroupLieAlgebra I G}
    (m : TorsionModel I I' A) : torsionLine I I' A :=
  (Matrix.chainTorsion (Module.finrank ℝ E') (fun i ↦ m.T.c i * Module.finrank ℝ E)
      (fun i ↦ (m.T.coboundaryMatrix m.U m.b i)ᵀ)
      (fun i ↦ Module.finrank ℝ (twistedCohomology I I' A i)) m.z)⁻¹ •
    (show torsionLine I I' A from (⨂ₜ[ℝ] i : {i : Fin (Module.finrank ℝ E' + 1) // Even (i : ℕ)},
      (exteriorPower.ιMulti ℝ _ (m.h i.1) : Module.detLine ℝ (twistedCohomology I I' A i.1)))
        ⊗ₜ[ℝ] m.f)

/-- `τ` is a Reidemeister torsion `τ_M(A)` of the flat connection `A` on the closed manifold `M`:
`dim M` is odd, `𝔤` is unimodular (`tr ad = 0`), and `τ = ±` the torsion of some model. Not yet
known to be single-valued (up to sign): that needs combinatorial invariance and the de Rham theorem.

An older version of `Gauge.IsReidemeisterTorsion`, which is to be used instead. The group need not
be compact here, as it is in the source, and the two versions are not compared.
See more: ohtsuki-problems-invariants, §7.2, unnumbered.
Catalogue: qt-con-reidemeister-torsion. -/
def IsReidemeisterTorsion [BoundarylessManifold I' M]
    (A : ∀ x : M, TangentSpace I' x →L[ℝ] GroupLieAlgebra I G) (τ : torsionLine I I' A) : Prop :=
  Odd (Module.finrank ℝ E') ∧ (∀ v : E, LinearMap.trace ℝ E (lieBracketL I G v : E →ₗ[ℝ] E) = 0) ∧
    ∃ m : TorsionModel I I' A, τ = m.torsion ∨ τ = -m.torsion

end LieGroup

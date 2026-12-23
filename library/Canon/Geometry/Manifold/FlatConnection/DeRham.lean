import Canon.AlgebraicTopology.HQFT.XManifold
import Canon.Geometry.Manifold.ChernSimons.Form
import Canon.Geometry.Manifold.FlatConnection.Torsion
import Canon.Topology.VectorBundle.Flat
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

open Bundle MulOpposite MeasureTheory Set
open scoped Manifold ContDiff

noncomputable section
universe u
namespace FlatVectorBundleCore

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H')
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
  {ι : Type*} (Z : FlatVectorBundleCore ℝ M F ι)

/-- A `V`-valued `k`-form read in the flat chart `indexAt x` of `x`: `y ↦ g_{i(y) i(x)}(y) ∘ σ y`.
See more: goldman-symplectic-nature, §1.8, p. 208, prose.
Catalogue: qt-def-de-rham-cohomology-with-local-coefficients. -/
def formAt {k : ℕ} (σ : M → E' [⋀^Fin k]→L[ℝ] F) (x : M) : M → E' [⋀^Fin k]→L[ℝ] F :=
  fun y ↦ (Z.coordChange (Z.indexAt y) (Z.indexAt x) y).compContinuousAlternatingMap (σ y)

/-- A `V`-valued form is smooth: in the flat chart and the manifold chart at `x`, it is `C^∞`.
See more: goldman-symplectic-nature, §1.8, p. 208, prose.
Catalogue: qt-def-de-rham-cohomology-with-local-coefficients. -/
def IsSmoothForm {k : ℕ} (σ : M → E' [⋀^Fin k]→L[ℝ] F) : Prop :=
  ∀ x : M, ContDiffOn ℝ ∞ (LieGroup.formInChartFin I' (Z.formAt σ x) x)
    ((extChartAt I' x).target ∩ (extChartAt I' x).symm ⁻¹' Z.baseSet (Z.indexAt x))

/-- The flat covariant exterior derivative `d_∇ : 𝒜^k(M; V) → 𝒜^{k+1}(M; V)`: at `x`, `dσ` with
`σ` read in the flat chart `indexAt x` (flat sections are constant there).
See more: goldman-symplectic-nature, §1.8, p. 208, prose.
Catalogue: qt-def-de-rham-cohomology-with-local-coefficients. -/
def flatExtDeriv {k : ℕ} (σ : M → E' [⋀^Fin k]→L[ℝ] F) (x : M) : E' [⋀^Fin (k + 1)]→L[ℝ] F :=
  LieGroup.extDerivForm I' (Z.formAt σ x) x

/-- The `d_∇`-closed smooth `V`-valued `k`-forms (a span, so total in `Z`).
See more: goldman-symplectic-nature, §1.8, p. 208, prose.
Catalogue: qt-def-de-rham-cohomology-with-local-coefficients. -/
def cocycles (k : ℕ) : Submodule ℝ (M → E' [⋀^Fin k]→L[ℝ] F) :=
  Submodule.span ℝ {σ | Z.IsSmoothForm I' σ ∧ Z.flatExtDeriv I' σ = 0}

/-- The `d_∇`-exact `V`-valued `k`-forms `d_∇τ`, `τ` smooth; none in degree `0`.
See more: goldman-symplectic-nature, §1.8, p. 208, prose.
Catalogue: qt-def-de-rham-cohomology-with-local-coefficients. -/
def coboundaries : (k : ℕ) → Submodule ℝ (M → E' [⋀^Fin k]→L[ℝ] F)
  | 0 => ⊥
  | k + 1 => Submodule.span ℝ
      (Z.flatExtDeriv I' '' {σ : M → E' [⋀^Fin k]→L[ℝ] F | Z.IsSmoothForm I' σ})

/-- De Rham cohomology `H^k(M; V)` with coefficients in the flat bundle `V`: closed mod exact.
See more: goldman-symplectic-nature, §1.8, p. 208, prose.
Catalogue: qt-def-de-rham-cohomology-with-local-coefficients. -/
abbrev deRhamCohomology (k : ℕ) : Type _ :=
  Z.cocycles I' k ⧸ (Z.coboundaries I' k).comap (Z.cocycles I' k).subtype

end FlatVectorBundleCore
namespace PrincipalBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H')
  {S : Type*} [TopologicalSpace S] {ES : Type*} [NormedAddCommGroup ES] [NormedSpace ℝ ES]
  {HS : Type*} [TopologicalSpace HS] {IS : ModelWithCorners ℝ ES HS} [ChartedSpace HS S]
  [IsManifold IS ∞ S] (P : PrincipalBundle.{u} G S)
  [ChartedSpace H' P.E] [IsManifold I' ∞ P.E]

/-- The fibre `(ad P)_x` of the adjoint bundle `ad P = P ×_G 𝔤`: maps `s : P_x → 𝔤` with
`s(p·g) = Ad(g⁻¹) s(p)`, i.e. the classes `[p, s p] ∈ P ×_G 𝔤`, with pointwise linear structure.
See more: goldman-symplectic-nature, §1.8, pp. 208-209, prose.
Catalogue: qt-con-adjoint-bundle-of-a-flat-principal-bundle. -/
def adjointFiber (x : S) : Submodule ℝ (P.proj ⁻¹' {x} → GroupLieAlgebra I G) where
  carrier := {s | ∀ (g : G) (p : P.proj ⁻¹' {x}),
    s ⟨op g • p.1, by rw [mem_preimage, P.proj_smul]; exact p.2⟩ = LieGroup.adjoint I G g⁻¹ (s p)}
  add_mem' {s t} hs ht g p := by simp only [Pi.add_apply, hs g p, ht g p, map_add]
  zero_mem' g p := by simp only [Pi.zero_apply, map_zero]
  smul_mem' c {s} hs g p := by simp only [Pi.smul_apply, hs g p, map_smul]

/-- `𝒜^k(S; ad P)`: smooth `𝔤`-valued `k`-forms on `P` vanishing on vertical vectors
`ι_p ξ = d(a ↦ p·a)_1 ξ`, with `R_g^*η = Ad(g⁻¹) η` (tensorial of type `Ad`).
See more: goldman-symplectic-nature, §1.8, pp. 208-209, prose.
Catalogue: qt-con-adjoint-bundle-of-a-flat-principal-bundle. -/
def tensorialForms (k : ℕ) : Submodule ℝ (P.E → E' [⋀^Fin k]→L[ℝ] E) where
  carrier := {η | LieGroup.IsSmoothForm I' η ∧
    (∀ (p : P.E) (v : Fin k → E') (i : Fin k) (ξ : GroupLieAlgebra I G),
      η p (Function.update v i (mfderiv I I' (fun a : G ↦ op a • p) 1 ξ)) = 0) ∧
    ∀ (g : G) (p : P.E) (v : Fin k → E'),
      η (op g • p) (fun i ↦ mfderiv I' I' (fun q : P.E ↦ op g • q) p (v i)) =
        LieGroup.adjoint I G g⁻¹ (η p v)}
  add_mem' {η η'} h h' := ⟨fun x ↦ ((h.1 x).add (h'.1 x)).congr fun y _ ↦ by
      ext v; rfl,
    fun p v i ξ ↦ (congrArg₂ (· + ·) (h.2.1 p v i ξ) (h'.2.1 p v i ξ)).trans (add_zero 0),
    fun g p v ↦ (congrArg₂ (· + ·) (h.2.2 g p v) (h'.2.2 g p v)).trans (map_add _ _ _).symm⟩
  zero_mem' := ⟨fun x ↦ (contDiffOn_const (c := (0 : E' [⋀^Fin k]→L[ℝ] E))).congr fun y _ ↦ by
      ext v; rfl,
    fun _ _ _ _ ↦ rfl, fun _ _ _ ↦ (map_zero _).symm⟩
  smul_mem' c {η} h := ⟨fun x ↦ ((h.1 x).const_smul c).congr fun y _ ↦ by
      ext v; rfl,
    fun p v i ξ ↦ (congrArg (c • ·) (h.2.1 p v i ξ)).trans (smul_zero c),
    fun g p v ↦ (congrArg (c • ·) (h.2.2 g p v)).trans (map_smul _ c _).symm⟩

/-- `d_Θ η = dη ∘ (1 − ι_p ∘ Θ_p)` on `𝒜^*(S; ad P)`, `ι_p = d(a ↦ p·a)_1` (`dη + [Θ ∧ η]`); for
the flat connection `Θ = D_φ` it is the flat connection `d_φ` of `ad P`.
See more: goldman-symplectic-nature, §1.8, pp. 208-209, prose.
Catalogue: qt-con-adjoint-bundle-of-a-flat-principal-bundle. -/
def covariantExtDeriv (Θ : ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G) {k : ℕ}
    (η : P.E → E' [⋀^Fin k]→L[ℝ] E) (p : P.E) : E' [⋀^Fin (k + 1)]→L[ℝ] E :=
  (LieGroup.extDerivForm I' η p).compContinuousLinearMap (ContinuousLinearMap.id ℝ E' -
    (@id (E →L[ℝ] E') (mfderiv I I' (fun a : G ↦ op a • p) 1)).comp (@id (E' →L[ℝ] E) (Θ p)))

/-- `Z^k(S; ad P) = Ker(d_Θ : 𝒜^k(S; ad P) → 𝒜^{k+1}(S; ad P))`.
See more: goldman-symplectic-nature, §1.8, pp. 208-209, prose.
Catalogue: qt-con-adjoint-bundle-of-a-flat-principal-bundle. -/
def adjointCocycles (Θ : ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G) (k : ℕ) :
    Submodule ℝ (P.E → E' [⋀^Fin k]→L[ℝ] E) :=
  Submodule.span ℝ {η | η ∈ P.tensorialForms I I' k ∧ P.covariantExtDeriv I I' Θ η = 0}

/-- `B^k(S; ad P) = Image(d_Θ : 𝒜^{k-1}(S; ad P) → 𝒜^k(S; ad P))`; none in degree `0`.
See more: goldman-symplectic-nature, §1.8, pp. 208-209, prose.
Catalogue: qt-con-adjoint-bundle-of-a-flat-principal-bundle. -/
def adjointCoboundaries (Θ : ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G) :
    (k : ℕ) → Submodule ℝ (P.E → E' [⋀^Fin k]→L[ℝ] E)
  | 0 => ⊥
  | k + 1 => Submodule.span ℝ (P.covariantExtDeriv I I' Θ '' (P.tensorialForms I I' k : Set _))

/-- `H^k(S; ad P) = Z^k/B^k` for a flat connection `Θ` (smooth principal bundle `hP`, `_hflat`).
See more: goldman-symplectic-nature, §1.8, pp. 208-209, prose.
Catalogue: qt-con-adjoint-bundle-of-a-flat-principal-bundle. -/
abbrev adjointCohomology (hP : P.IsSmooth IS I I')
    (Θ : P.connections I I' hP) (_hflat : ∀ p v w, LieGroup.curvatureForm I I' Θ.1 p v w = 0)
    (k : ℕ) : Type _ :=
  P.adjointCocycles I I' Θ.1 k ⧸ (P.adjointCoboundaries I I' Θ.1 k).comap
    (P.adjointCocycles I I' Θ.1 k).subtype

variable {S' : Type*} [TopologicalSpace S'] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S']
  [IsManifold (𝓡 2) ∞ S'] [MeasurableSpace S']
variable (Q : PrincipalBundle.{u} G S') [ChartedSpace H' Q.E] [IsManifold I' ∞ Q.E]
  {o : HQFT.ManifoldOrientation (𝓡 2) S'}

/-- A symmetric `Ad`-invariant bilinear form `B` on the Lie algebra `𝔤` of `G`, the coefficient
pairing of the de Rham model. Goldman's standing assumption also asks `B` to be nondegenerate;
here nondegeneracy is the separate predicate `InvariantForm.Nondegenerate`, asked only by
statements that need it: a declared widening of the source's class of forms, free of junk
(symmetry makes the pairing alternating, `Ad`-invariance makes it independent of the point of
the fibre). The zero form is one.
See more: goldman-symplectic-nature, §1.7, p. 207, prose.
Catalogue: qt-con-de-rham-model-of-the-pairing-b-via-bundle-valued-cup-product. -/
structure InvariantForm (G : Type*) [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] where
  /-- The bilinear form `B : 𝔤 × 𝔤 → ℝ`. -/
  B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)
  /-- `B` is symmetric. -/
  symm : B.IsSymm
  /-- `B` is invariant under the adjoint action: `B(Ad g a, Ad g b) = B(a, b)`. -/
  adInvariant : ∀ (g : G) (a b : GroupLieAlgebra I G),
    B (LieGroup.adjoint I G g a) (LieGroup.adjoint I G g b) = B a b

/-- The source's nondegeneracy of the invariant form `B` (part of Goldman's standing assumption
on `B`), kept apart from `InvariantForm`: the pairing is defined without it.
See more: goldman-symplectic-nature, §1.7, p. 207, prose.
Catalogue: qt-con-de-rham-model-of-the-pairing-b-via-bundle-valued-cup-product. -/
def InvariantForm.Nondegenerate (F : InvariantForm I G) : Prop :=
  F.B.Nondegenerate

/-- The zero form `B = 0`: symmetric, `Ad`-invariant, degenerate unless `𝔤 = 0`. -/
instance : Zero (InvariantForm I G) :=
  ⟨{ B := 0
     symm := ⟨fun _ _ ↦ rfl⟩
     adInvariant := fun _ _ _ ↦ rfl }⟩

/-- The density of `B_*(η ∧ θ)` against `ν` at `x`: `B(η w₀, θ w₁) − B(η w₁, θ w₀)` on lifts `w`
(along the submersion `Q.proj`) of the chart frame at a point over `x`, over `ν_x` of the frame.
`B` is an `InvariantForm`: Goldman's standing assumption (§1.7, p. 207) on the form on `𝔤`,
without nondegeneracy. The forms `η`, `θ` are not required to be tensorial: on tensorial forms
the value is the source's `B_*(η ∧ θ)`; on other input it depends on the chosen point over `x`
and on the chosen lifts.
See more: goldman-symplectic-nature, §1.8, p. 209, prose.
Catalogue: qt-con-de-rham-model-of-the-pairing-b-via-bundle-valued-cup-product. -/
def deRhamPairingDensity (B : InvariantForm I G)
    (hproj : ∀ p : Q.E, Function.Surjective (mfderiv I' (𝓡 2) Q.proj p))
    (V : ChernSimons.OrientedVolumeN 2 (𝓡 2) S' o)
    (η θ : ∀ p : Q.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G) (x : S') : ℝ :=
  let p : Q.E := Function.surjInv (f := Q.proj) (fun y ↦ by
    obtain ⟨e, hy, -⟩ := Q.exists_trivialization y
    exact ⟨e.toOpenPartialHomeomorph.symm (y, 1), e.proj_symm_apply' hy⟩) x
  let w : Fin 2 → TangentSpace I' p := fun i ↦
    Function.surjInv (hproj p) (EuclideanSpace.single i 1)
  (B.B (η p (w 0)) (θ p (w 1)) - B.B (η p (w 1)) (θ p (w 0))) /
    V.ν x fun i ↦ EuclideanSpace.single i 1

/-- The de Rham model of `ω(B)`: `(η, θ) ↦ ∫_S B_*(η ∧ θ)` on `ad Q`-valued 1-forms, over a closed
(compact, boundaryless) oriented surface `S`. `B` is an `InvariantForm`: Goldman's standing
assumption (§1.7, p. 207) on the form on `𝔤`, without nondegeneracy; the pairing is then
alternating. On non-tensorial `η`, `θ` the value depends on the chosen points and lifts of the
density.
See more: goldman-symplectic-nature, §1.8, p. 209, prose.
Catalogue: qt-con-de-rham-model-of-the-pairing-b-via-bundle-valued-cup-product. -/
def deRhamPairing [CompactSpace S'] [BoundarylessManifold (𝓡 2) S']
    (B : InvariantForm I G)
    (hproj : ∀ p : Q.E, Function.Surjective (mfderiv I' (𝓡 2) Q.proj p))
    (V : ChernSimons.OrientedVolumeN 2 (𝓡 2) S' o)
    (η θ : ∀ p : Q.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G) : ℝ :=
  ∫ x, Q.deRhamPairingDensity I I' B hproj V η θ x ∂V.μ

/-- The 2-form `Ω(B)` on the affine space `𝒜` of connections: on `T_A𝒜 = 𝒜¹(S; ad Q)` (the
direction of `𝒜`), `Ω(B)_A(η, θ) = ∫_S B_*(η ∧ θ)`, independent of `A`; `S` is a closed surface.
`B` is an `InvariantForm`: Goldman's standing assumption (§1.7, p. 207) on the form on `𝔤`;
nondegeneracy is not asked here. Directions are taken as raw forms: where they are not
tensorial, the value depends on the chosen points and lifts of the density.
See more: goldman-symplectic-nature, §1.8, p. 209, prose.
Catalogue: qt-def-the-closed-2-form-b-on-the-space-of-connections. -/
def atiyahBottForm [CompactSpace S'] [BoundarylessManifold (𝓡 2) S']
    (B : InvariantForm I G)
    (hproj : ∀ p : Q.E, Function.Surjective (mfderiv I' (𝓡 2) Q.proj p))
    (V : ChernSimons.OrientedVolumeN 2 (𝓡 2) S' o)
    (hP : Q.IsSmooth (𝓡 2) I I')
    (_A : Q.connections I I' hP) (η θ : (Q.connections I I' hP).direction) : ℝ :=
  Q.deRhamPairing I I' B hproj V η θ

end PrincipalBundle

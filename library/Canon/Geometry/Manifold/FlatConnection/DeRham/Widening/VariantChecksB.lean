import Canon.AlgebraicTopology.HQFT.XManifold
import Canon.Geometry.Manifold.ChernSimons.Form
import Canon.Geometry.Manifold.FlatConnection.Torsion
import Canon.Topology.VectorBundle.Flat
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

noncomputable section
universe u
namespace PrincipalBundle

open Bundle MulOpposite MeasureTheory Set
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H')

variable {S' : Type*} [TopologicalSpace S'] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S']
  [IsManifold (𝓡 2) ∞ S'] [MeasurableSpace S']
variable (Q : PrincipalBundle.{u} G S') [ChartedSpace H' Q.E] [IsManifold I' ∞ Q.E]
  {o : HQFT.ManifoldOrientation (𝓡 2) S'}
/-- The density of `B_*(η ∧ θ)` against `ν` at `x`: `B(η w₀, θ w₁) − B(η w₁, θ w₀)` on lifts `w`
(along the submersion `Q.proj`) of the chart frame at a point over `x`, over `ν_x` of the frame.
The point `p` over `x` is chosen with `Function.surjInv` applied to `Q.proj`. -/
def deRhamPairingDensityOld (B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G))
    (hproj : ∀ p : Q.E, Function.Surjective (mfderiv I' (𝓡 2) Q.proj p))
    (V : ChernSimons.OrientedVolumeN 2 (𝓡 2) S' o)
    (η θ : ∀ p : Q.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G) (x : S') : ℝ :=
  let p : Q.E := Function.surjInv (f := Q.proj) (fun y ↦ by
    obtain ⟨e, hy, -⟩ := Q.exists_trivialization y
    exact ⟨e.toOpenPartialHomeomorph.symm (y, 1), e.proj_symm_apply' hy⟩) x
  let w : Fin 2 → TangentSpace I' p := fun i ↦
    Function.surjInv (hproj p) (EuclideanSpace.single i 1)
  (B (η p (w 0)) (θ p (w 1)) - B (η p (w 1)) (θ p (w 0))) / V.ν x fun i ↦ EuclideanSpace.single i 1

/-- The de Rham model of `ω(B)`: `(η, θ) ↦ ∫_S B_*(η ∧ θ)` on `ad Q`-valued 1-forms, over a closed
(compact, boundaryless) oriented surface `S`.
It is defined as the integral over `x` of the density `B_*(η ∧ θ)` given above. -/
def deRhamPairingOld [CompactSpace S'] [BoundarylessManifold (𝓡 2) S']
    (B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G))
    (hproj : ∀ p : Q.E, Function.Surjective (mfderiv I' (𝓡 2) Q.proj p))
    (V : ChernSimons.OrientedVolumeN 2 (𝓡 2) S' o)
    (η θ : ∀ p : Q.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G) : ℝ :=
  ∫ x, Q.deRhamPairingDensityOld I I' B hproj V η θ x ∂V.μ

/-- The 2-form `Ω(B)` on the affine space `𝒜` of connections: on `T_A𝒜 = 𝒜¹(S; ad Q)` (the
direction of `𝒜`), `Ω(B)_A(η, θ) = ∫_S B_*(η ∧ θ)`, independent of `A`; `S` is a closed surface.
The connection argument `_A` is not used in the definition. -/
def atiyahBottFormOld [CompactSpace S'] [BoundarylessManifold (𝓡 2) S']
    (B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G))
    (hproj : ∀ p : Q.E, Function.Surjective (mfderiv I' (𝓡 2) Q.proj p))
    (V : ChernSimons.OrientedVolumeN 2 (𝓡 2) S' o)
    (hP : Q.IsSmooth (𝓡 2) I I')
    (_A : Q.connections I I' hP) (η θ : (Q.connections I I' hP).direction) : ℝ :=
  Q.deRhamPairingOld I I' B hproj V η θ

end PrincipalBundle

namespace PrincipalBundle.Sanity

open Bundle MulOpposite MeasureTheory Set Filter
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H')

variable {S' : Type*} [TopologicalSpace S'] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S']
  [IsManifold (𝓡 2) ∞ S'] [MeasurableSpace S'] [CompactSpace S'] [BoundarylessManifold (𝓡 2) S']
  (Q : PrincipalBundle.{u} G S')
  [ChartedSpace H' Q.E] [IsManifold I' ∞ Q.E] {o : HQFT.ManifoldOrientation (𝓡 2) S'}
  (B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G))
  (hproj : ∀ p : Q.E, Function.Surjective (mfderiv I' (𝓡 2) Q.proj p))
  (V : ChernSimons.OrientedVolumeN 2 (𝓡 2) S' o)

omit [CompleteSpace E] [FiniteDimensional ℝ E] [LieGroup I ∞ G] [FiniteDimensional ℝ E']
  [IsManifold I' ∞ Q.E] in
/-- As it stood:
`∫_S B_*(η ∧ η) = 0` for symmetric `B`: the pairing is alternating. -/
theorem deRhamPairing_self_old (hB : ∀ a b, B a b = B b a)
    (η : ∀ p : Q.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G) :
    Q.deRhamPairingOld I I' B hproj V η η = 0 := by
  have h : ∀ x, Q.deRhamPairingDensityOld I I' B hproj V η η x = 0 := fun x ↦ by
    simp only [PrincipalBundle.deRhamPairingDensityOld]
    rw [hB (η _ _) (η _ _), sub_self, zero_div]
  simp only [PrincipalBundle.deRhamPairingOld, h, integral_zero]

omit [CompleteSpace E] [FiniteDimensional ℝ E] [LieGroup I ∞ G] [FiniteDimensional ℝ E']
  [IsManifold I' ∞ Q.E] in
/-- As it stood:
`∫_S B_*(θ ∧ η) = −∫_S B_*(η ∧ θ)` for symmetric `B`. -/
theorem deRhamPairing_swap_old (hB : ∀ a b, B a b = B b a)
    (η θ : ∀ p : Q.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G) :
    Q.deRhamPairingOld I I' B hproj V θ η = -Q.deRhamPairingOld I I' B hproj V η θ := by
  have h : ∀ x, Q.deRhamPairingDensityOld I I' B hproj V θ η x =
      -Q.deRhamPairingDensityOld I I' B hproj V η θ x := fun x ↦ by
    simp only [PrincipalBundle.deRhamPairingDensityOld]
    rw [hB (θ _ _) (η _ _), hB (θ _ _) (η _ _)]
    ring
  unfold PrincipalBundle.deRhamPairingOld
  rw [← integral_neg]
  exact congrArg _ (funext h)

variable (hP : Q.IsSmooth (𝓡 2) I I')

omit [CompleteSpace E] [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- As it stood:
Translation invariance: `Ω(B)_A = Ω(B)_{A'}` for any two connections `A, A'`. -/
theorem atiyahBottForm_indep_old (A A' : Q.connections I I' hP)
    (η θ : (Q.connections I I' hP).direction) :
    Q.atiyahBottFormOld I I' B hproj V hP A η θ =
      Q.atiyahBottFormOld I I' B hproj V hP A' η θ :=
  rfl

/-- As it stood:
`Ω(B)_A(η, η) = 0` for symmetric `B`. -/
theorem atiyahBottForm_self_old (hB : ∀ a b, B a b = B b a) (A : Q.connections I I' hP)
    (η : (Q.connections I I' hP).direction) :
    Q.atiyahBottFormOld I I' B hproj V hP A η η = 0 :=
  deRhamPairing_self_old I I' Q B hproj V hB η

omit [CompleteSpace E] [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- As it stood:
Homogeneity: `Ω(B)_A(c • η, θ) = c * Ω(B)_A(η, θ)`. -/
theorem atiyahBottForm_smul_left_old (A : Q.connections I I' hP) (c : ℝ)
    (η θ : (Q.connections I I' hP).direction) :
    Q.atiyahBottFormOld I I' B hproj V hP A (c • η) θ =
      c * Q.atiyahBottFormOld I I' B hproj V hP A η θ := by
  have h : ∀ x, Q.deRhamPairingDensityOld I I' B hproj V (↑(c • η)) θ x =
      c * Q.deRhamPairingDensityOld I I' B hproj V η θ x := fun x ↦ by
    simp only [PrincipalBundle.deRhamPairingDensityOld, Submodule.coe_smul, Pi.smul_apply,
      FunLike.coe_smul, LinearMap.map_smul₂, smul_eq_mul]
    ring
  simp only [PrincipalBundle.atiyahBottFormOld, PrincipalBundle.deRhamPairingOld, h,
    integral_const_mul]

end PrincipalBundle.Sanity

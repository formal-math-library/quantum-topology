import Canon.Geometry.Manifold.ChernSimons.Connection
import Canon.Topology.FiberBundle.Associated
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.ContMDiffMap
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-!
# `Hₙ`-structures and differential `Hₙ`-structures

Orthonormal frames, reductions of the frame bundle along a homomorphism `ρ : G → O(n)`, and
their differential refinements by connections.

## Main definitions

* `OrthonormalFrameBundle`: the orthonormal frames of a Riemannian manifold.
* `HnStructure`, `HnManifold`: an `Hₙ`-structure and a manifold with one.
* `DifferentialHnStructure`: a connection lifting the Levi-Civita connection.
-/

open Bundle MulOpposite Manifold
open scoped ContDiff

noncomputable section

universe u

def Matrix.orthogonalGroup.toLinearIsometryEquiv (n : ℕ) :
    orthogonalGroup (Fin n) ℝ →*
      (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :=
  Unitary.linearIsometryEquiv.toMonoidHom.comp <| StarMonoidHom.toMonoidHom <| Unitary.map
    (({ toFun := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
        map_one' := map_one (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ))
        map_mul' := map_mul (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ))
        map_star' := map_star (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) }) :
      Matrix (Fin n) (Fin n) ℝ →⋆*
        (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))

namespace PrincipalBundle

variable {G : Type*} [Group G] [TopologicalSpace G] {B : Type*} [TopologicalSpace B]

def twist (φ : G ≃ₜ* G) (P : PrincipalBundle.{u} G B) : PrincipalBundle.{u} G B where
  E := P.E
  mulAction := MulAction.compHom P.E (MonoidHom.op φ.toMonoidHom)
  continuousSMul := @ContinuousSMul.mk _ _
    (MulAction.compHom P.E (MonoidHom.op φ.toMonoidHom)).toSMul _ _ <| by
    have h : Continuous (fun x : Gᵐᵒᵖ × P.E ↦ (MonoidHom.op φ.toMonoidHom x.1, x.2)) :=
      (continuous_op.comp (φ.continuous.comp continuous_unop)).fst'.prodMk continuous_snd
    exact P.continuousSMul.continuous_smul.comp h
  proj := P.proj
  proj_smul g p := P.proj_smul _ p
  exists_trivialization b := by
    obtain ⟨e, hb, he⟩ := P.exists_trivialization b
    refine ⟨e.transFiberHomeomorph φ.symm.toHomeomorph, hb, fun p hp g ↦ ?_⟩
    change φ.symm (e (op (φ g) • p)).2 = φ.symm (e p).2 * g
    simp only [he p hp, map_mul, ContinuousMulEquiv.symm_apply_apply]

end PrincipalBundle

variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H) (X : Type*) [TopologicalSpace X]
  [ChartedSpace H X] [RiemannianBundle (fun x : X ↦ TangentSpace I x)]

structure OrthonormalFrameBundle where
  proj : X
  frame : OrthonormalBasis (Fin n) ℝ (TangentSpace I proj)

namespace OrthonormalFrameBundle

variable {I X}

instance [IsManifold I 1 X]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) (fun x : X ↦ TangentSpace I x)] :
    TopologicalSpace (OrthonormalFrameBundle I X) :=
  TopologicalSpace.induced
    (fun b ↦ (b.proj, fun i ↦ (⟨b.proj, b.frame i⟩ : TangentBundle I X))) inferInstance

noncomputable def smul (b : OrthonormalFrameBundle I X) (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    OrthonormalFrameBundle I X :=
  ⟨b.proj, .ofRepr (b.frame.repr.trans (Matrix.orthogonalGroup.toLinearIsometryEquiv n A).symm)⟩

end OrthonormalFrameBundle

structure HnStructure {G : Type*} [Group G] [TopologicalSpace G]
    (ρ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ) [IsManifold I 1 X]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) (fun x : X ↦ TangentSpace I x)] where
  bundle : PrincipalBundle.{u} G X
  θ : OrthonormalFrameBundle I X ≃ₜ bundle.extendGroup ρ
  proj_θ : ∀ b, PrincipalBundle.extendGroup.proj (θ b) = b.proj
  θ_smul : ∀ b A, θ (b.smul A) = (θ b).smul A

structure HnManifold {G : Type*} [Group G] [TopologicalSpace G]
    (ρ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ) where
  carrier : Type u
  [topologicalSpace : TopologicalSpace carrier]
  [chartedSpace : ChartedSpace H carrier]
  [isManifold : IsManifold I ∞ carrier]
  [riemannianBundle : RiemannianBundle (fun x : carrier ↦ TangentSpace I x)]
  [isContMDiffRiemannianBundle : IsContMDiffRiemannianBundle I ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : carrier ↦ TangentSpace I x)]
  [isContinuousRiemannianBundle :
    IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) (fun x : carrier ↦ TangentSpace I x)]
  hnStructure : HnStructure.{u} I carrier ρ

namespace Matrix.orthogonalGroup

/-- The derivative at `1` of a homomorphism `ρ` from a Lie group to the orthogonal group, read as
a matrix: the entry `(j, i)` of `derivHom I_G ρ ξ` is the derivative of `g ↦ (ρ g) j i` along
`ξ`. -/
def derivHom {n : ℕ} {G : Type*} [Group G] [TopologicalSpace G] {E_G : Type*}
    [NormedAddCommGroup E_G] [NormedSpace ℝ E_G] {H_G : Type*} [TopologicalSpace H_G]
    (I_G : ModelWithCorners ℝ E_G H_G) [ChartedSpace H_G G]
    (ρ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ) (ξ : GroupLieAlgebra I_G G) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j i ↦
    @id ℝ (mfderiv I_G 𝓘(ℝ, ℝ) (fun g : G ↦ (ρ g : Matrix (Fin n) (Fin n) ℝ) j i) 1 ξ)

end Matrix.orthogonalGroup

/-- The orthonormal frame that an `Hₙ`-structure attaches to a point `p` of its principal bundle:
the one that `θ` sends to the class `[p, 1]`. -/
def HnStructure.frame {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H} {X : Type*}
    [TopologicalSpace X] [ChartedSpace H X] [RiemannianBundle (fun x : X ↦ TangentSpace I x)]
    [IsManifold I 1 X]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) (fun x : X ↦ TangentSpace I x)]
    {G : Type*} [Group G] [TopologicalSpace G] {ρ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ}
    (S : HnStructure.{u} I X ρ) (p : S.bundle.E) : OrthonormalFrameBundle I X :=
  S.θ.symm (PrincipalBundle.extendGroup.mk ρ (p, 1))

variable {I X}

/-- A **differential `Hₙ`-structure** on a Riemannian `n`-manifold `X`, relative to an
`Hₙ`-structure `S = (P, θ)` whose principal bundle is smooth: a connection `Θ` on `P` such that
`θ` carries the Levi-Civita connection of `X` to the connection which `Θ` induces on `ρ(P)`.

The isomorphism `θ` amounts to the equivariant map `p ↦ e(p) = S.frame p` from `P` to the
orthonormal frames, and the induced connection is the one whose pullback to `P` is `dρ ∘ Θ`. In
the frame `e(p)` the Levi-Civita connection `∇` has the form `ω_{ji} = ⟨e_j, ∇ e_i⟩`, so the
condition says `∇ e_i = ∑ j, dρ(Θ)_{ji} e_j`. It is written by pairing with a vector field `Y`:
`d⟨e_i, Y⟩ = ⟨e_i, ∇ Y⟩ + ∑ j, dρ(Θ)_{ji} ⟨e_j, Y⟩`, along every tangent vector of `P`.

See more: freed-hopkins-reflection-positivity-invertible-phases p.15
See more: freed-hopkins-reflection-positivity-invertible-phases p.15
Convention: a Lie group homomorphism is smooth (`_hρ`), P is a smooth bundle and θ is smooth, meaning the frames depend smoothly on the point of P; connections are one-forms on P; connection forms on frames are ω_ji = ⟨e_j, ∇e_i⟩, for the right action. -/
structure DifferentialHnStructure [IsManifold I ∞ X]
    [IsContMDiffRiemannianBundle I ∞ (EuclideanSpace ℝ (Fin n)) (fun x : X ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) (fun x : X ↦ TangentSpace I x)]
    {G : Type*} [Group G] [TopologicalSpace G] {E_G : Type*} [NormedAddCommGroup E_G]
    [NormedSpace ℝ E_G] {H_G : Type*} [TopologicalSpace H_G] (I_G : ModelWithCorners ℝ E_G H_G)
    [ChartedSpace H_G G] [LieGroup I_G ∞ G] {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H')
    {ρ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ}
    (_hρ : ∀ j i, ContMDiff I_G 𝓘(ℝ, ℝ) ∞ fun g : G ↦ (ρ g : Matrix (Fin n) (Fin n) ℝ) j i)
    (S : HnStructure.{u} I X ρ) [ChartedSpace H' S.bundle.E] [IsManifold I' ∞ S.bundle.E]
    (hP : S.bundle.IsSmooth I I_G I') where
  /-- The connection, as a one-form on the principal bundle. -/
  connectionForm : ∀ p : S.bundle.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I_G G
  /-- It is a connection on the principal bundle. -/
  isConnection : S.bundle.IsConnection I_G I' hP connectionForm
  /-- The frames which `θ` attaches to the points of the bundle depend smoothly on them. -/
  contMDiff_frame : ∀ i, ContMDiff I' I.tangent ∞ fun p : S.bundle.E ↦
    (⟨(S.frame p).proj, (S.frame p).frame i⟩ : TangentBundle I X)
  /-- `θ` carries the Levi-Civita connection to the connection induced by the form. -/
  map_leviCivita :
    haveI : IsContMDiffRiemannianBundle I 1 (EuclideanSpace ℝ (Fin n))
        (fun x : X ↦ TangentSpace I x) := .of_le (n := ∞) (by simp)
    ∃ cov : CovariantDerivative I (EuclideanSpace ℝ (Fin n)) (fun x : X ↦ TangentSpace I x),
      cov.torsion = 0 ∧ cov.IsMetricCompatible ∧
      ∀ (i : Fin n) (p : S.bundle.E) (v : TangentSpace I' p) (Y : (x : X) → TangentSpace I x),
        MDiffAt (T% Y) (S.frame p).proj →
          mfderiv I' 𝓘(ℝ, ℝ)
              (fun q ↦ inner ℝ ((S.frame q).frame i) (Y (S.frame q).proj)) p v =
            inner ℝ ((S.frame p).frame i)
                (cov Y (S.frame p).proj (mfderiv I' I (fun q ↦ (S.frame q).proj) p v)) +
              ∑ j, Matrix.orthogonalGroup.derivHom I_G ρ (connectionForm p v) j i *
                inner ℝ ((S.frame p).frame j) (Y (S.frame p).proj)

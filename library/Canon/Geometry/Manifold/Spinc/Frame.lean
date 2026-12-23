import Canon.LinearAlgebra.CliffordAlgebra.SpinRepresentationData
import Canon.Manifold.FrameCalculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Geometry.Manifold.MFDeriv.Basic


open scoped BigOperators Manifold

noncomputable section

namespace SpincFrame

def pauli : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def cliffordMul (b : OrthonormalBasis (Fin 3) ℝ V) : V →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun v := ∑ j, b.repr v j • (-Complex.I • pauli j)
  map_add' v w := by
    simp only [map_add, PiLp.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r v := by
    simp only [map_smul, PiLp.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum,
      RingHom.id_apply]

open scoped TensorProduct ContDiff InnerProductSpace
open InnerProductSpace Manifold

variable {n : ℕ} {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]

/-- Clifford multiplication by the vector `v` of `ℝⁿ` on `S`, for a spin representation `ρ` whose
module is identified with `S` by `U`: the action of `1 ⊗ v` in `ρ`, carried over by `U`. -/
def cliffordOp (ρ : SpinRepresentation (EuclideanSpace ℝ (Fin n))) (U : ρ.Δ ≃ₗ[ℂ] S)
    (v : EuclideanSpace ℝ (Fin n)) : S →ₗ[ℂ] S :=
  U.toLinearMap ∘ₗ
    ρ.clifford (1 ⊗ₜ CliffordAlgebra.ι (negNormSq (EuclideanSpace ℝ (Fin n))) v) ∘ₗ
      U.symm.toLinearMap

/-- The spin representation `ρ` is unitary for the inner product that `U` gives to its module:
every vector of `ℝⁿ` acts by a skew-adjoint operator. -/
def IsUnitarySpinModel (ρ : SpinRepresentation (EuclideanSpace ℝ (Fin n))) (U : ρ.Δ ≃ₗ[ℂ] S) :
    Prop :=
  ∀ (v : EuclideanSpace ℝ (Fin n)) (s t : S),
    ⟪cliffordOp ρ U v s, t⟫_ℂ = -⟪s, cliffordOp ρ U v t⟫_ℂ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {e : Fin n → (x : M) → TangentSpace I x}

/-- The covariant derivative on spinors of the Clifford connection that the Levi-Civita
connection and a connection `A` on the `U(1)`-bundle of a spin-c structure induce, written in a
frame. At the point `x` and the tangent vector `X` its value on the spinor field `ψ` is
`dψ X + 1/2 ∑_{i < j} ω_ij X • c (e i) (c (e j) (ψ x)) + 1/2 (i a X) • ψ x`. Here `e` is the
frame, `ω_ij X = g (∇_X (e i), e j)` are the Levi-Civita connection forms of the metric `g` for
which `e` is orthonormal (the value on `e k` is `Manifold.frameLeviCivitaCoeff he k i j`: the direction is the first index), `c` is
Clifford multiplication in the unitary spin representation `ρ`, and `i a` is the pullback of `A`
by a section.

See more: bohn-intro-sw-3-manifolds p.13
See more: bohn-intro-sw-3-manifolds p.174
See more: bohn-intro-sw-3-manifolds p.12
See more: bohn-intro-sw-3-manifolds p.174
Convention: `M` is the open set on which the frame and the section are given, the metric is the one for which the frame is orthonormal, the imaginary-valued form `A_α` is given by the real form `a` with `A_α = i a`, and the module of `ρ` is identified with an inner product space `S` by `U`; where `ψ` is not differentiable `dψ` is `0`. -/
def spincDerivative (he : IsLocalFrameOn I E ∞ e Set.univ)
    (ρ : SpinRepresentation (EuclideanSpace ℝ (Fin n))) (U : ρ.Δ ≃ₗ[ℂ] S)
    (_hU : IsUnitarySpinModel ρ U) (a : (x : M) → TangentSpace I x →L[ℝ] ℝ) (ψ : M → S) (x : M) :
    TangentSpace I x →ₗ[ℝ] S :=
  let dψ : TangentSpace I x →L[ℝ] S := mfderiv I 𝓘(ℝ, S) ψ x
  let c (i : Fin n) := cliffordOp ρ U (EuclideanSpace.single i 1)
  let conn (i j : Fin n) : TangentSpace I x →ₗ[ℝ] ℝ :=
    ∑ k, frameLeviCivitaCoeff he k i j x • he.coeff k x
  dψ.toLinearMap + (1 / 2 : ℝ) • ∑ i, ∑ j with i < j, (conn i j).smulRight (c i (c j (ψ x)))
    + (1 / 2 : ℝ) • (a x).toLinearMap.smulRight (Complex.I • ψ x)

end SpincFrame

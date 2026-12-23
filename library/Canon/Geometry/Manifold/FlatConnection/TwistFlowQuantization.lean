import Canon.Geometry.Manifold.ChernSimons.WZWExtended
import Canon.Geometry.Manifold.Teichmuller.TwistFlow
import Canon.Topology.Knot.LinkingNumber
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.RingTheory.Polynomial.Chebyshev
import Canon.Skein.MultiCurve.DehnThurston
import Mathlib.Algebra.RingQuot
import Canon.Skein.CharacterVariety.Trace
import Canon.Skein.Curves
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Canon.Geometry.Manifold.FlatConnection.SUnModuli


open MeasureTheory Bundle VectorField
open scoped Manifold ContDiff Real Quaternion

noncomputable section

namespace FlatConnection

variable {Γ : Type*} [Group Γ]

/-- The trace-angle function `ρ ↦ arccos (½ tr ρ(γ)) / π` of a conjugacy class `γ`, on the
representations in `SU(2)` up to conjugation. -/
def traceAngleFunction (γ : ConjClasses Γ) : CharacterVariety.HomQuotient Γ (unitary ℍ[ℝ]) → ℝ :=
  CharacterVariety.invariantFunctionOfConjClass
    (fun q : unitary ℍ[ℝ] => Real.arccos (q : ℍ[ℝ]).re / π) (fun g x => by
      have hc : ∀ a b : ℍ[ℝ], (a * b).re = (b * a).re := fun a b => by
        simp only [Quaternion.re_mul]; ring
      have h : ((g * x * g⁻¹ : unitary ℍ[ℝ]) : ℍ[ℝ]).re = (x : ℍ[ℝ]).re := by
        rw [← Unitary.star_eq_inv, Submonoid.coe_mul, Submonoid.coe_mul, Unitary.coe_star, hc,
          ← mul_assoc, Unitary.coe_star_mul_self, one_mul]
      rw [h]) γ

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- `φ` is the flow of the Hamiltonian vector field of `F`. -/
def IsHamiltonianFlow [IsManifold I ∞ M] (sω : SymplecticForm I M) (F : M → ℝ)
    (φ : ℝ → M → M) : Prop :=
  ∀ x, φ 0 x = x ∧ IsMIntegralCurve (fun t => φ t x) (sω.hamiltonianVectorField F)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S]

/-- The flat connections on the trivial `SU(2)`-bundle over the surface `S`: `da + a ∧ a = 0`. -/
def suTwoFlatForms : Set (suTwoForms (𝓡 2) S) :=
  {a | ∀ X Y : Π x : S, TangentSpace (𝓡 2) x,
    ContMDiff (𝓡 2) (𝓡 2).tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 2) S)) →
    ContMDiff (𝓡 2) (𝓡 2).tangent ∞ (fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 2) S)) → ∀ x,
    (id (mfderiv (𝓡 2) 𝓘(ℝ, ℍ[ℝ]) (fun y => a.1 y (Y y)) x (X x)) : ℍ[ℝ]) -
      (id (mfderiv (𝓡 2) 𝓘(ℝ, ℍ[ℝ]) (fun y => a.1 y (X y)) x (Y x)) : ℍ[ℝ]) -
      a.1 x (mlieBracket (𝓡 2) X Y x) + (a.1 x (X x) * a.1 x (Y x) - a.1 x (Y x) * a.1 x (X x)) = 0}

/-- The prequantum line bundle over the moduli space of the torus: the quotient of `ℝ² × ℂ` by the
translations by `2ℤ²` and the sign. -/
def TorusPrequantumBundle : Type :=
  Quot fun p q : ℝ × ℝ × ℂ =>
    (∃ m n : ℤ, q = (p.1 + 2 * m, p.2.1 + 2 * n,
      Complex.exp (π * Complex.I * (p.1 * n - p.2.1 * m)) * p.2.2)) ∨ q = (-p.1, -p.2.1, p.2.2)

/-- The connection form `2πi/4 (α dβ - β dα)`. -/
def torusConnectionForm (p v : ℝ × ℝ) : ℂ :=
  2 * π * Complex.I / 4 * (p.1 * v.2 - p.2 * v.1)

end FlatConnection

namespace Manifold

section Operators

variable {M : Type*} {L : M → Type*} [∀ x, AddCommGroup (L x)] [∀ x, Module ℂ (L x)]

/-- The operator `(Ψᵗ s)(ρ) = Φᵗ (s (Φ⁻ᵗ ρ))` on sections of a flow `Φ` that is lifted to a line
bundle by `T`. -/
def flowPullback (φ : ℝ → M → M) (T : Π t ρ, L (φ (-t) ρ) →ₗ[ℂ] L ρ) (t : ℝ) :
    (Π ρ, L ρ) →ₗ[ℂ] Π ρ, L ρ where
  toFun s ρ := T t ρ (s (φ (-t) ρ))
  map_add' s s' := funext fun ρ => by simp only [Pi.add_apply, map_add]
  map_smul' c s := funext fun ρ => by simp only [Pi.smul_apply, map_smul, RingHom.id_apply]

/-- The operator `Ψ^{1/2} + Ψ^{-1/2}` on sections. -/
def curveOperator (φ : ℝ → M → M) (T : Π t ρ, L (φ (-t) ρ) →ₗ[ℂ] L ρ) :
    (Π ρ, L ρ) →ₗ[ℂ] Π ρ, L ρ :=
  flowPullback φ T (1 / 2) + flowPullback φ T (-(1 / 2))

open Classical in
/-- The trace of the operator `(O s)(ρ) = K ρ (s (f ρ))` on sections, by its kernel on the diagonal:
the integral of `tr K` over the fixed points of `f`. It is `0` if these have measure zero, so it is
not the flat trace of Atiyah and Bott, which counts isolated fixed points. -/
def kernelTrace [MeasurableSpace M] (μ : Measure M) (f : M → M) (K : Π ρ, L (f ρ) →ₗ[ℂ] L ρ) : ℂ :=
  ∫ ρ, (if h : f ρ = ρ then
    LinearMap.trace ℂ (L ρ) (@Eq.rec M (f ρ) (fun y _ => L y →ₗ[ℂ] L ρ) (K ρ) ρ h) else 0) ∂μ

end Operators

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {L : M → Type*} [TopologicalSpace (TotalSpace ℂ L)]
  [∀ x, NormedAddCommGroup (L x)] [∀ x, InnerProductSpace ℂ (L x)] [FiberBundle ℂ L]
  [VectorBundle ℝ ℂ L] [ContMDiffVectorBundle ∞ ℂ L I]

/-- Let `flow` be the Hamiltonian flow of the smooth function `F` on the symplectic manifold
`(M, ω)`, and let `L` be a prequantum line bundle: its curvature is the symplectic form. The maps
`transport t ρ`, from the fibre of `L` over `flow (-t) ρ` to the fibre over `ρ`, are the **lift of
the flow to `L`** if they are parallel transport along the orbits.

This means that they are isometric, that the operators `s ↦ transport t (s ∘ flow (-t))` on sections
form a one-parameter group, and that its derivative at `t = 0` is `-∇_X` for the Hamiltonian vector
field `X` of `F`.

See more: standard textbooks
See more: marche-sqrt-minus-one p.3
Convention: signs as in the example of the source: the vector field `X` of `F` has `ω(X, ·) = -dF`, so it is the one that the library gives to `-F`, and `L` has curvature `2πi ω`. `M` is any manifold; for a trace-angle function it is the part of the moduli space where the function is smooth. -/
structure PrequantumFlowLift [FiniteDimensional ℝ E]
    {Ω : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} (P : PrequantumConnection I L Ω)
    {sω : SymplecticForm I M} {F : M → ℝ} {flow : ℝ → M → M}
    (hflow : FlatConnection.IsHamiltonianFlow sω (-F) flow)
    (transport : Π t ρ, L (flow (-t) ρ) →ₗ[ℂ] L ρ) : Prop where
  contMDiff : ContMDiff I 𝓘(ℝ, ℝ) ∞ F
  /-- The curvature of `L` is `2πi ω`. -/
  curvature_eq (s : Π x, L x) (Y Z : Π x : M, TangentSpace I x) :
    ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞ (fun x => TotalSpace.mk' ℂ x (s x)) → CMDiff ∞ (T% Y) →
    CMDiff ∞ (T% Z) → ∀ x, P.cov (fun y => P.cov s y (Z y)) x (Y x) -
      P.cov (fun y => P.cov s y (Y y)) x (Z x) - P.cov s x (mlieBracket I Y Z x) =
        (2 * π * Complex.I * sω.toFun x ![Y x, Z x]) • s x
  norm_transport : ∀ t ρ v, ‖transport t ρ v‖ = ‖v‖
  flowPullback_add : ∀ s t, flowPullback flow transport (s + t) =
    flowPullback flow transport s ∘ₗ flowPullback flow transport t
  hasDerivAt_flowPullback : ∀ s : Π x, L x,
    ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞ (fun x => TotalSpace.mk' ℂ x (s x)) → ∀ ρ,
    HasDerivAt (fun t => flowPullback flow transport t s ρ)
      (-P.cov s ρ (sω.hamiltonianVectorField (-F) ρ)) 0

end Manifold

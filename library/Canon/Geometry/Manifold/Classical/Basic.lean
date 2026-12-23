import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Topology.VectorBundle.Riemannian

open Set Bundle
open scoped Manifold ContDiff

namespace Manifold

abbrev EuclideanChart (M : Type*) [TopologicalSpace M] (n : ℕ) :=
  OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))

structure IsTopologicalManifold (n : ℕ) (M : Type*) [TopologicalSpace M] : Prop where
  t2Space : T2Space M
  secondCountableTopology : SecondCountableTopology M
  exists_chart : ∀ p : M, ∃ e : EuclideanChart M n, p ∈ e.source

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable (M) in
class IsSmoothManifold : Prop extends IsManifold I ∞ M where
  t2Space : T2Space M
  secondCountableTopology : SecondCountableTopology M

section Fields

variable [IsManifold I 1 M]

def IsSmoothVectorFieldOn (X : Π p : M, TangentSpace I p) (U : Set M) : Prop :=
  ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞ (fun p ↦ TotalSpace.mk' E p (X p) : M → TangentBundle I M) U

def IsSmoothCovectorFieldOn (θ : Π p : M, Module.Dual ℝ (TangentSpace I p)) (U : Set M) : Prop :=
  ∀ V ⊆ U, IsOpen V → ∀ X : Π p : M, TangentSpace I p, IsSmoothVectorFieldOn I X V →
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun p ↦ θ p (X p)) V

def IsSmoothTensorFieldOn (r s : ℕ)
    (t : Π p : M, MultilinearMap ℝ (fun _ : Fin r ↦ TangentSpace I p)
      (MultilinearMap ℝ (fun _ : Fin s ↦ Module.Dual ℝ (TangentSpace I p)) ℝ))
    (U : Set M) : Prop :=
  ∀ V ⊆ U, IsOpen V → ∀ X : Fin r → Π p : M, TangentSpace I p,
    (∀ i, IsSmoothVectorFieldOn I (X i) V) →
    ∀ θ : Fin s → Π p : M, Module.Dual ℝ (TangentSpace I p),
    (∀ j, IsSmoothCovectorFieldOn I (θ j) V) →
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun p ↦ t p (fun i ↦ X i p) (fun j ↦ θ j p)) V

end Fields

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] (J : ModelWithCorners ℝ E' H')
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

structure IsRiemannianIsometry [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)] (f : M ≃ N) : Prop where
  contMDiff : ContMDiff I J ∞ f
  contMDiff_symm : ContMDiff J I ∞ f.symm
  inner_mfderiv : ∀ (x : M) (v w : TangentSpace I x),
    (RiemannianBundle.g (E := fun y : N ↦ TangentSpace J y)).inner (f x)
        (mfderiv I J f x v) (mfderiv I J f x w) =
      (RiemannianBundle.g (E := fun x : M ↦ TangentSpace I x)).inner x v w

variable (M) in
def smoothIsometryGroup [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)] :
    Subgroup (Equiv.Perm M) where
  carrier := {φ | IsRiemannianIsometry I I φ}
  one_mem' := ⟨contMDiff_id, contMDiff_id, fun x v w ↦ by rw [Equiv.Perm.coe_one, mfderiv_id]; rfl⟩
  mul_mem' {φ ψ} hφ hψ := by
    have hφ : IsRiemannianIsometry I I φ := hφ
    have hψ : IsRiemannianIsometry I I ψ := hψ
    have hn : (∞ : WithTop ℕ∞) ≠ 0 := WithTop.coe_ne_zero.2 ENat.top_ne_zero
    refine ⟨hφ.contMDiff.comp hψ.contMDiff, hψ.contMDiff_symm.comp hφ.contMDiff_symm,
      fun x v w ↦ ?_⟩
    rw [Equiv.Perm.coe_mul, mfderiv_comp x (hφ.contMDiff.mdifferentiable hn (ψ x))
      (hψ.contMDiff.mdifferentiable hn x)]
    exact (hφ.inner_mfderiv (ψ x) _ _).trans (hψ.inner_mfderiv x v w)
  inv_mem' {φ} hφ := by
    have hφ : IsRiemannianIsometry I I φ := hφ
    have hn : (∞ : WithTop ℕ∞) ≠ 0 := WithTop.coe_ne_zero.2 ENat.top_ne_zero
    refine ⟨hφ.contMDiff_symm, hφ.contMDiff, fun x v w ↦ ?_⟩
    rw [Equiv.Perm.coe_inv]
    have hc := mfderiv_comp x (hφ.contMDiff.mdifferentiable hn (φ.symm x))
      (hφ.contMDiff_symm.mdifferentiable hn x)
    rw [φ.self_comp_symm, mfderiv_id] at hc
    have hv : ∀ u : TangentSpace I x, mfderiv I I φ (φ.symm x) (mfderiv I I φ.symm x u) = u :=
      fun u ↦ (DFunLike.congr_fun hc u).symm
    rw [← hφ.inner_mfderiv (φ.symm x), hv, hv, Equiv.apply_symm_apply]

variable (M) in
def IsHomogeneousRiemannian [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)] :
    Prop :=
  MulAction.IsPretransitive (smoothIsometryGroup I M) M

end Manifold

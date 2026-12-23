import Canon.Geometry.Manifold.Classical.Basic
import Canon.Geometry.Manifold.Complex
import Canon.Geometry.Manifold.Riemannian.Symmetric
import Canon.Topology.VectorBundle.Complex
import Mathlib.Algebra.Lie.Semisimple.Defs
import Mathlib.Geometry.Manifold.GroupLieAlgebra


open Bundle Manifold
open scoped Manifold ContDiff

section LieGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (G : Type*) [Group G] [TopologicalSpace G] [ChartedSpace H G]

class RealLieGroup : Prop extends LieGroup I ∞ G, IsSmoothManifold I G

variable [RealLieGroup I G] [CompleteSpace E] in
def IsAdjointLieGroup : Prop :=
  letI : LieGroup I (minSmoothness ℝ 3) G :=
    LieGroup.of_le (n := ∞) (by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out)
  ConnectedSpace G ∧ LieAlgebra.IsSemisimple ℝ (GroupLieAlgebra I G) ∧ Subgroup.center G = ⊥

end LieGroup

namespace LinearMap

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

def hermitianRealPart (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) : LinearMap.BilinForm ℝ V :=
  LinearMap.mk₂ ℝ (fun u v ↦ (B v u).re)
    (fun u₁ u₂ v ↦ by simp only [map_add, Complex.add_re])
    (fun r u v ↦ by
      change (B v ((r : ℂ) • u)).re = r * (B v u).re
      rw [map_smul, smul_eq_mul, Complex.re_ofReal_mul])
    (fun u v₁ v₂ ↦ by simp only [map_add, LinearMap.add_apply, Complex.add_re])
    (fun r u v ↦ by
      change (B ((r : ℂ) • v) u).re = r * (B v u).re
      rw [LinearMap.map_smulₛₗ₂, Complex.conj_ofReal, smul_eq_mul, Complex.re_ofReal_mul])

def hermitianImagPart (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) : LinearMap.BilinForm ℝ V :=
  LinearMap.mk₂ ℝ (fun u v ↦ -(B v u).im)
    (fun u₁ u₂ v ↦ by simp only [map_add, Complex.add_im, neg_add])
    (fun r u v ↦ by
      change -(B v ((r : ℂ) • u)).im = r * -(B v u).im
      rw [map_smul, smul_eq_mul, Complex.im_ofReal_mul, mul_neg])
    (fun u v₁ v₂ ↦ by simp only [map_add, LinearMap.add_apply, Complex.add_im, neg_add])
    (fun r u v ↦ by
      change -(B ((r : ℂ) • v) u).im = r * -(B v u).im
      rw [LinearMap.map_smulₛₗ₂, Complex.conj_ofReal, smul_eq_mul, Complex.im_ofReal_mul, mul_neg])

end LinearMap

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

def IsHermitianMetric (J : ComplexStructure E (fun x : M ↦ TangentSpace I x)) : Prop :=
  ∀ (x : M) (v w : TangentSpace I x),
    (RiemannianBundle.g (E := fun x : M ↦ TangentSpace I x)).inner x (J.toFun x v) (J.toFun x w) =
      (RiemannianBundle.g (E := fun x : M ↦ TangentSpace I x)).inner x v w

end Manifold

section HermitianManifold

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  (M : Type*) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

class IsHermitianManifold : Prop extends ComplexManifold E M,
    IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) where
  inner_I_smul (x : M) (v w : E) :
    (RiemannianBundle.g (E := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)).inner x (Complex.I • v : E)
        (Complex.I • w : E) =
      (RiemannianBundle.g (E := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)).inner x v w

def ComplexManifold.holomorphicIsometryGroup : Subgroup (Equiv.Perm M) where
  carrier := {φ | φ ∈ smoothIsometryGroup 𝓘(ℝ, E) M ∧ MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E) φ ∧
    MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E) φ.symm}
  one_mem' := ⟨(smoothIsometryGroup 𝓘(ℝ, E) M).one_mem, mdifferentiable_id, mdifferentiable_id⟩
  mul_mem' hφ hψ := ⟨(smoothIsometryGroup 𝓘(ℝ, E) M).mul_mem hφ.1 hψ.1, hφ.2.1.comp hψ.2.1,
    hψ.2.2.comp hφ.2.2⟩
  inv_mem' hφ := ⟨(smoothIsometryGroup 𝓘(ℝ, E) M).inv_mem hφ.1, hφ.2.2, hφ.2.1⟩

def IsHermitianSymmetricSpace : Prop :=
  IsHermitianManifold E M ∧ ConnectedSpace M ∧
    (∀ x y : M, ∃ φ ∈ ComplexManifold.holomorphicIsometryGroup E M, φ x = y) ∧
    ∃ p : M, ∃ s ∈ ComplexManifold.holomorphicIsometryGroup E M, IsSymmetryAt 𝓘(ℝ, E) p s

end HermitianManifold

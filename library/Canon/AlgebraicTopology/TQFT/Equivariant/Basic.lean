import Canon.Geometry.Manifold.MorseTheory.Fiberwise
import Canon.Geometry.Manifold.Bordism.OpenClosed
import Canon.AlgebraicTopology.TQFT.CobordismHypothesis
import Canon.Geometry.Manifold.Bordism.DisjointUnion
import Canon.RingTheory.Frobenius.Comultiplication
import Canon.AlgebraicTopology.TQFT.HilbertSpaceCat
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.Widesubcategory
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.IntegralCurve.Basic
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.Topology.Algebra.LinearMapCompletion
import Canon.AlgebraicTopology.EilenbergMacLane.KG1
import Canon.AlgebraicTopology.HQFT.Basic
import Canon.Topology.FiberBundle.Principal
import Canon.RingTheory.GradedAlgebra.GroupGraded
import Mathlib.LinearAlgebra.Coevaluation


open CategoryTheory TensorProduct

universe u v w

noncomputable section

namespace PrincipalBundle

variable (G : Type v) [Group G] [TopologicalSpace G] [ContinuousMul G]

def product (B : Type u) [TopologicalSpace B] : PrincipalBundle.{max u v} G B :=
  letI : MulAction Gᵐᵒᵖ (B × G) :=
    { smul a x := (x.1, x.2 * a.unop)
      one_smul x := Prod.ext rfl (mul_one x.2)
      mul_smul a b x := Prod.ext rfl (mul_assoc _ _ _).symm }
  haveI : ContinuousSMul Gᵐᵒᵖ (B × G) := ⟨(continuous_fst.comp continuous_snd).prodMk
    ((continuous_snd.comp continuous_snd).mul (MulOpposite.continuous_unop.comp continuous_fst))⟩
  { E := B × G
    proj := Prod.fst
    proj_smul := fun _ _ => rfl
    exists_trivialization := fun _ => ⟨
      { toOpenPartialHomeomorph := (Homeomorph.refl (B × G)).toOpenPartialHomeomorph
        baseSet := Set.univ
        open_baseSet := isOpen_univ
        source_eq := by simp only [Homeomorph.toOpenPartialHomeomorph_source]; rfl
        target_eq := by simp only [Homeomorph.toOpenPartialHomeomorph_target, Set.univ_prod_univ]
        proj_toFun := fun _ _ => rfl }, trivial, fun _ _ _ => rfl⟩ }

end PrincipalBundle

namespace ClosedOrientedManifold

variable (G : Type*) [Group G] [TopologicalSpace G]

structure WithGBundle [DiscreteTopology G] (n : ℕ) where
  toManifold : ClosedOrientedManifold.{u} n
  bundle : PrincipalBundle.{u} G toManifold

variable {G} in
structure Cobordism.WithGBundle [DiscreteTopology G] {n : ℕ} (P₀ P₁ : WithGBundle.{u} G n)
    extends Cobordism P₀.toManifold P₁.toManifold where
  bundle : PrincipalBundle.{u} G W
  mapIn : C(P₀.bundle.E, bundle.E)
  mapOut : C(P₁.bundle.E, bundle.E)
  proj_mapIn : ∀ p, bundle.proj (mapIn p) = inclIn (P₀.bundle.proj p)
  proj_mapOut : ∀ p, bundle.proj (mapOut p) = inclOut (P₁.bundle.proj p)
  mapIn_smul : ∀ (g : Gᵐᵒᵖ) p, mapIn (g • p) = g • mapIn p
  mapOut_smul : ∀ (g : Gᵐᵒᵖ) p, mapOut (g • p) = g • mapOut p

section Trivial

variable (G : Type u) [Group G] [TopologicalSpace G] [DiscreteTopology G] {n : ℕ}

def WithGBundle.trivial (Y : ClosedOrientedManifold.{u} n) : WithGBundle.{u} G n :=
  ⟨Y, PrincipalBundle.product G Y⟩

def Cobordism.WithGBundle.trivial {Y₀ Y₁ : ClosedOrientedManifold.{u} n} (W : Cobordism Y₀ Y₁) :
    Cobordism.WithGBundle (WithGBundle.trivial G Y₀) (WithGBundle.trivial G Y₁) where
  toCobordism := W
  bundle := PrincipalBundle.product G W.W
  mapIn := ⟨fun p : Y₀ × G => (W.inclIn p.1, p.2),
    (W.isSmoothEmbedding_inclIn.isEmbedding.continuous.comp continuous_fst).prodMk continuous_snd⟩
  mapOut := ⟨fun p : Y₁ × G => (W.inclOut p.1, p.2),
    (W.isSmoothEmbedding_inclOut.isEmbedding.continuous.comp continuous_fst).prodMk continuous_snd⟩
  proj_mapIn _ := rfl
  proj_mapOut _ := rfl
  mapIn_smul _ _ := rfl
  mapOut_smul _ _ := rfl

end Trivial

end ClosedOrientedManifold

namespace GroupGrading

variable {G K L : Type*} [Group G] [CommRing K] [Ring L] [Algebra K L]

structure ConjAction (𝒜 : G → Submodule K L) where
  toMonoidHom : G →* L ≃ₐ[K] L
  map_mem : ∀ (h g : G) ⦃a : L⦄, a ∈ 𝒜 g → toMonoidHom h a ∈ 𝒜 (h * g * h⁻¹)

def tracePairing {𝒜 : G → Submodule K L}
    (hmul : ∀ ⦃α β : G⦄ ⦃a b : L⦄, a ∈ 𝒜 α → b ∈ 𝒜 β → a * b ∈ 𝒜 (α * β))
    (θ : 𝒜 1 →ₗ[K] K) (g : G) : 𝒜 g →ₗ[K] 𝒜 g⁻¹ →ₗ[K] K :=
  LinearMap.mk₂ K (fun a b => θ ⟨a * b, mul_inv_cancel g ▸ hmul a.2 b.2⟩)
    (fun a a' b => by
      rw [← map_add]; congr 1; ext; simp only [Submodule.coe_add, add_mul, AddMemClass.mk_add_mk])
    (fun c a b => by
      rw [← map_smul]; congr 1; ext
      simp only [SetLike.val_smul, Algebra.smul_mul_assoc, SetLike.mk_smul_mk])
    (fun a b b' => by
      rw [← map_add]; congr 1; ext; simp only [Submodule.coe_add, mul_add, AddMemClass.mk_add_mk])
    (fun c a b => by
      rw [← map_smul]; congr 1; ext
      simp only [SetLike.val_smul, Algebra.mul_smul_comm, SetLike.mk_smul_mk])

def IsNondegenerateTrace {𝒜 : G → Submodule K L}
    (hmul : ∀ ⦃α β : G⦄ ⦃a b : L⦄, a ∈ 𝒜 α → b ∈ 𝒜 β → a * b ∈ 𝒜 (α * β))
    (θ : 𝒜 1 →ₗ[K] K) : Prop :=
  ∀ g, (tracePairing hmul θ g).IsPerfPair

def dualityElement {K : Type*} [Field K] [Algebra K L] {𝒜 : G → Submodule K L}
    (hmul : ∀ ⦃α β : G⦄ ⦃a b : L⦄, a ∈ 𝒜 α → b ∈ 𝒜 β → a * b ∈ 𝒜 (α * β))
    (θ : 𝒜 1 →ₗ[K] K) (g : G) [(tracePairing hmul θ g).IsPerfPair]
    [FiniteDimensional K (𝒜 g)] : 𝒜 g ⊗[K] 𝒜 g⁻¹ :=
  TensorProduct.map LinearMap.id (tracePairing hmul θ g).flip.toPerfPair.symm.toLinearMap
    (coevaluation K (𝒜 g) 1)

end GroupGrading

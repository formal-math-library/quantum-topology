import Canon.Algebra.Vertex.Virasoro.Basic
import Canon.CategoryTheory.Monoidal.Fusion.QuasiFrobenius
import Mathlib.RingTheory.Binomial


open CategoryTheory VertexOperator MonoidalCategory

noncomputable section

universe u

structure VertexOperatorAlgebra (V : Type u) [AddCommGroup V] [Module ℂ V] where
  vacuum : V
  Y : V →ₗ[ℂ] VertexOperator ℂ V
  conformalVector : V
  centralCharge : ℂ
  vacuum_ne_zero : vacuum ≠ 0
  ncoeff_Y_vacuum : ∀ n : ℤ, ncoeff (Y vacuum) n = if n = -1 then 1 else 0
  ncoeff_neg_one_vacuum : ∀ a : V, ncoeff (Y a) (-1) vacuum = a
  ncoeff_vacuum_of_nonneg : ∀ (a : V) (n : ℤ), 0 ≤ n → ncoeff (Y a) n vacuum = 0
  locality : ∀ a b : V, ∃ N : ℕ, ∀ m n : ℤ, ∑ i ∈ Finset.range (N + 1),
    ((-1 : ℂ) ^ i * N.choose i) • (ncoeff (Y a) (m + N - i) * ncoeff (Y b) (n + i) -
      ncoeff (Y b) (n + i) * ncoeff (Y a) (m + N - i)) = 0
  translation : ∀ (a : V) (n : ℤ), (Y conformalVector).stressCoeff (-1) * ncoeff (Y a) n -
    ncoeff (Y a) n * (Y conformalVector).stressCoeff (-1) = -(n : ℂ) • ncoeff (Y a) (n - 1)
  virasoro : ∀ m n : ℤ, (Y conformalVector).stressCoeff m * (Y conformalVector).stressCoeff n -
    (Y conformalVector).stressCoeff n * (Y conformalVector).stressCoeff m =
      ((m - n : ℤ) : ℂ) • (Y conformalVector).stressCoeff (m + n) +
        (if m + n = 0 then ((m ^ 3 - m : ℤ) : ℂ) / 12 * centralCharge else 0) • 1
  iSup_eigenspace : ⨆ n : ℤ, ((Y conformalVector).stressCoeff 0).eigenspace (n : ℂ) = ⊤
  finiteDimensional_eigenspace :
    ∀ h : ℂ, FiniteDimensional ℂ (((Y conformalVector).stressCoeff 0).eigenspace h)
  exists_le_re : ∃ N : ℝ, ∀ h : ℂ, ((Y conformalVector).stressCoeff 0).eigenspace h ≠ ⊥ → N ≤ h.re

structure SuperVertexOperatorAlgebra (V : Type u) [AddCommGroup V] [Module ℂ V] where
  parity : ZMod 2 → Submodule ℂ V
  vacuum : V
  Y : V →ₗ[ℂ] VertexOperator ℂ V
  conformalVector : V
  centralCharge : ℂ
  isCompl_parity : IsCompl (parity 0) (parity 1)
  vacuum_mem : vacuum ∈ parity 0
  conformalVector_mem : conformalVector ∈ parity 0
  ncoeff_mem : ∀ (p q : ZMod 2) (a x : V) (n : ℤ), a ∈ parity p → x ∈ parity q →
    ncoeff (Y a) n x ∈ parity (p + q)
  vacuum_ne_zero : vacuum ≠ 0
  ncoeff_Y_vacuum : ∀ n : ℤ, ncoeff (Y vacuum) n = if n = -1 then 1 else 0
  ncoeff_neg_one_vacuum : ∀ a : V, ncoeff (Y a) (-1) vacuum = a
  ncoeff_vacuum_of_nonneg : ∀ (a : V) (n : ℤ), 0 ≤ n → ncoeff (Y a) n vacuum = 0
  locality : ∀ (p q : ZMod 2) (a b : V), a ∈ parity p → b ∈ parity q → ∃ N : ℕ, ∀ m n : ℤ,
    ∑ i ∈ Finset.range (N + 1), ((-1 : ℂ) ^ i * N.choose i) •
      (ncoeff (Y a) (m + N - i) * ncoeff (Y b) (n + i) -
        (-1 : ℂ) ^ (p.val * q.val) • (ncoeff (Y b) (n + i) * ncoeff (Y a) (m + N - i))) = 0
  translation : ∀ (a : V) (n : ℤ), (Y conformalVector).stressCoeff (-1) * ncoeff (Y a) n -
    ncoeff (Y a) n * (Y conformalVector).stressCoeff (-1) = -(n : ℂ) • ncoeff (Y a) (n - 1)
  virasoro : ∀ m n : ℤ, (Y conformalVector).stressCoeff m * (Y conformalVector).stressCoeff n -
    (Y conformalVector).stressCoeff n * (Y conformalVector).stressCoeff m =
      ((m - n : ℤ) : ℂ) • (Y conformalVector).stressCoeff (m + n) +
        (if m + n = 0 then ((m ^ 3 - m : ℤ) : ℂ) / 12 * centralCharge else 0) • 1
  iSup_eigenspace : ⨆ n : ℤ, ((Y conformalVector).stressCoeff 0).eigenspace ((n : ℂ) / 2) = ⊤
  finiteDimensional_eigenspace :
    ∀ h : ℂ, FiniteDimensional ℂ (((Y conformalVector).stressCoeff 0).eigenspace h)
  exists_le_re : ∃ N : ℝ, ∀ h : ℂ, ((Y conformalVector).stressCoeff 0).eigenspace h ≠ ⊥ → N ≤ h.re

namespace VertexOperatorAlgebra

variable {V : Type u} [AddCommGroup V] [Module ℂ V] {M M₁ M₂ M₃ : Type*} [AddCommGroup M]
  [Module ℂ M] [AddCommGroup M₁] [Module ℂ M₁] [AddCommGroup M₂] [Module ℂ M₂] [AddCommGroup M₃]
  [Module ℂ M₃]

def JacobiIdentity {ι : Type*} [AddGroupWithOne ι] (Y₁ : V →ₗ[ℂ] VertexOperator ℂ M₁)
    (Y₂ : V →ₗ[ℂ] VertexOperator ℂ M₂) (Y₃ : V →ₗ[ℂ] VertexOperator ℂ M₃) (I : ι → M₁ → M₂ → M₃) :
    Prop :=
  ∀ (a : V) (x₁ : M₁) (x₂ : M₂) (m r : ℤ) (n : ι),
    ∑ᶠ j : ℕ, Ring.choose (m : ℂ) j • I ((m : ι) + n - j) (ncoeff (Y₁ a) (r + j) x₁) x₂ =
      ∑ᶠ j : ℕ, ((-1) ^ j * Ring.choose (r : ℂ) j) • (ncoeff (Y₃ a) (m + r - j) (I (n + j) x₁ x₂) -
        (-1 : ℂ) ^ r • I (n + (r : ι) - j) x₁ (ncoeff (Y₂ a) (m + j) x₂))

def IsStable (Y : V →ₗ[ℂ] VertexOperator ℂ M) (N : Submodule ℂ M) : Prop :=
  ∀ (a : V) (n : ℤ), ∀ x ∈ N, ncoeff (Y a) n x ∈ N

def HasFiniteLength (Y : V →ₗ[ℂ] VertexOperator ℂ M) : Prop :=
  ∃ ℓ : ℕ, ∀ c : Fin (ℓ + 1) → Submodule ℂ M, (∀ i, IsStable Y (c i)) → ¬ StrictMono c

def IsIrreducible (Y : V →ₗ[ℂ] VertexOperator ℂ M) : Prop :=
  Nontrivial M ∧ ∀ N : Submodule ℂ M, IsStable Y N → N = ⊥ ∨ N = ⊤

def IsHom (Y₁ : V →ₗ[ℂ] VertexOperator ℂ M₁) (Y₂ : V →ₗ[ℂ] VertexOperator ℂ M₂)
    (f : M₁ →ₗ[ℂ] M₂) : Prop :=
  ∀ (a : V) (n : ℤ) (x : M₁), f (ncoeff (Y₁ a) n x) = ncoeff (Y₂ a) n (f x)

def Isomorphic (Y₁ : V →ₗ[ℂ] VertexOperator ℂ M₁) (Y₂ : V →ₗ[ℂ] VertexOperator ℂ M₂) : Prop :=
  ∃ e : M₁ ≃ₗ[ℂ] M₂, IsHom Y₁ Y₂ e.toLinearMap

structure ModuleCat (A : VertexOperatorAlgebra V) where
  carrier : Type
  [isAddCommGroup : AddCommGroup carrier]
  [isModule : Module ℂ carrier]
  Y : V →ₗ[ℂ] VertexOperator ℂ carrier
  ncoeff_Y_vacuum : ∀ n : ℤ, ncoeff (Y A.vacuum) n = if n = -1 then 1 else 0
  jacobi : JacobiIdentity A.Y Y Y fun (n : ℤ) (a : V) (x : carrier) => ncoeff (Y a) n x
  iSup_eigenspace : ⨆ h : ℂ, ((Y A.conformalVector).stressCoeff 0).eigenspace h = ⊤
  finiteDimensional_eigenspace :
    ∀ h : ℂ, FiniteDimensional ℂ (((Y A.conformalVector).stressCoeff 0).eigenspace h)
  exists_le_re : ∃ N : ℝ, ∀ h : ℂ,
    ((Y A.conformalVector).stressCoeff 0).eigenspace h ≠ ⊥ → N ≤ h.re
  hasFiniteLength : HasFiniteLength Y

attribute [instance] ModuleCat.isAddCommGroup ModuleCat.isModule

variable {A : VertexOperatorAlgebra V}

instance : Category A.ModuleCat where
  Hom M N := {f : M.carrier →ₗ[ℂ] N.carrier // IsHom M.Y N.Y f}
  id M := ⟨LinearMap.id, fun _ _ _ => rfl⟩
  comp f g := ⟨g.1 ∘ₗ f.1, fun a n x => by rw [LinearMap.comp_apply, f.2, g.2]; rfl⟩

structure IntertwiningOperator (M₁ M₂ M₃ : A.ModuleCat) where
  mode : ℂ → M₁.carrier →ₗ[ℂ] M₂.carrier →ₗ[ℂ] M₃.carrier
  mode_eq_zero : ∀ (h : ℂ) (x₁ : M₁.carrier) (x₂ : M₂.carrier),
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k → mode (h + k) x₁ x₂ = 0
  jacobi : JacobiIdentity M₁.Y M₂.Y M₃.Y fun h x₁ x₂ => mode h x₁ x₂
  mode_translation : ∀ (h : ℂ) (x₁ : M₁.carrier),
    mode h ((M₁.Y A.conformalVector).stressCoeff (-1) x₁) = -h • mode (h - 1) x₁

def IsFusionProduct {M₁ M₂ W : A.ModuleCat} (𝒴 : IntertwiningOperator M₁ M₂ W) : Prop :=
  ∀ (M₃ : A.ModuleCat) (I : IntertwiningOperator M₁ M₂ M₃), ∃! f : W.carrier →ₗ[ℂ] M₃.carrier,
    IsHom W.Y M₃.Y f ∧ ∀ h x₁ x₂, I.mode h x₁ x₂ = f (𝒴.mode h x₁ x₂)

variable (A)

def IsRational : Prop :=
  (∀ (M : A.ModuleCat) (N : Submodule ℂ M.carrier), IsStable M.Y N →
      ∃ N', IsStable M.Y N' ∧ IsCompl N N') ∧
    ∃ ℓ : ℕ, ∀ S : Fin (ℓ + 1) → A.ModuleCat, (∀ i, IsIrreducible (S i).Y) →
      ∃ i j, i ≠ j ∧ Isomorphic (S i).Y (S j).Y

def IsHolomorphic : Prop :=
  A.IsRational ∧ IsIrreducible A.Y ∧ ∀ M : A.ModuleCat, IsIrreducible M.Y → Isomorphic M.Y A.Y

def ConformalDimensionCondition : Prop :=
  Module.finrank ℂ (((A.Y A.conformalVector).stressCoeff 0).eigenspace 0) = 1 ∧
    ∀ M : A.ModuleCat, IsIrreducible M.Y → ∃ h : ℝ, 0 ≤ h ∧
      ((M.Y A.conformalVector).stressCoeff 0).eigenspace h ≠ ⊥ ∧
      (∀ h' : ℂ, ((M.Y A.conformalVector).stressCoeff 0).eigenspace h' ≠ ⊥ →
        ∃ k : ℕ, h' = h + k) ∧ (h = 0 → Isomorphic M.Y A.Y)

structure StandingConditions : Prop where
  conformalDimension : A.ConformalDimensionCondition
  isRational : A.IsRational
  finite_intertwiningOperator : ∀ M₁ M₂ M₃ : A.ModuleCat, ∃ (n : ℕ)
    (I : Fin n → IntertwiningOperator M₁ M₂ M₃), ∀ J : IntertwiningOperator M₁ M₂ M₃,
      ∃ c : Fin n → ℂ, J.mode = ∑ i, c i • (I i).mode
  isIrreducible : IsIrreducible A.Y
  rigidBraided : ∃ mon : MonoidalCategory A.ModuleCat, letI := mon;
    Nonempty (BraidedCategory A.ModuleCat) ∧ Nonempty (RigidCategory A.ModuleCat) ∧
      ∀ M N : A.ModuleCat, ∃ 𝒴 : IntertwiningOperator M N (M ⊗ N), IsFusionProduct 𝒴

variable {A} {W : Type*} [AddCommGroup W] [Module ℂ W]

structure ConformalEmbedding (A : VertexOperatorAlgebra V) (B : VertexOperatorAlgebra W) where
  toLinearMap : V →ₗ[ℂ] W
  injective : Function.Injective toLinearMap
  map_vacuum : toLinearMap A.vacuum = B.vacuum
  map_ncoeff : ∀ (a : V) (n : ℤ) (x : V),
    toLinearMap (ncoeff (A.Y a) n x) = ncoeff (B.Y (toLinearMap a)) n (toLinearMap x)
  map_conformalVector : toLinearMap A.conformalVector = B.conformalVector

structure Extension (A : VertexOperatorAlgebra V) (B : VertexOperatorAlgebra W) extends
    ConformalEmbedding A B where
  hasFiniteLength : HasFiniteLength (B.Y ∘ₗ toLinearMap)

end VertexOperatorAlgebra

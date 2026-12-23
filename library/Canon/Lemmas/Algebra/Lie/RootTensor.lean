import Canon.Lemmas.Algebra.Lie.FreeGraded
import Mathlib.Algebra.Lie.Free
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Prod

/-!
# The root tensor of two Lie polynomials

For the free Lie algebra `L` on `X` and the free module `H` on `X` there is a bilinear map
`Ψ : L × L → H ⊗ L` with `Ψ(a_x, K) = a_x ⊗ K` and
`Ψ(⁅J₁, J₂⁆, K) = Ψ(J₁, ⁅J₂, K⁆) - Ψ(J₂, ⁅J₁, K⁆)`. For a Lie monomial `J`, read as a rooted
binary tree, `Ψ(J, K)` is the sum over the leaves `v` of `J` of `a_v ⊗ T_v`, where `T_v` is the
Lie word obtained by rerooting at `v` the tree in which `K` is grafted at the root of `J`.

It is built, for any module `M` and linear maps `e x : L → M`, from the Lie algebra map
`ρ : L → End (L × M)` with `ρ (a_x) (K, n) = (⁅a_x, K⁆, e x K)`: then
`ρ J (K, n) = (⁅J, K⁆, Ψ(J, K))` for all `J`.
-/

noncomputable section

open TensorProduct

namespace FreeLieAlgebra

variable {R : Type*} [CommRing R] {X : Type*} {M : Type*} [AddCommGroup M] [Module R M]

attribute [local instance] LieRing.ofAssociativeRing

/-- The endomorphism `(K, n) ↦ (⁅a_x, K⁆, e x K)` of `L × M`. -/
def rootGen (e : X → FreeLieAlgebra R X →ₗ[R] M) (x : X) :
    Module.End R (FreeLieAlgebra R X × M) :=
  LinearMap.prod
    ((LieModule.toEnd R (FreeLieAlgebra R X) (FreeLieAlgebra R X) (of R x)).comp
      (LinearMap.fst R _ _))
    ((e x).comp (LinearMap.fst R _ _))

/-- The Lie algebra map `ρ` from the free Lie algebra to the endomorphisms of `L × M` that
sends the generator `a_x` to `(K, n) ↦ (⁅a_x, K⁆, e x K)`. -/
def rootRep (e : X → FreeLieAlgebra R X →ₗ[R] M) :
    FreeLieAlgebra R X →ₗ⁅R⁆ Module.End R (FreeLieAlgebra R X × M) :=
  lift R (rootGen e)

/-- The bilinear map `Ψ_e : L × L → M` with `Ψ_e(a_x, K) = e x K` and
`Ψ_e(⁅J₁, J₂⁆, K) = Ψ_e(J₁, ⁅J₂, K⁆) - Ψ_e(J₂, ⁅J₁, K⁆)`. -/
def rootMap (e : X → FreeLieAlgebra R X →ₗ[R] M) :
    FreeLieAlgebra R X →ₗ[R] FreeLieAlgebra R X →ₗ[R] M :=
  LinearMap.mk₂ R (fun J K => (rootRep e J (K, 0)).2)
    (fun J₁ J₂ K => by simp)
    (fun c J K => by simp)
    (fun J K₁ K₂ => by
      have h : ((K₁ + K₂, 0) : FreeLieAlgebra R X × M) = (K₁, 0) + (K₂, 0) := by simp
      rw [h, map_add, Prod.snd_add])
    (fun c J K => by
      have h : ((c • K, 0) : FreeLieAlgebra R X × M) = c • (K, 0) := by simp
      rw [h, map_smul, Prod.smul_snd])

theorem rootMap_apply (e : X → FreeLieAlgebra R X →ₗ[R] M) (J K : FreeLieAlgebra R X) :
    rootMap e J K = (rootRep e J (K, 0)).2 := rfl

theorem rootRep_of (e : X → FreeLieAlgebra R X →ₗ[R] M) (x : X) :
    rootRep e (of R x) = rootGen e x :=
  lift_of_apply _ x

theorem rootRep_lie (e : X → FreeLieAlgebra R X →ₗ[R] M) (J₁ J₂ : FreeLieAlgebra R X)
    (p : FreeLieAlgebra R X × M) :
    rootRep e ⁅J₁, J₂⁆ p = rootRep e J₁ (rootRep e J₂ p) - rootRep e J₂ (rootRep e J₁ p) := by
  rw [LieHom.map_lie, Ring.lie_def]
  rfl

/-- Every element of the free Lie algebra lies in a submodule that contains the Lie monomials. -/
theorem mem_of_monomial_mem (S : Submodule R (FreeLieAlgebra R X))
    (h : ∀ m : FreeMagma X, monomial R X m ∈ S) (J : FreeLieAlgebra R X) : J ∈ S := by
  have key : (⊤ : Submodule R (FreeLieAlgebra R X)) ≤ S := by
    rw [← iSup_gradedPart]
    refine iSup_le fun n => Submodule.span_le.mpr ?_
    rintro _ ⟨m, -, rfl⟩
    exact h m
  exact key Submodule.mem_top

/-- The map `ρ J` is `(K, n) ↦ (⁅J, K⁆, Ψ_e(J, K))`. -/
theorem rootRep_apply (e : X → FreeLieAlgebra R X →ₗ[R] M) (J K : FreeLieAlgebra R X) (n : M) :
    rootRep e J (K, n) = (⁅J, K⁆, rootMap e J K) := by
  let S : Submodule R (FreeLieAlgebra R X) :=
    { carrier := {J | ∀ K n, rootRep e J (K, n) = (⁅J, K⁆, rootMap e J K)}
      add_mem' := fun {a b} ha hb K n => by
        rw [map_add, LinearMap.add_apply, ha K n, hb K n, add_lie, map_add, LinearMap.add_apply]
        rfl
      zero_mem' := fun K n => by
        rw [map_zero, LinearMap.zero_apply, zero_lie, map_zero, LinearMap.zero_apply]
        rfl
      smul_mem' := fun c a ha K n => by
        rw [map_smul, LinearMap.smul_apply, ha K n, smul_lie, map_smul, LinearMap.smul_apply]
        rfl }
  have hS : ∀ m : FreeMagma X, monomial R X m ∈ S := by
    intro m
    induction m with
    | ih1 x =>
      intro K n
      rw [monomial_of, rootMap_apply, rootRep_of]
      rfl
    | ih2 a b iha ihb =>
      intro K n
      have key : ∀ n : M, rootRep e ⁅monomial R X a, monomial R X b⁆ (K, n) =
          (⁅monomial R X a, ⁅monomial R X b, K⁆⁆ - ⁅monomial R X b, ⁅monomial R X a, K⁆⁆,
            rootMap e (monomial R X a) ⁅monomial R X b, K⁆ -
              rootMap e (monomial R X b) ⁅monomial R X a, K⁆) := by
        intro n
        rw [rootRep_lie, ihb K n, iha K n, iha, ihb]
        rfl
      rw [monomial_mul, rootMap_apply, key, key, lie_lie]
  exact mem_of_monomial_mem S hS J K n

theorem rootMap_of (e : X → FreeLieAlgebra R X →ₗ[R] M) (x : X) (K : FreeLieAlgebra R X) :
    rootMap e (of R x) K = e x K := by
  rw [rootMap_apply, rootRep_of]
  rfl

theorem rootMap_lie (e : X → FreeLieAlgebra R X →ₗ[R] M) (J₁ J₂ K : FreeLieAlgebra R X) :
    rootMap e ⁅J₁, J₂⁆ K = rootMap e J₁ ⁅J₂, K⁆ - rootMap e J₂ ⁅J₁, K⁆ := by
  rw [rootMap_apply, rootRep_lie, rootRep_apply e J₂, rootRep_apply e J₁ K, rootRep_apply e J₁,
    rootRep_apply e J₂]
  rfl

variable (R X)

/-- The root tensor `Ψ(J, K)` of two elements of the free Lie algebra on `X`, with values in
`H ⊗ L` for the free module `H` on `X`. -/
def rootTensor :
    FreeLieAlgebra R X →ₗ[R] FreeLieAlgebra R X →ₗ[R] (X →₀ R) ⊗[R] FreeLieAlgebra R X :=
  rootMap (M := (X →₀ R) ⊗[R] FreeLieAlgebra R X) fun x =>
    TensorProduct.mk R (X →₀ R) (FreeLieAlgebra R X) (Finsupp.single x 1)

variable {R X}

/-- The root tensor of a generator: `Ψ(a_x, K) = a_x ⊗ K`. -/
theorem rootTensor_of (x : X) (K : FreeLieAlgebra R X) :
    rootTensor R X (of R x) K = Finsupp.single x (1 : R) ⊗ₜ[R] K :=
  rootMap_of _ x K

/-- The root tensor of a bracket: `Ψ(⁅J₁, J₂⁆, K) = Ψ(J₁, ⁅J₂, K⁆) - Ψ(J₂, ⁅J₁, K⁆)`. -/
theorem rootTensor_lie (J₁ J₂ K : FreeLieAlgebra R X) :
    rootTensor R X ⁅J₁, J₂⁆ K = rootTensor R X J₁ ⁅J₂, K⁆ - rootTensor R X J₂ ⁅J₁, K⁆ :=
  rootMap_lie _ J₁ J₂ K

end FreeLieAlgebra

end

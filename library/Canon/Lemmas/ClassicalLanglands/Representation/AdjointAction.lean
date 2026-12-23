import Canon.Comodule.Forgetful
import Canon.Comodule.Symmetric
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Adjoint
import Canon.Lemmas.ClassicalLanglands.Representation.HighestWeight.HomComodule
import Canon.Lemmas.SatakeTheory.PinnedDerivations

/-!
# The adjoint representation acts on all representations

The action of the Lie algebra of a connected group on a representation `V` is a map of
representations from the tensor product of the adjoint representation with `V` to `V`.  It is
natural in `V` and satisfies the Leibniz rule, and it is universal with these properties: all such
families of maps from tensor products with a representation `B` come from one map from `B` to the
adjoint representation.

## Main definitions and results

* `FDComod.adjointAction`: the action.
* `FDComod.exists_lieAction_eq`: natural derivations are the actions of vectors.
* `FDComod.exists_comp_adjointAction`: the universal property.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory HopfAlgebra
open scoped TensorProduct

namespace FDComod

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] LieAlgebra.toModule

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- **Natural derivations** of the underlying spaces of representations are the actions of vectors
of the Lie algebra. -/
theorem exists_lieAction_eq (E : ∀ V : FDComod k H, V →ₗ[k] V)
    (hE : ∀ {V V' : FDComod k H} (f : V ⟶ V') (v : V),
      E V' (Hom.toLinearMap f v) = Hom.toLinearMap f (E V v))
    (hE' : ∀ (V V' : FDComod k H) (v : V) (v' : V'),
      E (V ⊗ V') (v ⊗ₜ[k] v') = E V v ⊗ₜ[k] v' + v ⊗ₜ[k] E V' v') :
    ∃ ξ : PointDerivation k H, ∀ V : FDComod k H, V.lieAction ξ = E V := by
  let N : (forgetModule : FDComod k H ⥤ ModuleCat k) ⟶ forgetModule :=
    { app := fun V ↦ ModuleCat.ofHom (E V)
      naturality := fun V V' f ↦ ModuleCat.hom_ext (LinearMap.ext fun v ↦ hE f v) }
  let _ : (forgetModule : FDComod k H ⥤ ModuleCat k).Braided :=
    { braided := fun V V' ↦ ModuleCat.hom_ext (TensorProduct.ext' fun v v' ↦ rfl) }
  have _ (V : FDComod k H) : Module.Finite k ((forgetModule : FDComod k H ⥤ ModuleCat k).obj V) :=
    V.isFinite
  have hunit : E (𝟙_ (FDComod k H)) (1 : k) = 0 := by
    have h1 := hE (λ_ (𝟙_ (FDComod k H))).hom ((1 : k) ⊗ₜ[k] (1 : k))
    rw [hE'] at h1
    have h2 : E (𝟙_ (FDComod k H)) ((1 : k) • (1 : k)) =
        E (𝟙_ (FDComod k H)) (1 : k) • (1 : k) + (1 : k) • E (𝟙_ (FDComod k H)) (1 : k) := h1
    rw [one_smul, one_smul, smul_eq_mul, mul_one] at h2
    exact left_eq_add.1 h2
  obtain ⟨ξ, hξ, -⟩ := SatakeTheory.existsUnique_pointDerivation (S := 𝟭 (FDComod k H)) forgetModule
    (Functor.leftUnitor _) N ⟨hunit, fun V V' v v' ↦ hE' V V' v v'⟩
  exact ⟨ξ, fun V ↦ LinearMap.ext fun v ↦ (hξ V v).symm⟩

variable [CharZero k] [IsAlgClosed k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]

/-- **The action of the Lie algebra** as a map of representations. -/
def adjointAction (V : FDComod k H) : adjointComodule k H ⊗ V ⟶ V :=
  let f : adjointComodule k H →ₗ[k] V →ₗ[k] V :=
    { toFun := fun x ↦ V.lieAction (x : PointDerivation k H)
      map_add' := map_add V.lieAction
      map_smul' := map_smul V.lieAction }
  ⟨TensorProduct.lift f, mem_homSubmodule_of_forall_lieAction fun x t ↦ by
    have h1 (y : PointDerivation k H) (v : V) : f ((adjointComodule k H).lieAction x y) v +
        f y (V.lieAction x v) = V.lieAction x (f y v) := by
      have h2 : V.lieAction ⁅x, y⁆ v + V.lieAction y (V.lieAction x v) =
          V.lieAction x (V.lieAction y v) := by
        rw [LieHom.map_lie, Ring.lie_def]
        simp
      exact (congrArg (fun z ↦ f z v + f y (V.lieAction x v))
        (lieAction_adjointComodule x y)).trans h2
    refine (congrArg (TensorProduct.lift f)
      (LinearMap.congr_fun (lieAction_tensorObj (adjointComodule k H) V x) t)).trans ?_
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht =>
      rw [map_add, map_add, hs, ht, map_add, map_add]
    | tmul y v =>
      rw [LinearMap.add_apply, map_add]
      exact h1 y v⟩

theorem adjointAction_tmul (V : FDComod k H) (x : PointDerivation k H) (v : V) :
    Hom.toLinearMap (adjointAction V) ((x : adjointComodule k H) ⊗ₜ[k] v) = V.lieAction x v :=
  TensorProduct.lift.tmul _ _

/-- **The adjoint representation is universal**: maps from tensor products with a representation
that are natural and satisfy the Leibniz rule come from one map to the adjoint representation. -/
theorem exists_comp_adjointAction {B : FDComod k H} (φ : ∀ V : FDComod k H, B ⊗ V ⟶ V)
    (hφ : ∀ {V V' : FDComod k H} (f : V ⟶ V'), B ◁ f ≫ φ V' = φ V ≫ f)
    (hφ' : ∀ V V' : FDComod k H, (α_ B V V').hom ≫ φ (V ⊗ V') = φ V ▷ V' +
      (β_ B V).hom ▷ V' ≫ (α_ V B V').hom ≫ V ◁ φ V') :
    ∃! ψ : B ⟶ adjointComodule k H, ∀ V, φ V = ψ ▷ V ≫ adjointAction V := by
  have h1 (b : B) : ∃ ξ : PointDerivation k H, ∀ V : FDComod k H, V.lieAction ξ =
      (Hom.toLinearMap (φ V) : B ⊗[k] V →ₗ[k] V) ∘ₗ TensorProduct.mk k B V b :=
    exists_lieAction_eq _ (fun f v ↦
      LinearMap.congr_fun (congrArg Hom.toLinearMap (hφ f)) (b ⊗ₜ[k] v)) fun V V' v v' ↦
        LinearMap.congr_fun (congrArg Hom.toLinearMap (hφ' V V')) ((b ⊗ₜ[k] v) ⊗ₜ[k] v')
  choose ξ hξ using h1
  have hext {x y : PointDerivation k H} (h : ∀ V : FDComod k H, V.lieAction x = V.lieAction y) :
      x = y := SatakeTheory.eq_of_differential_eq h
  let ψ : B →ₗ[k] adjointComodule k H :=
    { toFun := ξ
      map_add' := fun b c ↦ hext fun V ↦ by
        rw [hξ]
        exact ((congrArg (Hom.toLinearMap (φ V) ∘ₗ ·) (map_add (TensorProduct.mk k B V) b c)).trans
          (LinearMap.comp_add _ _ _)).trans ((congrArg₂ (· + ·) (hξ b V) (hξ c V)).symm.trans
            (map_add V.lieAction _ _).symm)
      map_smul' := fun c b ↦ hext fun V ↦ by
        rw [hξ]
        exact ((congrArg (Hom.toLinearMap (φ V) ∘ₗ ·) (map_smul (TensorProduct.mk k B V) c b)).trans
          (LinearMap.comp_smul _ _ _)).trans ((congrArg (c • ·) (hξ b V)).symm.trans
            (map_smul V.lieAction _ _).symm) }
  have hψ (V : FDComod k H) (b : B) (v : V) : V.lieAction (ξ b) v =
      Hom.toLinearMap (φ V) (b ⊗ₜ[k] v) := LinearMap.congr_fun (hξ b V) v
  refine ⟨⟨ψ, mem_homSubmodule_of_forall_lieAction fun x b ↦ hext fun V ↦ ?_⟩, fun V ↦
    hom_ext (TensorProduct.ext' fun b v ↦ ?_), fun χ hχ ↦ hom_ext (LinearMap.ext fun b ↦
      hext fun V ↦ LinearMap.ext fun v ↦ ?_)⟩
  · refine Eq.trans (LinearMap.ext fun v ↦ ?_)
      (congrArg V.lieAction (lieAction_adjointComodule x (ξ b))).symm
    have h1 : Hom.toLinearMap (φ V) ((B ⊗ V : FDComod k H).lieAction x (b ⊗ₜ[k] v)) =
        V.lieAction x (Hom.toLinearMap (φ V) (b ⊗ₜ[k] v)) :=
      lieAction_comm_of_mem_homSubmodule _ _ (φ V).2 x _
    have h2 : (B ⊗ V : FDComod k H).lieAction x (b ⊗ₜ[k] v) =
        B.lieAction x b ⊗ₜ[k] v + b ⊗ₜ[k] V.lieAction x v :=
      LinearMap.congr_fun (lieAction_tensorObj B V x) _
    rw [h2, map_add, ← hψ, ← hψ, ← hψ] at h1
    change V.lieAction (ξ (B.lieAction x b)) v = V.lieAction ⁅x, ξ b⁆ v
    rw [LieHom.map_lie, Ring.lie_def]
    exact eq_sub_of_add_eq h1
  · exact (hψ V b v).symm.trans (adjointAction_tmul V _ v).symm
  · refine (adjointAction_tmul V _ v).symm.trans (Eq.trans ?_ (hψ V b v).symm)
    exact (LinearMap.congr_fun (congrArg Hom.toLinearMap (hχ V)) (b ⊗ₜ[k] v)).symm

end FDComod

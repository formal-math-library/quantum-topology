/-
Change of base of a lattice of equivariant elements.
-/
import Canon.Lemmas.RingTheory.BaseChangeMap
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Change of base of submodules that span after base change

Let `M ⊆ B ⊗ V` be an `A`-submodule with `B ⊗_A M = B ⊗ V`, and `M' ⊆ B' ⊗ V'` one over `A'`
likewise, as for equivariant elements of torsors. If `B'` is faithfully flat over `A'`, a map of
the data with `V → V'` bijective exhibits `M'` as the base change of `M` along `A → A'`.

## Main results

* `Submodule.isBaseChangeMap_of_bijective_liftBaseChange`
-/

noncomputable section

universe u

open TensorProduct

namespace RingHom.IsBaseChangeMap

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] {M N : Type u} [AddCommGroup M]
  [Module R M] [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower R S N]

/-- A base change is a base change map along the algebra map. -/
theorem of_isBaseChange {f : M →ₗ[R] N} (hf : IsBaseChange S f) {φ : R →+* S}
    (hφ : algebraMap R S = φ) {u : M →+ N} (hu : ∀ x, f x = u x) : φ.IsBaseChangeMap u where
  map_smul r x := by
    rw [← hu, ← hu, ← hφ, f.map_smul]
    exact (algebraMap_smul S r (f x)).symm
  existsUnique P _ _ v hv := by
    subst hφ
    let : Module R P := Module.compHom P (algebraMap R S)
    have : IsScalarTower R S P := .of_algebraMap_smul fun _ _ ↦ rfl
    let g : M →ₗ[R] P := { v with map_smul' := hv }
    exact ⟨hf.lift g, fun x ↦ by rw [← hu]; exact hf.lift_eq g x,
      fun w hw ↦ hf.algHom_ext _ _ fun x ↦
        ((congrArg w (hu x)).trans (hw x)).trans (hf.lift_eq g x).symm⟩

end RingHom.IsBaseChangeMap

namespace Module.FaithfullyFlat

/-- A map that a bijection turns into a bijection after faithfully flat base change is
bijective. -/
theorem bijective_of_lTensor {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.FaithfullyFlat R M] {N N' : Type*} [AddCommGroup N] [Module R N] [AddCommGroup N']
    [Module R N'] (h : N →ₗ[R] N') {P : Type*} (g : M ⊗[R] N' → P) (hg : Function.Bijective g)
    (θ : M ⊗[R] N → P) (hθ : Function.Bijective θ) (hgθ : ∀ z, g (h.lTensor M z) = θ z) :
    Function.Bijective h := by
  have hb : Function.Bijective (h.lTensor M) :=
    (Function.Bijective.of_comp_iff' hg _).1 (by rwa [show g ∘ h.lTensor M = θ from funext hgθ])
  exact ⟨(lTensor_injective_iff_injective R M _).1 hb.1,
    (lTensor_surjective_iff_surjective R M _).1 hb.2⟩

end Module.FaithfullyFlat

/-- Base change descends along a faithfully flat algebra. -/
theorem IsBaseChange.of_comp_of_faithfullyFlat {R S T M N P : Type*} [CommRing R] [CommRing S]
    [CommRing T] [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    [Module.FaithfullyFlat S T] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [Module S N] [IsScalarTower R S N] [AddCommGroup P] [Module R P] [Module S P] [Module T P]
    [IsScalarTower R T P] [IsScalarTower S T P] [IsScalarTower R S P] {f : M →ₗ[R] N}
    {g : N →ₗ[S] P} (hg : IsBaseChange T g)
    (hgf : IsBaseChange T (g.restrictScalars R ∘ₗ f)) : IsBaseChange S f := by
  let θ := AlgebraTensorModule.cancelBaseChange R S T T M ≪≫ₗ hgf.equiv
  have key : ∀ z, hg.equiv ((f.liftBaseChange S).lTensor T z) = θ z := fun z ↦ by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul t y =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
      | tmul c m =>
        simp [θ, IsBaseChange.equiv_tmul, TensorProduct.smul_tmul', smul_comm c t]
  exact IsBaseChange.of_equiv (LinearEquiv.ofBijective (f.liftBaseChange S)
    (Module.FaithfullyFlat.bijective_of_lTensor (f.liftBaseChange S) _ hg.equiv.bijective _
      θ.bijective key)) fun x ↦ by simp

namespace Submodule

variable {k A A' B B' V V' : Type u} [CommRing k] [CommRing A] [CommRing A'] [CommRing B]
  [CommRing B'] [Algebra k B] [Algebra k B'] [Algebra A B] [Algebra A' B'] [SMulCommClass k A B]
  [SMulCommClass k A' B'] [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V']

/-- A map of spanning submodules over a faithfully flat base is a base change map. -/
theorem isBaseChangeMap_of_bijective_liftBaseChange [Module.FaithfullyFlat A' B']
    {M : Submodule A (B ⊗[k] V)} {M' : Submodule A' (B' ⊗[k] V')}
    (hM : Function.Bijective (M.subtype.liftBaseChange B))
    (hM' : Function.Bijective (M'.subtype.liftBaseChange B'))
    (φ : A →+* A') (ψ : B →ₐ[k] B') (hψ : ∀ a, ψ (algebraMap A B a) = algebraMap A' B' (φ a))
    (e : V ≃ₗ[k] V') (u : M →+ M')
    (hu : ∀ m, (u m : B' ⊗[k] V') = TensorProduct.map ψ.toLinearMap e.toLinearMap m) :
    φ.IsBaseChangeMap u := by
  let _ : Algebra A A' := φ.toAlgebra
  let _ : Algebra A B' := ((algebraMap A' B').comp φ).toAlgebra
  let _ : Algebra B B' := ψ.toRingHom.toAlgebra
  have : IsScalarTower A A' B' := .of_algebraMap_eq' rfl
  have : IsScalarTower A B B' := .of_algebraMap_eq fun a ↦ (hψ a).symm
  have : IsScalarTower k B B' := .of_algebraMap_eq fun r ↦ (ψ.commutes r).symm
  have : SMulCommClass k A B' := ⟨fun r a b ↦ by
    simp only [Algebra.smul_def, mul_left_comm]⟩
  have hΦ : ∀ (a : A) (x : B ⊗[k] V), TensorProduct.map ψ.toLinearMap e.toLinearMap (a • x) =
      φ a • TensorProduct.map ψ.toLinearMap e.toLinearMap x := fun a x ↦ by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul b v => simp [TensorProduct.smul_tmul', Algebra.smul_def, hψ]
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]
  let f : M →ₗ[A] M' :=
    { u with
      map_smul' := fun a m ↦ Subtype.ext <| by
        change (u (a • m) : B' ⊗[k] V') = a • (u m : B' ⊗[k] V')
        rw [hu, hu, Submodule.coe_smul, hΦ]
        exact algebraMap_smul A' a _ }
  let τ : B ⊗[k] V →ₗ[B] B' ⊗[k] V' :=
    AlgebraTensorModule.map (IsScalarTower.toAlgHom B B B').toLinearMap e.toLinearMap
  have hτ : ∀ x, τ x = TensorProduct.map ψ.toLinearMap e.toLinearMap x := fun x ↦ by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul b v => rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  have hV : IsBaseChange B' τ :=
    IsBaseChange.of_equiv (AlgebraTensorModule.cancelBaseChange k B B' B' V ≪≫ₗ
      AlgebraTensorModule.congr (LinearEquiv.refl B' B') e) fun x ↦ by
        induction x using TensorProduct.induction_on with
        | zero => simp
        | tmul b v => simp [τ, Algebra.smul_def]
        | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
  have hι : IsBaseChange B M.subtype :=
    IsBaseChange.of_equiv (LinearEquiv.ofBijective _ hM) fun x ↦ by simp
  have hι' : IsBaseChange B' M'.subtype :=
    IsBaseChange.of_equiv (LinearEquiv.ofBijective _ hM') fun x ↦ by simp
  have hcomp : τ.restrictScalars A ∘ₗ M.subtype = M'.subtype.restrictScalars A ∘ₗ f :=
    LinearMap.ext fun m ↦ (hτ m).trans (hu m).symm
  have h₁ : IsBaseChange B' (τ.restrictScalars A ∘ₗ M.subtype) := hι.comp hV
  rw [hcomp] at h₁
  have hf : IsBaseChange A' f :=
    IsBaseChange.of_comp_of_faithfullyFlat (R := A) (S := A') (T := B') (M := M) (N := M')
      (P := B' ⊗[k] V') (g := M'.subtype) hι' h₁
  exact RingHom.IsBaseChangeMap.of_isBaseChange (R := A) (S := A') (M := M) (N := M') (f := f) hf
    rfl fun _ ↦ rfl

end Submodule

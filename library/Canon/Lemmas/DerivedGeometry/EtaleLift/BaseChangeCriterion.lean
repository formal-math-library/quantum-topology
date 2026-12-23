import Canon.DerivedGeometry.DG.FaithfullyFlat
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Base change along a quotient of a polynomial ring

Let `φ : C → S` factor through a surjection `ψ : C[x] → S`, and let `g : M → N` be semilinear over
`φ`.  Then `N` is the base change of `M` as soon as the map `C[x] ⊗ M → N`, `p ⊗ m ↦ ψ p • g m`,
is surjective with kernel inside the kernel of `ψ` times the module.

## Main definitions

* `MvPolynomial.presentationMap`: the map `C[x] ⊗ M → N`.

## Main results

* `MvPolynomial.isBaseChangeAlong_of_presentation`: the criterion.
-/

open TensorProduct

namespace MvPolynomial

variable {σ C S M N : Type*} [CommRing C] [CommRing S] [AddCommGroup M] [Module C M]
  [AddCommGroup N] [Module S N] {φ : C →+* S} {g : M →ₛₗ[φ] N}

/-- The map `C[x] ⊗ M → N`, `p ⊗ m ↦ ψ p • g m`. -/
noncomputable def presentationMap (ψ : MvPolynomial σ C →+* S)
    (hC : ∀ c, ψ (MvPolynomial.C c) = φ c) (g : M →ₛₗ[φ] N) :
    MvPolynomial σ C ⊗[C] M →+ N :=
  TensorProduct.liftAddHom
    ((((smulAddHom S N).comp ψ.toAddMonoidHom).flip.comp g.toAddMonoidHom).flip)
    fun c p m => by
      show ψ (c • p) • g m = ψ p • g (c • m)
      rw [MvPolynomial.smul_eq_C_mul, map_mul, hC, g.map_smulₛₗ, smul_smul, mul_comm]

theorem presentationMap_tmul (ψ : MvPolynomial σ C →+* S)
    (hC : ∀ c, ψ (MvPolynomial.C c) = φ c) (g : M →ₛₗ[φ] N) (p : MvPolynomial σ C) (m : M) :
    presentationMap ψ hC g (p ⊗ₜ m) = ψ p • g m :=
  rfl

/-- An element `p ⊗ 1` of an ideal times the module comes from the ideal. -/
theorem mem_of_tmul_one_mem {J : Ideal (MvPolynomial σ C)} {p : MvPolynomial σ C}
    (h : p ⊗ₜ[C] (1 : C) ∈ J • (⊤ : Submodule (MvPolynomial σ C) (MvPolynomial σ C ⊗[C] C))) :
    p ∈ J := by
  let rid := TensorProduct.AlgebraTensorModule.rid C (MvPolynomial σ C) (MvPolynomial σ C)
  have h' := Submodule.smul_induction_on (p := fun u => rid u ∈ J) h
    (fun r hr u _ => by
      rw [map_smul, smul_eq_mul]
      exact J.mul_mem_right _ hr)
    fun u v hu hv => by rw [map_add]; exact add_mem hu hv
  simpa [rid] using h'

/-- A semilinear map is a base change when the induced map from the polynomials tensor the source
is surjective with the expected kernel. -/
theorem isBaseChangeAlong_of_presentation (ψ : MvPolynomial σ C →+* S)
    (hψ : Function.Surjective ψ) (hC : ∀ c, ψ (MvPolynomial.C c) = φ c)
    (hsurj : Function.Surjective (presentationMap ψ hC g))
    (hker : ∀ u, presentationMap ψ hC g u = 0 →
      u ∈ RingHom.ker ψ • (⊤ : Submodule (MvPolynomial σ C) (MvPolynomial σ C ⊗[C] M))) :
    g.IsSemilinearBaseChange := by
  unfold LinearMap.IsSemilinearBaseChange
  algebraize [φ]
  let : Module C N := Module.compHom N φ
  have : IsScalarTower C S N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let g' : M →ₗ[C] N :=
    { toFun := g, map_add' := map_add g, map_smul' := fun a x => g.map_smulₛₗ a x }
  let E : S ⊗[C] M →ₗ[S] N := TensorProduct.AlgebraTensorModule.lift
    (((LinearMap.lsmul S (M →ₗ[C] N)).flip g').restrictScalars S)
  have hE : ∀ s m, E (s ⊗ₜ m) = s • g m := fun s m => rfl
  let ψ' : MvPolynomial σ C →ₗ[C] S :=
    { toFun := ψ, map_add' := map_add ψ
      map_smul' := fun c p => by
        rw [MvPolynomial.smul_eq_C_mul, map_mul, hC, RingHom.id_apply, Algebra.smul_def]
        rfl }
  let π : MvPolynomial σ C ⊗[C] M →ₗ[C] S ⊗[C] M := LinearMap.rTensor M ψ'
  have hπ : ∀ p m, π (p ⊗ₜ m) = ψ p ⊗ₜ m := fun p m => rfl
  have hEπ : ∀ u, E (π u) = presentationMap ψ hC g u := fun u => by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul p m => rw [hπ, hE, presentationMap_tmul]
    | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]
  have hπsmul : ∀ (r : MvPolynomial σ C) u, π (r • u) = ψ r • π u := fun r u => by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul p m =>
      rw [TensorProduct.smul_tmul', hπ, hπ, TensorProduct.smul_tmul', smul_eq_mul, map_mul,
        smul_eq_mul]
    | add u v hu hv => rw [smul_add, map_add, map_add, hu, hv, smul_add]
  refine IsBaseChange.of_equiv (LinearEquiv.ofBijective E ⟨?_, fun y => ?_⟩) fun m => ?_
  · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    obtain ⟨u, rfl⟩ := LinearMap.rTensor_surjective M (g := ψ') hψ x
    have h := hker u (by rw [← hEπ]; exact hx)
    refine Submodule.smul_induction_on (p := fun u => π u = 0) h (fun r hr v _ => ?_)
      fun a b ha hb => by rw [map_add, ha, hb, add_zero]
    rw [hπsmul, RingHom.mem_ker.1 hr, zero_smul]
  · obtain ⟨u, rfl⟩ := hsurj y
    exact ⟨π u, hEπ u⟩
  · show E (1 ⊗ₜ m) = g m
    rw [hE, one_smul]

/-- The criterion, tested on a group mapping onto the source and the target. -/
theorem isBaseChangeAlong_of_comparison {Z : Type*} [AddCommGroup Z]
    (ψ : MvPolynomial σ C →+* S) (hψ : Function.Surjective ψ)
    (hC : ∀ c, ψ (MvPolynomial.C c) = φ c) (v : Z →+ MvPolynomial σ C ⊗[C] M)
    (hv : Function.Surjective v) (w : Z →+ N) (hw : Function.Surjective w)
    (hvw : ∀ z, presentationMap ψ hC g (v z) = w z) {J : Ideal (MvPolynomial σ C)}
    (hJ : J ≤ RingHom.ker ψ)
    (hker : ∀ z, w z = 0 →
      v z ∈ J • (⊤ : Submodule (MvPolynomial σ C) (MvPolynomial σ C ⊗[C] M))) :
    g.IsSemilinearBaseChange := by
  refine isBaseChangeAlong_of_presentation ψ hψ hC (fun y => ?_) fun u hu => ?_
  · obtain ⟨z, rfl⟩ := hw y
    exact ⟨v z, hvw z⟩
  · obtain ⟨z, rfl⟩ := hv u
    exact Submodule.smul_mono_left hJ (hker z ((hvw z).symm.trans hu))

end MvPolynomial

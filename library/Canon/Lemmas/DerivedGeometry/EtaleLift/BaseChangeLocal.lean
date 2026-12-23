import Canon.DerivedGeometry.DG.FaithfullyFlat
import Mathlib.RingTheory.LocalProperties.Exactness
import Mathlib.RingTheory.Localization.BaseChange

/-!
# Base change is local on the target ring

A map is a base change along `R → S` as soon as it becomes one after inverting each member of a
family generating the unit ideal of `S`; a bijective map over a bijective map of rings is a base
change; and an endomorphism of a base change that is linear over the identity and fixes the
source is the identity.

## Main results

* `IsBaseChange.of_localization_span`, `LinearMap.IsSemilinearBaseChange.of_localization_span`:
  locality.
* `LinearMap.IsSemilinearBaseChange.eq_self_of_apply`: rigidity.
* `LinearMap.IsSemilinearBaseChange.of_bijective`: bijective maps over bijective ring maps.
-/

open TensorProduct

/-- **Base change is local on the target ring.** -/
theorem IsBaseChange.of_localization_span {R S M N : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module S N]
    [IsScalarTower R S N] (f : M →ₗ[R] N) (s : Set S) (hs : Ideal.span s = ⊤)
    (T : s → Type*) [∀ r, CommRing (T r)] [∀ r, Algebra S (T r)] [∀ r, Algebra R (T r)]
    [∀ r, IsScalarTower R S (T r)] [∀ r : s, IsLocalization.Away r.1 (T r)] (O : s → Type*)
    [∀ r, AddCommGroup (O r)] [∀ r, Module R (O r)] [∀ r, Module S (O r)]
    [∀ r, Module (T r) (O r)] [∀ r, IsScalarTower R S (O r)] [∀ r, IsScalarTower S (T r) (O r)]
    [∀ r, IsScalarTower R (T r) (O r)] (g : ∀ r, N →ₗ[S] O r)
    (hg : ∀ r, IsBaseChange (T r) (g r))
    (hgf : ∀ r, IsBaseChange (T r) ((g r).restrictScalars R ∘ₗ f)) : IsBaseChange S f := by
  let Φ : S ⊗[R] M →ₗ[S] N := (TensorProduct.isBaseChange R M S).lift f
  have hΦ : ∀ x, Φ (1 ⊗ₜ x) = f x := fun x => (TensorProduct.isBaseChange R M S).lift_eq f x
  let j : ∀ r, S ⊗[R] M →ₗ[S] T r ⊗[R] M := fun r =>
    (TensorProduct.isBaseChange R M S).lift (TensorProduct.mk R (T r) M 1)
  have hj : ∀ r x, j r (1 ⊗ₜ x) = 1 ⊗ₜ x := fun r x =>
    (TensorProduct.isBaseChange R M S).lift_eq (TensorProduct.mk R (T r) M 1) x
  have hjb : ∀ r, IsBaseChange (T r) (j r) := fun r => by
    refine IsBaseChange.of_comp (TensorProduct.isBaseChange R M S) ?_
    rw [show ((j r : S ⊗[R] M →ₗ[R] T r ⊗[R] M)) ∘ₗ TensorProduct.mk R S M 1 =
      TensorProduct.mk R (T r) M 1 from LinearMap.ext (hj r)]
    exact TensorProduct.isBaseChange R M (T r)
  have hjl : ∀ r : s, IsLocalizedModule.Away r.1 (j r) := fun r =>
    (isLocalizedModule_iff_isBaseChange (.powers r.1) (T r) (j r)).2 (hjb r)
  have hgl : ∀ r : s, IsLocalizedModule.Away r.1 (g r) := fun r =>
    (isLocalizedModule_iff_isBaseChange (.powers r.1) (T r) (g r)).2 (hg r)
  have hbij : Function.Bijective Φ :=
    bijective_of_isLocalized_span s hs (fun r => T r ⊗[R] M) j O g Φ fun r => by
      have he : IsLocalizedModule.map (.powers r.1) (j r) (g r) Φ =
          (hgf r).equiv.toLinearMap.restrictScalars S := by
        refine IsLocalizedModule.linearMap_ext (.powers r.1) (j r) (g r) ?_
        rw [IsLocalizedModule.map_comp]
        refine (TensorProduct.isBaseChange R M S).algHom_ext _ _ fun x => ?_
        show g r (Φ (1 ⊗ₜ x)) = (hgf r).equiv (j r (1 ⊗ₜ x))
        rw [hΦ, hj, IsBaseChange.equiv_tmul, one_smul]
        rfl
      rw [he]
      exact (hgf r).equiv.bijective
  exact IsBaseChange.of_equiv (LinearEquiv.ofBijective Φ hbij) hΦ

namespace LinearMap.IsSemilinearBaseChange

variable {R S M N : Type*} [CommRing R] [CommRing S] {φ : R →+* S} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module S N] {f : M →ₛₗ[φ] N}

/-- A bijective map over a bijective map of rings is a base change. -/
theorem of_bijective (hφ : Function.Bijective φ) {g : M →ₛₗ[φ] N} (hg : Function.Bijective g) :
    g.IsSemilinearBaseChange := by
  unfold LinearMap.IsSemilinearBaseChange
  let _ := φ.toAlgebra
  let _ : Module R N := Module.compHom N φ
  have : IsScalarTower R S N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let g' : M →ₗ[R] N :=
    { toFun := g, map_add' := map_add g, map_smul' := fun a x => g.map_smulₛₗ a x }
  let E : S ⊗[R] M →ₗ[S] N := TensorProduct.AlgebraTensorModule.lift
    (((LinearMap.lsmul S (M →ₗ[R] N)).flip g').restrictScalars S)
  have h1 : ∀ x : S ⊗[R] M, ∃ m : M, x = 1 ⊗ₜ m := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨0, (TensorProduct.tmul_zero _ _).symm⟩
    | tmul s m =>
      obtain ⟨r, rfl⟩ := hφ.2 s
      refine ⟨r • m, ?_⟩
      rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
      rfl
    | add x y hx hy =>
      obtain ⟨m, rfl⟩ := hx
      obtain ⟨m', rfl⟩ := hy
      exact ⟨m + m', (TensorProduct.tmul_add _ _ _).symm⟩
  have hE : ∀ m, E (1 ⊗ₜ m) = g m := fun m => one_smul S (g m)
  refine IsBaseChange.of_equiv (LinearEquiv.ofBijective E ⟨fun x y hxy => ?_, fun n => ?_⟩) hE
  · obtain ⟨m, rfl⟩ := h1 x
    obtain ⟨m', rfl⟩ := h1 y
    rw [hg.1 ((hE m).symm.trans (hxy.trans (hE m')))]
  · obtain ⟨m, rfl⟩ := hg.2 n
    exact ⟨1 ⊗ₜ m, hE m⟩

/-- An endomorphism linear over the identity that fixes the source of a base change is the
identity. -/
theorem eq_self_of_apply (hf : f.IsSemilinearBaseChange) {σ : S →+* S} {u : N →ₛₗ[σ] N}
    (hσ : ∀ a, σ a = a) (h : ∀ m, u (f m) = f m) (x : N) : u x = x := by
  unfold LinearMap.IsSemilinearBaseChange at hf
  let _ := φ.toAlgebra
  let _ : Module R N := Module.compHom N φ
  have : IsScalarTower R S N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  induction x using hf.inductionOn with
  | zero => exact map_zero u
  | tmul m => exact h m
  | smul a n hn => rw [u.map_smulₛₗ, hσ, hn]
  | add a b ha hb => rw [map_add, ha, hb]

/-- **Base change is local on the target ring**, for semilinear maps. -/
theorem of_localization_span (f : M →ₛₗ[φ] N) (s : Set S) (hs : Ideal.span s = ⊤)
    (T : s → Type*) [∀ r, CommRing (T r)] (ψ : ∀ r, S →+* T r) (χ : ∀ r, R →+* T r)
    [∀ r, RingHomCompTriple φ (ψ r) (χ r)]
    (hT : ∀ r : s, letI := (ψ r).toAlgebra; IsLocalization.Away r.1 (T r))
    (O : s → Type*) [∀ r, AddCommGroup (O r)] [∀ r, Module (T r) (O r)]
    (g : ∀ r, N →ₛₗ[ψ r] O r) (hg : ∀ r, (g r).IsSemilinearBaseChange)
    (hgf : ∀ r, ((g r).comp f : M →ₛₗ[χ r] O r).IsSemilinearBaseChange) :
    f.IsSemilinearBaseChange := by
  obtain rfl : χ = fun r => (ψ r).comp φ :=
    funext fun r => (RingHomCompTriple.comp_eq (σ₁₂ := φ) (σ₂₃ := ψ r) (σ₁₃ := χ r)).symm
  unfold LinearMap.IsSemilinearBaseChange at hg hgf ⊢
  let _ := φ.toAlgebra
  let _ : ∀ r, Algebra S (T r) := fun r => (ψ r).toAlgebra
  let _ : ∀ r, Algebra R (T r) := fun r => ((ψ r).comp φ).toAlgebra
  let _ : Module R N := Module.compHom N φ
  let _ : ∀ r, Module S (O r) := fun r => Module.compHom (O r) (ψ r)
  let _ : ∀ r, Module R (O r) := fun r => Module.compHom (O r) ((ψ r).comp φ)
  have : IsScalarTower R S N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : ∀ r, IsScalarTower R S (T r) := fun r => IsScalarTower.of_algebraMap_eq' rfl
  have : ∀ r, IsScalarTower R S (O r) := fun r => IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : ∀ r, IsScalarTower S (T r) (O r) := fun r =>
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : ∀ r, IsScalarTower R (T r) (O r) := fun r =>
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : ∀ r : s, IsLocalization.Away r.1 (T r) := hT
  exact IsBaseChange.of_localization_span
    ({ toFun := f, map_add' := map_add f, map_smul' := fun a x => f.map_smulₛₗ a x } : M →ₗ[R] N)
    s hs T O
    (fun r => ({ toFun := g r, map_add' := map_add (g r),
                 map_smul' := fun a x => (g r).map_smulₛₗ a x } : N →ₗ[S] O r))
    hg hgf

end LinearMap.IsSemilinearBaseChange

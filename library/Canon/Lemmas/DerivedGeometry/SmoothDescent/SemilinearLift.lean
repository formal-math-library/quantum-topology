import Canon.DerivedGeometry.DG.FaithfullyFlat
import Canon.Lemmas.DerivedGeometry.EtaleLift.BaseChangeLocal
import Canon.Lemmas.DerivedGeometry.EtaleLift.FlatComposition
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Maps out of a semilinear base change

A semilinear map `f : M → N` that exhibits `N` as a base change is universal among the semilinear
maps out of `M` over ring maps that factor through that of `f`.

## Main definitions and results

* `LinearMap.compAlong`: composites of semilinear maps along a named composite of ring maps.
* `LinearMap.IsSemilinearBaseChange.hom_ext`, `LinearMap.IsSemilinearBaseChange.liftAlong`,
  `LinearMap.IsSemilinearBaseChange.equivOfBaseChange`.
* `ModuleCat.oneTmul f M`: the map `m ↦ 1 ⊗ m`, with `ModuleCat.isSemilinearBaseChange_oneTmul`.
-/

universe u

open CategoryTheory TensorProduct
open scoped ChangeOfRings

variable {R S T M N O : Type*} [CommRing R] [CommRing S] [CommRing T] {φ : R →+* S}
  {χ : R →+* T} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N] [AddCommGroup O]
  [Module T O]

namespace LinearMap

/-- The composite of semilinear maps, over a ring map equal to the composite. -/
def compAlong {ψ : S →+* T} (g : N →ₛₗ[ψ] O) (f : M →ₛₗ[φ] N) (h : χ = ψ.comp φ) :
    M →ₛₗ[χ] O :=
  haveI : RingHomCompTriple φ ψ χ := ⟨h.symm⟩
  g.comp f

@[simp]
theorem compAlong_apply {ψ : S →+* T} (g : N →ₛₗ[ψ] O) (f : M →ₛₗ[φ] N) (h : χ = ψ.comp φ)
    (m : M) : g.compAlong f h m = g (f m) :=
  rfl

namespace IsSemilinearBaseChange

/-- A composite of base changes is a base change. -/
theorem compAlong {ψ : S →+* T} {g : N →ₛₗ[ψ] O} {f : M →ₛₗ[φ] N}
    (hg : g.IsSemilinearBaseChange) (hf : f.IsSemilinearBaseChange) (h : χ = ψ.comp φ) :
    (g.compAlong f h).IsSemilinearBaseChange :=
  haveI : RingHomCompTriple φ ψ χ := ⟨h.symm⟩
  hf.comp hg

variable {f : M →ₛₗ[φ] N} (hf : f.IsSemilinearBaseChange)

include hf

/-- Semilinear maps out of a base change agree when they agree on the image. -/
theorem hom_ext {ψ : S →+* T} {g g' : N →ₛₗ[ψ] O} (h : ∀ m, g (f m) = g' (f m)) : g = g' := by
  refine LinearMap.ext fun x => ?_
  unfold LinearMap.IsSemilinearBaseChange at hf
  let _ := φ.toAlgebra
  let _ : Module R N := Module.compHom N φ
  have : IsScalarTower R S N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  induction x using hf.inductionOn with
  | zero => rw [map_zero, map_zero]
  | tmul m => exact h m
  | smul s n hn => rw [g.map_smulₛₗ, g'.map_smulₛₗ, hn]
  | add a b ha hb => rw [map_add, map_add, ha, hb]

variable (ψ : S →+* T)

/-- A map out of the source of a base change extends. -/
theorem exists_liftAlong (h : M →ₛₗ[χ] O) (hc : χ = ψ.comp φ) :
    ∃ l : N →ₛₗ[ψ] O, ∀ m, l (f m) = h m := by
  subst hc
  unfold LinearMap.IsSemilinearBaseChange at hf
  let _ := φ.toAlgebra
  let _ : Module R N := Module.compHom N φ
  let _ : Module S O := Module.compHom O ψ
  let _ : Module R O := Module.compHom O (ψ.comp φ)
  have : IsScalarTower R S N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower R S O := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let l := hf.lift
    ({ toFun := h, map_add' := map_add h, map_smul' := fun a x => h.map_smulₛₗ a x } : M →ₗ[R] O)
  exact ⟨{ toFun := l, map_add' := map_add l, map_smul' := fun s x => l.map_smul s x },
    fun m => hf.lift_eq _ m⟩

/-- The map out of a base change extending one out of its source. -/
noncomputable def liftAlong (h : M →ₛₗ[χ] O) (hc : χ = ψ.comp φ) : N →ₛₗ[ψ] O :=
  (hf.exists_liftAlong ψ h hc).choose

@[simp]
theorem liftAlong_apply (h : M →ₛₗ[χ] O) (hc : χ = ψ.comp φ) (m : M) :
    hf.liftAlong ψ h hc (f m) = h m :=
  (hf.exists_liftAlong ψ h hc).choose_spec m

omit hf

variable {O' : Type*} [AddCommGroup O'] [Module S O'] {g : M →ₛₗ[φ] O'}

/-- Two base changes along one map of rings are equivalent. -/
noncomputable def equivOfBaseChange (hf : f.IsSemilinearBaseChange)
    (hg : g.IsSemilinearBaseChange) : N ≃ₗ[S] O' :=
  LinearEquiv.ofLinearMap (hf.liftAlong (RingHom.id S) g (RingHom.id_comp φ).symm)
    (hg.liftAlong (RingHom.id S) f (RingHom.id_comp φ).symm)
    (hg.hom_ext fun m => by
      rw [LinearMap.comp_apply, liftAlong_apply, liftAlong_apply, LinearMap.id_apply])
    (hf.hom_ext fun m => by
      rw [LinearMap.comp_apply, liftAlong_apply, liftAlong_apply, LinearMap.id_apply])

@[simp]
theorem equivOfBaseChange_apply (hf : f.IsSemilinearBaseChange) (hg : g.IsSemilinearBaseChange)
    (m : M) : hf.equivOfBaseChange hg (f m) = g m :=
  hf.liftAlong_apply (RingHom.id S) g (RingHom.id_comp φ).symm m

/-- A base change over a bijective map of rings is bijective. -/
theorem bijective (hf : f.IsSemilinearBaseChange) (hφ : Function.Bijective φ) :
    Function.Bijective f := by
  let e := RingEquiv.ofBijective φ hφ
  let l : N →ₛₗ[e.symm.toRingHom] M := hf.liftAlong e.symm.toRingHom (LinearMap.id : M →ₗ[R] M)
    (RingHom.ext fun a => (e.symm_apply_apply a).symm)
  refine Function.bijective_iff_has_inverse.2 ⟨l, fun m => hf.liftAlong_apply _ _ _ m, fun x => ?_⟩
  exact hf.eq_self_of_apply (σ := φ.comp e.symm.toRingHom)
    (u := f.compAlong l rfl) (fun a => e.apply_symm_apply a)
    (fun m => congrArg f (hf.liftAlong_apply _ _ _ m)) x

end IsSemilinearBaseChange

end LinearMap

namespace ModuleCat

variable {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) (V : ModuleCat.{u} A)

/-- The map `m ↦ 1 ⊗ m`. -/
noncomputable def oneTmul : V →ₛₗ[f] ((extendScalars.{u, u, u} f).obj V : ModuleCat.{u} B) where
  toFun m := (1 : B) ⊗ₜ[A,f] m
  map_add' _ _ := TensorProduct.tmul_add _ _ _
  map_smul' a m := by
    refine Eq.trans ?_ (ExtendScalars.smul_tmul f (f a) 1 m).symm
    rw [mul_one]
    let _ := f.toAlgebra
    change (1 : B) ⊗ₜ[A] (a • m) = (f a) ⊗ₜ[A] m
    exact (TensorProduct.smul_tmul a (1 : B) m).symm.trans
      (congrArg (· ⊗ₜ[A] m) (mul_one (f a)))

/-- `m ↦ 1 ⊗ m` is a base change. -/
theorem isSemilinearBaseChange_oneTmul : (oneTmul f V).IsSemilinearBaseChange := by
  unfold LinearMap.IsSemilinearBaseChange
  let _ := f.toAlgebra
  exact TensorProduct.isBaseChange A V B

end ModuleCat

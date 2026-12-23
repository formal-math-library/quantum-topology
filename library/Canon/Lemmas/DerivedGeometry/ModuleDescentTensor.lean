import Canon.Lemmas.DerivedGeometry.SmoothDescent.SemilinearLift
import Mathlib.RingTheory.IsTensorProduct

/-!
# Modules over a tensor product of algebras

For algebras `S` and `A` over `k` and a module `M` over `A`, the extension of `M` along `A → S ⊗ A`
is that of `M`, as a module over `k`, along `k → S`.

## Main definitions and results, in `DerivedGeometry.ModuleDescent`

* `toRight S M`: the map from the second extension to the first, with `1 ⊗ m ↦ 1 ⊗ m`.
* `bijective_toRight`: it is bijective.
-/

universe u

open CategoryTheory TensorProduct

noncomputable section

namespace DerivedGeometry.ModuleDescent

/-- The first inclusion into a tensor product, as a map of rings. -/
abbrev leftHom (k S A : Type u) [CommRing k] [CommRing S] [CommRing A] [Algebra k S]
    [Algebra k A] : S →+* S ⊗[k] A :=
  (Algebra.TensorProduct.includeLeft : S →ₐ[k] S ⊗[k] A).toRingHom

/-- The second inclusion into a tensor product, as a map of rings. -/
abbrev rightHom (k S A : Type u) [CommRing k] [CommRing S] [CommRing A] [Algebra k S]
    [Algebra k A] : A →+* S ⊗[k] A :=
  (Algebra.TensorProduct.includeRight : A →ₐ[k] S ⊗[k] A).toRingHom

variable {k S A : Type u} [CommRing k] [CommRing S] [CommRing A] [Algebra k S] [Algebra k A]

/-- A module over `A`, as one over `k`. -/
abbrev ground (M : ModuleCat.{u} A) : ModuleCat.{u} k :=
  (ModuleCat.restrictScalars (algebraMap k A)).obj M

/-- The map `m ↦ 1 ⊗ m`, linear over `k`. -/
def groundOneTmul {B : Type u} [CommRing B] (f : A →+* B) (M : ModuleCat.{u} A) :
    ground (k := k) M →ₛₗ[f.comp (algebraMap k A)] (ModuleCat.extendScalars.{u, u, u} f).obj M where
  toFun := ModuleCat.oneTmul f M
  map_add' := map_add (ModuleCat.oneTmul f M)
  map_smul' r m := (ModuleCat.oneTmul f M).map_smulₛₗ (algebraMap k A r) m

variable (S) in
/-- The map `S ⊗ M ⟶ (S ⊗ A) ⊗ M`, with `1 ⊗ m ↦ 1 ⊗ m`. -/
def toRight (M : ModuleCat.{u} A) :
    ((ModuleCat.extendScalars.{u, u, u} (algebraMap k S)).obj (ground M) : ModuleCat.{u} S)
      →ₛₗ[leftHom k S A]
        ((ModuleCat.extendScalars.{u, u, u} (rightHom k S A)).obj M : ModuleCat.{u} (S ⊗[k] A)) :=
  (ModuleCat.isSemilinearBaseChange_oneTmul (algebraMap k S) (ground M)).liftAlong (leftHom k S A)
    (groundOneTmul (rightHom k S A) M)
    (RingHom.ext fun r => (AlgHom.commutes (Algebra.TensorProduct.includeRight : A →ₐ[k] S ⊗[k] A)
      r).trans (AlgHom.commutes (Algebra.TensorProduct.includeLeft : S →ₐ[k] S ⊗[k] A) r).symm)

theorem toRight_oneTmul (M : ModuleCat.{u} A) (m : ground (k := k) M) :
    toRight (k := k) S M (ModuleCat.oneTmul (algebraMap k S) (ground M) m) =
      ModuleCat.oneTmul (rightHom k S A) M m :=
  LinearMap.IsSemilinearBaseChange.liftAlong_apply _ _ _ _ m

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- The extension of a module along the second inclusion is its tensor product with the first
factor. -/
theorem exists_tensorEquiv (M : ModuleCat.{u} A) :
    ∃ κ : S ⊗[k] ground (k := k) M ≃+
        ((ModuleCat.extendScalars.{u, u, u} (rightHom k S A)).obj M : ModuleCat.{u} (S ⊗[k] A)),
      ∀ s (m : ground (k := k) M), κ (s ⊗ₜ m) =
        leftHom k S A s • ModuleCat.oneTmul (rightHom k S A) M m := by
  let _ : Module A (ground (k := k) M) := inferInstanceAs (Module A M)
  have : IsScalarTower k A (ground (k := k) M) := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  refine ⟨(Algebra.IsPushout.cancelBaseChange k S A (S ⊗[k] A)
    (ground (k := k) M)).symm.toAddEquiv, fun s m => ?_⟩
  refine (Algebra.IsPushout.cancelBaseChange_symm_tmul k S A (S ⊗[k] A) (ground (k := k) M)
    s m).trans ?_
  exact congrArg (fun b : S ⊗[k] A => b ⊗ₜ[A] m) (mul_one (s ⊗ₜ[k] (1 : A))).symm

/-- The extension of a module over `k`, as a tensor product over `k`. -/
def extendEquiv (S : Type u) [CommRing S] [Algebra k S] (N : ModuleCat.{u} k) :
    ((ModuleCat.extendScalars.{u, u, u} (algebraMap k S)).obj N : ModuleCat.{u} S) ≃+ S ⊗[k] N :=
  let e : (ModuleCat.restrictScalars (algebraMap k S)).obj (ModuleCat.of S S) ≃ₗ[k] S :=
    { AddEquiv.refl S with map_smul' := fun r s => (Algebra.smul_def (A := S) r s).symm }
  let L := TensorProduct.congr e (LinearEquiv.refl k N)
  L.toAddEquiv

theorem extendEquiv_smul_oneTmul (N : ModuleCat.{u} k) (s : S) (n : N) :
    extendEquiv S N (s • ModuleCat.oneTmul (algebraMap k S) N n) = s ⊗ₜ n :=
  congrArg (fun s : S => s ⊗ₜ[k] n) (mul_one s)

theorem bijective_toRight (M : ModuleCat.{u} A) : Function.Bijective (toRight (k := k) S M) := by
  obtain ⟨κ, hκ⟩ := exists_tensorEquiv (k := k) (S := S) M
  let e := extendEquiv S (ground (k := k) M)
  have h (x) : toRight (k := k) S M (e.symm x) = κ x := by
    induction x with
    | zero => rw [map_zero, map_zero, map_zero]
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | tmul s m =>
      rw [hκ, ← extendEquiv_smul_oneTmul, AddEquiv.symm_apply_apply, LinearMap.map_smulₛₗ,
        toRight_oneTmul]
  have h' : (toRight (k := k) S M : _ → _) = κ ∘ e :=
    funext fun x => (congrArg _ (e.symm_apply_apply x).symm).trans (h (e x))
  rw [h']
  exact κ.bijective.comp e.bijective

end DerivedGeometry.ModuleDescent

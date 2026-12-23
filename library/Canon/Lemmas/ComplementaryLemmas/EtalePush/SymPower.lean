import Mathlib.LinearAlgebra.TensorPower.Symmetric
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.Data.ZMod.Basic

/-!
# Symmetric powers of abelian groups

## Main definitions

* `ComplementaryLemmas.symPowMap`: the map `Sym^k M → Sym^k M'` of an additive map `M → M'`.
* `ComplementaryLemmas.symModMap`: the map `ℤ/N' ⊗ Sym^k M → ℤ/N ⊗ Sym^k M'`, for `N ∣ N'`.
-/

universe u

open scoped TensorProduct

noncomputable section

namespace ComplementaryLemmas

variable {M M' M'' : Type u} [AddCommGroup M] [AddCommGroup M'] [AddCommGroup M'']

/-- The map `Sym^k f : Sym^k M → Sym^k M'` of an additive map `f`. It is
`SymmetricPower.mapLinear` for groups in any universe. -/
def symPowMap (k : ℕ) (f : M →+ M') : Sym[ℤ]^k M →ₗ[ℤ] Sym[ℤ]^k M' :=
  AddMonoidHom.toIntLinearMap <| AddCon.lift _ ((SymmetricPower.mk ℤ (Fin k) M').toAddMonoidHom.comp
    (PiTensorProduct.map fun _ ↦ f.toIntLinearMap).toAddMonoidHom) <|
    AddCon.addConGen_le.2 fun x y h ↦ by
      cases h with
      | perm e g =>
        rw [AddCon.ker_rel]
        change SymmetricPower.mk ℤ (Fin k) M' (PiTensorProduct.map (fun _ ↦ f.toIntLinearMap)
            (⨂ₜ[ℤ] i, g i)) = SymmetricPower.mk ℤ (Fin k) M'
              (PiTensorProduct.map (fun _ ↦ f.toIntLinearMap) (⨂ₜ[ℤ] i, g (e i)))
        rw [PiTensorProduct.map_tprod, PiTensorProduct.map_tprod]
        exact (SymmetricPower.tprod_equiv e fun i ↦ f (g i)).symm

lemma symPowMap_mk (k : ℕ) (f : M →+ M') (t : ⨂[ℤ] _ : Fin k, M) :
    symPowMap k f (SymmetricPower.mk ℤ (Fin k) M t) =
      SymmetricPower.mk ℤ (Fin k) M' (PiTensorProduct.map (fun _ ↦ f.toIntLinearMap) t) := rfl

lemma symPowMap_id (k : ℕ) : symPowMap k (AddMonoidHom.id M) = LinearMap.id :=
  LinearMap.ext fun x ↦ AddCon.induction_on x fun t ↦
    congrArg (SymmetricPower.mk ℤ (Fin k) M) (LinearMap.congr_fun PiTensorProduct.map_id t)

lemma symPowMap_comp (k : ℕ) (g : M' →+ M'') (f : M →+ M') :
    symPowMap k (g.comp f) = symPowMap k g ∘ₗ symPowMap k f :=
  LinearMap.ext fun x ↦ AddCon.induction_on x fun t ↦
    congrArg (SymmetricPower.mk ℤ (Fin k) M'') (LinearMap.congr_fun
      (PiTensorProduct.map_comp (fun _ ↦ g.toIntLinearMap) (fun _ ↦ f.toIntLinearMap)) t)

/-- The map `ℤ/N' ⊗ Sym^k M → ℤ/N ⊗ Sym^k M'` of an additive map `f : M → M'`, for `N ∣ N'`. -/
def symModMap (k : ℕ) {N N' : ℕ} (h : N ∣ N') (f : M →+ M') :
    (ZMod N' ⊗[ℤ] Sym[ℤ]^k M) →+ (ZMod N ⊗[ℤ] Sym[ℤ]^k M') :=
  (TensorProduct.map (ZMod.castHom h (ZMod N)).toAddMonoidHom.toIntLinearMap
    (symPowMap k f)).toAddMonoidHom

lemma symModMap_tmul (k : ℕ) {N N' : ℕ} (h : N ∣ N') (f : M →+ M') (c : ZMod N')
    (x : Sym[ℤ]^k M) :
    symModMap k h f (c ⊗ₜ x) = (ZMod.castHom h (ZMod N) c) ⊗ₜ symPowMap k f x := rfl

lemma symModMap_id (k N : ℕ) :
    symModMap k (dvd_refl N) (AddMonoidHom.id M) = AddMonoidHom.id _ := by
  ext x
  induction x with
  | zero => simp
  | tmul c x => rw [symModMap_tmul, symPowMap_id, ZMod.castHom_self]; rfl
  | add x y hx hy => rw [map_add, hx, hy]; rfl

lemma symModMap_comp (k : ℕ) {N N' N'' : ℕ} (h : N ∣ N') (h' : N' ∣ N'') (g : M' →+ M'')
    (f : M →+ M') :
    symModMap k (h.trans h') (g.comp f) = (symModMap k h g).comp (symModMap k h' f) := by
  ext x
  induction x with
  | zero => simp
  | tmul c x =>
    rw [AddMonoidHom.comp_apply, symModMap_tmul, symModMap_tmul, symModMap_tmul, symPowMap_comp,
      LinearMap.comp_apply, ← RingHom.comp_apply, ZMod.castHom_comp]
  | add x y hx hy => rw [map_add, hx, hy, map_add]

end ComplementaryLemmas

/-
Localisation of equivariant modules at semi-invariants.
-/
import Canon.Lemmas.AffineGroup.Cohomological.ModuleOperations
import Mathlib.RingTheory.Localization.BaseChange

/-!
# Localisation of equivariant modules

The localisation of an equivariant module at a semi-invariant `q` is an equivariant module over
the localised comodule algebra and over the algebra itself; the map to it is equivariant, with
kernel and cokernel killed elementwise by powers of `q`.

## Main results

* `RightComodule.EquivariantModule.exists_away`: the localised module.
-/

noncomputable section

open Coalgebra TensorProduct CategoryTheory

universe u

namespace RightComodule

variable {k H A : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing A] [Algebra k A]

/-- The action is associative. -/
theorem tensorAct_mul {M : Type u} [AddCommGroup M] [Module k M] [Module A M]
    [IsScalarTower k A M] (z z' : A ⊗[k] H) (w : M ⊗[k] H) :
    tensorAct H M (z * z') w = tensorAct H M z (tensorAct H M z' w) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a h =>
    induction z' using TensorProduct.induction_on with
    | zero => simp
    | tmul b g =>
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul m e => simp [mul_smul, mul_assoc]
      | add x y hx hy => simp only [map_add, hx, hy]
    | add x y hx hy => simp only [mul_add, map_add, LinearMap.add_apply, hx, hy]
  | add x y hx hy => simp only [add_mul, map_add, LinearMap.add_apply, hx, hy]

namespace EquivariantModule

variable {P : RightComodule k H A}

section Coaction

variable {A' : Type u} [CommRing A'] [Algebra A A'] [Algebra k A'] [IsScalarTower k A A']

/-- The product of a tensor over the localised algebra and a tensor over the module. -/
def pairTensor (M : EquivariantModule P) : A' ⊗[k] H →ₗ[k] M.comod.carrier ⊗[k] H →ₗ[k]
    (A' ⊗[A] M.comod.carrier) ⊗[k] H :=
  TensorProduct.map₂
    (LinearMap.mk₂ k (fun (a : A') (m : M.comod.carrier) ↦ a ⊗ₜ[A] m)
      (fun a b m ↦ TensorProduct.add_tmul a b m) (fun r a m ↦ (TensorProduct.smul_tmul' r a m).symm)
      (fun a m n ↦ TensorProduct.tmul_add a m n) (fun r a m ↦ TensorProduct.tmul_smul r a m))
    (LinearMap.mul k H)

/-- The product of pure tensors. -/
@[simp]
theorem pairTensor_tmul (M : EquivariantModule P) (a : A') (h : H) (m : M.comod.carrier) (g : H) :
    M.pairTensor (a ⊗ₜ[k] h) (m ⊗ₜ[k] g) = (a ⊗ₜ[A] m) ⊗ₜ[k] (h * g) := by
  simp [pairTensor]

/-- The product is balanced over the algebra. -/
theorem pairTensor_act (M : EquivariantModule P) (z : A ⊗[k] H) (y : A' ⊗[k] H)
    (w : M.comod.carrier ⊗[k] H) :
    M.pairTensor (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k A A') (AlgHom.id k H) z * y)
      w = M.pairTensor y (tensorAct H _ z w) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a h =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul b g =>
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul m e =>
        simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
          Algebra.TensorProduct.tmul_mul_tmul, pairTensor_tmul, tensorAct_tmul]
        rw [show (IsScalarTower.toAlgHom k A A') a * b = a • b from (Algebra.smul_def a b).symm,
          TensorProduct.smul_tmul, mul_left_comm, mul_assoc]
      | add u v hu hv => simp only [map_add, hu, hv]
    | add u v hu hv => simp only [mul_add, map_add, LinearMap.add_apply, hu, hv]
  | add u v hu hv => simp only [map_add, add_mul, LinearMap.add_apply, hu, hv]

/-- The product is linear over the localised algebra. -/
theorem pairTensor_mul (M : EquivariantModule P) (z y : A' ⊗[k] H)
    (w : M.comod.carrier ⊗[k] H) :
    M.pairTensor (z * y) w = tensorAct H _ z (M.pairTensor y w) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a h =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul b g =>
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul m e => simp [mul_assoc, TensorProduct.smul_tmul']
      | add u v hu hv => simp only [map_add, hu, hv]
    | add u v hu hv => simp only [mul_add, map_add, LinearMap.add_apply, hu, hv]
  | add u v hu hv => simp only [map_add, add_mul, LinearMap.add_apply, hu, hv]

/-- The coaction on a base change along an equivariant algebra map. -/
theorem exists_baseChange_coact (M : EquivariantModule P) {Q : RightComodule k H A'}
    (hQ : Q.IsAlgebraCoaction)
    (hα : P.IsEquivariant Q (IsScalarTower.toAlgHom k A A').toLinearMap) :
    ∃ δ : A' ⊗[A] M.comod.carrier →ₗ[k] (A' ⊗[A] M.comod.carrier) ⊗[k] H,
      (∀ a m, δ (a ⊗ₜ m) = M.pairTensor (Q.coact a) (M.comod.coact m)) ∧
      (TensorProduct.assoc k _ H H).toLinearMap ∘ₗ δ.rTensor H ∘ₗ δ =
          (comul (R := k) (A := H)).lTensor _ ∘ₗ δ ∧
      (counit (R := k) (A := H)).lTensor _ ∘ₗ δ = (TensorProduct.mk k _ k).flip 1 := by
  have hQα : ∀ r, Q.coact (algebraMap A A' r) =
      Algebra.TensorProduct.map (IsScalarTower.toAlgHom k A A') (AlgHom.id k H) (P.coact r) :=
    fun r ↦ (hα.apply r).symm
  let f : A' →+ M.comod.carrier →+ (A' ⊗[A] M.comod.carrier) ⊗[k] H :=
    { toFun := fun a ↦ ((M.pairTensor (Q.coact a)) ∘ₗ M.comod.coact).toAddMonoidHom
      map_zero' := by ext m; simp
      map_add' := fun a b ↦ by ext m; simp }
  let δ₀ : A' ⊗[A] M.comod.carrier →+ (A' ⊗[A] M.comod.carrier) ⊗[k] H :=
    TensorProduct.liftAddHom f fun r a m ↦ by
      change M.pairTensor (Q.coact (r • a)) (M.comod.coact m) =
        M.pairTensor (Q.coact a) (M.comod.coact (r • m))
      rw [Algebra.smul_def, hQ.coact_mul, hQα, M.coact_smul, pairTensor_act]
  have hδ₀ : ∀ a m, δ₀ (a ⊗ₜ m) = M.pairTensor (Q.coact a) (M.comod.coact m) := fun a m ↦ rfl
  let δ : A' ⊗[A] M.comod.carrier →ₗ[k] (A' ⊗[A] M.comod.carrier) ⊗[k] H :=
    { toFun := δ₀
      map_add' := map_add δ₀
      map_smul' := fun c x ↦ by
        induction x using TensorProduct.induction_on with
        | zero => simp
        | tmul a m => rw [TensorProduct.smul_tmul', hδ₀, map_smul, map_smul, hδ₀]; rfl
        | add x y hx hy => simp only [smul_add, map_add, hx, hy] }
  refine ⟨δ, hδ₀, LinearMap.ext fun x ↦ ?_, LinearMap.ext fun x ↦ ?_⟩
  · induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a m =>
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [show δ (a ⊗ₜ m) = _ from hδ₀ a m]
      let F : A' ⊗[k] (H ⊗[k] H) →ₗ[k] M.comod.carrier ⊗[k] (H ⊗[k] H) →ₗ[k]
          (A' ⊗[A] M.comod.carrier) ⊗[k] (H ⊗[k] H) :=
        TensorProduct.map₂
          (LinearMap.mk₂ k (fun (a : A') (m : M.comod.carrier) ↦ a ⊗ₜ[A] m)
            (fun a b m ↦ TensorProduct.add_tmul a b m)
            (fun r a m ↦ (TensorProduct.smul_tmul' r a m).symm)
            (fun a m n ↦ TensorProduct.tmul_add a m n)
            (fun r a m ↦ TensorProduct.tmul_smul r a m))
          (LinearMap.mul k (H ⊗[k] H))
      have h1 : ∀ (z : A' ⊗[k] H) (w : M.comod.carrier ⊗[k] H),
          TensorProduct.assoc k _ H H (δ.rTensor H (M.pairTensor z w)) =
            F (TensorProduct.assoc k A' H H (Q.coact.rTensor H z))
              (TensorProduct.assoc k _ H H (M.comod.coact.rTensor H w)) := by
        intro z w
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul b g =>
          induction w using TensorProduct.induction_on with
          | zero => simp
          | tmul n e =>
            rw [pairTensor_tmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
              LinearMap.rTensor_tmul, show δ (b ⊗ₜ n) = _ from hδ₀ b n]
            induction Q.coact b using TensorProduct.induction_on with
            | zero => simp
            | tmul b' g' =>
              induction M.comod.coact n using TensorProduct.induction_on with
              | zero => simp
              | tmul n' e' => simp [F]
              | add u v hu hv => simp only [map_add, add_tmul, hu, hv]
            | add u v hu hv => simp only [map_add, add_tmul, LinearMap.add_apply, hu, hv]
          | add u v hu hv => simp only [map_add, hu, hv]
        | add u v hu hv => simp only [map_add, LinearMap.add_apply, hu, hv]
      have h2 : ∀ (z : A' ⊗[k] H) (w : M.comod.carrier ⊗[k] H),
          F ((comul (R := k) (A := H)).lTensor A' z) ((comul (R := k) (A := H)).lTensor _ w) =
            (comul (R := k) (A := H)).lTensor _ (M.pairTensor z w) := by
        intro z w
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul b g =>
          induction w using TensorProduct.induction_on with
          | zero => simp
          | tmul n e => simp [F]
          | add u v hu hv => simp only [map_add, hu, hv]
        | add u v hu hv => simp only [map_add, LinearMap.add_apply, hu, hv]
      rw [h1, assoc_rTensor_coact, M.comod.coassoc_apply, h2]
    | add u v hu hv => simp only [map_add, hu, hv]
  · induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a m =>
      simp only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply]
      rw [show δ (a ⊗ₜ m) = _ from hδ₀ a m]
      let G : A' ⊗[k] k →ₗ[k] M.comod.carrier ⊗[k] k →ₗ[k] (A' ⊗[A] M.comod.carrier) ⊗[k] k :=
        TensorProduct.map₂
          (LinearMap.mk₂ k (fun (a : A') (m : M.comod.carrier) ↦ a ⊗ₜ[A] m)
            (fun a b m ↦ TensorProduct.add_tmul a b m)
            (fun r a m ↦ (TensorProduct.smul_tmul' r a m).symm)
            (fun a m n ↦ TensorProduct.tmul_add a m n)
            (fun r a m ↦ TensorProduct.tmul_smul r a m))
          (LinearMap.mul k k)
      have h1 : ∀ (z : A' ⊗[k] H) (w : M.comod.carrier ⊗[k] H),
          (counit (R := k) (A := H)).lTensor _ (M.pairTensor z w) =
            G ((counit (R := k) (A := H)).lTensor A' z)
              ((counit (R := k) (A := H)).lTensor _ w) := by
        intro z w
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul b g =>
          induction w using TensorProduct.induction_on with
          | zero => simp
          | tmul n e => simp [G]
          | add u v hu hv => simp only [map_add, hu, hv]
        | add u v hu hv => simp only [map_add, LinearMap.add_apply, hu, hv]
      have hc : (counit (R := k) (A := H)).lTensor A' (Q.coact a) = a ⊗ₜ 1 :=
        (TensorProduct.rid k A').injective
          ((Q.rid_lTensor_counit_coact a).trans (by simp))
      rw [h1, hc, M.comod.counit_apply]
      simp [G]
    | add u v hu hv => simp only [map_add, hu, hv]

end Coaction

/-- The localisation of an equivariant module at a semi-invariant. -/
theorem exists_away (hP : P.IsAlgebraCoaction) (M : EquivariantModule P) {q : A}
    (hq : P.IsSemiInvariant q) :
    ∃ (M' : EquivariantModule (hP.away (Localization.Away q) q hq)) (M₀ : EquivariantModule P)
      (_ : M₀.comod ≅ M'.comod) (i : Hom M M₀),
      (∀ x, i.toLinearMap x = 0 → ∃ n : ℕ, q ^ n • x = 0) ∧
        (∀ y, ∃ (n : ℕ) (x : M.comod.carrier), i.toLinearMap x = q ^ n • y) ∧
        ∀ (n : ℕ) (y : M₀.comod.carrier), q ^ n • y = 0 → y = 0 := by
  let A' := Localization.Away q
  have hQ := hP.isAlgebraCoaction_away A' q hq
  obtain ⟨δ, hδ, h1, h2⟩ :=
    M.exists_baseChange_coact hQ (hP.isEquivariant_algebraMap_away A' q hq)
  let C : Comod.{u, u, u} k H :=
    { carrier := A' ⊗[A] M.comod.carrier, coact := δ, coassoc := h1, counit := h2 }
  let _ : Module A' C.carrier := inferInstanceAs (Module A' (A' ⊗[A] M.comod.carrier))
  have _ : IsScalarTower k A' C.carrier :=
    inferInstanceAs (IsScalarTower k A' (A' ⊗[A] M.comod.carrier))
  let _ : Module A C.carrier := inferInstanceAs (Module A (A' ⊗[A] M.comod.carrier))
  have _ : IsScalarTower k A C.carrier :=
    inferInstanceAs (IsScalarTower k A (A' ⊗[A] M.comod.carrier))
  have hsmul : ∀ (a : A') (x : A' ⊗[A] M.comod.carrier),
      δ (a • x) = tensorAct H _ ((hP.away A' q hq).coact a) (δ x) := fun a x ↦ by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul b m => rw [TensorProduct.smul_tmul', smul_eq_mul, hδ, hQ.coact_mul, pairTensor_mul, hδ]
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]
  have hsmul' : ∀ (a : A) (x : A' ⊗[A] M.comod.carrier),
      δ (a • x) = tensorAct H _ (P.coact a) (δ x) := fun a x ↦ by
    rw [← algebraMap_smul A' a x, hsmul, hP.away_coact_algebraMap]
    induction P.coact a using TensorProduct.induction_on with
    | zero => simp
    | tmul r h =>
      induction δ x using TensorProduct.induction_on with
      | zero => simp
      | tmul y g => simp
      | add u v hu hv => simp only [map_add, hu, hv]
    | add u v hu hv => simp only [map_add, LinearMap.add_apply, hu, hv]
  let i : M.comod.carrier →ₗ[A] A' ⊗[A] M.comod.carrier := TensorProduct.mk A A' _ 1
  have hi : C.coact ∘ₗ i.restrictScalars k = (i.restrictScalars k).rTensor H ∘ₗ M.comod.coact := by
    refine LinearMap.ext fun m ↦ ?_
    change δ (1 ⊗ₜ m) = _
    rw [hδ, hQ.coact_one, LinearMap.comp_apply]
    induction M.comod.coact m using TensorProduct.induction_on with
    | zero => simp
    | tmul n e => simp [i, Algebra.TensorProduct.one_def]
    | add u v hu hv => simp only [map_add, hu, hv]
  refine ⟨{ comod := C, coact_smul := hsmul }, { comod := C, coact_smul := hsmul' }, Iso.refl _,
    { toLinearMap := i, comm := hi }, fun x hx ↦ ?_, fun y ↦ ?_, fun n y hy ↦ ?_⟩
  · obtain ⟨⟨_, n, rfl⟩, hn⟩ :=
      (IsLocalizedModule.eq_zero_iff (Submonoid.powers q) i).mp hx
    exact ⟨n, hn⟩
  · obtain ⟨⟨x, ⟨_, n, rfl⟩⟩, hn⟩ := IsLocalizedModule.surj (Submonoid.powers q) i y
    exact ⟨n, x, hn.symm⟩
  · rw [← algebraMap_smul A' (q ^ n) y] at hy
    exact (((IsLocalization.Away.algebraMap_isUnit q).pow n).smul_eq_zero).mp
      (by rwa [map_pow] at hy)

end EquivariantModule

end RightComodule

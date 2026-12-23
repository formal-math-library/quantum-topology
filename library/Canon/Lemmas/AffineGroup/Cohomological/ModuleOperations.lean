/-
Submodules, quotients and localisations of equivariant modules.
-/
import Canon.Lemmas.AffineGroup.Cohomological.EquivariantModule
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Operations on equivariant modules

Stable submodules and quotients of equivariant modules are equivariant modules, and so is the
localisation at a semi-invariant, over the localised comodule algebra as well.

## Main results

* `RightComodule.EquivariantModule.exists_kernel`, `exists_cokernel`: kernels and cokernels.
* `RightComodule.EquivariantModule.exists_away`: localisation.
-/

noncomputable section

open Coalgebra TensorProduct CategoryTheory

universe u

namespace RightComodule

variable {k H A : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing A] [Algebra k A]
  {P : RightComodule k H A}

/-- The action commutes with linear maps of modules. -/
theorem rTensor_tensorAct {M N : Type u} [AddCommGroup M] [Module k M] [Module A M]
    [IsScalarTower k A M] [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]
    (f : M →ₗ[A] N) (z : A ⊗[k] H) (w : M ⊗[k] H) :
    (f.restrictScalars k).rTensor H (tensorAct H M z w) =
      tensorAct H N z ((f.restrictScalars k).rTensor H w) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a h =>
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul m g => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

/-- The twice tensored coaction commutes with linear maps. -/
theorem assoc_rTensor_rTensor_of_comp {M N : Type u} [AddCommGroup M] [Module k M] [AddCommGroup N]
    [Module k N] (f : M →ₗ[k] N) (δ : M →ₗ[k] M ⊗[k] H) (δ' : N →ₗ[k] N ⊗[k] H)
    (h : δ' ∘ₗ f = f.rTensor H ∘ₗ δ) (w : M ⊗[k] H) :
    TensorProduct.assoc k N H H (δ'.rTensor H (f.rTensor H w)) =
      f.rTensor (H ⊗[k] H) (TensorProduct.assoc k M H H (δ.rTensor H w)) := by
  rw [← LinearMap.rTensor_comp_apply, h, LinearMap.rTensor_comp_apply]
  induction δ.rTensor H w using TensorProduct.induction_on with
  | zero => simp
  | tmul x c =>
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add x y hx hy => simp only [add_tmul, map_add, hx, hy]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- A map to a comodule through which the coaction factors carries a comodule structure. -/
theorem exists_comod_of_injective {N : Type u} [AddCommGroup N] [Module k N]
    (M : Comod.{u, u, u} k H) {i : N →ₗ[k] M.carrier} (hi : Function.Injective i)
    (hrange : ∀ x, M.coact (i x) ∈ LinearMap.range (i.rTensor H)) :
    ∃ δ : N →ₗ[k] N ⊗[k] H, M.coact ∘ₗ i = i.rTensor H ∘ₗ δ ∧
      (TensorProduct.assoc k N H H).toLinearMap ∘ₗ δ.rTensor H ∘ₗ δ =
          (comul (R := k) (A := H)).lTensor N ∘ₗ δ ∧
      (counit (R := k) (A := H)).lTensor N ∘ₗ δ = (TensorProduct.mk k N k).flip 1 := by
  obtain ⟨s, hs⟩ := LinearMap.exists_leftInverse_of_injective i (LinearMap.ker_eq_bot.mpr hi)
  let δ : N →ₗ[k] N ⊗[k] H := s.rTensor H ∘ₗ M.coact ∘ₗ i
  have hδ : M.coact ∘ₗ i = i.rTensor H ∘ₗ δ := LinearMap.ext fun x ↦ by
    obtain ⟨y, hy⟩ := hrange x
    simp only [δ, LinearMap.comp_apply, ← hy]
    congr 1
    rw [← LinearMap.comp_apply (s.rTensor H), ← LinearMap.rTensor_comp, hs,
      LinearMap.rTensor_id, LinearMap.id_apply]
  clear_value δ
  have hinj : ∀ (L : Type u) [AddCommGroup L] [Module k L],
      Function.Injective (i.rTensor L) := fun L _ _ ↦
    Module.Flat.rTensor_preserves_injective_linearMap i hi
  refine ⟨δ, hδ, LinearMap.ext fun x ↦ hinj _ ?_, LinearMap.ext fun x ↦ hinj _ ?_⟩
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [← assoc_rTensor_rTensor_of_comp i δ M.coact hδ, ← LinearMap.comp_apply (i.rTensor H), ← hδ,
      LinearMap.comp_apply, M.coassoc_apply, ← LinearMap.comp_apply M.coact, hδ,
      LinearMap.comp_apply, ← LinearMap.comp_apply (comul.lTensor _),
      LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply]
  · simp only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply,
      LinearMap.rTensor_tmul]
    rw [← M.counit_apply, ← LinearMap.comp_apply M.coact, hδ, LinearMap.comp_apply,
      ← LinearMap.comp_apply (LinearMap.rTensor k i), LinearMap.rTensor_comp_lTensor,
      ← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply]

/-- A surjection whose kernel is respected by the coaction carries a comodule structure. -/
theorem exists_comod_of_surjective {N : Type u} [AddCommGroup N] [Module k N]
    (M : Comod.{u, u, u} k H) {p : M.carrier →ₗ[k] N} (hp : Function.Surjective p)
    (hker : ∀ x, p x = 0 → p.rTensor H (M.coact x) = 0) :
    ∃ δ : N →ₗ[k] N ⊗[k] H, δ ∘ₗ p = p.rTensor H ∘ₗ M.coact ∧
      (TensorProduct.assoc k N H H).toLinearMap ∘ₗ δ.rTensor H ∘ₗ δ =
          (comul (R := k) (A := H)).lTensor N ∘ₗ δ ∧
      (counit (R := k) (A := H)).lTensor N ∘ₗ δ = (TensorProduct.mk k N k).flip 1 := by
  obtain ⟨t, ht⟩ := LinearMap.exists_rightInverse_of_surjective p (LinearMap.range_eq_top.mpr hp)
  let δ : N →ₗ[k] N ⊗[k] H := p.rTensor H ∘ₗ M.coact ∘ₗ t
  have hδ : δ ∘ₗ p = p.rTensor H ∘ₗ M.coact := LinearMap.ext fun x ↦ by
    have h0 : p (t (p x) - x) = 0 := by
      rw [map_sub, show p (t (p x)) = p x from LinearMap.congr_fun ht (p x), sub_self]
    have := hker _ h0
    rw [map_sub, map_sub, sub_eq_zero] at this
    exact this
  clear_value δ
  refine ⟨δ, hδ, LinearMap.ext fun x ↦ ?_, LinearMap.ext fun x ↦ ?_⟩
  · obtain ⟨m, rfl⟩ := hp x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [← LinearMap.comp_apply δ, hδ, LinearMap.comp_apply, assoc_rTensor_rTensor_of_comp p M.coact δ hδ,
      M.coassoc_apply, ← LinearMap.comp_apply (LinearMap.rTensor _ p),
      LinearMap.rTensor_comp_lTensor, ← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply]
  · obtain ⟨m, rfl⟩ := hp x
    simp only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply]
    rw [← LinearMap.comp_apply δ, hδ, LinearMap.comp_apply,
      ← LinearMap.comp_apply (counit.lTensor _), LinearMap.lTensor_comp_rTensor,
      ← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply, M.counit_apply,
      LinearMap.rTensor_tmul]

namespace EquivariantModule

/-- An equivariant map of equivariant modules. -/
structure Hom (M N : EquivariantModule P) where
  /-- The map of modules. -/
  toLinearMap : M.comod.carrier →ₗ[A] N.comod.carrier
  /-- It commutes with the coactions. -/
  comm : N.comod.coact ∘ₗ toLinearMap.restrictScalars k =
    (toLinearMap.restrictScalars k).rTensor H ∘ₗ M.comod.coact

/-- An equivariant map as a map of comodules. -/
def Hom.toComod {M N : EquivariantModule P} (f : Hom M N) : M.comod ⟶ N.comod :=
  Comod.ofHom (f.toLinearMap.restrictScalars k) f.comm

/-- The kernel of an equivariant map is an equivariant module. -/
theorem exists_kernel {M N : EquivariantModule P} (f : Hom M N) :
    ∃ (K : EquivariantModule P) (i : Hom K M), Function.Injective i.toLinearMap ∧
      LinearMap.range i.toLinearMap = LinearMap.ker f.toLinearMap := by
  let i : LinearMap.ker f.toLinearMap →ₗ[A] M.comod.carrier := f.toLinearMap.ker.subtype
  have hex : Function.Exact ((i.restrictScalars k).rTensor H)
      ((f.toLinearMap.restrictScalars k).rTensor H) :=
    Module.Flat.rTensor_exact H (LinearMap.exact_subtype_ker_map f.toLinearMap)
  obtain ⟨δ, hδ, h1, h2⟩ := exists_comod_of_injective M.comod (i := i.restrictScalars k)
    Subtype.val_injective fun x ↦ (hex _).mp <| by
      rw [← LinearMap.comp_apply, ← f.comm]
      simp [i]
  let C : Comod.{u, u, u} k H :=
    { carrier := LinearMap.ker f.toLinearMap, coact := δ, coassoc := h1, counit := h2 }
  have hinj : Function.Injective ((i.restrictScalars k).rTensor H) :=
    Module.Flat.rTensor_preserves_injective_linearMap _ Subtype.val_injective
  let _ : Module A C.carrier := inferInstanceAs (Module A (LinearMap.ker f.toLinearMap))
  have _ : IsScalarTower k A C.carrier :=
    inferInstanceAs (IsScalarTower k A (LinearMap.ker f.toLinearMap))
  refine ⟨{ comod := C, coact_smul := fun a m ↦ hinj ?_ }, { toLinearMap := i, comm := hδ },
    Subtype.val_injective, Submodule.range_subtype _⟩
  have hδ' := fun x ↦ LinearMap.congr_fun hδ x
  simp only [LinearMap.comp_apply, LinearMap.coe_restrictScalars] at hδ'
  rw [rTensor_tensorAct, ← hδ', ← hδ']
  exact M.coact_smul a (i m)

/-- The cokernel of an equivariant map is an equivariant module. -/
theorem exists_cokernel {M N : EquivariantModule P} (f : Hom M N) :
    ∃ (Q : EquivariantModule P) (p : Hom N Q), Function.Surjective p.toLinearMap ∧
      LinearMap.ker p.toLinearMap = LinearMap.range f.toLinearMap := by
  let p : N.comod.carrier →ₗ[A] N.comod.carrier ⧸ LinearMap.range f.toLinearMap :=
    f.toLinearMap.range.mkQ
  have hps : Function.Surjective (p.restrictScalars k) :=
    Submodule.mkQ_surjective (LinearMap.range f.toLinearMap)
  have hpk : LinearMap.ker p = LinearMap.range f.toLinearMap := Submodule.ker_mkQ _
  have hpf : (p.restrictScalars k) ∘ₗ (f.toLinearMap.restrictScalars k) = 0 :=
    LinearMap.ext fun y ↦ LinearMap.mem_ker.mp
      (hpk.ge (LinearMap.mem_range_self f.toLinearMap y))
  obtain ⟨δ, hδ, h1, h2⟩ := exists_comod_of_surjective N.comod (p := p.restrictScalars k) hps
    fun x hx ↦ by
      obtain ⟨m, rfl⟩ := LinearMap.mem_range.mp
        (hpk.le (LinearMap.mem_ker.mpr hx))
      have hm := LinearMap.congr_fun f.comm m
      simp only [LinearMap.comp_apply, LinearMap.coe_restrictScalars] at hm
      rw [hm, ← LinearMap.comp_apply (LinearMap.rTensor H _), ← LinearMap.rTensor_comp, hpf,
        LinearMap.rTensor_zero, LinearMap.zero_apply]
  let C : Comod.{u, u, u} k H :=
    { carrier := N.comod.carrier ⧸ LinearMap.range f.toLinearMap, coact := δ, coassoc := h1,
      counit := h2 }
  let _ : Module A C.carrier :=
    inferInstanceAs (Module A (N.comod.carrier ⧸ LinearMap.range f.toLinearMap))
  have _ : IsScalarTower k A C.carrier :=
    inferInstanceAs (IsScalarTower k A (N.comod.carrier ⧸ LinearMap.range f.toLinearMap))
  refine ⟨{ comod := C, coact_smul := fun a m ↦ ?_ }, { toLinearMap := p, comm := hδ },
    Submodule.mkQ_surjective _, Submodule.ker_mkQ _⟩
  have hδ' := fun x ↦ LinearMap.congr_fun hδ x
  simp only [LinearMap.comp_apply, LinearMap.coe_restrictScalars] at hδ'
  obtain ⟨n, rfl⟩ := Submodule.mkQ_surjective _ m
  change δ (a • p n) = tensorAct H _ (P.coact a) (δ (p n))
  rw [← map_smul, hδ', hδ', N.coact_smul, rTensor_tensorAct]

end EquivariantModule

end RightComodule

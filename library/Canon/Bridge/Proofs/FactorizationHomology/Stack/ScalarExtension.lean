/-
Semilinear maps that are extensions of scalars, and their behaviour under faithfully flat base
change.
-/
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Extensions of scalars

A semilinear map `g : M → N` along a map of rings `φ : A → B` is an extension of scalars when
semilinear maps out of `M` are, by composition with `g`, the linear maps out of `N`.  This is the
condition on the restriction maps of a quasi-coherent sheaf.

## Main results

* `IsScalarExtension.comp`: composition;
* `IsScalarExtension.bijective_lift`, `isScalarExtension_of_bijective_lift`: comparison with the
  tensor product;
* `IsScalarExtension.of_comp_faithfullyFlat`: extensions of scalars descend along faithfully
  flat maps.
-/

open TensorProduct

universe u

namespace FactorizationHomology.Bridge

variable {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]

/-- The semilinear map `g` makes its target the extension of scalars of its source. -/
def IsScalarExtension {φ : A →+* B} {M N : Type u} [AddCommGroup M] [Module A M] [AddCommGroup N]
    [Module B N] (g : M →ₛₗ[φ] N) : Prop :=
  ∀ (P : ModuleCat.{u} B) (g' : M →ₛₗ[φ] P), ∃! h : N →ₗ[B] P, ∀ m, h (g m) = g' m

namespace IsScalarExtension

variable {φ : A →+* B} {ψ : B →+* C} {χ : A →+* C} {M N O : Type u} [AddCommGroup M]
  [Module A M] [AddCommGroup N] [Module B N] [AddCommGroup O] [Module C O]
  {g : M →ₛₗ[φ] N} {g' : N →ₛₗ[ψ] O}

/-- Two linear maps out of an extension of scalars that agree on the source are equal. -/
theorem hom_ext (hg : IsScalarExtension g) {P : Type u} [AddCommGroup P] [Module B P]
    {h h' : N →ₗ[B] P} (e : ∀ m, h (g m) = h' (g m)) : h = h' :=
  (hg (ModuleCat.of B P) (h'.comp g)).unique e fun _ => rfl

/-- Extensions of scalars compose. -/
theorem comp (hg : IsScalarExtension g) (hg' : IsScalarExtension g') [RingHomCompTriple φ ψ χ] :
    IsScalarExtension (g'.comp g : M →ₛₗ[χ] O) := by
  intro P f
  let : Module B P := Module.compHom P ψ
  let f₁ : M →ₛₗ[φ] P :=
    { toFun := f
      map_add' := map_add f
      map_smul' := fun a m => (f.map_smulₛₗ a m).trans
        (congrArg (fun c : C => c • f m) RingHomCompTriple.comp_apply.symm) }
  obtain ⟨h₁, hh₁, -⟩ := hg (ModuleCat.of B P) f₁
  let f₂ : N →ₛₗ[ψ] P :=
    { toFun := h₁
      map_add' := map_add h₁
      map_smul' := fun b n => h₁.map_smul b n }
  obtain ⟨h, hh, hu⟩ := hg' P f₂
  refine ⟨h, fun m => (hh (g m)).trans (hh₁ m), fun h' e => hu h' fun n => ?_⟩
  let h'' : N →ₗ[B] P :=
    { toFun := fun n => h' (g' n)
      map_add' := fun a b => by simp only [map_add]
      map_smul' := fun b n => (congrArg h' (g'.map_smulₛₗ b n)).trans (h'.map_smul _ _) }
  exact LinearMap.congr_fun
    (hg.hom_ext (h := h'') (h' := h₁) fun m => (e m).trans (hh₁ m).symm) n

/-- Composing an extension of scalars with a linear equivalence gives one. -/
theorem trans_equiv (hg : IsScalarExtension g) {N' : Type u} [AddCommGroup N'] [Module B N']
    (e : N ≃ₗ[B] N') : IsScalarExtension (e.toLinearMap.comp g) := by
  intro P f
  obtain ⟨h, hh, hu⟩ := hg P f
  refine ⟨h.comp e.symm.toLinearMap, fun m => ?_, fun h' eh => LinearMap.ext fun n => ?_⟩
  · simpa using hh m
  · have := LinearMap.congr_fun (hu (h'.comp e.toLinearMap) eh) (e.symm n)
    simpa using this

/-- A linear map between two extensions of scalars of one module that respects the two maps is
bijective. -/
theorem bijective_of_comp_eq (hg : IsScalarExtension g) {N' : Type u} [AddCommGroup N']
    [Module B N'] {g₂ : M →ₛₗ[φ] N'} (hg₂ : IsScalarExtension g₂) (L : N →ₗ[B] N')
    (hL : ∀ m, L (g m) = g₂ m) : Function.Bijective L := by
  obtain ⟨L', hL', -⟩ := hg₂ (ModuleCat.of B N) g
  have h₁ : L'.comp L = LinearMap.id :=
    hg.hom_ext fun m => (congrArg L' (hL m)).trans (hL' m)
  have h₂ : L.comp L' = LinearMap.id :=
    hg₂.hom_ext fun m => (congrArg L (hL' m)).trans (hL m)
  exact ⟨Function.LeftInverse.injective (LinearMap.congr_fun h₁),
    Function.RightInverse.surjective (LinearMap.congr_fun h₂)⟩

end IsScalarExtension

section Algebra

variable [Algebra A B] {M : Type u} [AddCommGroup M] [Module A M] {N : Type u} [AddCommGroup N]
  [Module B N]

/-- The inclusion of a module in its tensor product with an algebra, as a semilinear map. -/
noncomputable def toTensor : M →ₛₗ[algebraMap A B] B ⊗[A] M where
  toFun m := 1 ⊗ₜ m
  map_add' := tmul_add 1
  map_smul' a m := by rw [tmul_smul, algebraMap_smul]

/-- The tensor product with an algebra is an extension of scalars. -/
theorem isScalarExtension_toTensor : IsScalarExtension (toTensor (A := A) (B := B) (M := M)) := by
  intro P f
  let : Module A P := Module.compHom P (algebraMap A B)
  have : IsScalarTower A B P := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let f' : M →ₗ[A] P :=
    { toFun := f
      map_add' := map_add f
      map_smul' := fun a m => f.map_smulₛₗ a m }
  refine ⟨f'.liftBaseChange B, fun m => ?_, fun h e => ?_⟩
  · show (f'.liftBaseChange B) (1 ⊗ₜ m) = f m
    simp [f']
  · refine LinearMap.ext fun x => ?_
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul b m =>
      have h1 : h ((1 : B) ⊗ₜ[A] m) = f m := e m
      rw [show (b ⊗ₜ[A] m : B ⊗[A] M) = b • ((1 : B) ⊗ₜ[A] m) by
        simp [TensorProduct.smul_tmul'], map_smul, map_smul, h1]
      simp [f']

variable [Module A N] [IsScalarTower A B N]

/-- A semilinear map along an algebra map, as a linear map. -/
def asLinearMap (g : M →ₛₗ[algebraMap A B] N) : M →ₗ[A] N where
  toFun := g
  map_add' := map_add g
  map_smul' a m := (g.map_smulₛₗ a m).trans (algebraMap_smul B a (g m))

theorem liftBaseChange_asLinearMap_toTensor (g : M →ₛₗ[algebraMap A B] N) (m : M) :
    (asLinearMap g).liftBaseChange B (toTensor (A := A) (B := B) m) = g m := by
  simp [toTensor, asLinearMap]

/-- An extension of scalars is the tensor product. -/
theorem IsScalarExtension.bijective_lift {g : M →ₛₗ[algebraMap A B] N}
    (hg : IsScalarExtension g) : Function.Bijective ((asLinearMap g).liftBaseChange B) :=
  (isScalarExtension_toTensor (A := A) (B := B) (M := M)).bijective_of_comp_eq hg _
    (liftBaseChange_asLinearMap_toTensor g)

/-- A map whose extension to the tensor product is bijective is an extension of scalars. -/
theorem isScalarExtension_of_bijective_lift {g : M →ₛₗ[algebraMap A B] N}
    (h : Function.Bijective ((asLinearMap g).liftBaseChange B)) : IsScalarExtension g := by
  have e : g =
      (LinearEquiv.ofBijective ((asLinearMap g).liftBaseChange B) h).toLinearMap.comp toTensor :=
    LinearMap.ext fun m => (liftBaseChange_asLinearMap_toTensor g m).symm
  rw [e]
  exact isScalarExtension_toTensor.trans_equiv _

end Algebra

/-- Extensions of scalars descend along faithfully flat maps: if `g'` is the extension of scalars
along the faithfully flat map `ψ` and `g' ∘ g` is an extension of scalars, then so is `g`. -/
theorem IsScalarExtension.of_comp_faithfullyFlat {φ : A →+* B} {ψ : B →+* C} {χ : A →+* C}
    {M N O : Type u} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module B N]
    [AddCommGroup O] [Module C O] {g : M →ₛₗ[φ] N} {g' : N →ₛₗ[ψ] O}
    (hψ : letI := ψ.toAlgebra; Module.FaithfullyFlat B C) (hg' : IsScalarExtension g')
    [RingHomCompTriple φ ψ χ] (h : IsScalarExtension (g'.comp g : M →ₛₗ[χ] O)) :
    IsScalarExtension g := by
  let : Algebra A B := φ.toAlgebra
  let : Algebra B C := ψ.toAlgebra
  let : Module A N := Module.compHom N φ
  have : IsScalarTower A B N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let : Module B O := Module.compHom O ψ
  have : IsScalarTower B C O := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : Module.FaithfullyFlat B C := hψ
  let L : B ⊗[A] M →ₗ[B] N := (asLinearMap g).liftBaseChange B
  refine isScalarExtension_of_bijective_lift ?_
  rw [← Module.FaithfullyFlat.lTensor_bijective_iff_bijective B C]
  let c : M →ₛₗ[χ] C ⊗[B] (B ⊗[A] M) :=
    (toTensor (A := B) (B := C) (M := B ⊗[A] M)).comp (toTensor (A := A) (B := B) (M := M))
  have hc : IsScalarExtension c := isScalarExtension_toTensor.comp isScalarExtension_toTensor
  let e := LinearEquiv.ofBijective _ hg'.bijective_lift
  let c' : M →ₛₗ[χ] C ⊗[B] N :=
    (toTensor (A := B) (B := C) (M := N)).comp g
  have hc' : IsScalarExtension c' := by
    have e' : c' = e.symm.toLinearMap.comp (g'.comp g : M →ₛₗ[χ] O) :=
      LinearMap.ext fun m => (e.symm_apply_eq.2
        (liftBaseChange_asLinearMap_toTensor g' (g m)).symm).symm
    rw [e']
    exact h.trans_equiv _
  have hL := hc.bijective_of_comp_eq hc' (L.baseChange C) fun m => by
    show L.baseChange C (1 ⊗ₜ toTensor (A := A) (B := B) m) = 1 ⊗ₜ g m
    rw [LinearMap.baseChange_tmul, liftBaseChange_asLinearMap_toTensor]
  rwa [LinearMap.baseChange_eq_ltensor] at hL

end FactorizationHomology.Bridge

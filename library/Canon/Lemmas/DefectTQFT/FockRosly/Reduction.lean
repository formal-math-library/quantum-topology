/-
Reductions modulo the variable of modules over a ring of formal power series.
-/
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Reductions modulo the variable

A reduction of a module over `k⟦X⟧` is a map to a module over `k` that is semilinear for the
constant coefficient, surjective, with kernel the multiples of `X`. It exists for a free finite
module and is universal among the semilinear maps, so endomorphisms descend, and the tensor
product of two reductions is a reduction.

## Main results

* `DefectTQFT.FockRosly.exists_isReduction`
* `DefectTQFT.FockRosly.IsReduction.exists_comp`
* `DefectTQFT.FockRosly.IsReduction.tensor`
-/

open PowerSeries TensorProduct

noncomputable section

namespace DefectTQFT.FockRosly

variable {k : Type*} [CommRing k] {M : Type*} [AddCommGroup M] [Module k⟦X⟧ M]
  {V : Type*} [AddCommGroup V] [Module k V]
  {N : Type*} [AddCommGroup N] [Module k⟦X⟧ N]
  {W : Type*} [AddCommGroup W] [Module k W] {U : Type*} [AddCommGroup U] [Module k U]

/-- The map `π` is a reduction modulo `X`: it is surjective and its kernel consists of the
multiples of `X`. -/
structure IsReduction (π : M →ₛₗ[(constantCoeff : k⟦X⟧ →+* k)] V) : Prop where
  /-- The map is surjective. -/
  surjective : Function.Surjective π
  /-- The kernel consists of multiples of `X`. -/
  exists_smul_eq : ∀ w, π w = 0 → ∃ w', w = (X : k⟦X⟧) • w'

namespace IsReduction

variable {π : M →ₛₗ[(constantCoeff : k⟦X⟧ →+* k)] V}

/-- Two linear maps that agree on the image of a reduction are equal. -/
theorem hom_ext (h : IsReduction π) {f g : V →ₗ[k] U} (e : ∀ w, f (π w) = g (π w)) : f = g :=
  LinearMap.ext fun v => by
    obtain ⟨w, rfl⟩ := h.surjective v
    exact e w

/-- **A semilinear map factors through a reduction.** -/
theorem exists_comp (h : IsReduction π) (φ : M →ₛₗ[(constantCoeff : k⟦X⟧ →+* k)] U) :
    ∃ f : V →ₗ[k] U, ∀ w, f (π w) = φ w := by
  let s := Function.surjInv h.surjective
  have hs : ∀ v, π (s v) = v := Function.surjInv_eq h.surjective
  have key : ∀ w, φ (s (π w)) = φ w := fun w => by
    obtain ⟨w', hw'⟩ := h.exists_smul_eq (s (π w) - w) (by rw [map_sub, hs, sub_self])
    rw [sub_eq_iff_eq_add.1 hw', map_add, map_smulₛₗ, constantCoeff_X, zero_smul, zero_add]
  refine ⟨{ toFun := fun v => φ (s v), map_add' := fun v v' => ?_, map_smul' := fun c v => ?_ },
    key⟩
  · rw [← map_add, ← key (s v + s v'), map_add π, hs, hs]
  · obtain ⟨w, rfl⟩ := h.surjective v
    rw [RingHom.id_apply, key, ← constantCoeff_C c, ← map_smulₛₗ π, key, map_smulₛₗ]

/-- An endomorphism descends along a reduction. -/
theorem exists_end (h : IsReduction π) (T : Module.End k⟦X⟧ M) :
    ∃ A : Module.End k V, ∀ w, π (T w) = A (π w) := by
  obtain ⟨A, hA⟩ := h.exists_comp (π.comp T)
  exact ⟨A, fun w => (hA w).symm⟩

/-- The target of a reduction of a finite module is finite. -/
theorem finite (h : IsReduction π) [Module.Finite k⟦X⟧ M] : Module.Finite k V :=
  haveI : RingHomSurjective (constantCoeff : k⟦X⟧ →+* k) := ⟨fun c => ⟨C c, constantCoeff_C c⟩⟩
  Module.Finite.of_surjective π h.surjective

end IsReduction

/-- **A free finite module has a reduction**: the constant coefficients of the coordinates in a
basis. -/
theorem exists_isReduction (k : Type) [CommRing k] (M : Type) [AddCommGroup M] [Module k⟦X⟧ M]
    [Module.Free k⟦X⟧ M] [Module.Finite k⟦X⟧ M] :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module k V)
      (π : M →ₛₗ[(constantCoeff : k⟦X⟧ →+* k)] V), IsReduction π := by
  let b := Module.Free.chooseBasis k⟦X⟧ M
  refine ⟨Module.Free.ChooseBasisIndex k⟦X⟧ M → k, inferInstance, inferInstance,
    { toFun := fun w i => constantCoeff (b.equivFun w i)
      map_add' := fun w w' => funext fun i => by simp
      map_smul' := fun c w => funext fun i => by simp },
    fun v => ⟨b.equivFun.symm fun i => C (v i), funext fun i => ?_⟩, fun w hw => ?_⟩
  · rw [LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply, constantCoeff_C]
  · choose t ht using fun i => X_dvd_iff.2 (congrFun hw i)
    refine ⟨b.equivFun.symm t, b.equivFun.injective (funext fun i => ?_)⟩
    rw [map_smul, LinearEquiv.apply_symm_apply]
    exact ht i

/-- **The tensor product of two reductions is a reduction.** -/
theorem IsReduction.tensor {k : Type} [CommRing k] {M N : Type} [AddCommGroup M] [Module k⟦X⟧ M]
    [Module.Free k⟦X⟧ M] [Module.Finite k⟦X⟧ M] [AddCommGroup N] [Module k⟦X⟧ N]
    [Module.Free k⟦X⟧ N] [Module.Finite k⟦X⟧ N] [Module k V] [Module k W]
    {π : M →ₛₗ[(constantCoeff : k⟦X⟧ →+* k)] V} {π' : N →ₛₗ[(constantCoeff : k⟦X⟧ →+* k)] W}
    (h : IsReduction π) (h' : IsReduction π') : IsReduction (TensorProduct.map π π') := by
  obtain ⟨U, _, _, p, hp⟩ := exists_isReduction k (M ⊗[k⟦X⟧] N)
  choose A hA using fun b : N => h.exists_comp (p.comp ((TensorProduct.mk k⟦X⟧ M N).flip b))
  obtain ⟨G, hG⟩ := h'.exists_comp
    { toFun := A
      map_add' := fun b b' => h.hom_ext fun a => by simp [hA]
      map_smul' := fun c b => h.hom_ext fun a => by simp [hA] }
  have key : ∀ z, TensorProduct.lift G.flip (TensorProduct.map π π' z) = p z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      rw [TensorProduct.map_tmul, TensorProduct.lift.tmul, LinearMap.flip_apply, hG]
      exact hA b a
    | add z z' e e' => simp only [map_add, e, e']
  refine ⟨fun z => ?_, fun z hz => hp.exists_smul_eq z (by rw [← key, hz, map_zero])⟩
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | tmul v w =>
    obtain ⟨a, rfl⟩ := h.surjective v
    obtain ⟨b, rfl⟩ := h'.surjective w
    exact ⟨a ⊗ₜ b, TensorProduct.map_tmul _ _ _ _⟩
  | add z z' e e' =>
    obtain ⟨a, ha⟩ := e
    obtain ⟨b, hb⟩ := e'
    exact ⟨a + b, by rw [map_add, ha, hb]⟩

end DefectTQFT.FockRosly

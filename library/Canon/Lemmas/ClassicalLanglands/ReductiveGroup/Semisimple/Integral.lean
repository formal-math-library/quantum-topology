/-
The normalised integral of a connected reductive group in characteristic zero.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Semisimple.CompleteReducibility
import Canon.Lemmas.InvariantTheory.Comodule.Integral

/-!
# The normalised integral of a connected reductive group

A finite-dimensional stable submodule of the regular comodule is a comodule, so semisimplicity
of all comodules gives stable complements inside it, and with them a normalised integral.

## Main results

* `RightComodule.hasStableComplements_of_forall_isActSemisimple`: act-semisimplicity of all
  comodules gives stable complements in the regular comodule.
* `HopfAlgebra.IsReductive.exists_isNormalizedIntegral`: a connected reductive group over an
  algebraically closed field of characteristic zero has a normalised integral.
-/

noncomputable section

open Coalgebra TensorProduct

universe u

namespace RightComodule

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {W : Submodule k H}

/-- The coaction of a stable submodule of the regular comodule. -/
def regularCoact (hW : (RightComodule.self k H).IsStable W) : W →ₗ[k] W ⊗[k] H :=
  (LinearEquiv.ofInjective (W.subtype.rTensor H)
      (Module.Flat.rTensor_preserves_injective_linearMap (M := H) _
        W.injective_subtype)).symm.toLinearMap ∘ₗ
    (comul ∘ₗ W.subtype).codRestrict (LinearMap.range (W.subtype.rTensor H))
      fun w ↦ hW w w.2

theorem rTensor_subtype_regularCoact (hW : (RightComodule.self k H).IsStable W) (w : W) :
    W.subtype.rTensor H (regularCoact hW w) = comul (w : H) :=
  congrArg Subtype.val (LinearEquiv.apply_symm_apply
    (LinearEquiv.ofInjective (W.subtype.rTensor H)
      (Module.Flat.rTensor_preserves_injective_linearMap (M := H) _ W.injective_subtype))
    ((comul ∘ₗ W.subtype).codRestrict (LinearMap.range (W.subtype.rTensor H))
      (fun w ↦ hW w w.2) w))

/-- A finite-dimensional stable submodule of the regular comodule, as a comodule. -/
abbrev regularSubcomodule (hW : (RightComodule.self k H).IsStable W) [Module.Finite k W] :
    FDComod k H where
  carrier := W
  coact := regularCoact hW
  coassoc := by
    refine LinearMap.ext fun w ↦ Module.Flat.rTensor_preserves_injective_linearMap
      (M := H ⊗[k] H) _ W.injective_subtype ?_
    have hsq : W.subtype.rTensor (H ⊗[k] H) ∘ₗ (TensorProduct.assoc k W H H).toLinearMap =
        (TensorProduct.assoc k H H H).toLinearMap ∘ₗ (W.subtype.rTensor H).rTensor H :=
      TensorProduct.ext_threefold fun _ _ _ ↦ rfl
    have hcomp : W.subtype.rTensor H ∘ₗ regularCoact hW = comul ∘ₗ W.subtype :=
      LinearMap.ext (rTensor_subtype_regularCoact hW)
    simp only [LinearMap.comp_apply]
    rw [← LinearMap.comp_apply (W.subtype.rTensor (H ⊗[k] H)), hsq, LinearMap.comp_apply,
      ← LinearMap.rTensor_comp_apply, hcomp, LinearMap.rTensor_comp_apply,
      rTensor_subtype_regularCoact, LinearEquiv.coe_coe, Coalgebra.coassoc_apply,
      ← LinearMap.comp_apply (W.subtype.rTensor (H ⊗[k] H)), LinearMap.rTensor_comp_lTensor,
      ← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply, rTensor_subtype_regularCoact]
  counit := by
    refine LinearMap.ext fun w ↦ Module.Flat.rTensor_preserves_injective_linearMap
      (M := k) _ W.injective_subtype ?_
    simp only [LinearMap.comp_apply]
    rw [← LinearMap.comp_apply (W.subtype.rTensor k), LinearMap.rTensor_comp_lTensor,
      ← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply, rTensor_subtype_regularCoact,
      Coalgebra.lTensor_counit_comul]
    rfl

theorem coe_act_regularSubcomodule (hW : (RightComodule.self k H).IsStable W)
    [Module.Finite k W] (φ : H →ₗ[k] k) (w : W) :
    (FDComod.act φ (regularSubcomodule hW) w : H) =
      TensorProduct.rid k H (φ.lTensor H (comul (w : H))) := by
  rw [← rTensor_subtype_regularCoact hW w, RightComodule.rid_lTensor_rTensor]
  rfl

/-- If all comodules are act-semisimple, stable submodules have stable complements inside the
finite-dimensional stable submodules of the regular comodule. -/
theorem hasStableComplements_of_forall_isActSemisimple
    (h : ∀ M : FDComod k H, FDComod.IsActSemisimple M) : HasStableComplements k H := by
  intro W N hfin hW hN hNW
  obtain ⟨W', hc, hW'⟩ := h (regularSubcomodule hW) (N.comap W.subtype) fun φ w hw ↦ by
    obtain ⟨y, hy⟩ := hN _ hw
    rw [Submodule.mem_comap, Submodule.subtype_apply, coe_act_regularSubcomodule hW,
      show comul (R := k) (w : H) = N.subtype.rTensor H y from hy.symm,
      RightComodule.rid_lTensor_rTensor]
    exact Submodule.coe_mem _
  have hmap : (N.comap W.subtype).map W.subtype = N := by
    rw [Submodule.map_comap_subtype, inf_eq_right.2 hNW]
  refine ⟨W'.map W.subtype, ?_, ?_, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    obtain ⟨z, hz⟩ :=
      FDComod.coact_mem_range_rTensor_subtype (regularSubcomodule hW) W' hW' ⟨v, hv⟩
    refine ⟨(((W.subtype.comp W'.subtype).codRestrict (W'.map W.subtype)
      fun x ↦ Submodule.mem_map_of_mem x.2).rTensor H) z, ?_⟩
    rw [← LinearMap.rTensor_comp_apply, LinearMap.subtype_comp_codRestrict,
      LinearMap.rTensor_comp_apply, hz]
    exact rTensor_subtype_regularCoact hW v
  · rw [← hmap, ← Submodule.map_inf _ W.injective_subtype, hc.inf_eq_bot, Submodule.map_bot]
  · rw [← hmap, ← Submodule.map_sup, hc.sup_eq_top, Submodule.map_subtype_top]

end RightComodule

namespace HopfAlgebra

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]

/-- **A connected reductive group has a normalised integral** in characteristic zero. -/
theorem IsReductive.exists_isNormalizedIntegral (hH : IsReductive k H) :
    ∃ μ : H →ₗ[k] k, RightComodule.IsNormalizedIntegral μ :=
  have : Nontrivial H := (Bialgebra.counitAlgHom k H).toRingHom.domain_nontrivial
  RightComodule.exists_isNormalizedIntegral
    (RightComodule.hasStableComplements_of_forall_isActSemisimple hH.isActSemisimple)

end HopfAlgebra

import Canon.Lemmas.ComplementaryLemmas.UpperShriek.Determined
import Mathlib.CategoryTheory.Adjunction.Additive

/-!
# Pullbacks are linear on maps
-/

noncomputable section

universe u

open CategoryTheory ChangeOfRings

namespace ComplementaryLemmas.UpperShriek

variable {A B : CommRingCat.{u}}

theorem coextendScalars_map_smul (g : A →+* B) {M N : ModuleCat.{u} A} (a : A) (φ : M ⟶ N) :
    (ModuleCat.coextendScalars g).map (a • φ) = g a • (ModuleCat.coextendScalars g).map φ := by
  refine ModuleCat.hom_ext (LinearMap.ext fun l => LinearMap.ext fun (b : B) => ?_)
  have h : l (b * g a) = a • l b := (congrArg l (mul_comm b (g a))).trans (l.map_smul a b)
  change a • φ (l b) = φ (l (b * g a))
  rw [h, map_smul]

theorem extendScalars_map_smul (g : A →+* B) {M N : ModuleCat.{u} A} (a : A) (φ : M ⟶ N) :
    (ModuleCat.extendScalars g).map (a • φ) = g a • (ModuleCat.extendScalars g).map φ := by
  let := Module.compHom B g
  refine ModuleCat.ExtendScalars.hom_ext fun m => ?_
  refine (TensorProduct.smul_tmul (R := A) a (1 : B) (φ m)).symm.trans ?_
  exact congrArg (fun b : B => b ⊗ₜ[A, g] φ m) rfl

theorem functor_map_smul [IsNoetherianRing A] (sh : CommRingCat.UpperShriek.{u}) (f : A ⟶ B)
    (hq : f.hom.QuasiFinite) (ht : f.hom.FiniteType) {M N : ModuleCat.{u} A} (a : A) (φ : M ⟶ N) :
    (sh.functor f hq ht).map (a • φ) = f.hom a • (sh.functor f hq ht).map φ := by
  obtain ⟨B, g, h, hg, hh, rfl, e⟩ := exists_functor_iso f hq ht
  obtain ⟨e⟩ := e sh
  rw [← cancel_mono (e.hom.app N), e.hom.naturality, Functor.comp_map, coextendScalars_map_smul,
    extendScalars_map_smul, Linear.comp_smul, Linear.smul_comp, e.hom.naturality]
  rfl

theorem functor_map_add [IsNoetherianRing A] (sh : CommRingCat.UpperShriek.{u}) (f : A ⟶ B)
    (hq : f.hom.QuasiFinite) (ht : f.hom.FiniteType) {M N : ModuleCat.{u} A} (φ ψ : M ⟶ N) :
    (sh.functor f hq ht).map (φ + ψ) = (sh.functor f hq ht).map φ + (sh.functor f hq ht).map ψ := by
  obtain ⟨B, g, h, hg, hh, rfl, e⟩ := exists_functor_iso f hq ht
  obtain ⟨e⟩ := e sh
  have : (ModuleCat.coextendScalars.{u, u, u} g.hom).Additive :=
    (ModuleCat.restrictCoextendScalarsAdj g.hom).right_adjoint_additive
  have : (ModuleCat.extendScalars.{u, u, u} h.hom).Additive :=
    (ModuleCat.extendRestrictScalarsAdj h.hom).left_adjoint_additive
  have := Functor.additive_of_iso e.symm
  exact Functor.map_add _

end ComplementaryLemmas.UpperShriek

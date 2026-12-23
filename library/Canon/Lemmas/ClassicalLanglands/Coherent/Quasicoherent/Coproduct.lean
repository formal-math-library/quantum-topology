import Canon.Lemmas.ClassicalLanglands.Coherent.Cohomology.Basic
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.SheafificationSection
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.TensorSection
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.QuasiCoherent.ModuleOnKFlat
import Mathlib.Algebra.Category.ModuleCat.Colimits

/-!
# Coproducts of quasi-coherent modules

Base change commutes with coproducts, so the coproduct presheaf of a family of quasi-coherent
modules localizes on affine opens. Hence coproducts of quasi-coherent modules are quasi-coherent
and their sections over an affine open are the direct sum of the sections.

## Main results

* `RingHom.IsBaseChangeMap.of_isColimit_cofan`: base change commutes with coproducts;
* `Scheme.Modules.isQuasicoherent_sigma`, `Scheme.Modules.preservesColimit_moduleSections`.
-/

universe u v

open CategoryTheory Limits TopologicalSpace Opposite

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace RingHom.IsBaseChangeMap

variable {R S : Type u} [CommRing R] [CommRing S] {φ : R →+* S} {J : Type v}
  {f : J → ModuleCat.{u} R} {g : J → ModuleCat.{u} S} {c : Cofan f} {d : Cofan g}

/-- A map between coproducts that is a base change on each summand is a base change. -/
theorem of_isColimit_cofan (hc : IsColimit c) (hd : IsColimit d) (u : c.pt →+ d.pt)
    (hu : ∀ (r : R) x, u (r • x) = φ r • u x) (v : ∀ j, f j →+ g j)
    (hv : ∀ j, φ.IsBaseChangeMap (v j)) (h : ∀ j x, u (c.inj j x) = d.inj j (v j x)) :
    φ.IsBaseChangeMap u := by
  refine ⟨hu, fun P _ _ w hw ↦ ?_⟩
  choose b hb using fun j ↦ ((hv j).existsUnique P (w.comp (c.inj j).hom.toAddMonoidHom)
    fun r x ↦ by simp [hw]).exists
  let T := ModuleCat.of S P
  let W : d.pt ⟶ T := Cofan.IsColimit.desc hd fun j ↦ ModuleCat.ofHom (Y := T) (b j)
  have hW (j : J) (x : g j) : W (d.inj j x) = b j x :=
    congr($(Cofan.IsColimit.fac hd (fun j ↦ ModuleCat.ofHom (Y := T) (b j)) j) x)
  let T' := (ModuleCat.restrictScalars φ).obj T
  let l : c.pt ⟶ T' := ModuleCat.ofHom (Y := T')
    { toFun := fun x ↦ W (u x)
      map_add' := fun x y ↦ (congrArg W (map_add u x y)).trans (map_add W.hom (u x) (u y))
      map_smul' := fun r x ↦ (congrArg W (hu r x)).trans (W.hom.map_smul (φ r) (u x)) }
  let l' : c.pt ⟶ T' := ModuleCat.ofHom (Y := T')
    { toFun := fun x ↦ w x
      map_add' := fun x y ↦ map_add w x y
      map_smul' := hw }
  have hl : l = l' := Cofan.IsColimit.hom_ext hc _ _ fun j ↦ by
    ext x
    change W (u (c.inj j x)) = w (c.inj j x)
    rw [h, hW, hb]
    rfl
  refine ⟨W.hom, fun x ↦ congr($hl x), fun W' hW' ↦ ?_⟩
  have : ModuleCat.ofHom (Y := T) W' = W := Cofan.IsColimit.hom_ext hd _ _ fun j ↦ by
    refine ModuleCat.hom_ext ((hv j).hom_ext fun x ↦ ?_)
    change W' (d.inj j (v j x)) = W (d.inj j (v j x))
    rw [hW, ← h, hW', hb]
    rfl
  exact congrArg ModuleCat.Hom.hom this

end RingHom.IsBaseChangeMap

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {J : Type v} [HasColimitsOfShape (Discrete J) AddCommGrpCat.{u}]
  [HasColimitsOfShape (Discrete J) X.Modules] (M : J → X.Modules)

/-- The presheaf coproduct of a family of modules. -/
abbrev sigmaPresheaf : X.PresheafOfModules :=
  ∐ fun j ↦ (toPresheafOfModules X).obj (M j)

/-- From the presheaf coproduct to the coproduct. -/
def fromSigmaPresheaf : sigmaPresheaf M ⟶ (toPresheafOfModules X).obj (∐ M) :=
  Sigma.desc fun j ↦ (toPresheafOfModules X).map (Sigma.ι M j)

/-- The coproduct of modules is the sheaf associated with the presheaf coproduct. -/
def sigmaSheafifyIso : (sheafifyFunctor X).obj (sigmaPresheaf M) ≅ ∐ M where
  hom := ((sheafifyAdjunction X).homEquiv _ _).symm (fromSigmaPresheaf M)
  inv := Sigma.desc fun j ↦ (asIso (sheafifyAdjunction X).counit).inv.app (M j) ≫
    (sheafifyFunctor X).map (Sigma.ι (fun j ↦ (toPresheafOfModules X).obj (M j)) j)
  hom_inv_id := by
    refine Cofan.IsColimit.hom_ext (isColimitOfHasCoproductOfPreservesColimit (sheafifyFunctor X)
      fun j ↦ (toPresheafOfModules X).obj (M j)) _ _ fun j ↦ ?_
    change (sheafifyFunctor X).map (Sigma.ι _ j) ≫ _ = (sheafifyFunctor X).map (Sigma.ι _ j) ≫ _
    rw [Category.comp_id, Adjunction.homEquiv_counit, Category.assoc,
      ← (sheafifyFunctor X).map_comp_assoc, fromSigmaPresheaf, Sigma.ι_desc]
    erw [(sheafifyAdjunction X).counit_naturality_assoc]
    rw [Sigma.ι_desc, ← Category.assoc]
    change ((asIso (sheafifyAdjunction X).counit).hom.app (M j) ≫
      (asIso (sheafifyAdjunction X).counit).inv.app (M j)) ≫ _ = _
    rw [Iso.hom_inv_id_app]
    exact Category.id_comp _
  inv_hom_id := by
    refine Sigma.hom_ext _ _ fun j ↦ ?_
    rw [Sigma.ι_desc_assoc, Category.comp_id, Category.assoc, Adjunction.homEquiv_counit,
      ← (sheafifyFunctor X).map_comp_assoc, fromSigmaPresheaf, Sigma.ι_desc]
    erw [(sheafifyAdjunction X).counit_naturality]
    rw [← Category.assoc]
    change ((asIso (sheafifyAdjunction X).counit).inv.app (M j) ≫
      (asIso (sheafifyAdjunction X).counit).hom.app (M j)) ≫ _ = _
    rw [Iso.inv_hom_id_app]
    exact Category.id_comp _

variable [∀ j, (M j).IsQuasicoherent]

/-- The presheaf coproduct of quasi-coherent modules localizes on affine opens. -/
theorem isLocalizingPresheaf_sigmaPresheaf : IsLocalizingPresheaf (sigmaPresheaf M) := by
  intro U hU f
  let P := fun j ↦ (toPresheafOfModules X).obj (M j)
  exact RingHom.IsBaseChangeMap.of_isColimit_cofan (R := Γ(X, U)) (S := Γ(X, X.basicOpen f))
    (isColimitOfHasCoproductOfPreservesColimit
      (_root_.PresheafOfModules.evaluation X.ringCatSheaf.obj (op U) :
        X.PresheafOfModules ⥤ ModuleCat.{u} Γ(X, U)) P)
    (isColimitOfHasCoproductOfPreservesColimit
      (_root_.PresheafOfModules.evaluation X.ringCatSheaf.obj (op (X.basicOpen f)) :
        X.PresheafOfModules ⥤ ModuleCat.{u} Γ(X, X.basicOpen f)) P) _
    (fun r x ↦ ((sigmaPresheaf M).map (homOfLE (X.basicOpen_le f)).op).hom.map_smul r x)
    (fun j ↦ ((M j).presheaf.map (homOfLE (X.basicOpen_le f)).op).hom)
    (fun j ↦ isBaseChangeMap_res_basicOpen (M j) hU f)
    fun j x ↦ (_root_.PresheafOfModules.naturality_apply (Sigma.ι P j)
      (homOfLE (X.basicOpen_le f)).op x).symm

/-- A coproduct of quasi-coherent modules is quasi-coherent. -/
theorem isQuasicoherent_sigma : (∐ M).IsQuasicoherent :=
  have := isQuasicoherent_sheafification (isLocalizingPresheaf_sigmaPresheaf M)
  (SheafOfModules.isQuasicoherent.{u} X.ringCatSheaf).prop_of_iso (sigmaSheafifyIso M) this

/-- Sections over an affine open of the presheaf coproduct are those of the coproduct. -/
theorem bijective_fromSigmaPresheaf_app {U : X.Opens} (hU : IsAffineOpen U) :
    Function.Bijective (((_root_.PresheafOfModules.evaluation _ (op U)).map
      (fromSigmaPresheaf M))) := by
  have h : fromSigmaPresheaf M = (sheafifyAdjunction X).unit.app _ ≫
      (toPresheafOfModules X).map (sigmaSheafifyIso M).hom := by
    exact ((((sheafifyAdjunction X).homEquiv _ _).apply_symm_apply _).symm).trans
      ((sheafifyAdjunction X).homEquiv_unit _ _ _)
  have hiso := ConcreteCategory.bijective_of_isIso ((sigmaSheafifyIso M).hom.app U)
  have hcomp := hiso.comp
    (bijective_sheafificationSection (isLocalizingPresheaf_sigmaPresheaf M) hU)
  rw [h]
  exact hcomp

/-- Sections over an affine open commute with coproducts of quasi-coherent modules. -/
theorem preservesColimit_moduleSections {U : X.Opens} (hU : IsAffineOpen U) :
    PreservesColimit (Discrete.functor M) (openModuleSections U) := by
  let P := fun j ↦ (toPresheafOfModules X).obj (M j)
  let E := _root_.PresheafOfModules.evaluation X.ringCatSheaf.obj (op U)
  have : IsIso (E.map (fromSigmaPresheaf M)) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (bijective_fromSigmaPresheaf_app M hU)
  refine preservesColimit_of_preserves_colimit_cocone (coproductIsCoproduct M) ?_
  refine (isColimitMapCoconeCofanMkEquiv _ _ _).symm ?_
  refine IsColimit.ofIsoColimit (isColimitOfHasCoproductOfPreservesColimit E P) ?_
  refine Cofan.ext (asIso (E.map (fromSigmaPresheaf M))) fun j ↦ ?_
  change E.map (Sigma.ι P j) ≫ E.map (fromSigmaPresheaf M) = E.map _
  rw [← E.map_comp, fromSigmaPresheaf, Sigma.ι_desc]

end AlgebraicGeometry.Scheme.Modules

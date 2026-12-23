import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.PullbackSection
import Canon.Lemmas.RingTheory.BaseChangeMap
import Mathlib.AlgebraicGeometry.Modules.Tilde

/-!
# Pullback of `M^~` along a map of affine schemes

For `φ : R ⟶ S` the pullback of `M^~` to `Spec S` is the module of `S ⊗ M`, and pulling back
global sections is `m ↦ 1 ⊗ m`.
-/

universe u

open CategoryTheory TopologicalSpace Opposite

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {R S : CommRingCat.{u}} (φ : R ⟶ S)

/-- The action of `R` on global sections of a pushforward is restricted from `S`. -/
lemma smul_pushforward_specMap (N : (Spec S).Modules) (r : R) (x : Γ(N, ⊤)) :
    HSMul.hSMul (β := Γ((pushforward (Spec.map φ)).obj N, ⊤)) r x = φ r • x := by
  change HSMul.hSMul (α := Γ(Spec S, ⊤)) (β := Γ(N, ⊤)) ((Spec.map φ).app ⊤
      ((Spec R).presheaf.map (⊤ : (Spec R).Opens).leTop.op ((Scheme.ΓSpecIso R).inv r))) x =
    (Spec S).presheaf.map (⊤ : (Spec S).Opens).leTop.op ((Scheme.ΓSpecIso S).inv (φ r)) • x
  have e : (⊤ : (Spec R).Opens).leTop.op = 𝟙 _ := rfl
  have e' : (⊤ : (Spec S).Opens).leTop.op = 𝟙 _ := rfl
  rw [e, e', CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, CommRingCat.id_apply,
    CommRingCat.id_apply]
  exact congrArg (· • x) (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality φ) r).symm

/-- Global sections of a pushforward are the global sections with restricted scalars, for one
module. -/
def pushforwardΓIso (N : (Spec S).Modules) :
    moduleSpecΓFunctor.obj ((pushforward (Spec.map φ)).obj N) ≅
      (ModuleCat.restrictScalars φ.hom).obj (moduleSpecΓFunctor.obj N) :=
  LinearEquiv.toModuleIso
    (X₁ := moduleSpecΓFunctor.obj ((pushforward (Spec.map φ)).obj N))
    (X₂ := (ModuleCat.restrictScalars φ.hom).obj (moduleSpecΓFunctor.obj N))
    { AddEquiv.refl Γ(N, ⊤) with map_smul' := fun r x ↦ smul_pushforward_specMap φ N r x }

/-- Global sections of a pushforward are the global sections with restricted scalars. -/
def pushforwardCompΓIso :
    pushforward (Spec.map φ) ⋙ moduleSpecΓFunctor ≅
      moduleSpecΓFunctor ⋙ ModuleCat.restrictScalars φ.hom :=
  NatIso.ofComponents (pushforwardΓIso φ) fun _ ↦ rfl

/-- Global sections of `M^~` pulled back to `Spec S`, as a map from `M`. -/
def pullbackTildeUnit (M : ModuleCat.{u} R) :
    M →+ Γ((pullback (Spec.map φ)).obj (tilde M), ⊤) :=
  (pullbackSectionHom (Spec.map φ) (tilde M) (U := ⊤) (V := ⊤) le_rfl).comp
    (tilde.toOpen M ⊤).hom.toAddMonoidHom

/-- Pulled back global sections of `M^~` are a base change of `M` along `φ`. -/
theorem isBaseChangeMap_pullbackTildeUnit (M : ModuleCat.{u} R) :
    φ.hom.IsBaseChangeMap (pullbackTildeUnit φ M) := by
  let adjA := (tilde.adjunction (R := R)).comp (pullbackPushforwardAdjunction (Spec.map φ))
  let adjB := (ModuleCat.extendRestrictScalarsAdj φ.hom).comp (tilde.adjunction (R := S))
  let L := (conjugateIsoEquiv adjA adjB).symm (pushforwardCompΓIso φ)
  let T := (ModuleCat.extendScalars φ.hom).obj M
  let e₁ : T ≃+ Γ(tilde T, ⊤) := (tilde.isoTop T).toLinearEquiv.toAddEquiv
  let e₂ : Γ(tilde T, ⊤) ≃+ Γ((pullback (Spec.map φ)).obj (tilde M), ⊤) :=
    AddEquiv.ofBijective ((L.hom.app M).app ⊤).hom
      (ConcreteCategory.bijective_of_isIso ((L.hom.app M).app ⊤))
  refine (ModuleCat.isBaseChangeMap_tmul φ.hom M).of_addEquiv (RingEquiv.refl R) (RingEquiv.refl S)
    (fun _ ↦ rfl) (AddEquiv.refl M) (e₁.trans e₂) (fun _ _ ↦ rfl) (fun s y ↦ ?_) (fun x ↦ ?_)
  · exact (congrArg ((L.hom.app M).app ⊤) ((tilde.isoTop T).hom.hom.map_smul s y)).trans
      (Hom.app_smul (L.hom.app M) _ _)
  · have h := congr(($(unit_conjugateEquiv_symm adjA adjB (pushforwardCompΓIso φ).hom M)) x)
    refine Eq.trans ?_ h
    exact res_self (M := (pullback (Spec.map φ)).obj (tilde M)) _

end AlgebraicGeometry.Scheme.Modules

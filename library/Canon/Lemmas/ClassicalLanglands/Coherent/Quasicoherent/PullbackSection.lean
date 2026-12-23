import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Localization
import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# Pulling back sections of a module

For `f : X ⟶ Y`, a module `M` on `Y` and `V ≤ f⁻¹ U`, the map `Γ(M, U) → Γ(f^* M, V)` obtained
from the unit of the adjunction `f^* ⊣ f_*`. It is semilinear, natural, compatible with
composition of morphisms, and bijective for an open immersion mapping `V` onto `U`.
-/

universe u

open CategoryTheory TopologicalSpace Opposite

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)

/-- A section over `U` pulled back to a section over `V ≤ f⁻¹ U`. -/
def pullbackSectionHom (M : Y.Modules) {U : Y.Opens} {V : X.Opens} (h : V ≤ f ⁻¹ᵁ U) :
    Γ(M, U) →+ Γ((pullback f).obj M, V) :=
  AddMonoidHom.mk' (fun x ↦ ((pullback f).obj M).res h
      ((((pullbackPushforwardAdjunction f).unit.app M).app U) x))
    fun x y ↦ by simp only [res, map_add]

variable {f}

lemma pullbackSection_smul (M : Y.Modules) {U : Y.Opens} {V : X.Opens} (h : V ≤ f ⁻¹ᵁ U)
    (r : Γ(Y, U)) (x : Γ(M, U)) :
    pullbackSectionHom f M h (r • x) = f.appLE U V h r • pullbackSectionHom f M h x := by
  refine (congrArg (((pullback f).obj M).res h)
    (Hom.app_smul ((pullbackPushforwardAdjunction f).unit.app M) r x)).trans ?_
  exact res_smul h (f.app U r) _

lemma res_pullbackSection (M : Y.Modules) {U : Y.Opens} {V V' : X.Opens} (h : V ≤ f ⁻¹ᵁ U)
    (hV : V' ≤ V) (x : Γ(M, U)) :
    ((pullback f).obj M).res hV (pullbackSectionHom f M h x) = pullbackSectionHom f M (hV.trans h) x :=
  res_res _ _ _

lemma pullbackSection_res (M : Y.Modules) {U U' : Y.Opens} {V : X.Opens} (h : V ≤ f ⁻¹ᵁ U')
    (hU : U' ≤ U) (x : Γ(M, U)) :
    pullbackSectionHom f M h (M.res hU x) = pullbackSectionHom f M (h.trans (f.preimage_mono hU)) x := by
  have := ((pullbackPushforwardAdjunction f).unit.app M).mapPresheaf.naturality (homOfLE hU).op
  have e := ConcreteCategory.congr_hom this x
  exact (congrArg (((pullback f).obj M).res h) e).trans (res_res _ _ _)

lemma pullbackSection_naturality {M N : Y.Modules} (φ : M ⟶ N) {U : Y.Opens} {V : X.Opens}
    (h : V ≤ f ⁻¹ᵁ U) (x : Γ(M, U)) :
    ((pullback f).map φ).app V (pullbackSectionHom f M h x) = pullbackSectionHom f N h (φ.app U x) := by
  have e := congr(($((pullbackPushforwardAdjunction f).unit.naturality φ)).app U x)
  have e' := ConcreteCategory.congr_hom
    (((pullback f).map φ).mapPresheaf.naturality (homOfLE h).op)
    (((pullbackPushforwardAdjunction f).unit.app M).app U x)
  exact e'.trans (congrArg (((pullback f).obj N).res h) e.symm)

variable (f)

/-- Pulling back along `f ≫ g` is pulling back along `g` and then along `f`. -/
lemma pullbackComp_hom_pullbackSection (M : Z.Modules) {W : Z.Opens} {U : Y.Opens} {V : X.Opens}
    (h₁ : U ≤ g ⁻¹ᵁ W) (h₂ : V ≤ f ⁻¹ᵁ U) (x : Γ(M, W)) :
    ((pullbackComp f g).hom.app M).app V
        (pullbackSectionHom f ((pullback g).obj M) h₂ (pullbackSectionHom g M h₁ x)) =
      pullbackSectionHom (f ≫ g) M (h₂.trans (f.preimage_mono h₁)) x := by
  have key := unit_conjugateEquiv ((pullbackPushforwardAdjunction g).comp
    (pullbackPushforwardAdjunction f)) (pullbackPushforwardAdjunction (f ≫ g))
    (pullbackComp f g).inv M
  rw [conjugateEquiv_pullbackComp_inv] at key
  have e := congr(($key).app W x)
  let L := ((pullbackComp f g).hom.app M)
  have hx : ((pullbackPushforwardAdjunction (f ≫ g)).unit.app M).app W x =
      L.app (f ⁻¹ᵁ (g ⁻¹ᵁ W))
        (((pullbackPushforwardAdjunction f).unit.app ((pullback g).obj M)).app (g ⁻¹ᵁ W)
          (((pullbackPushforwardAdjunction g).unit.app M).app W x)) := by
    refine Eq.trans ?_ (congrArg (L.app (f ⁻¹ᵁ (g ⁻¹ᵁ W))) e).symm
    exact (congr(($((pullbackComp f g).inv_hom_id_app M)).app (f ⁻¹ᵁ (g ⁻¹ᵁ W))
      $(rfl))).symm
  refine Eq.trans ?_ (congrArg (((pullback (f ≫ g)).obj M).res
    (h₂.trans (f.preimage_mono h₁))) hx).symm
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (L.mapPresheaf.naturality
    (homOfLE (h₂.trans (f.preimage_mono h₁))).op) _)
  refine congrArg (L.app V) ?_
  exact pullbackSection_res (f := f) ((pullback g).obj M) h₂ h₁ _

/-- Pulling back along equal morphisms agrees. -/
lemma pullbackCongr_hom_pullbackSection {f' : X ⟶ Y} (hf : f = f') (M : Y.Modules) {U : Y.Opens}
    {V : X.Opens} (h : V ≤ f ⁻¹ᵁ U) (x : Γ(M, U)) :
    ((pullbackCongr hf).hom.app M).app V (pullbackSectionHom f M h x) =
      pullbackSectionHom f' M (hf ▸ h) x := by
  subst hf
  rfl

/-- Pulling back along an open immersion is bijective onto sections over an open mapped onto the
given one. -/
lemma bijective_pullbackSection_of_isOpenImmersion [IsOpenImmersion f] (M : Y.Modules)
    {U : Y.Opens} {V : X.Opens} (h : V ≤ f ⁻¹ᵁ U) (hUV : f ''ᵁ V = U) :
    Function.Bijective (pullbackSectionHom f M h) := by
  have key : ∀ x, pullbackSectionHom f M h x =
      ((restrictFunctorIsoPullback f).hom.app M).app V
        ((M.restrictAppIso f V).inv (M.res hUV.le x)) := by
    intro x
    have e := congr(($((restrictAdjunction f).unit_leftAdjointUniq_hom_app
      (pullbackPushforwardAdjunction f) M)).app U x)
    let L := (restrictFunctorIsoPullback f).hom.app M
    refine (congrArg (((pullback f).obj M).res h) e).symm.trans ?_
    refine (ConcreteCategory.congr_hom (L.mapPresheaf.naturality (homOfLE h).op)
      ((restrictAdjunction f).unit.app M |>.app U x)).symm.trans ?_
    refine congrArg (L.app V) ?_
    show M.res (Scheme.Hom.image_mono f h) (M.res (f.image_preimage_le U) x) = M.res hUV.le x
    exact res_res _ _ x
  have : IsIso (((restrictFunctorIsoPullback f).hom.app M).app V) := inferInstance
  rw [funext key]
  exact (ConcreteCategory.bijective_of_isIso _).comp
    ((ConcreteCategory.bijective_of_isIso (M.restrictAppIso f V).inv).comp
      ⟨res_injective_of_le hUV.le hUV.ge, fun y ↦ ⟨M.res hUV.ge y, by rw [res_res, res_self]⟩⟩)

end AlgebraicGeometry.Scheme.Modules

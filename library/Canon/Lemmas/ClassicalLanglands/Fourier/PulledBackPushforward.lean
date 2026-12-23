import Canon.ClassicalLanglands.ConstantAlongFibres
import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.Sections
import Canon.Lemmas.ClassicalLanglands.SixOperations.OpenExtension

/-!
# Direct images of modules over pulled back functions, and extensions from opens

For a commutative square `ρ ≫ f = q ≫ π` functions pulled back along `f` go to functions pulled
back along `q`, so modules over the latter push forward along `ρ`. A map to such a direct image
gives, for opens with `D' ≤ ρ⁻¹ D`, a map between the direct images of the extensions from `D`
and from `D'`; these are the components of maps between Čech complexes.

## Main definitions

* `ClassicalLanglands.pulledBackPushforward`: the direct image along `ρ`.
* `ClassicalLanglands.extendPushforwardMap`: the map between direct images of extensions.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules (extendOpen extendEquiv extendEquiv_res extendEquiv_smul)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalLanglands

variable {Z Z₀ Y S : Scheme.{u}} {ρ : Z ⟶ Z₀} {q : Z ⟶ S} {f : Z₀ ⟶ Y} {π : S ⟶ Y}
  (w : ρ ≫ f = q ≫ π)

include w in
/-- In a commutative square a function pulled back along the two ways is one function. -/
theorem appLE_appLE_comm {W : Y.Opens} {V : Z₀.Opens} (hV : V ≤ f ⁻¹ᵁ W) {V' : Z.Opens}
    (hV' : V' ≤ ρ ⁻¹ᵁ V) (h : V' ≤ q ⁻¹ᵁ (π ⁻¹ᵁ W)) (r : Γ(Y, W)) :
    ρ.appLE V V' hV' (f.appLE W V hV r) = q.appLE (π ⁻¹ᵁ W) V' h (π.app W r) := by
  have key : f.appLE W V hV ≫ ρ.appLE V V' hV' = π.app W ≫ q.appLE (π ⁻¹ᵁ W) V' h := by
    rw [Scheme.Hom.appLE_comp_appLE, ← Scheme.Hom.appLE_eq_app,
      Scheme.Hom.appLE_comp_appLE]
    simp only [w]
  exact ConcreteCategory.congr_hom key r

include w in
/-- Functions pulled back along `f` go to functions pulled back along `q`. -/
theorem app_mem_pulledBackSubring_of_comm {V : Z₀.Opens} (a : pulledBackSubring f V) :
    ρ.app V a.1 ∈ pulledBackSubring q (ρ ⁻¹ᵁ V) := by
  intro z hz
  obtain ⟨W, V', hV, hW, hz', r, hr⟩ := a.2 (ρ.base z) hz
  have hq : ρ ⁻¹ᵁ V' ≤ q ⁻¹ᵁ (π ⁻¹ᵁ W) := fun y hy => by
    have := hW hy
    change (ρ ≫ f).base y ∈ W at this
    rw [w] at this
    exact this
  refine ⟨π ⁻¹ᵁ W, ρ ⁻¹ᵁ V', ρ.preimage_mono hV, hq, hz', π.app W r,
    Eq.trans ?_ (appLE_appLE_comm w hW le_rfl hq r)⟩
  rw [← hr, Scheme.Hom.appLE_eq_app]
  exact (ConcreteCategory.congr_hom (ρ.naturality (homOfLE hV).op) a.1).symm

/-- The map of functions pulled back along `f` to those pulled back along `q`, along `ρ`. -/
def pulledBackAlong : pulledBackSheaf f ⟶ ((Opens.map ρ.base).sheafPushforwardContinuous
    RingCat.{u} (Opens.grothendieckTopology Z₀) (Opens.grothendieckTopology Z)).obj
      (pulledBackSheaf q) :=
  ⟨{ app := fun V => RingCat.ofHom (RingHom.codRestrict
        ((ρ.app V.unop).hom.comp (pulledBackSubring f V.unop).subtype) _
        (app_mem_pulledBackSubring_of_comm w))
     naturality := fun V V' i => by
      ext a
      exact Subtype.ext (ConcreteCategory.congr_hom (ρ.naturality i) a.1) }⟩

/-- Direct image along `ρ` of modules over the pulled back functions. -/
def pulledBackPushforward :
    SheafOfModules.{u} (pulledBackSheaf q) ⥤ SheafOfModules.{u} (pulledBackSheaf f) :=
  SheafOfModules.pushforward.{u} (pulledBackAlong w)

instance : (pulledBackPushforward w).Additive where
  map_add := rfl

/-- A map to a direct image along `ρ` of modules is one over the pulled back functions. -/
def restrictPushforward {M : Z₀.Modules} {N : Z.Modules}
    (g : M ⟶ (Scheme.Modules.pushforward ρ).obj N) :
    (SheafOfModules.restrictScalars.{u} (pulledBackInclusion f)).obj M ⟶
      (pulledBackPushforward w).obj
        ((SheafOfModules.restrictScalars.{u} (pulledBackInclusion q)).obj N) :=
  homOfApp (M := (SheafOfModules.restrictScalars.{u} (pulledBackInclusion f)).obj M)
    (fun W => (g.app W).hom)
    (fun h x => PresheafOfModules.naturality_apply g.val (homOfLE h).op x)
    fun _ r x => g.app_smul r.1 x

variable {M : Z₀.Modules} {N : SheafOfModules.{u} (pulledBackSheaf q)}
  (g : (SheafOfModules.restrictScalars.{u} (pulledBackInclusion f)).obj M ⟶
    (pulledBackPushforward w).obj N) {D : Z₀.Opens} {D' : Z.Opens} (h : D' ≤ ρ ⁻¹ᵁ D)

include w h in
theorem inf_preimage_le (W : Y.Opens) :
    D' ⊓ q ⁻¹ᵁ (π ⁻¹ᵁ W) ≤ ρ ⁻¹ᵁ (D ⊓ f ⁻¹ᵁ W) := fun y hy => ⟨h hy.1, by
  have := hy.2
  change (q ≫ π).base y ∈ W at this
  rw [← w] at this
  exact this⟩

/-- The sections of `extendPushforwardMap`. -/
def extendPushforwardApp (W : Y.Opens) :
    Γ(extendOpen D M, f ⁻¹ᵁ W) →+ N.val.obj (op (D' ⊓ q ⁻¹ᵁ (π ⁻¹ᵁ W))) :=
  ((resHom N (inf_preimage_le w h W)).comp
    (g.val.app (op (D ⊓ f ⁻¹ᵁ W))).hom.toAddMonoidHom).comp
      (extendEquiv D M (f ⁻¹ᵁ W)).toAddMonoidHom

/-- A map to a direct image along `ρ` gives one between direct images to the base of the
extensions from `D` and from `D' ≤ ρ⁻¹ D`. -/
def extendPushforwardMap : (Scheme.Modules.pushforward f).obj (extendOpen D M) ⟶
    (Scheme.Modules.pushforward π).obj ((relativePushforward q).obj
      ((extendFromOpen D' (pulledBackSheaf q)).obj N)) :=
  Scheme.Modules.homOfSections
    (fun W => extendPushforwardApp w g h W)
    (fun {W V} hVW x => by
      change resHom N _ (g.val.app _ (extendEquiv D M (f ⁻¹ᵁ V)
          ((extendOpen D M).res (f.preimage_mono hVW) x))) =
        resHom N (inf_le_inf_left D' (q.preimage_mono (π.preimage_mono hVW)))
          (resHom N _ (g.val.app _ (extendEquiv D M (f ⁻¹ᵁ W) x)))
      rw [extendEquiv_res, resHom_resHom]
      refine (congrArg (resHom N _) (PresheafOfModules.naturality_apply g.val
        (homOfLE (inf_le_inf_left D (f.preimage_mono hVW))).op _)).trans ?_
      exact resHom_resHom N _ (ρ.preimage_mono (inf_le_inf_left D (f.preimage_mono hVW))) _)
    (fun W r x => by
      let x' : Γ(extendOpen D M, f ⁻¹ᵁ W) := x
      change resHom N _ (g.val.app _ (extendEquiv D M (f ⁻¹ᵁ W) (f.app W r • x'))) = _
      rw [extendEquiv_smul]
      let a : pulledBackSubring f (D ⊓ f ⁻¹ᵁ W) :=
        ⟨_, isPulledBack_restrict f inf_le_right (app_mem_pulledBackSubring f W r)⟩
      refine (congrArg (resHom N _) ((g.val.app _).hom.map_smul a _)).trans
        ((resHom_smul N (inf_preimage_le w h W) _ _).trans ?_)
      refine congrArg (· • _) (Subtype.ext ?_)
      change ρ.appLE _ _ (inf_preimage_le w h W) (f.appLE W _ inf_le_right r) =
        q.appLE (π ⁻¹ᵁ W) _ inf_le_right (π.app W r)
      exact appLE_appLE_comm w _ _ _ r)

/-- On sections `extendPushforwardMap` is the given map followed by restriction. -/
theorem extendPushforwardMap_app_apply (W : Y.Opens) (x : Γ(extendOpen D M, f ⁻¹ᵁ W)) :
    (extendPushforwardMap w g h).app W x =
      resHom N (inf_preimage_le w h W) (g.val.app (op (D ⊓ f ⁻¹ᵁ W))
        (extendEquiv D M (f ⁻¹ᵁ W) x)) := rfl

/-- `extendPushforwardMap` is natural in the modules. -/
theorem extendPushforwardMap_naturality {M' : Z₀.Modules}
    {N' : SheafOfModules.{u} (pulledBackSheaf q)}
    (g' : (SheafOfModules.restrictScalars.{u} (pulledBackInclusion f)).obj M' ⟶
      (pulledBackPushforward w).obj N') (a : M ⟶ M') (b : N ⟶ N')
    (hab : (SheafOfModules.restrictScalars.{u} (pulledBackInclusion f)).map a ≫ g' =
      g ≫ (pulledBackPushforward w).map b) :
    (Scheme.Modules.pushforward f).map (Scheme.Modules.extendOpenMap D a) ≫
        extendPushforwardMap w g' h =
      extendPushforwardMap w g h ≫ (Scheme.Modules.pushforward π).map
        ((relativePushforward q).map ((extendFromOpen D' (pulledBackSheaf q)).map b)) :=
  Scheme.Modules.hom_ext _ _ fun W => by
    ext x
    let x' : Γ(extendOpen D M, f ⁻¹ᵁ W) := x
    let y : Γ(M, D ⊓ f ⁻¹ᵁ W) := extendEquiv D M (f ⁻¹ᵁ W) x'
    change resHom N' _ (g'.val.app _ (extendEquiv D M' (f ⁻¹ᵁ W)
        ((Scheme.Modules.extendOpenMap D a).app (f ⁻¹ᵁ W) x'))) =
      b.val.app (op (D' ⊓ q ⁻¹ᵁ (π ⁻¹ᵁ W))) (resHom N _ (g.val.app _ y))
    rw [Scheme.Modules.extendEquiv_extendOpenMap]
    refine (congrArg (resHom N' _) (congr(($hab).val.app (op (D ⊓ f ⁻¹ᵁ W)) y))).trans ?_
    exact (PresheafOfModules.naturality_apply b.val
      (homOfLE (inf_preimage_le w h W)).op (g.val.app _ y)).symm

/-- `extendPushforwardMap` commutes with shrinking the opens. -/
theorem extendPushforwardMap_shrink {E : Z₀.Opens} {E' : Z.Opens} (hE : E ≤ D) (hE' : E' ≤ D')
    (h₁ : E' ≤ ρ ⁻¹ᵁ E) :
    (Scheme.Modules.pushforward f).map (Scheme.Modules.extendMap hE M) ≫
        extendPushforwardMap w g h₁ =
      extendPushforwardMap w g h ≫ (Scheme.Modules.pushforward π).map
        ((relativePushforward q).map ((extendFromOpenMap (pulledBackSheaf q) hE').app N)) :=
  Scheme.Modules.hom_ext _ _ fun W => by
    ext x
    let x' : Γ(extendOpen D M, f ⁻¹ᵁ W) := x
    change resHom N _ (g.val.app _ (extendEquiv E M (f ⁻¹ᵁ W)
        ((Scheme.Modules.extendMap hE M).app (f ⁻¹ᵁ W) x'))) =
      resHom N (inf_le_inf_right _ hE') (resHom N _ (g.val.app _ (extendEquiv D M (f ⁻¹ᵁ W) x')))
    rw [Scheme.Modules.extendEquiv_map, resHom_resHom]
    refine (congrArg (resHom N _) (PresheafOfModules.naturality_apply g.val
      (homOfLE (inf_le_inf_right (f ⁻¹ᵁ W) hE)).op _)).trans ?_
    exact resHom_resHom N _ (ρ.preimage_mono (inf_le_inf_right (f ⁻¹ᵁ W) hE)) _

end ClassicalLanglands

end

import Canon.Lemmas.Algebra.Homology.LeftResolutionExchange
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.Augmentation
import Canon.Lemmas.ClassicalLanglands.SixOperations.InducedExchange
import Canon.Lemmas.ClassicalLanglands.SixOperations.SheafExchange
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pullback

/-!
# The exchange map on resolutions by induced modules

Over a square of spaces with a map of bimodules, the resolution of `f_* M` by induced modules maps
to the direct image of the resolution of `M`; followed by the exchange map of the tensor products
this gives a natural map `T ⊗ resolution (f_* M) ⟶ f'_* (T' ⊗ resolution M)`. Its degree `0`
lies over the exchange map of `M`.

## Main results

* `ClassicalLanglands.RelativeBimodule.tensorResolutionExchange`
* `ClassicalLanglands.RelativeBimodule.tensorResolutionExchange_augmentation`
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite

universe u

namespace ClassicalLanglands.RelativeBimodule

variable {X Y X' Y' : TopCat.{u}} {k : Type u} [CommRing k] {f : X ⟶ Y} {g : Y' ⟶ Y}
  {f' : X' ⟶ Y'} {g' : X' ⟶ X}
  {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  {R' : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {S : Sheaf (Opens.grothendieckTopology Y') RingCat.{u}}
  {S' : Sheaf (Opens.grothendieckTopology X') RingCat.{u}}
  {φ : R ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat.{u}
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R'}
  {ψ : S ⟶ ((Opens.map f').sheafPushforwardContinuous RingCat.{u}
    (Opens.grothendieckTopology Y') (Opens.grothendieckTopology X')).obj S'}
  {w : f' ≫ g = g' ≫ f} {T : RelativeBimodule g S.obj R.obj}
  {T' : RelativeBimodule g' S'.obj R'.obj} (θ : SquareHom φ.hom ψ.hom w T T')
  {α : constRing Y k ⟶ R.obj} {α' : constRing X k ⟶ R'.obj}
  (hφ : ∀ (U : Opens Y) (c : k),
    (φ.hom.app (op U)).hom ((α.app (op U)).hom c) =
      (α'.app (op ((Opens.map f).obj U))).hom c)

variable (φ) in
/-- The map of presheaves of rings under a map into a direct image. -/
abbrev presheafRingMap : R.obj ⟶ (Opens.map f).op ⋙ R'.obj := φ.hom

local instance presheafPushforward_additive :
    (PresheafOfModules.pushforward.{u} (presheafRingMap φ)).Additive where
  map_add := rfl

local instance sheafPushforward_additive : (SheafOfModules.pushforward.{u} ψ).Additive where
  map_add := rfl

local instance presheafPushforward_preservesKernels {M N : PresheafOfModules.{u} R'.obj}
    (a : M ⟶ N) : PreservesLimit (parallelPair a 0)
      (PresheafOfModules.pushforward.{u} (presheafRingMap φ)) :=
  have : PreservesLimitsOfSize.{0, 0}
      (PresheafOfModules.pushforward.{u} (presheafRingMap φ)) :=
    (Adjunction.ofIsRightAdjoint _).rightAdjoint_preservesLimits
  inferInstance

/-- The direct image of presheaves of modules along `φ`. -/
abbrev presheafDirectImage : PresheafOfModules.{u} R'.obj ⥤ PresheafOfModules.{u} R.obj :=
  PresheafOfModules.pushforward (presheafRingMap φ)

variable {A B : Type*} [Category* A] [Category* B]

/-- A natural map on presheaves of modules over a direct image, read on sheaves of modules. -/
private def onSheaves {E : PresheafOfModules.{u} R.obj ⥤ A} {F : PresheafOfModules.{u} R'.obj ⥤ B}
    {G : B ⥤ A} (e : presheafDirectImage (φ := φ) ⋙ E ⟶ F ⋙ G) :
    SheafOfModules.pushforward.{u} φ ⋙ SheafOfModules.forget R ⋙ E ⟶
      (SheafOfModules.forget R' ⋙ F) ⋙ G where
  app M := e.app M.val
  naturality _ _ a := e.naturality a.val

/-- A square of natural maps on presheaves of modules, read on sheaves of modules and moved along
equalities of functors. -/
private theorem onSheaves_app_comp {E E' K : PresheafOfModules.{u} R.obj ⥤ A} (hE : E = E')
    {F F' K' : PresheafOfModules.{u} R'.obj ⥤ B} (hF : F = F') {G : B ⥤ A}
    {e : presheafDirectImage (φ := φ) ⋙ E ⟶ F ⋙ G}
    {e' : presheafDirectImage (φ := φ) ⋙ E' ⟶ F' ⋙ G} (he : e ≍ e') {a : E ⟶ K} {a' : E' ⟶ K}
    (ha : a ≍ a') {b : F ⟶ K'} {b' : F' ⟶ K'} (hb : b ≍ b') (M : SheafOfModules.{u} R') {Z : A}
    {z : G.obj (K'.obj M.val) ⟶ Z} {s : K.obj (presheafDirectImage.obj M.val) ⟶ Z}
    (h : e'.app M.val ≫ G.map (b'.app M.val) ≫ z =
      a'.app (presheafDirectImage.obj M.val) ≫ s) :
    (onSheaves e).app M ≫ G.map ((Functor.whiskerLeft (SheafOfModules.forget R') b).app M) ≫ z =
      (Functor.whiskerLeft (SheafOfModules.forget R) a).app
        ((SheafOfModules.pushforward.{u} φ).obj M) ≫ s := by
  subst hE hF
  obtain rfl := eq_of_heq he
  obtain rfl := eq_of_heq ha
  obtain rfl := eq_of_heq hb
  exact h

/-- The exchange map of sheaves between the functors being resolved. -/
abbrev resolvedExchange :
    presheafDirectImage (φ := φ) ⋙ T.sheafTensor ⟶
      T'.sheafTensor ⋙ SheafOfModules.pushforward.{u} ψ :=
  sheafExchange θ

include hφ

/-- The exchange map on the resolutions of presheaves of modules, tensored. -/
abbrev presheafResolutionExchange :=
  Abelian.LeftResolution.extendedExchange (Λ := inducedResolution α) (Λ' := inducedResolution α')
    (G := presheafDirectImage (φ := φ)) (inducedExchange hφ) (inducedExchange_action hφ)
    (resolvedExchange θ)

/-- The map `T ⊗ resolution (f_* M) ⟶ f'_* (T' ⊗ resolution M)`, natural in `M`. -/
def tensorResolutionExchange :
    SheafOfModules.pushforward.{u} φ ⋙ tensorResolution α T ⟶
      tensorResolution α' T' ⋙
        (SheafOfModules.pushforward.{u} ψ).mapHomologicalComplex (ComplexShape.up ℤ) :=
  onSheaves (by exact presheafResolutionExchange θ hφ)

/-- Through the augmentations the exchange on resolutions lies over the exchange map of `M`. -/
theorem tensorResolutionExchange_augmentation (M : SheafOfModules.{u} R') :
    (tensorResolutionExchange θ hφ).app M ≫
        ((SheafOfModules.pushforward.{u} ψ).mapHomologicalComplex (ComplexShape.up ℤ)).map
          ((tensorResolutionAugmentation α' T').app M) ≫
        (HomologicalComplex.singleMapHomologicalComplex (SheafOfModules.pushforward.{u} ψ)
          (ComplexShape.up ℤ) 0).hom.app (T'.sheafTensor.obj M.val) =
      (tensorResolutionAugmentation α T).app ((SheafOfModules.pushforward.{u} φ).obj M) ≫
        (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).map
          ((resolvedExchange θ).app M.val) := by
  refine onSheaves_app_comp ?_ ?_ (e' := presheafResolutionExchange θ hφ) ?_
    (a' := (inducedResolution α).mapAugmentation T.sheafTensor) ?_
    (b' := (inducedResolution α').mapAugmentation T'.sheafTensor) ?_ M
    (Abelian.LeftResolution.extendedExchange_augmentation (Λ := inducedResolution α)
      (Λ' := inducedResolution α') (G := presheafDirectImage (φ := φ)) (H := T.sheafTensor)
      (H' := T'.sheafTensor) (G' := SheafOfModules.pushforward.{u} ψ) (inducedExchange hφ)
      (inducedExchange_action hφ) (resolvedExchange θ) M.val)
  exacts [rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl]

end ClassicalLanglands.RelativeBimodule

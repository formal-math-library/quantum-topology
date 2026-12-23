import Canon.ClassicalLanglands.Picard.Maps
import Canon.Lemmas.ClassicalLanglands.Picard.Autoduality.DetTranslate
import Canon.Lemmas.ClassicalLanglands.WeilPairing.Family
import Canon.Lemmas.LanglandsStatement.RankOne.TensorMapExists
import Canon.Lemmas.MainEquivalence.Lines.InvertibleLines

/-!
# The universal family of line bundles over the Picard stack

The line bundles on the `X_R` given by the points of the Picard stack form a family over it: the
isomorphisms that belong to the morphisms of points compose.

## Main definitions

* `ClassicalLanglands.picardFamily X`: the universal family of line bundles.
-/

noncomputable section

universe u v w

open CategoryTheory MonoidalCategory Opposite DerivedGeometry
open scoped CategoryTheory.Bicategory

namespace AlgebraicGeometry

namespace Scheme.Modules

variable {X Y Z : Scheme.{u}}

/-- Comparisons that compose do so after the identifications along equal maps. -/
theorem IsPullbackComp.congr_map {g₁ g₁' : X ⟶ Y} {g₂ g₂' : Y ⟶ Z} {g₃ g₃' : X ⟶ Z} (h₁ : g₁ = g₁')
    (h₂ : g₂ = g₂') (h₃ : g₃ = g₃') (e : g₁ ≫ g₂ = g₃) {e' : g₁' ≫ g₂' = g₃'} {L : Z.Modules}
    {M : Y.Modules} {N : X.Modules} {b : (pullback g₂').obj L ⟶ M} {a : (pullback g₁').obj M ⟶ N}
    {c : (pullback g₃').obj L ⟶ N} (h : IsPullbackComp g₁' g₂' e' b a c) :
    IsPullbackComp g₁ g₂ e ((pullbackCongr h₂).hom.app L ≫ b) ((pullbackCongr h₁).hom.app M ≫ a)
      ((pullbackCongr h₃).hom.app L ≫ c) := by
  subst h₁ h₂ h₃
  simpa [pullbackCongr] using h

/-- The identification of two inverse images along an identity is that of one of them. -/
theorem pullbackCompCongrIso_id (e : 𝟙 X ≫ 𝟙 X = 𝟙 X) (M : X.Modules) :
    (pullbackCompCongrIso e M).hom = (pullbackId X).hom.app ((pullback (𝟙 X)).obj M) := by
  have h := congr(($(pseudofunctor_right_unitality (𝟙 X))).app M)
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.rightUnitor_hom_app,
    eqToHom_app] at h
  have h' := (Iso.inv_comp_eq ((pullbackComp (𝟙 X) (𝟙 X)).app M)).1 h
  rw [pullbackCompCongrIso_hom]
  refine Eq.trans ?_ h'.symm
  simp [pullbackCongr]

/-- A comparison along an identity that composes with itself is the identification. -/
theorem eq_pullbackIdCongrIso_of_isPullbackComp {T : X ⟶ X} (hT : T = 𝟙 X) (e : T ≫ T = T)
    {M : X.Modules} {t : (pullback T).obj M ⟶ M} [IsIso t] (h : IsPullbackComp T T e t t t) :
    t = (pullbackIdCongrIso hT M).hom := by
  subst hT
  have h' := (cancel_mono t).1 h
  rw [pullbackCompCongrIso_id] at h'
  have hn := (pullbackId X).hom.naturality t
  rw [h'] at hn
  rw [pullbackIdCongrIso_hom]
  refine ((cancel_epi _).1 hn).symm.trans ?_
  simp [pullbackCongr]

end Scheme.Modules

namespace DetCohomology

open Scheme.Modules hiding pullback

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {Y : Type w} [Category.{v} Y] {π : Y ⥤ Over (Spec (.of k))}

/-- A family of modules from isomorphisms that compose. -/
def StackFamily.ofComp {P : ∀ S : Over (Spec (.of k)), (Total f S).Modules → Prop}
    (obj : ∀ y, (Total f (π.obj y)).Modules) (prop : ∀ y, P (π.obj y) (obj y))
    (m : ∀ {a b : Y} (g : a ⟶ b),
      (Scheme.Modules.pullback (totalMap f (π.map g))).obj (obj b) ⟶ obj a)
    (hm : ∀ {a b : Y} (g : a ⟶ b), IsIso (m g))
    (hcomp : ∀ {a b c : Y} (g : a ⟶ b) (h : b ⟶ c),
      Scheme.Modules.IsPullbackComp (totalMap f (π.map g)) (totalMap f (π.map h))
        (totalMap_map_comp f π g h) (m h) (m g) (m (g ≫ h))) :
    StackFamily f π P :=
  .ofHom obj prop m hm (fun a => by
    have key : ∀ (t : a ⟶ a) (_ : t = 𝟙 a)
        (e : totalMap f (π.map (𝟙 a)) ≫ totalMap f (π.map (𝟙 a)) = totalMap f (π.map t))
        (e' : totalMap f (π.map (𝟙 a)) ≫ totalMap f (π.map (𝟙 a)) = totalMap f (π.map (𝟙 a))),
        IsPullbackComp _ _ e (m (𝟙 a)) (m (𝟙 a)) (m t) →
          IsPullbackComp _ _ e' (m (𝟙 a)) (m (𝟙 a)) (m (𝟙 a)) := by
      rintro _ rfl e e' h
      exact h
    have := hm (𝟙 a)
    exact eq_pullbackIdCongrIso_of_isPullbackComp (totalMap_id f (π.map_id a)) _
      (key _ (Category.comp_id (𝟙 a)) _
        (by rw [totalMap_id f (π.map_id a), Category.comp_id]) (hcomp (𝟙 a) (𝟙 a)))) hcomp

end DetCohomology

namespace LineBundleTensor

open Scheme.Modules (IsPullbackComp)

section

variable {C : Type (u + 1)} [Category.{u} C] {D : Type (u + 1)} [Category.{u} D]
  {F : C ⥤ Scheme.{u}} {H : D ⥤ Cᵒᵖ}

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The maps of modules of two morphisms of points compose to that of the composite. -/
theorem isPullbackComp_moduleHom {a b c : Pseudofunctor.Grothendieck (points F H)} (φ : a ⟶ b)
    (ψ : b ⟶ c) {χ : a ⟶ c} (hχ : χ = φ ≫ ψ)
    (e : baseMap ψ.base ≫ baseMap φ.base = baseMap χ.base) :
    IsPullbackComp (M := a.fiber.of.obj) (M' := b.fiber.of.obj) (M'' := c.fiber.of.obj)
      (baseMap ψ.base) (baseMap φ.base) e
      (moduleHom φ.fiber) (moduleHom ψ.fiber) (moduleHom χ.fiber) := by
  subst hχ
  have h : moduleHom (φ ≫ ψ).fiber = moduleHom
      (((points F H).mapComp φ.base.toLoc ψ.base.toLoc).hom.toNatTrans.app a.fiber ≫
        ((points F H).map ψ.base.toLoc).toFunctor.map φ.fiber ≫ ψ.fiber) := by
    rw [Pseudofunctor.Grothendieck.categoryStruct_comp_fiber]
  rw [moduleHom_comp, moduleHom_comp, moduleHom_map, moduleHom_mapComp] at h
  exact (Iso.inv_comp_eq _).1 h.symm

end

variable {k : Type u} [CommRing k] {C : Type (u + 1)} [Category.{u} C] (F : C ⥤ Scheme.{u})
  (H : CommAlgCat.{u} k ⥤ Cᵒᵖ)

/-- The stack of line bundles along a functor, as a prestack on algebras. -/
abbrev bundlePrestack : ClassicalPrestack k :=
  .ofPseudofunctor (points F H) fun _ => inferInstanceAs (IsGroupoid (Core _))

variable {F H}

/-- The map of modules under a morphism of points. -/
def pointHom {a b : (bundlePrestack F H).obj} (φ : a ⟶ b) :
    (Scheme.Modules.pullback (baseMap (F := F) (H := H) φ.base)).obj a.fiber.of.obj ⟶
      b.fiber.of.obj :=
  moduleHom (F := F) (H := H) φ.fiber

/-- The maps of modules of morphisms of points compose. -/
theorem isPullbackComp_pointHom {a b c : (bundlePrestack F H).obj} (φ : a ⟶ b) (ψ : b ⟶ c) :
    IsPullbackComp _ _ (baseMap_comp (F := F) (H := H) φ.base ψ.base) (pointHom φ) (pointHom ψ)
      (pointHom (φ ≫ ψ)) :=
  isPullbackComp_moduleHom φ ψ rfl _

/-- The map of modules under a morphism of points is an isomorphism. -/
theorem isIso_pointHom {a b : (bundlePrestack F H).obj} (φ : a ⟶ b) : IsIso (pointHom φ) :=
  ((ObjectProperty.ι _).mapIso φ.fiber.iso).isIso_hom

end LineBundleTensor

end AlgebraicGeometry

namespace ClassicalLanglands

open AlgebraicGeometry AlgebraicGeometry.DetCohomology AlgebraicGeometry.LineBundleTensor
open AlgebraicGeometry.Scheme.Modules (pullbackCongr)
open LanglandsStatement.StackLine (spectra)

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

/-- The universal family over the stack of line bundles along `S ↦ X × S`. -/
private def linesFamily : BundleFamily X.hom (spectra (LineBundleTensor.bundlePrestack
    (tensorLeft X ⋙ Over.forget (Spec (CommRingCat.of k))) (algSpec (CommRingCat.of k)).rightOp)) :=
  .ofComp (fun b => b.unop.fiber.of.obj)
    (fun b => Scheme.Modules.IsInvertible.isVectorBundle b.unop.fiber.of.property)
    (fun g => (pullbackCongr (Autoduality.totalMap_eq_whiskerLeft _)).hom.app _ ≫ pointHom g.unop)
    (fun g => IsIso.comp_isIso'
      ((pullbackCongr (Autoduality.totalMap_eq_whiskerLeft _)).app _).isIso_hom
      (isIso_pointHom g.unop))
    fun g h => (isPullbackComp_pointHom h.unop g.unop).congr_map _ _ _ _

/-- **The universal family of line bundles** over the Picard stack. -/
def picardFamily : BundleFamily X.hom (spectra (picardPrestack X)) :=
  linesFamily X

/-- The line bundles of the universal family are those of the points. -/
theorem picardFamily_obj (b : (picardPrestack X).obj) : (picardFamily X).obj (op b) = bundleAt b :=
  rfl

end ClassicalLanglands

end

import Canon.ClassicalLanglands.Picard.Maps.AbelJacobi
import Canon.Lemmas.ClassicalLanglands.WeilPairing.PicardFamily
import Canon.Lemmas.LanglandsSpectral.RK1.CurveClasses.BundleTransition

/-!
# The universal family along a map given by a line bundle

A line bundle `L` on `X × X` gives a map from `X` to its Picard stack. The universal family of line
bundles restricts along it to the inverse images of `L` along the points of `X`, and the comparison
maps of the family are the identifications of inverse images along composites.

## Main results

* `ClassicalLanglands.isPullbackComp_toPicardPrestack`.
-/

noncomputable section

universe u

open CategoryTheory Opposite DerivedGeometry MonoidalCategory
open AlgebraicGeometry.Scheme.Modules (pullbackCompCongrIso pullbackCongr IsPullbackComp)
open CategoryTheory.Pseudofunctor.Grothendieck (ofElements ofElementsFiber)

namespace CategoryTheory.Pseudofunctor

open scoped CategoryTheory.Bicategory

/-- If the coherence of the groupoids of objects with a property is the inverse of an isomorphism,
then the inverse coherence is that isomorphism. -/
theorem fullsubcategory_coreLocallyDiscrete_mapComp_inv {E : Type (u + 1)} [Category.{u} E]
    {Φ : LocallyDiscrete E ⥤ᵖ Cat.{u, u + 1}} (P : Φ.ObjectProperty) [P.IsClosedUnderMapObj]
    {a b c : LocallyDiscrete E} (p : a ⟶ b) (q : b ⟶ c)
    (x : P.fullsubcategory.coreLocallyDiscrete.obj a)
    (i : (Φ.map q).toFunctor.obj ((Φ.map p).toFunctor.obj x.of.obj) ≅
      (Φ.map (p ≫ q)).toFunctor.obj x.of.obj)
    (h : ((P.fullsubcategory.coreLocallyDiscrete.mapComp p q).hom.toNatTrans.app x).iso.hom.hom =
      i.inv) :
    ((P.fullsubcategory.coreLocallyDiscrete.mapComp p q).inv.toNatTrans.app x).iso.hom.hom =
      i.hom := by
  have h' : ((P.fullsubcategory.coreLocallyDiscrete.mapComp p q).inv.toNatTrans.app
      x).iso.hom.hom ≫ i.inv = 𝟙 _ := by
    rw [← h]
    exact congrArg (fun t => t.iso.hom.hom)
      (Cat.Hom.inv_hom_id_toNatTrans_app (P.fullsubcategory.coreLocallyDiscrete.mapComp p q) x)
  exact (Iso.comp_inv_eq_id i).1 h'

end CategoryTheory.Pseudofunctor

namespace AlgebraicGeometry

/-- The identification along a composite composes with identities. -/
theorem Scheme.Modules.isPullbackComp_id {X Y Z : Scheme.{u}} {g : X ⟶ Y} {g' : Y ⟶ Z}
    {g'' : X ⟶ Z} {e : g ≫ g' = g''} {M : Z.Modules}
    {m : (pullback g).obj ((pullback g').obj M) ⟶ (pullback g'').obj M}
    (h : m = (pullbackCompCongrIso e M).hom) : IsPullbackComp g g' e (𝟙 _) m (𝟙 _) := by
  rw [IsPullbackComp, h, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]

namespace LineBundleTensor

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {C : Type (u + 1)} [Category.{u} C] {F : C ⥤ Scheme.{u}}

/-- The inverse coherence of the stack of line bundles along an equal composite. -/
theorem lineBundleStack_mapComp'_inv {a b c : LocallyDiscrete Cᵒᵖ} {p : a ⟶ b} {q : b ⟶ c}
    {r : a ⟶ c} (h : p ≫ q = r) (e : F.map q.as.unop ≫ F.map p.as.unop = F.map r.as.unop)
    (x : (lineBundleStack F).obj a) :
    (((lineBundleStack F).mapComp' p q r h).inv.toNatTrans.app x).iso.hom.hom =
      (pullbackCompCongrIso e x.of.obj).hom := by
  subst h
  rw [Pseudofunctor.mapComp'_eq_mapComp]
  have h := lineBundleStack_mapComp_eq F (p := p) (q := q) rfl e x
  rw [eqToHom_refl, Category.id_comp] at h
  exact Pseudofunctor.fullsubcategory_coreLocallyDiscrete_mapComp_inv (invertibleProperty F) p q x
    (pullbackCompCongrIso e x.of.obj) h

variable {k : Type u} [CommRing k] {H : CommAlgCat.{u} k ⥤ Cᵒᵖ} {d₀ : Cᵒᵖ}
  (c : (lineBundleStack F).obj ⟨d₀⟩) {P : CommAlgCat.{u} k ⥤ Type u}
  (ξ : ∀ p : P.Elements, d₀ ⟶ H.obj p.1)
  (hξ : ∀ {p q : P.Elements} (φ : p ⟶ q), ξ p ≫ H.map φ.1 = ξ q) {p q : P.Elements} (φ : p ⟶ q)
  (e : F.map (H.map φ.1).unop ≫ F.map (ξ p).unop = F.map (ξ q).unop)

/-- The map of modules of a morphism between inverse images of one line bundle. -/
theorem pointHom_ofElements :
    pointHom (F := F) (H := H) ((ofElements H (lineBundleStack F) c ξ hξ).map φ) =
      (pullbackCompCongrIso e c.of.obj).hom :=
  LanglandsSpectral.CurveClasses.ofElementsFiber_induction (lineBundleStack F)
    (Q := fun f g r x t => ∀ e : F.map g.as.unop ≫ F.map f.as.unop = F.map r.as.unop,
      t.iso.hom.hom = (pullbackCompCongrIso e x.of.obj).hom)
    (fun _ _ _ h x e => lineBundleStack_mapComp'_inv h e x) H c ξ hξ φ e

/-- It composes to the identity over the points. -/
theorem isPullbackComp_ofElements :
    IsPullbackComp (M := c.of.obj)
      (M' := ((ofElements H (lineBundleStack F) c ξ hξ).obj p).fiber.of.obj)
      (M'' := ((ofElements H (lineBundleStack F) c ξ hξ).obj q).fiber.of.obj)
      (F.map (H.map φ.1).unop) (F.map (ξ p).unop) e (𝟙 _)
      (pointHom (F := F) (H := H) ((ofElements H (lineBundleStack F) c ξ hξ).map φ)) (𝟙 _) :=
  Scheme.Modules.isPullbackComp_id (pointHom_ofElements (F := F) (H := H) c ξ hξ φ e)

end LineBundleTensor

end AlgebraicGeometry

namespace ClassicalLanglands

open AlgebraicGeometry AlgebraicGeometry.DetCohomology AlgebraicGeometry.LineBundleTensor
open LanglandsStatement (toPicardPrestack)

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- Inverse images along the map of products given by a map of bases, in its two notations. -/
abbrev totalCongr {S S' : Over (Spec (CommRingCat.of k))} (φ : S' ⟶ S) :
    Scheme.Modules.pullback (totalMap X.hom φ) ≅
      Scheme.Modules.pullback ((tensorLeft X ⋙ Over.forget (Spec (CommRingCat.of k))).map φ) :=
  pullbackCongr (Autoduality.totalMap_eq_whiskerLeft φ)

/-- Maps that compose with those of the points do so with the comparison maps of the universal
family. -/
theorem isPullbackComp_picardFamily {a b : (picardPrestack X).obj} (φ : a ⟶ b)
    {L : (Total X.hom X).Modules} {x : (algSpec (CommRingCat.of k)).obj (op a.base) ⟶ X}
    {y : (algSpec (CommRingCat.of k)).obj (op b.base) ⟶ X}
    (h : (algSpec (CommRingCat.of k)).map φ.base.op ≫ x = y)
    (e : (tensorLeft X ⋙ Over.forget _).map ((algSpec (CommRingCat.of k)).map φ.base.op) ≫
      (tensorLeft X ⋙ Over.forget _).map x = (tensorLeft X ⋙ Over.forget _).map y)
    {a' : (Scheme.Modules.pullback ((tensorLeft X ⋙ Over.forget _).map x)).obj L ⟶ a.fiber.of.obj}
    {b' : (Scheme.Modules.pullback ((tensorLeft X ⋙ Over.forget _).map y)).obj L ⟶ b.fiber.of.obj}
    (h' : IsPullbackComp _ _ e a' (pointHom (F := tensorLeft X ⋙ Over.forget _)
      (H := (algSpec (CommRingCat.of k)).rightOp) φ) b') :
    IsPullbackComp (totalMap X.hom ((algSpec (CommRingCat.of k)).map φ.base.op)) (totalMap X.hom x)
      (totalMap_comp X.hom h.symm).symm ((totalCongr x).hom.app L ≫ a')
        ((picardFamily X).map φ.op).hom ((totalCongr y).hom.app L ≫ b') := by
  have := h'.congr_map (Autoduality.totalMap_eq_whiskerLeft _)
    (Autoduality.totalMap_eq_whiskerLeft _) (Autoduality.totalMap_eq_whiskerLeft _)
    (totalMap_comp X.hom h.symm).symm
  exact this

/-- **The universal family along the map given by a line bundle** on `X × X` consists of its inverse
images along the points. -/
theorem isPullbackComp_toPicardPrestack (c : (picardStack X).obj ⟨op X⟩)
    {p q : (schemePrestack X).obj} (φ : p ⟶ q) :
    IsPullbackComp (M := c.of.obj) (totalMap X.hom ((algSpec (CommRingCat.of k)).map φ.1.op))
      (totalMap X.hom p.2) (totalMap_comp X.hom φ.2.symm).symm
      ((totalCongr (X := X) p.2).hom.app c.of.obj ≫ 𝟙 _)
      ((picardFamily X).map ((toPicardPrestack c).map φ).op).hom
      ((totalCongr (X := X) q.2).hom.app c.of.obj ≫ 𝟙 _) :=
  have e : (tensorLeft X ⋙ Over.forget _).map ((algSpec (CommRingCat.of k)).map φ.1.op) ≫
      (tensorLeft X ⋙ Over.forget _).map p.2 = (tensorLeft X ⋙ Over.forget _).map q.2 :=
    ((tensorLeft X ⋙ Over.forget _).map_comp _ _).symm.trans
      (congrArg (tensorLeft X ⋙ Over.forget _).map φ.2)
  isPullbackComp_picardFamily ((toPicardPrestack c).map φ) φ.2 e
    (isPullbackComp_ofElements (F := tensorLeft X ⋙ Over.forget (Spec (CommRingCat.of k)))
      (H := (algSpec (CommRingCat.of k)).rightOp) c
      (P := (Scheme.schemePoints (CommRingCat.of k)).obj X) (fun p => p.2.op)
      (fun φ => LanglandsStatement.op_point_comp φ) φ e)

end ClassicalLanglands

end

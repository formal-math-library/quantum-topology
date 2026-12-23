/-
Images of arrows under maps of labels between named objects.
-/
import Canon.FusionFieldTheory.Proofs.LaxCoslice.TensorHom
import Canon.FusionFieldTheory.Proofs.LaxCoslice.LabelCoslice
import Canon.Lemmas.FusionFieldTheory.LaxCoslice.Pairing

/-!
# Images of arrows between named objects

The image of an arrow under a map of labels, between named images, is the image under the functor
on objects under the base, conjugated by renamings. So these images compose, tight arrows have
tight images, and over a pair of maps of labels arrows are the pairs of their images.

## Main results

* `FusionFieldTheory.BicatCoslice.labelImage_eq_map`, `labelImage_comp`, `labelImage_labelImage`.
* `FusionFieldTheory.BicatCoslice.isTight_labelImage`, `exists_labelImage_pair`.
-/

universe w v u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.BicatCoslice

/-- Renaming a 1-morphism out of the base is the arrow of a renaming of objects. -/
theorem adjustHom_eqToHom {B : Type u} [Bicategory.{w, v} B] {o x : B} {f f' : o ⟶ x}
    (h : f = f') :
    adjustHom (eqToHom h) = eqToHom (congrArg (BicatCoslice.mk x) h) := by
  subst h
  simp [adjustHom, id_eq_homMk]

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} {hC : IsSymmetricMonoidalComplete C}
  {k k' k'' : SegalGamma} {g : k ⟶ k'} {x y z w : LabelBicat hC k}
  {a b c d : LabelBicat hC k'} (hx : (labelMap hC g).obj x = a) (hy : (labelMap hC g).obj y = b)
  (hz : (labelMap hC g).obj z = c) {F : x ⟶ y} {G : x ⟶ z}

/-- The image of an object of named image is the image of its 1-morphism. -/
theorem map_obj_mk (F : x ⟶ y) :
    (map (labelMap hC g) hx).obj (⟨y, F⟩ : BicatCoslice x) =
      ⟨b, (labelHom hC g hx hy).obj F⟩ := by
  subst hx hy
  rfl

/-- The named image of an arrow is its image between renamed objects. -/
theorem labelImage_eq_map (r : (⟨y, F⟩ : BicatCoslice x) ⟶ ⟨z, G⟩) :
    labelImage g hx hy hz r =
      eqToHom (map_obj_mk hx hy F).symm ≫ (map (labelMap hC g) hx).map r ≫
        eqToHom (map_obj_mk hx hz G) := by
  subst hx hy hz
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- Named images of composites are composites. -/
theorem labelImage_comp (hw : (labelMap hC g).obj w = d) {H : x ⟶ w}
    (r : (⟨y, F⟩ : BicatCoslice x) ⟶ ⟨z, G⟩) (s : (⟨z, G⟩ : BicatCoslice x) ⟶ ⟨w, H⟩) :
    labelImage g hx hy hw (r ≫ s) = labelImage g hx hy hz r ≫ labelImage g hx hz hw s := by
  simp [labelImage_eq_map]

/-- Tight arrows have tight named images. -/
theorem isTight_labelImage {r : (⟨y, F⟩ : BicatCoslice x) ⟶ ⟨z, G⟩} (hr : IsTight r) :
    IsTight (labelImage g hx hy hz r) := by
  rw [labelImage_eq_map]
  exact (isTight_eqToHom _).comp ((hr.map _ hx).comp (isTight_eqToHom _))

/-- Named images compose as the maps of labels do. -/
theorem labelImage_labelImage {g' : k' ⟶ k''} {h : k ⟶ k''} (e : g ≫ g' = h)
    {a' b' c' : LabelBicat hC k''} (ha : (labelMap hC g').obj a = a')
    (hb : (labelMap hC g').obj b = b') (hc : (labelMap hC g').obj c = c')
    (hxc : (labelMap hC h).obj x = a') (hyc : (labelMap hC h).obj y = b')
    (hzc : (labelMap hC h).obj z = c') (r : (⟨y, F⟩ : BicatCoslice x) ⟶ ⟨z, G⟩) :
    labelImage g' ha hb hc (labelImage g hx hy hz r) ≫
        adjustHom ((labelHomComp hC e hx hz ha hc hxc hzc).hom.app G) =
      adjustHom ((labelHomComp hC e hx hy ha hb hxc hyc).hom.app F) ≫
        labelImage h hxc hyc hzc r := by
  simp only [labelHomComp, eqToIso.hom, eqToHom_app, adjustHom_eqToHom, labelImage_eq_map,
    Functor.map_comp, eqToHom_map, labelCoslice_map_map_map hC e hx ha hxc, Category.assoc,
    eqToHom_trans, eqToHom_trans_assoc]

variable {g₂ : k ⟶ k'} {a₂ b₂ c₂ : LabelBicat hC k'} (hx₂ : (labelMap hC g₂).obj x = a₂)
  (hy₂ : (labelMap hC g₂).obj y = b₂) (hz₂ : (labelMap hC g₂).obj z = c₂)

/-- Over a pair of maps of labels there is an arrow with any two named images. -/
theorem exists_labelImage_pair
    (hg : ∀ s t, IsWeakEquivalence (CartesianMonoidalCategory.lift
      (((cellsMap 1 (C.map g)).app s).app t) (((cellsMap 1 (C.map g₂)).app s).app t)))
    (r₁ : (⟨b, (labelHom hC g hx hy).obj F⟩ : BicatCoslice a) ⟶ ⟨c, (labelHom hC g hx hz).obj G⟩)
    (r₂ : (⟨b₂, (labelHom hC g₂ hx₂ hy₂).obj F⟩ : BicatCoslice a₂) ⟶
      ⟨c₂, (labelHom hC g₂ hx₂ hz₂).obj G⟩) :
    ∃ r : (⟨y, F⟩ : BicatCoslice x) ⟶ ⟨z, G⟩,
      labelImage g hx hy hz r = r₁ ∧ labelImage g₂ hx₂ hy₂ hz₂ r = r₂ := by
  subst hx hy hz hx₂ hy₂ hz₂
  obtain ⟨r, hr⟩ := (bijective_map_pair (labelMap hC g) (labelMap hC g₂)
    (isEquivalence_mapFunctor_pairing hC g g₂ hg) rfl rfl (X := (⟨y, F⟩ : BicatCoslice x))
    (Y := ⟨z, G⟩)).2 (r₁, r₂)
  exact ⟨r, congrArg Prod.fst hr, congrArg Prod.snd hr⟩

end FusionFieldTheory.BicatCoslice

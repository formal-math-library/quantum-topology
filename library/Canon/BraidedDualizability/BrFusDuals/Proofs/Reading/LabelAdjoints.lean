/-
Adjoints in the target of a comparison from adjoints of labels.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.LabelBicat
import Canon.CobordismGeneral.Algebras.Proofs.Reflect.Bicategorical

/-!
# Adjoints from labels

If the labels of a comparison meet every class of arrows and every 1-morphism between two
labels in their bicategory has both adjoints, then so has every 1-morphism of the target between
their objects, provided that the comparison meets every class of those.

* `BraidedDualizability.Reading.Labels.exists_adjunctions`
-/

noncomputable section

universe v w w' u' a b

open CategoryTheory Bicategory HigherCat HigherCat.NUpleSimplicialSpace

namespace BraidedDualizability.Reading

variable {n : ℕ} {V : NUpleSimplicialSpace.{v} (n + 2)} {hV : IsCompleteNFoldSegal V}
  {B : Type u'} [Bicategory.{w, w'} B] {I : Type a} (L : Labels.{v, a, b} hV I)
  (C : Comparison hV B)

/-- A 1-morphism of the target between labelled objects is isomorphic to the image of a label. -/
theorem Labels.exists_iso_map (hC : ∀ x y, (C.hom x y).EssSurj)
    (hL : ∀ (i j : I) (p : hoCat (V.homSpace (L.obj i) (L.obj j))),
      ∃ f, Nonempty (hoCat.mk (L.arr (i := i) (j := j) f) ≅ p))
    {i j : I} (F : C.obj (L.obj i) ⟶ C.obj (L.obj j)) :
    ∃ f : (⟨i⟩ : L.Bicat C) ⟶ ⟨j⟩, Nonempty (((L.transportData C).map _ _).obj f ≅ F) := by
  have := hC (L.obj i) (L.obj j)
  obtain ⟨f, ⟨e⟩⟩ := hL i j ((C.hom _ _).objPreimage F)
  exact ⟨f, ⟨(C.hom _ _).mapIso e ≪≫ (C.hom _ _).objObjPreimageIso F⟩⟩

/-- **Adjoints from labels.** -/
theorem Labels.exists_adjunctions (hC : ∀ x y, (C.hom x y).EssSurj)
    (hL : ∀ (i j : I) (p : hoCat (V.homSpace (L.obj i) (L.obj j))),
      ∃ f, Nonempty (hoCat.mk (L.arr (i := i) (j := j) f) ≅ p))
    {i j : I}
    (h : ∀ f : (⟨i⟩ : L.Bicat C) ⟶ ⟨j⟩,
      (∃ g : (⟨j⟩ : L.Bicat C) ⟶ ⟨i⟩, Nonempty (Bicategory.Adjunction f g)) ∧
        ∃ g : (⟨j⟩ : L.Bicat C) ⟶ ⟨i⟩, Nonempty (Bicategory.Adjunction g f))
    (F : C.obj (L.obj i) ⟶ C.obj (L.obj j)) :
    (∃ G : C.obj (L.obj j) ⟶ C.obj (L.obj i), Nonempty (Bicategory.Adjunction F G)) ∧
      ∃ G : C.obj (L.obj j) ⟶ C.obj (L.obj i), Nonempty (Bicategory.Adjunction G F) := by
  obtain ⟨f, ⟨e⟩⟩ := L.exists_iso_map C hC hL F
  obtain ⟨⟨g, ⟨adj⟩⟩, g', ⟨adj'⟩⟩ := h f
  exact ⟨⟨_, ⟨((L.transportData C).mapAdjunction adj).ofIsoLeft e⟩⟩,
    _, ⟨((L.transportData C).mapAdjunction adj').ofIsoRight e⟩⟩

end BraidedDualizability.Reading

end

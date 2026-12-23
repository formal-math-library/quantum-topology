import Canon.FusionFieldTheory.Framed.Proofs.Converse.ArrowClasses
import Canon.Lemmas.FurtherProofs.TVRT.Labels.Functor
import Canon.Lemmas.FurtherProofs.TVRT.Labels.Line
import Canon.Lemmas.FurtherProofs.TVRT.Labels.LinearReading
import Canon.Lemmas.FurtherProofs.TVRT.Labels.Proofs.RegularArrows
import Canon.PrTensor.Presentation.Proofs.Invertible.Spaces
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Labels of arrows of `Cat_ℂ` out of the unit

In `Cat_ℂ` an arrow out of the unit is labelled by a category with an object. When the arrows
between the two ends are read in a semisimple category, by an equivalence not assumed linear, the
label is that category with the object that reads the arrow, as soon as all these arrows are
regular.

* `FurtherProofs.TVRT.exists_label_of_isRegularArrow`
-/

open CategoryTheory CategoryTheory.Limits Simplicial Opposite HigherCat
  HigherCat.NUpleSimplicialSpace HigherFusion TensorCat

open BraidedDualizability.Invertible (isEquivalentObj_unit_iff)
open TensorCat.TCPresentation (homSpaceArrow)

noncomputable section

namespace FurtherProofs.TVRT

variable {K : SegalGamma ⥤ NUpleSimplicialSpace.{1} 2} (P : CatCPresentation K)

/-- The space of all arrows of a complete fold Segal space is complete. -/
theorem isCompleteNFoldSegal_arrows {n : ℕ} {X : NUpleSimplicialSpace.{1} (n + 1)}
    (h : IsCompleteNFoldSegal X) (a : SimplexCategory) :
    IsCompleteNFoldSegal (X.curry.obj (op a)) :=
  ⟨h.1.curry_obj a, fun _ => h.2.1 _, fun i => (h.2.2 i.succ).curry_obj a⟩

/-- The class of the 1-morphism of a composite functor is the composite of the classes. -/
theorem homMk_one_comp {A A' A'' : CatCObj} (f : A ⟶ A') (g : A' ⟶ A'') :
    hoCat.homMk (P.one (f ≫ g)) = hoCat.homMk (P.one f) ≫ hoCat.homMk (P.one g) := by
  obtain ⟨t, a, b, c, -⟩ := P.isCatC.composition A A' A''
  have hK := P.monoidal.2 (1 : ℕ)
  rw [← homMk_eq_of_nonempty_iso hK ⟨a (f, g)⟩, ← homMk_eq_of_nonempty_iso hK ⟨b (f, g)⟩,
    ← homMk_eq_of_nonempty_iso hK ⟨c (f, g)⟩]
  exact (hoCat.homMk_comp _).symm

/-- The functor of a regular label is a retract of its composite with a functor back and itself. -/
theorem exists_retract_of_isRegularArrow {A B : CatCObj} {F : A ⟶ B}
    (h : IsRegularArrow (P.one F)) : ∃ G : B ⟶ A, Nonempty (Retract F (F ≫ G ≫ F)) := by
  have hK := P.monoidal.2 (1 : ℕ)
  obtain ⟨g, t, ht, ⟨r⟩⟩ := h
  obtain ⟨G, hG⟩ := P.isCatC.one_essSurj g
  have := isEquivalence_labelFunctor P A B
  have e : hoCat.homMk (P.one (F ≫ G ≫ F)) = hoCat.homMk t := by
    rw [ht, homMk_one_comp, homMk_one_comp, hoCat.homMk_eq_of_isEquivalentObj hG]
  obtain ⟨i⟩ := hoCat.nonempty_iso_of_isEquivalentObj ((FusionFieldTheory.homMk_eq_iff hK).1 e)
  exact ⟨G, ⟨retractOfMap (labelFunctor P A B) (Iso.refl _) i r⟩⟩

/-- Objects with matching images correspond along two spans of equivalences. -/
theorem nonempty_spans_iso {V A W X B : Type*} [Category* V] [Category* A] [Category* W]
    [Category* X] [Category* B] (R : V ⥤ A) [R.IsEquivalence] (L : V ⥤ W) (T : X ⥤ W)
    [T.IsEquivalence] (H : X ⥤ B) {p : V} {f : X} (i : Nonempty (L.obj p ≅ T.obj f)) :
    Nonempty ((R.inv ⋙ L ⋙ T.inv ⋙ H).obj (R.obj p) ≅ H.obj f) :=
  ⟨H.mapIso (T.inv.mapIso (L.mapIso (R.asEquivalence.unitIso.app p).symm ≪≫ i.some) ≪≫
    (T.asEquivalence.unitIso.app f).symm)⟩

/-- **Labels of arrows out of the unit.** In `Cat_ℂ` let all arrows from a unit `x` to `y` be
regular, and let an equivalence `H`, not assumed linear, read them in a semisimple category `B`.
Then `y` is labelled by a category linearly equivalent to `B`, and an arrow `f` from `x` to `y` by a
functor from vector spaces to it whose value at the line goes to `H f`. -/
theorem exists_label_of_isRegularArrow {x y : (K.obj (1 : ℕ)).Obj} (hx : IsUnitObj K x)
    (f : ((K.obj (1 : ℕ)).homSpace x y).Obj)
    (hr : ∀ g : ((K.obj (1 : ℕ)).homSpace x y).Obj, IsRegularArrow g)
    {B : Type 1} [Category.{0} B] [Preadditive B] [Linear ℂ B] [IsLocallyFinite ℂ B]
    [IsSemisimple B] (H : hoCat ((K.obj (1 : ℕ)).homSpace x y) ⥤ B) [H.IsEquivalence] :
    ∃ (A : CatCObj) (pt : catCVect ⟶ A) (e : A ⥤ B),
      e.IsEquivalence ∧ e.Additive ∧ e.Linear ℂ ∧
      Nonempty (e.obj (pt.functor.obj (FGModuleCat.of ℂ ℂ)) ≅ H.obj (hoCat.mk f)) ∧
      IsEquivalentObj ((K.obj (1 : ℕ)).curry _⦋1⦌)
        (objMap (homSpaceArrow _ (P.obj catCVect) (P.obj A)) (P.one pt))
        (objMap (homSpaceArrow _ x y) f) ∧
      IsEquivalentObj (K.obj (1 : ℕ)) (P.obj A) y := by
  have hK := P.monoidal.2 (1 : ℕ)
  obtain ⟨A, hA⟩ := P.isCatC.obj_essSurj y
  have hx' : IsEquivalentObj (K.obj (1 : ℕ)) x (P.obj catCVect) := by
    obtain ⟨-, e₀, he₀⟩ := P.isCatC.product.2.1
    exact ((isEquivalentObj_unit_iff P.monoidal.1 hK hx e₀ _).1 he₀.symm).symm
  obtain ⟨T, hT, h⟩ := exists_endsTransfer hK hx' hA.symm
  have : HasFiniteBiproducts A := .of_hasFiniteCoproducts
  have : HasFiniteBiproducts B := by
    obtain ⟨a, rfl⟩ := IsLocallyFinite.abelian (k := ℂ) (C := B)
    exact Abelian.hasFiniteBiproducts
  have := isEquivalence_evalLine A
  have := isEquivalence_labelFunctor P catCVect A
  let L := labelFunctor P catCVect A
  let R := evalLine A
  have hreg : ∀ F : catCVect ⟶ A, IsRegularArrow (P.one F) := fun F =>
    (h (T.objPreimage (hoCat.mk (P.one F))).as (P.one F) ⟨T.objObjPreimageIso _⟩).2 (hr _)
  obtain ⟨e, he, hadd, hlin, hobj⟩ := exists_linearReading (k := ℂ) (R.inv ⋙ L ⋙ T.inv ⋙ H)
    fun a => by
      let F := R.inv.obj a
      let i : F.functor.obj (FGModuleCat.of ℂ ℂ) ≅ a := R.asEquivalence.counitIso.app a
      obtain ⟨G, ⟨r⟩⟩ := exists_retract_of_isRegularArrow P (hreg F)
      exact ⟨G.functor, F.functor, G.additive, G.linear, F.additive,
        ⟨retractOfMap (𝟭 _) i.symm ((G.functor ⋙ F.functor).mapIso i.symm) (r.map R)⟩⟩
  obtain ⟨pt, i⟩ := ‹L.IsEquivalence›.essSurj.mem_essImage (T.obj (hoCat.mk f))
  refine ⟨A, pt, e, he, hadd, hlin, ?_, ?_, hA⟩
  · obtain ⟨j⟩ := hobj (R.obj pt)
    obtain ⟨k⟩ := nonempty_spans_iso R L T H i
    exact ⟨j ≪≫ k⟩
  · exact (isEquivalentObj_iff_of_isCompleteNFoldSegal (isCompleteNFoldSegal_arrows hK ⦋1⦌) _ _).2
      (h f (P.one pt) (i.map Iso.symm)).1

end FurtherProofs.TVRT

/-
Cells moved by invertible 1-morphisms and constant families of labels.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.ConstantSelection
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SelectionRestriction
import Canon.FusionFieldTheory.Proofs.Powers.HomSpace

/-!
# Moved cells and constant families of labels

Moving cells by invertible 1-morphisms keeps two different arrows between their images under a
map of targets, and every cell between moved 1-morphisms is a moved one. Constant families of
images of labels in the fibrant model are images of constant families in a power, their edges
and cells those of the constant families of the labels and of their classes.

## Main results

* `FusionFieldTheory.Extension.hasTwoCells_map₂_moved_targetHom`: moving by invertible
  1-morphisms.
* `FusionFieldTheory.Extension.exists_constantPoint`: constant families of labelled objects.
* `FusionFieldTheory.Extension.cellArrowOf_map₂_constantModel`: constant families of classes.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
  CobordismLow.DimensionTwo.DualPart
open CobordismLow.DimensionOne (constPower)
open CobordismLow.Local (model)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

section Moved

universe w

variable {C₀ C AR : SegalGamma ⥤ NUpleSimplicialSpace.{w} 2}
  {h₀ : IsSymmetricMonoidalComplete C₀} {hC : IsSymmetricMonoidalComplete C}
  {hA : IsSymmetricMonoidalComplete AR} {i : C ⟶ AR} {s t : AR ⟶ C} (hs : i ≫ s = 𝟙 C)
  (ht : i ≫ t = 𝟙 C) (T : C₀ ⟶ C) {a b a₀ b₀ : LabelBicat h₀ oneLabel}

/-- **Moved cells.** Moving two parallel cells by invertible 1-morphisms on both sides and by
isomorphisms keeps two different arrows between their images under a map of targets. -/
theorem hasTwoCells_map₂_moved_iff {ja : a₀ ⟶ a} (hja : IsInvertible ja) {jb : b ⟶ b₀}
    (hjb : IsInvertible jb) {f g : a ⟶ b} {f' g' : a₀ ⟶ b₀} (i₁ : ja ≫ f ≫ jb ≅ f')
    (i₂ : ja ≫ g ≫ jb ≅ g') (p q : f ⟶ g) :
    HasTwoCells hA hs ht ((targetMap h₀ hC T oneLabel).map₂ (i₁.inv ≫ ja ◁ (p ▷ jb) ≫ i₂.hom))
        ((targetMap h₀ hC T oneLabel).map₂ (i₁.inv ≫ ja ◁ (q ▷ jb) ≫ i₂.hom)) ↔
      HasTwoCells hA hs ht ((targetMap h₀ hC T oneLabel).map₂ p)
        ((targetMap h₀ hC T oneLabel).map₂ q) := by
  let F := targetMap h₀ hC T oneLabel
  have hj' : IsInvertible (F.map ja) := Dualizable.isInvertible_map F hja
  have hk' : IsInvertible (F.map jb) := Dualizable.isInvertible_map F hjb
  have e : ∀ r : f ⟶ g, F.map₂ (i₁.inv ≫ ja ◁ (r ▷ jb) ≫ i₂.hom) =
      ((F.mapComp ja (f ≫ jb) ≪≫ Bicategory.whiskerLeftIso (F.map ja) (F.mapComp f jb)).symm ≪≫
          F.map₂Iso i₁).inv ≫ F.map ja ◁ (F.map₂ r ▷ F.map jb) ≫
        ((F.mapComp ja (g ≫ jb) ≪≫ Bicategory.whiskerLeftIso (F.map ja) (F.mapComp g jb)).symm ≪≫
          F.map₂Iso i₂).hom := fun r ↦ by
    simp [F.map₂_whisker_left, F.map₂_whisker_right]
  refine Iff.trans (Iff.of_eq (by rw [e, e])) ((hasTwoCells_conj_iff hs ht _ _ _ _).trans
    ((hasTwoCells_whiskerLeft_iff hs ht hj' _ _).trans
      (hasTwoCells_whiskerRight_iff hs ht hk' _ _)))

/-- Two different arrows between images of endomorphisms moved by invertible 1-morphisms are
those between the images of the endomorphisms, at named images of the ends. -/
theorem hasTwoCells_map₂_moved_targetHom {ja : a₀ ⟶ a} (hja : IsInvertible ja) {jb : b ⟶ b₀}
    (hjb : IsInvertible jb) {f : a ⟶ b} {f' : a₀ ⟶ b₀} {i₁ : ja ≫ f ≫ jb ≅ f'} {p q : f ⟶ f}
    {p' q' : f' ⟶ f'} (hp : p' = i₁.inv ≫ ja ◁ (p ▷ jb) ≫ i₁.hom)
    (hq : q' = i₁.inv ≫ ja ◁ (q ▷ jb) ≫ i₁.hom) {a' b' : LabelBicat hC oneLabel}
    (ha : (targetMap h₀ hC T oneLabel).obj a = a') (hb : (targetMap h₀ hC T oneLabel).obj b = b') :
    HasTwoCells hA hs ht ((targetMap h₀ hC T oneLabel).map₂ p')
        ((targetMap h₀ hC T oneLabel).map₂ q') ↔
      HasTwoCells hA hs ht ((targetHom T ha hb).map p) ((targetHom T ha hb).map q) := by
  subst hp hq ha hb
  refine (hasTwoCells_map₂_moved_iff hs ht T hja hjb i₁ i₁ p q).trans ?_
  have hT : (targetMap h₀ hC T oneLabel).mapFunctor a b =
      targetHom (hC := h₀) (hC' := hC) T (x := a) (y := b) rfl rfl := by
    rw [targetHom_eq_homImage]
    rfl
  show HasTwoCells hA hs ht (((targetMap h₀ hC T oneLabel).mapFunctor a b).map p)
    (((targetMap h₀ hC T oneLabel).mapFunctor a b).map q) ↔ _
  rw [hT]

end Moved

section Bicategory

universe w₁ w₂ v₁ v₂ u₁ u₂ v₃ u₃

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]

/-- A pseudofunctor carries cells moved by 1-morphisms to cells moved by their images. -/
theorem exists_iso_map₂_moved {B' : Type u₂} [Bicategory.{w₂, v₂} B'] (F : Pseudofunctor B B')
    {a b c d : B} {l : c ⟶ a} {r : b ⟶ d} {f : a ⟶ b} {f' : c ⟶ d} (j : (l ≫ f) ≫ r ≅ f') :
    ∃ i : F.map l ≫ F.map f ≫ F.map r ≅ F.map f', ∀ p : f ⟶ f,
      F.map₂ (j.inv ≫ (l ◁ p) ▷ r ≫ j.hom) = i.inv ≫ F.map l ◁ (F.map₂ p ▷ F.map r) ≫ i.hom :=
  ⟨((F.mapComp (l ≫ f) r ≪≫ Bicategory.whiskerRightIso (F.mapComp l f) _) ≪≫ α_ _ _ _).symm ≪≫
    F.map₂Iso j, fun p => by
      rw [PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_comp, F.map₂_whisker_right,
        F.map₂_whisker_left]
      simp⟩

/-- Between invertible 1-morphisms every cell is one moved by them. -/
theorem exists_eq_moved {a b c d : B} {l : c ⟶ a} {r : b ⟶ d} (hl : IsInvertible l)
    (hr : IsInvertible r) {f g : a ⟶ b} {F G : c ⟶ d} (i : l ≫ f ≫ r ≅ F) (k : l ≫ g ≫ r ≅ G)
    (u : F ⟶ G) : ∃ u₀ : f ⟶ g, u = i.inv ≫ l ◁ (u₀ ▷ r) ≫ k.hom := by
  obtain ⟨l', ⟨i₁⟩, ⟨i₂⟩⟩ := hl
  obtain ⟨r', ⟨k₁⟩, ⟨k₂⟩⟩ := hr
  have : (Bicategory.precomp d l).Full :=
    ((Bicategory.precompEquivalenceOfIso i₁ i₂ d).isEquivalence_functor).full
  have : (Bicategory.postcomp a r).Full :=
    ((Bicategory.postcompEquivalenceOfIso k₁ k₂ a).isEquivalence_functor).full
  obtain ⟨v, hv⟩ := (Bicategory.precomp d l).map_surjective (i.hom ≫ u ≫ k.inv)
  obtain ⟨u₀, rfl⟩ := (Bicategory.postcomp a r).map_surjective v
  exact ⟨u₀, by simp [show l ◁ (u₀ ▷ r) = i.hom ≫ u ≫ k.inv from hv]⟩

end Bicategory

section Cells

universe w

variable {C C' : SegalGamma ⥤ NUpleSimplicialSpace.{w} 2} {hC : IsSymmetricMonoidalComplete C}
  {hC' : IsSymmetricMonoidalComplete C'}

/-- The arrow of an image under a map of targets is the image of the arrow. -/
theorem cellArrowOf_map₂ (T : C ⟶ C') {a b : LabelBicat hC oneLabel} {f g : a ⟶ b} (p : f ⟶ g) :
    cellArrowOf hC' ((targetMap hC hC' T oneLabel).map₂ p) =
      (cellArrowOf hC p).map ((targetCellsMap T).app (op ⦋1⦌)) := by
  have hT : (targetMap hC hC' T oneLabel).mapFunctor a b =
      targetHom (hC := hC) (hC' := hC') T (x := a) (y := b) rfl rfl := by
    rw [targetHom_eq_homImage]
    rfl
  show cellArrowOf hC' (((targetMap hC hC' T oneLabel).mapFunctor a b).map p) = _
  rw [hT]
  exact cellArrowOf_targetHom T rfl rfl p

end Cells

section Constant

variable {S : SSet.{0}} {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  {hC : IsSymmetricMonoidalComplete (D ⋙ truncation 2 1)}
  {hS : IsSymmetricMonoidalComplete ((powerTarget S).obj D ⋙ truncation 2 1)}
  {hM : IsSymmetricMonoidalComplete (Functor.curry.obj (model (D ⋙ truncation 2 1)))}
  {hMS : IsSymmetricMonoidalComplete (Functor.curry.obj (model (D ⋙ truncation 2 1) ⋙ ihom S))}
  {x y : (D.obj oneLabel).Obj} {a₁ b₁ : LabelBicat hC oneLabel} {a₀ b₀ : LabelBicat hM oneLabel}
  {v : ((D.obj oneLabel).homSpace x y).Obj}

include hC hS in
/-- Constant families of images of labels in the model are images of constant families. -/
theorem exists_constantPoint (ha₁ : a₁.mark = labelMark x)
    (ha₀ : (targetMap hC hM (modelUnit (D ⋙ truncation 2 1)) oneLabel).obj a₁ = a₀) :
    ∃ c : LabelBicat hS oneLabel, c.mark = labelMark (D := (powerTarget S).obj D) (constObj S x) ∧
      (targetMap hS hMS (truncationPowerUnit S D) oneLabel).obj c =
        (targetMap hM hMS (constantModel S (D ⋙ truncation 2 1)) oneLabel).obj a₀ := by
  refine ⟨(targetMap hC hS (Functor.whiskerRight (constantFamilies S D) (truncation 2 1))
    oneLabel).obj a₁, ?_, ?_⟩
  · exact (congrArg (mapPoint _) ha₁).trans (mapPoint_labelMark_map (constantFamilies S D) rfl)
  · subst ha₀
    exact (targetMap_obj_trans _ rfl a₁).trans
      (targetMap_obj_trans (modelUnit (D ⋙ truncation 2 1)) (modelUnit_comp_constantModel S)
        a₁).symm

/-- The constant family of a 1-morphism over a label is over the constant family of the label. -/
theorem edge_map_constantModel {f₀ : a₀ ⟶ b₀}
    (hf₀ : f₀.edge = mapPoint (targetCellsMap (modelUnit (D ⋙ truncation 2 1))) (labelEdge D v)) :
    ((targetMap hM hMS (constantModel S (D ⋙ truncation 2 1)) oneLabel).map f₀).edge =
      mapPoint (targetCellsMap (truncationPowerUnit S D)) (labelEdge ((powerTarget S).obj D)
        (objMap (homSpaceMap (constPower (D.obj oneLabel) S) x y) v)) := by
  refine (congrArg (mapPoint _) hf₀).trans ((Bridge.mapPoint_comp _ _ _).symm.trans ?_)
  refine (congrArg (fun χ => mapPoint χ (labelEdge D v))
    (targetCellsMap_square (modelUnit_comp_constantModel S (D := D)))).trans ?_
  exact (Bridge.mapPoint_comp _ _ _).trans (congrArg (mapPoint _)
    (mapPoint_labelEdge_map (constantFamilies S D) rfl rfl
      (congrArg (fun φ => objMap φ v) (homSpaceMapOfEq_rfl _ _ _))))

/-- The constant family of a cell over a class is over a constant family of the class. -/
theorem cellArrowOf_map₂_constantModel {f₀ : a₀ ⟶ b₀} {p : f₀ ⟶ f₀}
    (κ : (((D.obj oneLabel).homSpace x y).homSpace v v).Obj)
    (hp : cellArrowOf hM p = (labelArrow D (appendObj ⦋0⦌ _ κ)).map
      ((targetCellsMap (modelUnit (D ⋙ truncation 2 1))).app (op ⦋1⦌))) :
    cellArrowOf hMS ((targetMap hM hMS (constantModel S (D ⋙ truncation 2 1)) oneLabel).map₂ p) =
      (labelArrow ((powerTarget S).obj D) (appendObj ⦋0⦌ _ (objMap (homSpaceMap
        (homSpaceMap (constPower (D.obj oneLabel) S) x y) v v) κ))).map
          ((targetCellsMap (truncationPowerUnit S D)).app (op ⦋1⦌)) := by
  refine (cellArrowOf_map₂ _ p).trans ((congrArg (fun t => HoArrow.map _ t) hp).trans ?_)
  refine (HoArrow.map_map _ _ _).trans ?_
  refine (congrArg (fun χ => HoArrow.map χ (labelArrow D (appendObj ⦋0⦌ _ κ)))
    (NatTrans.congr_app (targetCellsMap_square (modelUnit_comp_constantModel S (D := D)))
      (op ⦋1⦌))).trans ?_
  refine (HoArrow.map_map _ _ _).symm.trans (congrArg (fun t => HoArrow.map _ t) ?_)
  refine (labelArrow_appendObj_map (constantFamilies S D) rfl rfl rfl rfl κ).trans ?_
  rw [homSpaceMapOfEq_rfl, homSpaceMapOfEq_rfl]
  rfl

end Constant

end FusionFieldTheory.Extension

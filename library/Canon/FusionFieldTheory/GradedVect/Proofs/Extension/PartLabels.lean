/-
1-morphisms of the model of a part as labels between chosen objects of a presentation.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.ConstantSelection
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.LabelImages
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SidePins
import Canon.FusionFieldTheory.GradedVect.Proofs.Main.PartModel
import Canon.FusionFieldTheory.Proofs.Boundary.PairLift
import Canon.FusionFieldTheory.Proofs.Dualizable.ReadingConj
import Canon.FusionFieldTheory.Proofs.Extension.ModelInclusion
import Canon.FusionFieldTheory.Proofs.Extension.PartTwoHom
import Canon.FusionFieldTheory.Proofs.Extension.ReadingLabels
import Canon.Lemmas.HigherCat.EdgeClass

/-!
# The labels of a part between the objects of a presentation

Let `ι : D ⟶ A` be a part of a presented 3-category. An object of the model of its truncation
whose image is equivalent to that of a finite tensor category `C` is equivalent to the label of
an object `x` with image `C`, by a 1-morphism over any given equivalence of the images, as an
invertible 1-morphism between objects of the part is in it. So between two such objects the
1-morphisms of the model are the arrows between `x` and `y`, naturally over those of the
presented space.

## Main results

* `FusionFieldTheory.Extension.exists_partLabels`: **the labels of a part.**
* `FusionFieldTheory.Extension.comp_conjugateEndsIso_conj_iff`: the same ends for a conjugated
  reading.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open TensorCat hiding IsInvertible
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.DualLink (IsComponentInclusion)
open CobordismLow.Local (model)
open FusionFieldTheory.Dualizable
open CobordismGeneral.Algebras (markObj markIndex_hom_ext markIndexHom)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

section Reflect

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {B' : Type u₂} [Bicategory.{w₂, v₂} B']
  (F : B ⥤ᵖ B')

/-- Invertible 1-morphisms are reflected by a pseudofunctor which is fully faithful on the
1-morphisms at both ends and has the inverse in its image. -/
theorem isInvertible_of_map_of_iso {a b : B} [(F.mapFunctor a a).Full]
    [(F.mapFunctor a a).Faithful] [(F.mapFunctor b b).Full] [(F.mapFunctor b b).Faithful]
    {f : a ⟶ b} {g : b ⟶ a} (i : 𝟙 (F.obj a) ≅ F.map f ≫ F.map g)
    (j : F.map g ≫ F.map f ≅ 𝟙 (F.obj b)) : IsInvertible f :=
  ⟨g, ⟨(F.mapFunctor a a).preimageIso (F.mapId a ≪≫ i ≪≫ (F.mapComp f g).symm)⟩,
    ⟨(F.mapFunctor b b).preimageIso (F.mapComp g f ≪≫ j ≪≫ (F.mapId b).symm)⟩⟩

/-- Invertible 1-morphisms are reflected by a pseudofunctor which is an equivalence on
1-morphisms. -/
theorem isInvertible_of_map [∀ a b, (F.mapFunctor a b).IsEquivalence] {a b : B} {f : a ⟶ b}
    (h : IsInvertible (F.map f)) : IsInvertible f := by
  obtain ⟨g, ⟨i⟩, ⟨j⟩⟩ := h
  let e : F.map ((F.mapFunctor b a).objPreimage g) ≅ g := (F.mapFunctor b a).objObjPreimageIso g
  exact isInvertible_of_map_of_iso F (i ≪≫ Bicategory.whiskerLeftIso _ e.symm)
    (Bicategory.whiskerRightIso e _ ≪≫ j)

/-- Composites over given invertible 1-morphisms, after a functor equal to that on 1-morphisms
up to named images of ends. -/
theorem nonempty_map_comp_iso {a b : B} {p : B'} {h : F.obj b = p} {H : (b ⟶ b) ⥤ (p ⟶ p)}
    (hH : HEq H (F.mapFunctor b b)) {Q : a ⟶ b} {q : b ⟶ b} {A' : p ⟶ F.obj a}
    (i : 𝟙 (F.obj a) ≅ (F.map Q ≫ eqToHom h) ≫ A') {E₀ : F.obj a ⟶ p}
    (iq : H.obj q ≅ A' ≫ E₀) : Nonempty (F.map (Q ≫ q) ≫ eqToHom h ≅ E₀) := by
  subst h
  obtain rfl := eq_of_heq hH
  exact ⟨ρ_ _ ≪≫ F.mapComp Q q ≪≫ Bicategory.whiskerLeftIso (F.map Q) iq ≪≫
    (α_ _ _ _).symm ≪≫ Bicategory.whiskerRightIso ((Bicategory.whiskerRightIso
      (ρ_ (F.map Q)).symm A') ≪≫ i.symm) E₀ ≪≫ λ_ E₀⟩

end Reflect

section Classes

universe u

variable {n : ℕ}

/-- Objects with an isomorphism between their classes are in one component, by completeness. -/
theorem π₀_mk_eq_of_iso {X : NUpleSimplicialSpace.{u} (n + 1)} (hX : IsCompleteNFoldSegal X)
    {x y : X.Obj} (f : hoCat.mk x ⟶ hoCat.mk y) [IsIso f] : SSet.π₀.mk x = SSet.π₀.mk y := by
  have h : arrowClass hX f = arrowClass hX (𝟙 (hoCat.mk y)) := by
    rw [← arrowClass_comp_left hX f (𝟙 _), Category.comp_id]
  have h₁ : SSet.π₀.mk (X.objZero x) = SSet.π₀.mk (X.objZero y) :=
    (arrowClass_end hX f 0).symm.trans ((congrArg _ h).trans (arrowClass_end hX _ 0))
  let c : zeroIndex (n + 1) ⟶ (consFunctor n).obj (⦋0⦌, zeroIndex n) := fun i =>
    eqToHom (by cases i using Fin.cases <;> rfl)
  have hback : ∀ z : X.Obj, (X.map c.op).app (op ⦋0⦌) (X.objZero z) = z := fun z => by
    rw [objZero, ← NatTrans.comp_app_apply, ← X.map_comp, ← op_comp,
      hom_zeroIndex_ext (c ≫ toZero _) (𝟙 _), op_id, X.map_id]
    rfl
  have h₂ := π₀_mk_app_eq (X.map c.op) h₁
  rwa [hback, hback] at h₂

/-- An invertible 1-morphism of an arrow has an isomorphism for its class. -/
theorem isIso_homMk_of_isInvertible {X : NUpleSimplicialSpace.{0} (n + 2)}
    (hX : IsCompleteNFoldSegal X) {x y : X.Obj} {f : (X.homSpace x y).Obj}
    (h : IsInvertible (arr hX f)) : IsIso (hoCat.homMk f) := by
  obtain ⟨g, ⟨i⟩, ⟨j⟩⟩ := h
  obtain ⟨b, rfl⟩ := exists_arrFunctor_obj_eq hX y x g
  have key : ∀ {p q : X.Obj} (u : (X.homSpace p q).Obj) (v : (X.homSpace q p).Obj),
      Nonempty (arr hX u ≫ arr hX v ≅ 𝟙 (pt hX p)) → hoCat.homMk u ≫ hoCat.homMk v = 𝟙 _ := by
    rintro p q u v ⟨k⟩
    obtain ⟨c, hc, ⟨l⟩⟩ := exists_comp_arr_iso hX u v
    let m : arr hX c ≅ arr hX (X.idHom p) := l.symm ≪≫ k ≪≫ (arrIdIso hX p).symm
    refine hc.symm.trans (Eq.trans ?_ (hoCat.homMk_idHom p))
    have := (arrFunctor hX p p).preimageIso m
    exact hoCat.homMk_eq_of_isEquivalentObj
      ((isEquivalentObj_iff_of_isCompleteNFoldSegal (isCompleteNFoldSegal_homSpace hX p p) _ _).2
        (π₀_mk_eq_of_iso (isCompleteNFoldSegal_homSpace hX p p) this.hom))
  exact ⟨hoCat.homMk b, key f b ⟨i.symm⟩, key b f ⟨j⟩⟩

end Classes

section Marks

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {hC : IsSymmetricMonoidalComplete C}
  {m : SegalGamma}

/-- **The ends of an invertible 1-morphism are in one component**, by completeness. -/
theorem π₀_mk_mark_eq_of_isInvertible {a b : LabelBicat hC m} {f : a ⟶ b} (hf : IsInvertible f) :
    SSet.π₀.mk a.mark = SSet.π₀.mk b.mark := by
  obtain ⟨x, rfl⟩ : ∃ x, pt (n := 0) (hC.2 m) x = a :=
    Boundary.pt_surjective (n := 0) (hC.2 m) a
  obtain ⟨y, rfl⟩ : ∃ y, pt (n := 0) (hC.2 m) y = b :=
    Boundary.pt_surjective (n := 0) (hC.2 m) b
  obtain ⟨w, rfl⟩ := Dualizable.exists_arrFunctor_obj_eq (n := 0) (hC.2 m) x y f
  have := isIso_homMk_of_isInvertible (n := 0) (hC.2 m) hf
  exact π₀_mk_app_eq ((C.obj m).map (toZero ((cellIndexFunctor 1 2).obj (⦋0⦌, ⦋0⦌))).op)
    (π₀_mk_eq_of_iso (hC.2 m) (hoCat.homMk w))

end Marks

section Cells

variable {k : Type} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (P : TCPresentation k A) (hA₂ : IsSymmetricMonoidalComplete (A ⋙ truncation 2 1))
  (hN : IsSymmetricMonoidalComplete (Functor.curry.obj (model (A ⋙ truncation 2 1))))

/-- The 1-morphisms between two objects of the presented space, read in the model of the
truncation. -/
def modelArrows (x y : (A.obj oneLabel).Obj) :
    hoCat ((A.obj oneLabel).homSpace x y) ⥤
      ((targetMap hA₂ hN (toModel _) oneLabel).obj
          ((truncationMarkMap P hA₂).pseudofunctor.obj (pt P.complete x)) ⟶
        (targetMap hA₂ hN (toModel _) oneLabel).obj
          ((truncationMarkMap P hA₂).pseudofunctor.obj (pt P.complete y))) :=
  (arrFunctor P.complete x y ⋙ (truncationMarkMap P hA₂).pseudofunctor.mapFunctor _ _) ⋙
    (targetMap hA₂ hN (toModel _) oneLabel).mapFunctor _ _

/-- The pseudofunctor to the truncation is an equivalence on 1-morphisms. -/
theorem isEquivalence_mapFunctor_truncationMarkMap
    (a b : MarkedBicat (isMarked_cells P.complete)) :
    ((truncationMarkMap P hA₂).pseudofunctor.mapFunctor a b).IsEquivalence :=
  isEquivalence_homFunctor_of_isWeakEquivalence _ _ _ _
    (fun i j => isWeakEquivalence_of_isIso
      (((truncationCells (A.obj (1 : ℕ))).app i).app j).hom) _ _

instance (x y : (A.obj oneLabel).Obj) : (modelArrows P hA₂ hN x y).IsEquivalence := by
  have := isEquivalence_mapFunctor_truncationMarkMap P hA₂
  have := isEquivalence_mapFunctor_toModel (hC := hA₂) (hM := hN) (k := oneLabel)
  unfold modelArrows
  infer_instance

variable {hA₂ hN}

/-- An invertible 1-morphism of the model between objects of the presented space has an
isomorphism for its class. -/
theorem isIso_homMk_of_modelArrows {x y : (A.obj oneLabel).Obj}
    {w : ((A.obj oneLabel).homSpace x y).Obj}
    (h : IsInvertible ((modelArrows P hA₂ hN x y).obj (hoCat.mk w))) :
    IsIso (hoCat.homMk w) := by
  have := isEquivalence_mapFunctor_truncationMarkMap P hA₂
  have := isEquivalence_mapFunctor_toModel (hC := hA₂) (hM := hN) (k := oneLabel)
  let T := targetMap hA₂ hN (toModel _) oneLabel
  let S := (truncationMarkMap P hA₂).pseudofunctor
  have h₁ : IsInvertible (S.map (arr P.complete w)) := isInvertible_of_map T h
  exact isIso_homMk_of_isInvertible (n := 1) P.complete (isInvertible_of_map S h₁)

/-- The cell of a class of 2-morphisms in the truncation is the arrow of its label. -/
theorem cellArrowOf_truncationMarkMap_arr {x y : (A.obj oneLabel).Obj}
    {u v : ((A.obj oneLabel).homSpace x y).Obj}
    (p : (((A.obj oneLabel).homSpace x y).homSpace u v).Obj) :
    cellArrowOf hA₂ (((truncationMarkMap P hA₂).pseudofunctor.mapFunctor _ _).map
      ((arrFunctor P.complete x y).map (hoCat.homMk p : hoCat.mk u ⟶ hoCat.mk v))) =
        labelArrow A (appendObj ⦋0⦌ _ p) := by
  refine (IsPinned.arrow_mapCell (isMarked_cells P.complete).isPinned
    (isMarked_label hA₂ oneLabel).isPinned
    (Bridge.pinnedMap (truncationCells (A.obj (1 : ℕ))).hom) (hx := rfl) (hy := rfl)
    ((arrFunctor P.complete _ _).map (hoCat.homMk p : hoCat.mk u ⟶ hoCat.mk v))).trans ?_
  rw [labelArrow, cellArrow, zeroArrow_cellLift, HoArrow.map_map, HoArrow.map_map]
  refine Eq.trans (congrArg (HoArrow.map _) ((HoPoint.arrow_map _ _).trans
    (congrArg (HoArrow.map _) (arrow_zeroFunctor_map_homMk _ p)))) ?_
  refine (HoArrow.map_map _ _ _).trans ?_
  exact congrArg (fun t => HoArrow.map t _) (pairPins_truncationCells x y)

/-- The edge of an arrow in the truncation is the edge of its label. -/
theorem edge_truncationMarkMap_arr {x y : (A.obj oneLabel).Obj}
    (w : ((A.obj oneLabel).homSpace x y).Obj) :
    (((truncationMarkMap P hA₂).pseudofunctor.mapFunctor _ _).obj
      ((arrFunctor P.complete x y).obj (hoCat.mk w))).edge = labelEdge A w :=
  congrArg HoArrow.src (cellArrowOf_truncationMarkMap_arr P (hA₂ := hA₂)
    (((A.obj oneLabel).homSpace x y).idHom w))

end Cells

section Square

variable {C₁ C₂ C₃ C₄ : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
  {h₁ : IsSymmetricMonoidalComplete C₁} {h₂ : IsSymmetricMonoidalComplete C₂}
  {h₃ : IsSymmetricMonoidalComplete C₃} {h₄ : IsSymmetricMonoidalComplete C₄}
  {F : C₁ ⟶ C₂} {G : C₂ ⟶ C₄} {F' : C₁ ⟶ C₃} {G' : C₃ ⟶ C₄}

/-- A commuting square of maps of targets on the 1-morphisms between two objects, after functors
that commute with one of its sides. -/
theorem nonempty_square_functor_iso (e : F ≫ G = F' ≫ G') {x x₂ : LabelBicat h₁ oneLabel}
    {y y₂ : LabelBicat h₃ oneLabel} (hy : (targetMap h₁ h₃ F' oneLabel).obj x = y)
    (hy₂ : (targetMap h₁ h₃ F' oneLabel).obj x₂ = y₂)
    (hG : (targetMap h₂ h₄ G oneLabel).obj ((targetMap h₁ h₂ F oneLabel).obj x) =
      (targetMap h₃ h₄ G' oneLabel).obj y)
    (hG₂ : (targetMap h₂ h₄ G oneLabel).obj ((targetMap h₁ h₂ F oneLabel).obj x₂) =
      (targetMap h₃ h₄ G' oneLabel).obj y₂)
    {X₀ X : Type*} [Category X₀] [Category X] {κ : X₀ ⥤ X} {L₀ : X₀ ⥤ (x ⟶ x₂)}
    {L : X ⥤ (y ⟶ y₂)} (hV : L₀ ⋙ targetHom F' hy hy₂ = κ ⋙ L) :
    Nonempty ((L₀ ⋙ (targetMap h₁ h₂ F oneLabel).mapFunctor x x₂) ⋙ targetHom G hG hG₂ ≅
      κ ⋙ L ⋙ (targetMap h₃ h₄ G' oneLabel).mapFunctor y y₂) := by
  subst hy hy₂
  have hF : (targetMap h₁ h₂ F oneLabel).mapFunctor x x₂ =
      targetHom (hC := h₁) (hC' := h₂) F (x := x) (y := x₂) rfl rfl :=
    (targetHom_eq_homImage F rfl rfl).symm
  have hG' : ∀ a b : LabelBicat h₃ oneLabel, (targetMap h₃ h₄ G' oneLabel).mapFunctor a b =
      targetHom (hC := h₃) (hC' := h₄) G' (x := a) (y := b) rfl rfl :=
    fun a b => (targetHom_eq_homImage G' rfl rfl).symm
  rw [hF, hG']
  exact ⟨Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft L₀
    (targetHomTrans F rfl rfl rfl hG hG₂ ((targetMap_obj_trans F rfl x).symm.trans hG)
        ((targetMap_obj_trans F rfl x₂).symm.trans hG₂) ≪≫
      (targetHomTrans (H := F ≫ G) F' e.symm rfl rfl rfl rfl _ _).symm) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    eqToIso (congrArg (· ⋙ targetHom G' rfl rfl) hV) ≪≫ Functor.associator _ _ _⟩

end Square

section Part

variable {k : Type} [Field k] [PerfectField k] {A D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (P : TCPresentation k A) {hA₂ : IsSymmetricMonoidalComplete (A ⋙ truncation 2 1)}
  {F : Set (EdgeClasses A)} {ι : D ⟶ A}
  (hι : ∀ m K, IsComponentInclusion ((ι.app m).app K) ∧
    ∀ z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔ HasEdgesIn F m K z)
  {hM : IsSymmetricMonoidalComplete (Functor.curry.obj (model (D ⋙ truncation 2 1)))}
  {hN : IsSymmetricMonoidalComplete (Functor.curry.obj (model (A ⋙ truncation 2 1)))}

/-- An object of the presented space is its label in the truncation. -/
theorem mark_truncationMarkMap_pt (z : (A.obj oneLabel).Obj) :
    ((truncationMarkMap P hA₂).pseudofunctor.obj (pt P.complete z)).mark = labelMark z :=
  (Dualizable.labelMark_eq z).symm

/-- An object is determined by its label. -/
theorem eq_of_labelMark_eq {z z' : (A.obj oneLabel).Obj} (h : labelMark z = labelMark z') :
    z = z' := by
  let X := A.obj oneLabel
  rw [Dualizable.labelMark_eq, Dualizable.labelMark_eq] at h
  have hback : ∀ m : levelPoint (X.cells 1) 0,
      mapPoint (truncationCells X).inv (mapPoint (truncationCells X).hom m) = m := fun m =>
    congrArg (fun t => ((t.app (op ⦋0⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) m)
      (truncationCells X).hom_inv_id
  have h' : objMark X z = objMark X z' :=
    (hback _).symm.trans ((congrArg (mapPoint (truncationCells X).inv) h).trans (hback _))
  have hz : ∀ z : X.Obj, markObj X (objMark X z) = z := fun z => by
    refine (NatTrans.comp_app_apply _ _ _ _).symm.trans ?_
    rw [← X.map_comp, ← op_comp,
      hom_zeroIndex_ext (markIndexHom 1 ≫ toZero _) (𝟙 _), op_id, X.map_id]
    rfl
  exact (hz z).symm.trans ((congrArg (markObj X) h').trans (hz z'))

include hι in
/-- **An object of the part over a tensor category.** An object whose image is joined to that of
a tensor category by an invertible 1-morphism is joined to a label of an object with exactly that
image. -/
theorem exists_partObject {C : FinTensorCat.{0, 0, 1} k} {a : LabelBicat hM oneLabel}
    {E₀ : (targetMap hM hN (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).obj a ⟶
      (toModelReading hN (labelReading P hA₂)).pt C} (hE : IsInvertible E₀) :
    ∃ x : (D.obj oneLabel).Obj, objMap (ι.app oneLabel) x = P.obj C ∧
      SSet.π₀.mk a.mark = SSet.π₀.mk (mapPoint (Bridge.cellsMap 1
        ((toModel (D ⋙ truncation 2 1)).app oneLabel)) (labelMark x)) := by
  let ι₂ := Functor.whiskerRight ι (truncation 2 1)
  let K := op ((cellIndexFunctor 1 2).obj (⦋0⦌, ⦋0⦌))
  obtain ⟨c, hc⟩ := (isWeakEquivalence_toModel (C := D ⋙ truncation 2 1) oneLabel
    K).bijective_mapπ₀.2 (SSet.π₀.mk a.mark)
  obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective c
  rw [SSet.mapπ₀_mk] at hc
  have h₁ : SSet.π₀.mk (((ι₂.app oneLabel).app K).app (op ⦋0⦌) z) =
      SSet.π₀.mk (labelMark (P.obj C)) := by
    refine (isWeakEquivalence_toModel (C := A ⋙ truncation 2 1) oneLabel
      K).bijective_mapπ₀.1 ?_
    refine (SSet.mapπ₀_mk _ _).trans (Eq.trans ?_ (SSet.mapπ₀_mk _ _).symm)
    refine (congrArg SSet.π₀.mk (congrArg (fun t => ((t.app oneLabel).app K).app (op ⦋0⦌) z)
      (toModel_modelMap ι₂)).symm).trans ?_
    refine Eq.trans ?_ ((π₀_mk_mark_eq_of_isInvertible hE).trans (congrArg SSet.π₀.mk
      (congrArg (mapPoint (Bridge.cellsMap 1 ((toModel (A ⋙ truncation 2 1)).app oneLabel)))
        (mark_truncationMarkMap_pt P (hA₂ := hA₂) (P.obj C)))))
    exact π₀_mk_app_eq (((modelMap ι₂).app oneLabel).app K) hc
  have hi : IsComponentInclusion ((ι₂.app oneLabel).app K) := (hι _ _).1
  have : SSet.KanComplex (((A ⋙ truncation 2 1).obj oneLabel).obj K) :=
    (hA₂.2 oneLabel).2.1 K.unop
  obtain ⟨z', hz'⟩ := (hi.mem_range_of_π₀_eq h₁).1 ⟨z, rfl⟩
  have hzz : SSet.π₀.mk z = SSet.π₀.mk z' :=
    injective_mapπ₀_of_componentInclusion hi ((SSet.mapπ₀_mk _ _).trans
      ((h₁.trans (congrArg SSet.π₀.mk hz'.symm)).trans (SSet.mapπ₀_mk _ _).symm))
  obtain ⟨x, hx⟩ : ∃ x, labelMark x = z' := by
    let X := D.obj oneLabel
    let j := mapPoint (truncationCells X).inv (z' : levelPoint (((truncation 2 1).obj X).cells 1) 0)
    refine ⟨markObj X j, ?_⟩
    rw [Dualizable.labelMark_eq]
    have hj : objMark X (markObj X j) = j := by
      refine (NatTrans.comp_app_apply _ _ _ _).symm.trans ?_
      rw [← X.map_comp, ← op_comp, markIndex_hom_ext (toZero _ ≫ markIndexHom 1) (𝟙 _),
        op_id, X.map_id]
      rfl
    rw [hj]
    exact congrArg (fun t => ((t.app (op ⦋0⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) z')
      (truncationCells X).inv_hom_id
  subst hx
  refine ⟨x, eq_of_labelMark_eq ((labelMark_objMap ι x).trans hz'), hc.symm.trans ?_⟩
  exact π₀_mk_app_eq (((toModel (D ⋙ truncation 2 1)).app oneLabel).app K) hzz

include hι in
/-- **An arrow with the class of one of the part between isomorphisms is one of the part.** -/
theorem exists_partArrow (hD : IsCompleteNFoldSegal (D.obj oneLabel))
    {x y : (D.obj oneLabel).Obj} {x' y' : (A.obj oneLabel).Obj}
    (hx : objMap (ι.app oneLabel) x = x') (hy : objMap (ι.app oneLabel) y = y')
    (u : ((D.obj oneLabel).homSpace x y).Obj) (w : ((A.obj oneLabel).homSpace x' y').Obj)
    (i : (hoCat.mk x' : hoCat (A.obj oneLabel)) ⟶ hoCat.mk x') [IsIso i]
    (j : (hoCat.mk y' : hoCat (A.obj oneLabel)) ⟶ hoCat.mk y') [IsIso j]
    (h : hoCat.homMk w = i ≫ hoCat.homMk (objMap (homSpaceMapOfEq (ι.app oneLabel) hx hy) u) ≫ j)
    (hA : IsCompleteNFoldSegal (A.obj oneLabel)) :
    ∃ v, objMap (homSpaceMapOfEq (ι.app oneLabel) hx hy) v = w := by
  subst hx hy
  have h₁ : arrowClass hA (hoCat.homMk w) =
      arrowClass hA ((hoCat.map (ι.app oneLabel)).map (hoCat.homMk u)) := by
    rw [h, arrowClass_comp_left, arrowClass_comp_right, hoCat.map_map_homMk]
    rfl
  have hcl := h₁.trans (Dualizable.arrowClass_map hD hA (ι.app oneLabel) (hoCat.homMk u))
  rw [arrowClass_homMk, arrowClass_homMk, SSet.mapπ₀_mk] at hcl
  refine mem_range_homSpaceMapOfEq (fun K => (hι oneLabel K).1) rfl rfl
    (op (zeroIndex 2)) w ?_
  exact ((hι oneLabel _).1.mem_range_of_π₀_eq hcl.symm).1 ⟨_, rfl⟩

/-- Images of arrows with given images, after isomorphic functors. -/
theorem nonempty_obj_iso_of_objMap_eq {n : ℕ} {W W' : NUpleSimplicialSpace.{0} (n + 1)}
    {C : Type*} [Category C] {C' : Type*} [Category C'] {Ψ : hoCat W ⥤ C} {T : C ⥤ C'}
    {M : hoCat W' ⥤ C'} {ψ : W ⟶ W'} (χ : Ψ ⋙ T ≅ hoCat.map ψ ⋙ M) {v : W.Obj} {w : W'.Obj}
    (hv : objMap ψ v = w) {θ : C'} (i : M.obj (hoCat.mk w) ≅ θ) :
    Nonempty (T.obj (Ψ.obj (hoCat.mk v)) ≅ θ) := by
  subst hv
  exact ⟨χ.app (hoCat.mk v) ≪≫ i⟩

end Part

section Labels

/-- The functor of a map of targets between named images is that on 1-morphisms. -/
theorem heq_targetHom {C C' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    {hC : IsSymmetricMonoidalComplete C} {hC' : IsSymmetricMonoidalComplete C'} (F : C ⟶ C')
    {m : SegalGamma} {x y : LabelBicat hC m} {a b : LabelBicat hC' m}
    (hx : (targetMap hC hC' F m).obj x = a) (hy : (targetMap hC hC' F m).obj y = b) :
    HEq (targetHom F hx hy) ((targetMap hC hC' F m).mapFunctor x y) := by
  subst hx hy
  rfl

variable {k : Type} [Field k] [PerfectField k] {A D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (P : TCPresentation k A) {hA₂ : IsSymmetricMonoidalComplete (A ⋙ truncation 2 1)}
  {F : Set (EdgeClasses A)} {ι : D ⟶ A}
  (hι : ∀ m K, IsComponentInclusion ((ι.app m).app K) ∧
    ∀ z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔ HasEdgesIn F m K z)
  (hD : IsSymmetricMonoidalComplete D)
  {hC : IsSymmetricMonoidalComplete (D ⋙ truncation 2 1)}
  {hM : IsSymmetricMonoidalComplete (Functor.curry.obj (model (D ⋙ truncation 2 1)))}
  {hN : IsSymmetricMonoidalComplete (Functor.curry.obj (model (A ⋙ truncation 2 1)))}
  {x y : (D.obj oneLabel).Obj} {x' y' : (A.obj oneLabel).Obj}
  (hx : objMap (ι.app oneLabel) x = x') (hy : objMap (ι.app oneLabel) y = y')

/-- The object of the model of the part at a label. -/
abbrev partPoint (hC : IsSymmetricMonoidalComplete (D ⋙ truncation 2 1))
    (hM : IsSymmetricMonoidalComplete (Functor.curry.obj (model (D ⋙ truncation 2 1))))
    (x : (D.obj oneLabel).Obj) : LabelBicat hM oneLabel :=
  (targetMap hC hM (toModel _) oneLabel).obj ⟨labelMark x⟩

include hx in
/-- The label of an object goes to that of its image. -/
theorem targetMap_obj_label_eq :
    (targetMap hC hA₂ (Functor.whiskerRight ι (truncation 2 1)) oneLabel).obj ⟨labelMark x⟩ =
      (truncationMarkMap P hA₂).pseudofunctor.obj (pt P.complete x') :=
  congrArg MarkedBicat.mk
    ((mapPoint_labelMark_map ι hx).trans (mark_truncationMarkMap_pt P (hA₂ := hA₂) x').symm)

include hx in
/-- The map of models takes the object at a label to that of the image. -/
theorem targetMap_partPoint :
    (targetMap hM hN (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).obj
        (partPoint hC hM x) = (targetMap hA₂ hN (toModel _) oneLabel).obj
      ((truncationMarkMap P hA₂).pseudofunctor.obj (pt P.complete x')) :=
  (targetMap_modelMap_obj _ _).trans (congrArg _ (targetMap_obj_label_eq P hx))

include hD in
/-- Functors of labels of the part go to the arrows of the presented space. -/
theorem labelFunctor_comp_part {Ψ : hoCat ((D.obj oneLabel).homSpace x y) ⥤
      ((⟨labelMark x⟩ : LabelBicat hC oneLabel) ⟶ ⟨labelMark y⟩)}
    (he : ∀ u, (Ψ.obj (hoCat.mk u)).edge = labelEdge D u)
    (hm : ∀ {u v} (p : (((D.obj oneLabel).homSpace x y).homSpace u v).Obj),
      cellArrowOf hC (Ψ.map (hoCat.homMk p)) = labelArrow D (appendObj ⦋0⦌ _ p)) :
    Ψ ⋙ targetHom (hC := hC) (hC' := hA₂) (Functor.whiskerRight ι (truncation 2 1))
        (targetMap_obj_label_eq P hx) (targetMap_obj_label_eq P hy) =
      hoCat.map (homSpaceMapOfEq (ι.app oneLabel) hx hy) ⋙ arrFunctor P.complete x' y' ⋙
        (truncationMarkMap P hA₂).pseudofunctor.mapFunctor _ _ := by
  subst hx hy
  rw [homSpaceMapOfEq_rfl]
  exact labelFunctor_comp_objMap ι hD _ _ he hm
    (L := arrFunctor P.complete _ _ ⋙ (truncationMarkMap P hA₂).pseudofunctor.mapFunctor _ _)
    (edge_truncationMarkMap_arr P) (cellArrowOf_truncationMarkMap_arr P)

include hD in
/-- **The functor of labels to the model of the part**, over the arrows of the presented space. -/
theorem exists_partFunctor :
    ∃ Ψ : hoCat ((D.obj oneLabel).homSpace x y) ⥤ (partPoint hC hM x ⟶ partPoint hC hM y),
      Ψ.Full ∧ Ψ.EssSurj ∧
      (∀ {u v} (p : (((D.obj oneLabel).homSpace x y).homSpace u v).Obj),
        cellArrowOf hM (Ψ.map (hoCat.homMk p)) =
          (labelArrow D (appendObj ⦋0⦌ _ p)).map (modelLabels D)) ∧
      Nonempty (Ψ ⋙ targetHom (hC' := hN) (modelMap (Functor.whiskerRight ι (truncation 2 1)))
          (targetMap_partPoint P hx) (targetMap_partPoint P hy) ≅
        hoCat.map (homSpaceMapOfEq (ι.app oneLabel) hx hy) ⋙ modelArrows P hA₂ hN x' y') := by
  obtain ⟨Ψ, hfull, he, hm⟩ := exists_labelFunctor hD
    (a := (⟨labelMark x⟩ : LabelBicat hC oneLabel)) (b := ⟨labelMark y⟩) (x := x) (y := y) rfl rfl
  have : Ψ.EssSurj := ⟨fun f => by
    obtain ⟨u, hu⟩ := exists_labelEdge_eq D hD (a := (⟨labelMark x⟩ : LabelBicat hC oneLabel))
      (b := ⟨labelMark y⟩) rfl rfl f
    exact ⟨hoCat.mk u, ⟨eqToIso (MarkedArr.ext' ((he u).trans hu.symm))⟩⟩⟩
  have := isEquivalence_mapFunctor_toModel (hC := hC) (hM := hM) (k := oneLabel) ⟨labelMark x⟩
    ⟨labelMark y⟩
  refine ⟨Ψ ⋙ (targetMap hC hM (toModel _) oneLabel).mapFunctor _ _, inferInstance,
    inferInstance, fun p => ?_, ?_⟩
  · exact (cellArrowOf_targetHom (toModel (D ⋙ truncation 2 1)) rfl rfl _).trans
      (congrArg (HoArrow.map _) (hm p))
  have hobj := labelFunctor_comp_part P (hA₂ := hA₂) hD hx hy he fun p => hm p
  exact nonempty_square_functor_iso (toModel_modelMap _) (targetMap_obj_label_eq P hx)
    (targetMap_obj_label_eq P hy) (targetMap_partPoint P hx) (targetMap_partPoint P hy) hobj

include hι hD hC in
/-- An invertible endomorphism of the image of a label is that of one of the label. -/
theorem exists_partEndo {θ : (targetMap hA₂ hN (toModel _) oneLabel).obj
      ((truncationMarkMap P hA₂).pseudofunctor.obj (pt P.complete x')) ⟶
        (targetMap hA₂ hN (toModel _) oneLabel).obj
      ((truncationMarkMap P hA₂).pseudofunctor.obj (pt P.complete x'))} (hθ : IsInvertible θ) :
    ∃ q : partPoint hC hM x ⟶ partPoint hC hM x, IsInvertible q ∧
      Nonempty ((targetHom (hC' := hN) (modelMap (Functor.whiskerRight ι (truncation 2 1)))
        (targetMap_partPoint P hx) (targetMap_partPoint P hx)).obj q ≅ θ) := by
  obtain ⟨Ψ, -, -, -, ⟨χ⟩⟩ := exists_partFunctor P hD (hA₂ := hA₂) (hC := hC) (hM := hM)
    (hN := hN) hx hx
  have lift : ∀ {θ}, IsInvertible θ → ∃ q : partPoint hC hM x ⟶ partPoint hC hM x,
      Nonempty ((targetHom (hC' := hN) (modelMap (Functor.whiskerRight ι (truncation 2 1)))
        (targetMap_partPoint P hx) (targetMap_partPoint P hx)).obj q ≅ θ) := fun {θ} hθ => by
    obtain ⟨W, ⟨i⟩⟩ := Functor.EssSurj.mem_essImage (F := modelArrows P hA₂ hN x' x') θ
    obtain ⟨w, rfl⟩ := hoCat.mk_bijective.2 W
    have := isIso_homMk_of_modelArrows P (hθ.of_iso i.symm)
    obtain ⟨v, hv⟩ := exists_partArrow hι (hD.2 oneLabel) hx hx
      (((D.obj oneLabel).idHom x)) w (hoCat.homMk w) (𝟙 _) (by
        subst hx
        rw [Category.comp_id, homSpaceMapOfEq_rfl, ← hoCat.map_map_homMk, hoCat.homMk_idHom,
          CategoryTheory.Functor.map_id]
        exact (Category.comp_id _).symm) P.complete
    exact ⟨Ψ.obj (hoCat.mk v), nonempty_obj_iso_of_objMap_eq χ hv i⟩
  obtain ⟨θ', ⟨i⟩, ⟨j⟩⟩ := hθ
  obtain ⟨q, ⟨iq⟩⟩ := lift ⟨θ', ⟨i⟩, ⟨j⟩⟩
  obtain ⟨q', ⟨iq'⟩⟩ := lift (θ := θ') ⟨θ, ⟨j.symm⟩, ⟨i.symm⟩⟩
  refine ⟨q, ?_, ⟨iq⟩⟩
  have hF := full_faithful_modelMap (F := Functor.whiskerRight ι (truncation 2 1))
    (fun _ _ => (hι _ _).1) (Dualizable.containsArrows_part hι) (hM := hM) (hM' := hN)
    (partPoint hC hM x) (partPoint hC hM x)
  have key : ∀ {p} (h : (targetMap hM hN (modelMap (Functor.whiskerRight ι (truncation 2 1)))
      oneLabel).obj (partPoint hC hM x) = p) {θ θ' : p ⟶ p}
      (_ : (targetHom (hC' := hN) (modelMap (Functor.whiskerRight ι (truncation 2 1))) h h).obj q
        ≅ θ)
      (_ : (targetHom (hC' := hN) (modelMap (Functor.whiskerRight ι (truncation 2 1))) h h).obj q' ≅
        θ') (_ : 𝟙 p ≅ θ ≫ θ') (_ : θ' ≫ θ ≅ 𝟙 p), IsInvertible q := by
    intro p h θ θ' a b c d
    subst h
    have := hF.1
    have := hF.2
    exact isInvertible_of_map_of_iso _ (g := q')
      (c ≪≫ Bicategory.whiskerRightIso a.symm _ ≪≫ Bicategory.whiskerLeftIso _ b.symm)
      (Bicategory.whiskerRightIso b _ ≪≫ Bicategory.whiskerLeftIso _ a ≪≫ d)
  exact key _ iq iq' i j

include hι hD hC in
/-- **Ends of the part over invertible 1-morphisms.** -/
theorem exists_partEnd {a : LabelBicat hM oneLabel}
    (hmark : SSet.π₀.mk a.mark = SSet.π₀.mk (partPoint hC hM x).mark)
    {E₀ : (targetMap hM hN (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).obj a ⟶
      (targetMap hA₂ hN (toModel _) oneLabel).obj
        ((truncationMarkMap P hA₂).pseudofunctor.obj (pt P.complete x'))} (hE : IsInvertible E₀) :
    ∃ Q : a ⟶ partPoint hC hM x, IsInvertible Q ∧
      Nonempty ((targetMap hM hN (modelMap (Functor.whiskerRight ι (truncation 2 1)))
        oneLabel).map Q ≫ eqToHom (targetMap_partPoint P hx) ≅ E₀) := by
  let Φ := targetMap hM hN (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel
  obtain ⟨Q, hQ⟩ := exists_invertible_of_π₀_eq hmark
  let h := targetMap_partPoint P (hA₂ := hA₂) (hC := hC) (hM := hM) (hN := hN) hx
  have hA : IsInvertible (Φ.map Q ≫ eqToHom h) :=
    (Dualizable.isInvertible_map Φ hQ).comp (isInvertible_eqToHom h)
  obtain ⟨A', ⟨i⟩, ⟨j⟩⟩ := hA
  obtain ⟨q, hq, ⟨iq⟩⟩ := exists_partEndo P hι hD (hC := hC) (hM := hM) (hN := hN) hx
    (θ := A' ≫ E₀) (IsInvertible.comp ⟨_, ⟨j.symm⟩, ⟨i.symm⟩⟩ hE)
  refine ⟨Q ≫ q, hQ.comp hq, nonempty_map_comp_iso Φ ?_ i iq⟩
  exact heq_targetHom _ _ _

end Labels

section Whisker

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {B' : Type u₂} [Bicategory.{w₂, v₂} B']

/-- The inverse of a 1-morphism over the inverse of a given one is over that one. -/
theorem nonempty_map_inverse_iso (S : B ⥤ᵖ B') {b c : B} {q : B'} (h : S.obj c = q)
    {E₁ : q ⟶ S.obj b} {E₁' : S.obj b ⟶ q} (i : 𝟙 q ≅ E₁ ≫ E₁') {R : b ⟶ c} {Q : c ⟶ b}
    (iR : 𝟙 b ≅ R ≫ Q) (τ : S.map R ≫ eqToHom h ≅ E₁') :
    Nonempty (eqToHom h.symm ≫ S.map Q ≅ E₁) := by
  subst h
  let u : 𝟙 (S.obj b) ≅ E₁' ≫ S.map Q := (S.mapId b).symm ≪≫ (S.mapFunctor b b).mapIso iR ≪≫
    S.mapComp R Q ≪≫ Bicategory.whiskerRightIso ((ρ_ _).symm ≪≫ τ) _
  exact ⟨Bicategory.whiskerRightIso i _ ≪≫ α_ _ _ _ ≪≫
    Bicategory.whiskerLeftIso E₁ u.symm ≪≫ ρ_ _⟩

/-- Functors between whiskered 1-morphisms over given ones, after a pseudofunctor. -/
theorem nonempty_whisker_comp_mapFunctor_iso (S : B ⥤ᵖ B') {a b c d : B} {p q : B'}
    (hp : S.obj a = p) (hq : S.obj b = q) {H : (a ⟶ b) ⥤ (p ⟶ q)}
    (hH : HEq H (S.mapFunctor a b)) {l : c ⟶ a} {r : b ⟶ d} {E₀ : S.obj c ⟶ p}
    {E₁ : q ⟶ S.obj d} (i : S.map l ≫ eqToHom hp ≅ E₀) (j : eqToHom hq.symm ≫ S.map r ≅ E₁)
    {X : Type*} [Category X] {Y : Type*} [Category Y] {Ψ : X ⥤ (a ⟶ b)} {M₁ : X ⥤ Y}
    {M₂ : Y ⥤ (p ⟶ q)} (χ : Ψ ⋙ H ≅ M₁ ⋙ M₂) :
    Nonempty ((Ψ ⋙ Bicategory.precomp b l ⋙ Bicategory.postcomp c r) ⋙ S.mapFunctor c d ≅
      M₁ ⋙ M₂ ⋙ Bicategory.precomp q E₀ ⋙ Bicategory.postcomp (S.obj c) E₁) := by
  subst hp hq
  obtain rfl := eq_of_heq hH
  obtain ⟨n⟩ := nonempty_mapFunctor_whisker_iso S l r
  let n' := n ≪≫ Functor.isoWhiskerLeft (S.mapFunctor a b) (Functor.isoWhiskerRight
    ((Bicategory.precomposing _ _ _).mapIso ((ρ_ _).symm ≪≫ i)) _ ≪≫
      Functor.isoWhiskerLeft _ ((Bicategory.postcomposing _ _ _).mapIso ((λ_ _).symm ≪≫ j)))
  exact ⟨Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft Ψ n' ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight χ _ ≪≫ Functor.associator _ _ _⟩

/-- A conjugate between equivalences, with the equivalences moved to the ends. -/
def conjugateEndsIso {a b c d p q : B} (e₀ : Bicategory.Equivalence a p)
    (e₁ : Bicategory.Equivalence b q) (u : Bicategory.Equivalence c p)
    (v : Bicategory.Equivalence d q) (M : c ⟶ d) :
    (e₀.hom ≫ u.inv ≫ M ≫ v.hom) ≫ e₁.inv ≅ ((e₀.hom ≫ u.inv) ≫ M) ≫ v.hom ≫ e₁.inv :=
  Bicategory.whiskerRightIso ((α_ _ _ _).symm ≪≫ (α_ _ _ _).symm) _ ≪≫ α_ _ _ _

/-- Equations through conjugates are those through the moved ends. -/
theorem comp_conjugateEndsIso_eq_iff {a b c d p q : B} (e₀ : Bicategory.Equivalence a p)
    (e₁ : Bicategory.Equivalence b q) (u : Bicategory.Equivalence c p)
    (v : Bicategory.Equivalence d q) {M M' : c ⟶ d} {f f' : a ⟶ b}
    (j : f ≅ (e₀.hom ≫ u.inv ≫ M ≫ v.hom) ≫ e₁.inv)
    (j' : f' ≅ (e₀.hom ≫ u.inv ≫ M' ≫ v.hom) ≫ e₁.inv) (x : f ⟶ f') (m : M ⟶ M') :
    x ≫ (j' ≪≫ conjugateEndsIso e₀ e₁ u v M').hom =
        (j ≪≫ conjugateEndsIso e₀ e₁ u v M).hom ≫
          ((e₀.hom ≫ u.inv) ◁ m) ▷ (v.hom ≫ e₁.inv) ↔
      x ≫ j'.hom = j.hom ≫ (e₀.hom ◁ (u.inv ◁ (m ▷ v.hom))) ▷ e₁.inv := by
  have h : (e₀.hom ◁ (u.inv ◁ (m ▷ v.hom))) ▷ e₁.inv ≫ (conjugateEndsIso e₀ e₁ u v M').hom =
      (conjugateEndsIso e₀ e₁ u v M).hom ≫
        ((e₀.hom ≫ u.inv) ◁ m) ▷ (v.hom ≫ e₁.inv) := by
    simp only [conjugateEndsIso, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom]
    bicategory
  simp only [Iso.trans_hom, Category.assoc, ← h]
  rw [← Category.assoc, ← Category.assoc, cancel_mono]

/-- Equations through conjugates of a conjugated reading are those through the moved ends. -/
theorem comp_conjugateEndsIso_conj_iff {k : Type} [Field k] (R : TCReading k B)
    {z : FinTensorCat.{0, 0, 1} k → B} (eR : ∀ C, Bicategory.Equivalence (R.pt C) (z C))
    {a b : B} {C E : FinTensorCat.{0, 0, 1} k} (e₀ : Bicategory.Equivalence a (z C))
    (e₁ : Bicategory.Equivalence b (z E)) {c c' : FinBimodCat k C E} {f f' : a ⟶ b}
    (j : f ≅ (e₀.hom ≫ (R.conj eR).one c) ≫ e₁.inv)
    (j' : f' ≅ (e₀.hom ≫ (R.conj eR).one c') ≫ e₁.inv) (x : f ⟶ f') (l : c ⟶ c') :
    x ≫ (j' ≪≫ conjugateEndsIso e₀ e₁ (eR C) (eR E) (R.one c')).hom =
        (j ≪≫ conjugateEndsIso e₀ e₁ (eR C) (eR E) (R.one c)).hom ≫
          ((e₀.hom ≫ (eR C).inv) ◁ R.two l) ▷ ((eR E).hom ≫ e₁.inv) ↔
      x ≫ j'.hom = j.hom ≫ (e₀.hom ◁ (R.conj eR).two l) ▷ e₁.inv :=
  comp_conjugateEndsIso_eq_iff e₀ e₁ (eR C) (eR E) j j' x (R.two l)

/-- Whiskering with invertible 1-morphisms on both sides is an equivalence. -/
theorem isEquivalence_precomp_postcomp {a b c d : B} {l : c ⟶ a} {r : b ⟶ d}
    (hl : IsInvertible l) (hr : IsInvertible r) :
    (Bicategory.precomp b l ⋙ Bicategory.postcomp c r).IsEquivalence := by
  obtain ⟨l', ⟨i⟩, ⟨i'⟩⟩ := hl
  obtain ⟨r', ⟨k⟩, ⟨k'⟩⟩ := hr
  have : (Bicategory.precomp b l).IsEquivalence :=
    (Bicategory.precompEquivalenceOfIso i i' b).isEquivalence_functor
  have : (Bicategory.postcomp c r).IsEquivalence :=
    (Bicategory.postcompEquivalenceOfIso k k' c).isEquivalence_functor
  infer_instance

end Whisker

section Main

variable {k : Type} [Field k] [PerfectField k] {A D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (P : TCPresentation k A) {hA₂ : IsSymmetricMonoidalComplete (A ⋙ truncation 2 1)}
  {F : Set (EdgeClasses A)} {ι : D ⟶ A}
  (hι : ∀ m K, IsComponentInclusion ((ι.app m).app K) ∧
    ∀ z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔ HasEdgesIn F m K z)
  (hD : IsSymmetricMonoidalComplete D) (hC : IsSymmetricMonoidalComplete (D ⋙ truncation 2 1))
  {hM : IsSymmetricMonoidalComplete (Functor.curry.obj (model (D ⋙ truncation 2 1)))}
  {hN : IsSymmetricMonoidalComplete (Functor.curry.obj (model (A ⋙ truncation 2 1)))}
  {C E : FinTensorCat.{0, 0, 1} k} {a b : LabelBicat hM oneLabel}

include hι hD in
/-- **The labels of a part.** Over invertible 1-morphisms from the image of `a` to that of `C`
and from that of `E` to the image of `b`, the 1-morphisms from `a` to `b` are the arrows between
objects with exactly these images, between invertible ones, naturally over the 1-morphisms of the
presented space. -/
theorem exists_partLabels
    {E₀ : (targetMap hM hN (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).obj a ⟶
      (toModelReading hN (labelReading P hA₂)).pt C}
    {E₁ : (toModelReading hN (labelReading P hA₂)).pt E ⟶
      (targetMap hM hN (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).obj b}
    (h₀ : IsInvertible E₀) (h₁ : IsInvertible E₁) :
    ∃ (x y : (D.obj oneLabel).Obj) (hx : objMap (ι.app oneLabel) x = P.obj C)
      (hy : objMap (ι.app oneLabel) y = P.obj E)
      (Q₀ : a ⟶ partPoint hC hM x) (Q₁ : partPoint hC hM y ⟶ b)
      (Ψ : hoCat ((D.obj oneLabel).homSpace x y) ⥤ (partPoint hC hM x ⟶ partPoint hC hM y)),
      IsInvertible Q₀ ∧ IsInvertible Q₁ ∧
      (Ψ ⋙ Bicategory.precomp _ Q₀ ⋙ Bicategory.postcomp _ Q₁).Full ∧
      (Ψ ⋙ Bicategory.precomp _ Q₀ ⋙ Bicategory.postcomp _ Q₁).EssSurj ∧
      (∀ {u v} (p : (((D.obj oneLabel).homSpace x y).homSpace u v).Obj),
        cellArrowOf hM (Ψ.map (hoCat.homMk p)) =
          (labelArrow D (appendObj ⦋0⦌ _ p)).map (modelLabels D)) ∧
      Nonempty ((Ψ ⋙ Bicategory.precomp _ Q₀ ⋙ Bicategory.postcomp _ Q₁) ⋙
          (targetMap hM hN (modelMap (Functor.whiskerRight ι (truncation 2 1)))
            oneLabel).mapFunctor a b ≅
        hoCat.map (homSpaceMapOfEq (ι.app oneLabel) hx hy) ⋙
          modelArrows P hA₂ hN (P.obj C) (P.obj E) ⋙ Bicategory.precomp _ E₀ ⋙
            Bicategory.postcomp _ E₁) := by
  let Φ := targetMap hM hN (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel
  obtain ⟨x, hx, hxm⟩ := exists_partObject P hι h₀
  obtain ⟨E₁', ⟨i⟩, ⟨j⟩⟩ := h₁
  obtain ⟨y, hy, hym⟩ := exists_partObject P hι (E₀ := E₁') ⟨E₁, ⟨j.symm⟩, ⟨i.symm⟩⟩
  obtain ⟨Q₀, hQ₀, ⟨τ₀⟩⟩ := exists_partEnd P hι hD (hC := hC) hx hxm h₀
  obtain ⟨R, hR, ⟨τR⟩⟩ := exists_partEnd P hι hD (hC := hC) hy hym (E₀ := E₁')
    ⟨E₁, ⟨j.symm⟩, ⟨i.symm⟩⟩
  obtain ⟨Q₁, ⟨iR⟩, ⟨jR⟩⟩ := hR
  obtain ⟨τ₁⟩ := nonempty_map_inverse_iso Φ
    (targetMap_partPoint P (hA₂ := hA₂) (hC := hC) (hM := hM) (hN := hN) hy) i iR τR
  obtain ⟨Ψ, hfull, hess, hcells, ⟨χ⟩⟩ :=
    exists_partFunctor P hD (hA₂ := hA₂) (hC := hC) (hM := hM) (hN := hN) hx hy
  have hQ₁ : IsInvertible Q₁ := ⟨R, ⟨jR.symm⟩, ⟨iR.symm⟩⟩
  have := isEquivalence_precomp_postcomp hQ₀ hQ₁
  exact ⟨x, y, hx, hy, Q₀, Q₁, Ψ, hQ₀, hQ₁, inferInstance, inferInstance, hcells,
    nonempty_whisker_comp_mapFunctor_iso Φ (targetMap_partPoint P hx) (targetMap_partPoint P hy)
      (heq_targetHom _ _ _) τ₀ τ₁ χ⟩

end Main

end FusionFieldTheory.Extension

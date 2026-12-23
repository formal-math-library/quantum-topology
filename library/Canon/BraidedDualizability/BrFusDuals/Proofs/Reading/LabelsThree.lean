/-
Labels of the 3- and 4-morphisms of a presentation of `BrTens`.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.LabelsTwo

/-!
# The bicategory of labelled 3-morphisms

Between two labelled 1-morphisms of a presented space, centered bimodule categories label
objects and centered bimodule functors label arrows, composed by composition of functors. In
the bicategory of these labels the classes of bimodule transformations are all the 2-morphisms,
each once, and vertical and horizontal composition are those of transformations.

## Main results

* `BraidedDualizability.Reading.threeLabels`: the labels.
* `BraidedDualizability.Reading.fourCell`, `fourCell_bijective`, `fourCell_comp`,
  `fourCell_hcomp`: the 2-morphisms and their composites.
-/

noncomputable section

universe v w w' u u'

open CategoryTheory Bicategory HigherCat HigherCat.NUpleSimplicialSpace PrTensor

namespace BraidedDualizability.Reading

variable {k : Type u} [Field k] {S : SubBrTens k}
  {B : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} (P : BrTensPresentation S B)
  {X Y : S.Obj} (C D : S.One X Y)

/-- The space of 2-morphisms between two labelled 1-morphisms. -/
abbrev threeSpace : NUpleSimplicialSpace.{v} 2 :=
  ((B.obj (1 : ℕ)).homSpace (P.obj X) (P.obj Y)).homSpace (P.one C) (P.one D)

/-- An arrow of a 2-fold space, with the lengths of indices of the general statements. -/
abbrev arrowTwo {V : NUpleSimplicialSpace.{v} 2} {x y : V.Obj} (g : (V.homSpace x y).Obj) :
    (V.homSpace (n := 0 + 1) x y).Obj (n := 0 + 1) := g

/-- Composition of labelled 3-morphisms, read in homotopy categories. -/
def threeReading (M N Q : S.Two C D) :=
  (nonempty_spanReading (P.three_hcomp M N Q)).some

/-- The labels of 2- and 3-morphisms between two labelled 1-morphisms: centered bimodule
categories and their functors, composed as functors. -/
def threeLabels : Labels (n := 0) (isComplete_twoHom P C D) (S.Two C D) where
  obj := P.two
  Arr := S.Three
  arr f := arrowTwo (P.three f)
  id M := ⟨𝟙 M.1, S.three_id M.2⟩
  idIso M := (hoCat.nonempty_iso_of_isEquivalentObj (P.three_id M)).some
  comp f g := ⟨f.1 ≫ g.1, S.three_comp f.2 g.2⟩
  compIso {M N Q} f g :=
    (threeReading P C D M N Q).composeIso
      (compFunctorIso (isComplete_twoHom P C D) _ _ _) (f, g)

variable {P C D}

variable {T : Type u'} [Bicategory.{w, w'} T]
  (K : Comparison (n := 0) (isComplete_twoHom P C D) T)
  {i j l : (threeLabels P C D).Bicat K}

/-- The functor that labels a 1-morphism. -/
abbrev threeFunctor (f : i ⟶ j) : i.val.1 ⟶ j.val.1 :=
  ((threeLabels P C D).label K f).1

/-- The 2-morphism of a bimodule transformation. -/
def fourCell {f g : i ⟶ j} (η : threeFunctor K f ⟶ threeFunctor K g) : f ⟶ g :=
  (threeLabels P C D).cell K (fourClass P η)

/-- Every 2-morphism is that of exactly one transformation. -/
theorem fourCell_bijective (f g : i ⟶ j) :
    Function.Bijective (fourCell K : (threeFunctor K f ⟶ threeFunctor K g) → (f ⟶ g)) := by
  obtain ⟨hi, hs⟩ := bijective_fourClass P
    ((threeLabels P C D).label K f) ((threeLabels P C D).label K g)
  refine ⟨fun η θ h => hi (congrArg ((threeLabels P C D).cellHom K) h), fun φ => ?_⟩
  obtain ⟨η, hη⟩ := hs ((threeLabels P C D).cellHom K φ)
  exact ⟨η, (threeLabels P C D).cellHom_injective K hη⟩

/-- The identity transformation gives the identity. -/
theorem fourCell_id (f : i ⟶ j) : fourCell K (𝟙 (threeFunctor K f)) = 𝟙 f :=
  (threeLabels P C D).cellHom_injective K (fourClass_id P _)

/-- Vertical composition is composition of transformations. -/
theorem fourCell_comp {f g h : i ⟶ j} (η : threeFunctor K f ⟶ threeFunctor K g)
    (θ : threeFunctor K g ⟶ threeFunctor K h) :
    fourCell K (η ≫ θ) = fourCell K η ≫ fourCell K θ :=
  (threeLabels P C D).cellHom_injective K (fourClass_comp P η θ).symm

/-- Horizontal composition is horizontal composition of transformations. -/
theorem fourCell_hcomp {f f' : i ⟶ j} {g g' : j ⟶ l}
    (η : threeFunctor K f ⟶ threeFunctor K f') (θ : threeFunctor K g ⟶ threeFunctor K g') :
    fourCell K η ▷ g ≫ f' ◁ fourCell K θ =
      fourCell K (f := f ≫ g) (g := f' ≫ g')
        (η ▷ threeFunctor K g ≫ threeFunctor K f' ◁ θ) :=
  (threeLabels P C D).cell_hcomp K _ _ _
    ((threeReading P C D i.val j.val l.val).composeIso_natural
      (compFunctorIso (isComplete_twoHom P C D) _ _ _)
      (τ := ((threeLabels P C D).label K f, (threeLabels P C D).label K g))
      (τ' := ((threeLabels P C D).label K f', (threeLabels P C D).label K g')) (η, θ))

/-- Whiskering on the left is whiskering of transformations. -/
theorem whiskerLeft_fourCell (f : i ⟶ j) {g g' : j ⟶ l}
    (θ : threeFunctor K g ⟶ threeFunctor K g') :
    f ◁ fourCell K θ = fourCell K (f := f ≫ g) (g := f ≫ g') (threeFunctor K f ◁ θ) := by
  have h := fourCell_hcomp K (𝟙 (threeFunctor K f)) θ
  rw [fourCell_id, Bicategory.id_whiskerRight, Category.id_comp] at h
  refine h.trans (congrArg (fourCell K (f := f ≫ g) (g := f ≫ g')) ?_)
  exact (congrArg (· ≫ threeFunctor K f ◁ θ) (Bicategory.id_whiskerRight _ _)).trans
    (Category.id_comp _)

/-- Whiskering on the right is whiskering of transformations. -/
theorem fourCell_whiskerRight {f f' : i ⟶ j} (η : threeFunctor K f ⟶ threeFunctor K f')
    (g : j ⟶ l) :
    fourCell K η ▷ g = fourCell K (f := f ≫ g) (g := f' ≫ g) (η ▷ threeFunctor K g) := by
  have h := fourCell_hcomp K η (𝟙 (threeFunctor K g))
  rw [fourCell_id, Bicategory.whiskerLeft_id, Category.comp_id] at h
  refine h.trans (congrArg (fourCell K (f := f ≫ g) (g := f' ≫ g)) ?_)
  exact (congrArg (η ▷ threeFunctor K g ≫ ·) (Bicategory.whiskerLeft_id _ _)).trans
    (Category.comp_id _)

end BraidedDualizability.Reading

end

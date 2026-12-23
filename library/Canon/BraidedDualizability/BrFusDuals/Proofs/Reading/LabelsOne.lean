/-
The bicategory of labelled 1-morphisms of a presented space.
-/
import Canon.BraidedDualizability.BrFus.Proofs.Closure.Existence
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.LabelBicat
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.WitnessComposites
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reduction.Levels
import Canon.Lemmas.HigherCat.LoopActionUnit
import Canon.PrTensor.Presentation.Proofs.BrFus.Reading.NaturalSpan

/-!
# Labelled 1-morphisms

In a presented space the objects of the sub-4-category and its central algebras are labels of
objects and arrows: the identity is the regular algebra and two composable algebras have a chosen
composite. A centred bimodule category gives a 2-morphism of their bicategory; every 2-morphism
is one, composites along a 1-morphism give composites and composites along an object give
horizontal composites.

* `BraidedDualizability.Reading.oneLabels`: the labels.
* `BraidedDualizability.Reading.twoClass` and its rules.
-/

noncomputable section

universe v u w w' u'

open CategoryTheory Bicategory HigherCat HigherCat.NUpleSimplicialSpace PrTensor

namespace BraidedDualizability.Reading

variable {k : Type u} [Field k] {S : SubBrTens k}
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} (P : BrTensPresentation S A)

/-- The composites of central algebras over three objects, as indices of the natural span. -/
abbrev OneTriple (X Y Z : S.Obj) : Type _ :=
  Σ p : S.One X Y × S.One Y Z × S.One X Z, CentralAlg.Composite p.1.1 p.2.1.1 p.2.2.1

variable (S) in
/-- A chosen composite of two 1-morphisms. -/
def oneComposite {X Y Z : S.Obj} (C : S.One X Y) (D : S.One Y Z) : OneTriple X Y Z :=
  have h := Closure.exists_one_composite S C.1 D.1 C.2 D.2
  ⟨(C, D, ⟨h.choose, h.choose_spec.1⟩), h.choose_spec.2.some⟩

/-- The reading of composition along an object. -/
def oneReading (X Y Z : S.Obj) :=
  (nonempty_spanReading (P.one_hcomp X Y Z)).some

/-- The identification of a presented composite with the composite of the space. -/
def oneComposeIso {X Y Z : S.Obj} (τ : OneTriple X Y Z) :
    (compFunctor P.complete (P.obj X) (P.obj Y) (P.obj Z)).obj
        (hoCat.mk (P.one τ.1.1), hoCat.mk (P.one τ.1.2.1)) ≅ hoCat.mk (P.one τ.1.2.2) :=
  (oneReading P X Y Z).composeIso (compFunctorIso P.complete _ _ _) τ

/-- The labels of objects and 1-morphisms. -/
def oneLabels : Labels P.complete S.Obj where
  obj := P.obj
  Arr := S.One
  arr := P.one
  id X := ⟨CentralAlg.regular X.1, S.one_regular X.2⟩
  idIso X := (hoCat.nonempty_iso_of_isEquivalentObj (P.one_regular X)).some
  comp C D := (oneComposite S C D).1.2.2
  compIso C D := oneComposeIso P (oneComposite S C D)

/-- The class of a 2-morphism, an arrow between the points of two 1-morphisms. -/
def twoClass {X Y : S.Obj} {C D : S.One X Y} (M : S.Two C D) :
    hoCat.mk (P.one C) ⟶ hoCat.mk (P.one D) :=
  hoCat.homMk (P.two M)

/-- Every arrow between the points of two 1-morphisms is a class. -/
theorem exists_twoClass_eq {X Y : S.Obj} {C D : S.One X Y}
    (φ : hoCat.mk (P.one C) ⟶ hoCat.mk (P.one D)) : ∃ M, twoClass P M = φ := by
  obtain ⟨x, rfl⟩ := hoCat.exists_homMk_eq (isComplete_oneHom P X Y).1.isSegalSpace_zeroSlice φ
  obtain ⟨M, h⟩ := P.two_essSurj x
  exact ⟨M, hoCat.homMk_eq_of_isEquivalentObj h⟩

/-- The class of the regular bimodule category is the identity. -/
theorem twoClass_regular {X Y : S.Obj} (C : S.One X Y) :
    twoClass P ⟨CenteredBimod.regular C.1, S.two_regular C.2⟩ = 𝟙 (hoCat.mk (P.one C)) :=
  (hoCat.homMk_eq_of_isEquivalentObj (P.two_regular C)).trans (hoCat.homMk_idHom _)

/-- The class of a composite along a 1-morphism is the composite of the classes. -/
theorem twoClass_composite {X Y : S.Obj} {C D E : S.One X Y} {M : S.Two C D} {N : S.Two D E}
    {Q : S.Two C E} (c : CenteredBimod.Composite M.1 N.1 Q.1) :
    twoClass P M ≫ twoClass P N = twoClass P Q := by
  obtain ⟨R⟩ := nonempty_spanReading (P.two_hcomp C D E)
  exact homMk_comp_of_witness_three (isComplete_oneHom P X Y) _ (R.first ⟨(M, N, Q), c⟩)
    (R.second ⟨(M, N, Q), c⟩) (R.third ⟨(M, N, Q), c⟩)

/-- Two classes are equal when and only when the two points are isomorphic one level up. -/
theorem twoClass_eq_iff {X Y : S.Obj} {C D : S.One X Y} (M N : S.Two C D) :
    twoClass P M = twoClass P N ↔ Nonempty (hoCat.mk (P.two M) ≅ hoCat.mk (P.two N)) := by
  have h := isCompleteNFoldSegal_homSpace (isComplete_oneHom P X Y) (P.one C) (P.one D)
  refine ⟨fun e => hoCat.nonempty_iso_of_isEquivalentObj ?_,
    fun ⟨i⟩ => hoCat.homMk_eq_of_isEquivalentObj (isEquivalentObj_of_hoCat_iso h i)⟩
  exact (isEquivalentObj_iff_of_isCompleteNFoldSegal h _ _).2
    (π₀_mk_eq_of_homMk_eq (isComplete_oneHom P X Y) e)

variable {B : Type u'} [Bicategory.{w, w'} B] (C₀ : Comparison P.complete B)

/-- The 2-morphism of the bicategory of labels given by a centred bimodule category. -/
def twoMor {i j : (oneLabels P).Bicat C₀} {f g : i ⟶ j}
    (M : S.Two (X := i.val) (Y := j.val) ((oneLabels P).label C₀ f) ((oneLabels P).label C₀ g)) :
    f ⟶ g :=
  (oneLabels P).cell C₀ (twoClass P M)

/-- A composite along an object of centred bimodule categories between chosen composites gives
the horizontal composite of their 2-morphisms. -/
theorem twoMor_hcomp {i j l : (oneLabels P).Bicat C₀} {f f' : i ⟶ j} {g g' : j ⟶ l}
    (M : S.Two (X := i.val) (Y := j.val) ((oneLabels P).label C₀ f) ((oneLabels P).label C₀ f'))
    (N : S.Two (X := j.val) (Y := l.val) ((oneLabels P).label C₀ g) ((oneLabels P).label C₀ g'))
    (Q : S.Two (oneComposite S ((oneLabels P).label C₀ f) ((oneLabels P).label C₀ g)).1.2.2
      (oneComposite S ((oneLabels P).label C₀ f') ((oneLabels P).label C₀ g')).1.2.2)
    (c : CenteredBimod.HComposite M.1 N.1
      (oneComposite S ((oneLabels P).label C₀ f) ((oneLabels P).label C₀ g)).2
      (oneComposite S ((oneLabels P).label C₀ f') ((oneLabels P).label C₀ g')).2 Q.1) :
    twoMor P C₀ M ▷ g ≫ f' ◁ twoMor P C₀ N = twoMor P C₀ (f := f ≫ g) (g := f' ≫ g') Q :=
  (oneLabels P).cell_hcomp C₀ (twoClass P M) (twoClass P N) (twoClass P Q)
    ((oneReading P i.val j.val l.val).composeIso_natural (compFunctorIso P.complete _ _ _)
      (τ := oneComposite S _ _) (τ' := oneComposite S _ _) ⟨(M, N, Q), c⟩)

end BraidedDualizability.Reading

end

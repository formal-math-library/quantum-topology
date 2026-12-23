/-
The bicategory of labelled 2-morphisms of a presented space between two labelled objects.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.LabelsOne

/-!
# Labelled 2-morphisms

Between two labelled objects the central algebras and the centred bimodule categories are labels
of objects and arrows, with the regular bimodule category as identity and chosen composites. A
centred bimodule functor gives a 2-morphism of their bicategory; every 2-morphism is one,
composites of functors give composites and induced functors give horizontal composites.

* `BraidedDualizability.Reading.twoLabels`: the labels.
* `BraidedDualizability.Reading.threeClass` and its rules.
-/

noncomputable section

universe v u w w' u'

open CategoryTheory Bicategory HigherCat HigherCat.NUpleSimplicialSpace PrTensor

namespace BraidedDualizability.Reading

variable {k : Type u} [Field k] {S : SubBrTens k}
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} (P : BrTensPresentation S A) {X Y : S.Obj}

/-- An arrow of a 3-fold space, with the lengths of indices of the general statements. -/
abbrev arrowThree {V : NUpleSimplicialSpace.{v} 3} {x y : V.Obj} (g : (V.homSpace x y).Obj) :
    (V.homSpace (n := 1 + 1) x y).Obj (n := 1 + 1) := g

/-- The composites of centred bimodule categories over three 1-morphisms, as indices of the
natural span. -/
abbrev TwoTriple (C D E : S.One X Y) : Type _ :=
  Σ p : S.Two C D × S.Two D E × S.Two C E, CenteredBimod.Composite p.1.1 p.2.1.1 p.2.2.1

/-- A chosen composite of two 2-morphisms along a 1-morphism. -/
def twoComposite {C D E : S.One X Y} (M : S.Two C D) (N : S.Two D E) : TwoTriple C D E :=
  have h := Closure.exists_two_composite S M.1 N.1 M.2 N.2
  ⟨(M, N, ⟨h.choose, h.choose_spec.1⟩), h.choose_spec.2.some⟩

/-- The reading of composition along a 1-morphism. -/
def twoReading (C D E : S.One X Y) :=
  (nonempty_spanReading (P.two_hcomp C D E)).some

/-- The identification of a presented composite with the composite of the space. -/
def twoComposeIso {C D E : S.One X Y} (τ : TwoTriple C D E) :=
  (twoReading P C D E).composeIso (compFunctorIso (n := 1) (isComplete_oneHom P X Y) _ _ _) τ

variable (X Y) in
/-- The labels of 1- and 2-morphisms between two objects. -/
def twoLabels : Labels (n := 1) (isComplete_oneHom P X Y) (S.One X Y) where
  obj := P.one
  Arr := S.Two
  arr f := arrowThree (P.two f)
  id C := ⟨CenteredBimod.regular C.1, S.two_regular C.2⟩
  idIso C := (hoCat.nonempty_iso_of_isEquivalentObj (P.two_regular C)).some
  comp M N := (twoComposite M N).1.2.2
  compIso M N := twoComposeIso P (twoComposite M N)

variable {C D : S.One X Y} {M N : S.Two C D}

/-- The class of a 3-morphism, an arrow between the points of two 2-morphisms. -/
def threeClass (f : S.Three M N) : hoCat.mk (P.two M) ⟶ hoCat.mk (P.two N) :=
  hoCat.homMk (P.three f)

/-- Every arrow between the points of two 2-morphisms is a class. -/
theorem exists_threeClass_eq (φ : hoCat.mk (P.two M) ⟶ hoCat.mk (P.two N)) :
    ∃ f, threeClass P f = φ := by
  obtain ⟨x, rfl⟩ := hoCat.exists_homMk_eq (isComplete_twoHom P C D).1.isSegalSpace_zeroSlice φ
  obtain ⟨f, h⟩ := P.three_essSurj x
  exact ⟨f, hoCat.homMk_eq_of_isEquivalentObj h⟩

/-- The class of the identity functor is the identity. -/
theorem threeClass_id (M : S.Two C D) :
    threeClass P ⟨𝟙 M.1, S.three_id M.2⟩ = 𝟙 (hoCat.mk (P.two M)) :=
  (hoCat.homMk_eq_of_isEquivalentObj (P.three_id M)).trans (hoCat.homMk_idHom _)

/-- The class of a composite of functors is the composite of the classes. -/
theorem threeClass_comp {Q : S.Two C D} (f : S.Three M N) (g : S.Three N Q) :
    threeClass P f ≫ threeClass P g = threeClass P ⟨f.1 ≫ g.1, S.three_comp f.2 g.2⟩ := by
  obtain ⟨R⟩ := nonempty_spanReading (P.three_hcomp M N Q)
  exact homMk_comp_of_witness_two (isComplete_twoHom P C D) _ (R.first (f, g))
    (R.second (f, g)) (R.third (f, g))

/-- The class of a transformation between two functors, in the homotopy category one level
up. -/
def fourClass {f g : S.Three M N} (η : f.1 ⟶ g.1) :
    hoCat.mk (P.three f) ⟶ hoCat.mk (P.three g) :=
  hoCat.homMk (P.four η)

/-- The class of a composite of transformations is the composite of the classes. -/
theorem fourClass_comp {f g h : S.Three M N} (η : f.1 ⟶ g.1) (θ : g.1 ⟶ h.1) :
    fourClass P η ≫ fourClass P θ = fourClass P (η ≫ θ) :=
  hoCat_homMk_comp_of_isCompositeArrow (P.four_comp η θ)

/-- The class of an identity transformation is the identity. -/
theorem fourClass_id (f : S.Three M N) : fourClass P (𝟙 f.1) = 𝟙 (hoCat.mk (P.three f)) :=
  (hoCat.homMk_eq_of_isEquivalentObj (P.four_id f)).trans (hoCat.homMk_idHom _)

/-- The classes of transformations are all arrows between the points of two functors, each
once. -/
theorem bijective_fourClass (f g : S.Three M N) :
    Function.Bijective (fourClass P (f := f) (g := g)) := by
  have h := isCompleteNFoldSegal_homSpace (isComplete_twoHom P C D) (P.two M) (P.two N)
  refine ⟨fun η θ e => P.four_injective η θ ?_, fun φ => ?_⟩
  · exact (isEquivalentObj_iff_of_isCompleteNFoldSegal
      (isCompleteNFoldSegal_homSpace h _ _) _ _).2 (π₀_mk_eq_of_homMk_eq h e)
  · obtain ⟨x, rfl⟩ := hoCat.exists_homMk_eq h.1.isSegalSpace_zeroSlice φ
    obtain ⟨η, hη⟩ := P.four_surjective x
    exact ⟨η, hoCat.homMk_eq_of_isEquivalentObj hη⟩

/-- Two functors have one class exactly when they are isomorphic. -/
theorem threeClass_eq_iff (f g : S.Three M N) :
    threeClass P f = threeClass P g ↔ Nonempty (f.1 ≅ g.1) := by
  have h := isCompleteNFoldSegal_homSpace (isComplete_twoHom P C D) (P.two M) (P.two N)
  refine ⟨fun e => ?_, fun ⟨i⟩ => hoCat.homMk_eq_of_isEquivalentObj
    (isEquivalentObj_of_hoCat_iso h ⟨fourClass P i.hom, fourClass P i.inv, ?_, ?_⟩)⟩
  · obtain ⟨i⟩ := hoCat.nonempty_iso_of_isEquivalentObj
      ((isEquivalentObj_iff_of_isCompleteNFoldSegal h _ _).2
        (π₀_mk_eq_of_homMk_eq (isComplete_twoHom P C D) e))
    obtain ⟨a, ha⟩ := (bijective_fourClass P f g).2 i.hom
    obtain ⟨b, hb⟩ := (bijective_fourClass P g f).2 i.inv
    refine ⟨⟨a, b, (bijective_fourClass P f f).1 ?_, (bijective_fourClass P g g).1 ?_⟩⟩
    · rw [← fourClass_comp, ha, hb, i.hom_inv_id, fourClass_id]
    · rw [← fourClass_comp, ha, hb, i.inv_hom_id, fourClass_id]
  · rw [fourClass_comp, i.hom_inv_id, fourClass_id]
  · rw [fourClass_comp, i.inv_hom_id, fourClass_id]

variable {B : Type u'} [Bicategory.{w, w'} B]
  (C₀ : Comparison (isComplete_oneHom P X Y) B)

/-- The 2-morphism of the bicategory of labels given by a centred bimodule functor. -/
def threeMor {i j : (twoLabels P X Y).Bicat C₀} {f g : i ⟶ j}
    (F : S.Three (C := i.val) (D := j.val) ((twoLabels P X Y).label C₀ f)
      ((twoLabels P X Y).label C₀ g)) : f ⟶ g :=
  (twoLabels P X Y).cell C₀ (threeClass P F)

/-- A functor induced on chosen composites gives the horizontal composite of the 2-morphisms of
the two functors that induce it. -/
theorem threeMor_hcomp {i j l : (twoLabels P X Y).Bicat C₀} {f f' : i ⟶ j} {g g' : j ⟶ l}
    (F : S.Three (C := i.val) (D := j.val) ((twoLabels P X Y).label C₀ f)
      ((twoLabels P X Y).label C₀ f'))
    (G : S.Three (C := j.val) (D := l.val) ((twoLabels P X Y).label C₀ g)
      ((twoLabels P X Y).label C₀ g'))
    (H : S.Three (twoComposite ((twoLabels P X Y).label C₀ f) ((twoLabels P X Y).label C₀ g)).1.2.2
      (twoComposite ((twoLabels P X Y).label C₀ f') ((twoLabels P X Y).label C₀ g')).1.2.2)
    (h : CenteredBimod.IsInducedFunctor
      (twoComposite ((twoLabels P X Y).label C₀ f) ((twoLabels P X Y).label C₀ g)).2
      (twoComposite ((twoLabels P X Y).label C₀ f') ((twoLabels P X Y).label C₀ g')).2
      F.1 G.1 H.1) :
    threeMor P C₀ F ▷ g ≫ f' ◁ threeMor P C₀ G = threeMor P C₀ (f := f ≫ g) (g := f' ≫ g') H :=
  (twoLabels P X Y).cell_hcomp C₀ (threeClass P F) (threeClass P G) (threeClass P H)
    ((twoReading P i.val j.val l.val).composeIso_natural
      (compFunctorIso (isComplete_oneHom P X Y) _ _ _)
      (τ := twoComposite _ _) (τ' := twoComposite _ _) ⟨(F, G, H), h⟩)

end BraidedDualizability.Reading

end

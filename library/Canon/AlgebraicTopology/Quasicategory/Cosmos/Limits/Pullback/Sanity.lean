import Canon.AlgebraicTopology.Quasicategory.Cosmos.Limits.Pullback
import Canon.Lemmas.ComplementaryLemmas.Cosmos.CospanCategory
import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete

/-!
# Tests for pullbacks and pushouts in a 2-category

In the 2-category of categories they are the pullback and pushout squares, and none is taken along
the identity of `0 → 1`.  In the 2-category of sets, where all 2-cells are identities, the set of
two elements is no object of cospans of a point.
-/

section

universe v u

namespace PullbackSanity

open CategoryTheory Limits Bicategory ComplementaryLemmas ComplementaryLemmas.CategoryComma

section Unique

variable {B : Type u} [Bicategory.{v, v} B] {x a arr e : B} {dom cod : arr ⟶ a} {κ : dom ⟶ cod}
  {l r : e ⟶ arr} {δ : a ⟶ e} {d : x ⟶ e}

/-- Characterisation: two pullbacks of the same cospans are isomorphic.
Catalogue: ht-def-pushout-and-pullback-2. -/
theorem IsPullbackOfDiagram.nonempty_iso {t t' : RightLift δ d}
    (h : IsPullbackOfDiagram κ l r δ t) (h' : IsPullbackOfDiagram κ l r δ t') :
    Nonempty (t.lift ≅ t'.lift) :=
  ⟨(CostructuredArrow.proj _ _).mapIso ((RightLift.IsAbsKan.isKan h.2.2.some).uniqueUpToIso
    (RightLift.IsAbsKan.isKan h'.2.2.some))⟩

/-- Characterisation: two pushouts of the same spans are isomorphic.
Catalogue: ht-def-pushout-and-pullback-2. -/
theorem IsPushoutOfDiagram.nonempty_iso {t t' : LeftLift δ d}
    (h : IsPushoutOfDiagram κ l r δ t) (h' : IsPushoutOfDiagram κ l r δ t') :
    Nonempty (t.lift ≅ t'.lift) :=
  ⟨(StructuredArrow.proj _ _).mapIso ((LeftLift.IsAbsKan.isKan h.2.2.some).uniqueUpToIso
    (LeftLift.IsAbsKan.isKan h'.2.2.some))⟩

end Unique

section Categories

variable {A X : Cat.{v, max u v}}

/-- Agreement: in a category a family of squares is a pullback of its cospans exactly if each of the
squares is a pullback in Mathlib's sense.  Catalogue: ht-def-pushout-and-pullback-2. -/
theorem isPullbackOfDiagram_iff_isPullback {d : X ⟶ catCsp A} (t : RightLift (catδ A) d) :
    IsPullbackOfDiagram (catκ A) (catL A) (catR A) (catδ A) t ↔ ∀ x : X, IsPullback
      ((t.counit.toNatTrans.app x).app .left) ((t.counit.toNatTrans.app x).app .right)
      ((d.toFunctor.obj x).map WalkingCospan.Hom.inl)
      ((d.toFunctor.obj x).map WalkingCospan.Hom.inr) :=
  isPullbackOfDiagram_cat_iff t

/-- Agreement: in a category a family of squares is a pushout of its spans exactly if each of the
squares is a pushout in Mathlib's sense.  Catalogue: ht-def-pushout-and-pullback-2. -/
theorem isPushoutOfDiagram_iff_isPushout {d : X ⟶ catSpn A} (t : LeftLift (catSδ A) d) :
    IsPushoutOfDiagram (catκ A) (catSL A) (catSR A) (catSδ A) t ↔ ∀ x : X, IsPushout
      ((d.toFunctor.obj x).map WalkingSpan.Hom.fst) ((d.toFunctor.obj x).map WalkingSpan.Hom.snd)
      ((t.unit.toNatTrans.app x).app .left) ((t.unit.toNatTrans.app x).app .right) :=
  isPushoutOfDiagram_cat_iff t

end Categories

section Identity

/-- The category `0 → 1`. -/
abbrev catTwo : Cat.{0, 0} := Cat.of (Fin 2)

/-- Isomorphic objects of `0 → 1` are equal. -/
theorem catTwo_eq {i j : catTwo} (e : i ≅ j) : i = j :=
  le_antisymm (α := Fin 2) (leOfHom e.hom) (leOfHom e.inv)

/-- Isomorphic functors to `0 → 1` are equal on objects. -/
theorem catTwo_obj_eq {w : Cat.{0, 0}} {F G : w ⟶ catTwo} (e : F ≅ G) (X : w) :
    F.toFunctor.obj X = G.toFunctor.obj X :=
  catTwo_eq ((Cat.Hom.toNatIso e).app X)

/-- The constant functor at `i`. -/
abbrev atTwo (i : Fin 2) : catTwo ⟶ catTwo := constHom (x := catTwo) catTwo i

/-- The arrow `0 → 1`, as a 2-cell. -/
def zeroToOne : atTwo 0 ⟶ atTwo 1 :=
  ⟨{ app _ := homOfLE (X := Fin 2) (Fin.zero_le _), naturality _ _ _ := rfl }⟩

variable {x arr : Cat.{0, 0}} {dom cod : arr ⟶ catTwo} (κ : dom ⟶ cod) (l r : catTwo ⟶ arr)

/-- Non-instance: nothing is a pullback along the identity of `0 → 1`, whatever the objects of
arrows and cospans are: the cospan `0 → 1 ← 1` is not constant. -/
theorem not_isPullbackOfDiagram_id {d : x ⟶ catTwo} (t : RightLift (𝟙 catTwo) d) :
    ¬ IsPullbackOfDiagram κ l r (𝟙 catTwo) t := by
  rintro ⟨h, ⟨i, h₀, h₁, -, hl, hr⟩, -⟩
  obtain rfl : l = i := hl
  obtain rfl : r = l := hr
  obtain ⟨u, e, e', -⟩ := h.isWeakCommaSquare.lift catTwo (atTwo 0) (atTwo 1 ≫ r)
    (zeroToOne ≫ eqToHom (congrArg (atTwo 1 ≫ ·) h₁.symm))
  have e₀ := catTwo_obj_eq (eqToIso (congrArg (u ≫ ·) h₀.symm) ≪≫ e) (0 : Fin 2)
  have e₁ := catTwo_obj_eq (eqToIso (congrArg (u ≫ ·) h₁.symm) ≪≫ Bicategory.whiskerRightIso e' cod
    ≪≫ eqToIso (congrArg (atTwo 1 ≫ ·) h₁)) (0 : Fin 2)
  exact Fin.zero_ne_one (e₀.symm.trans e₁)

/-- Non-instance: nothing is a pushout along the identity of `0 → 1`, whatever the objects of
arrows and spans are: the span `0 ← 0 → 1` is not constant. -/
theorem not_isPushoutOfDiagram_id {d : x ⟶ catTwo} (t : LeftLift (𝟙 catTwo) d) :
    ¬ IsPushoutOfDiagram κ l r (𝟙 catTwo) t := by
  rintro ⟨h, ⟨i, h₀, h₁, -, hl, hr⟩, -⟩
  obtain rfl : l = i := hl
  obtain rfl : r = l := hr
  obtain ⟨u, e, e', -⟩ := h.isWeakCommaSquare.lift catTwo (atTwo 0 ≫ r) (atTwo 1)
    (eqToHom (congrArg (atTwo 0 ≫ ·) h₀) ≫ zeroToOne)
  have e₀ := catTwo_obj_eq (eqToIso (congrArg (u ≫ ·) h₀.symm) ≪≫ Bicategory.whiskerRightIso e dom
    ≪≫ eqToIso (congrArg (atTwo 0 ≫ ·) h₀)) (0 : Fin 2)
  have e₁ := catTwo_obj_eq (eqToIso (congrArg (u ≫ ·) h₁.symm) ≪≫ e') (0 : Fin 2)
  exact Fin.zero_ne_one (e₀.symm.trans e₁)

end Identity

section Sets

/-- The 2-category of sets, in which all 2-cells are identities. -/
abbrev Dis := LocallyDiscrete Type

/-- The one-point set. -/
abbrev dOne : Dis := ⟨PUnit⟩

/-- The two-element set. -/
abbrev dBool : Dis := ⟨Bool⟩

/-- A map of sets, as a 1-cell. -/
def dMap {X Y : Type} (f : X → Y) : (⟨X⟩ : Dis) ⟶ ⟨Y⟩ := Discrete.mk (TypeCat.ofHom f)

/-- The map of the two-element set to a point. -/
abbrev dBang : dBool ⟶ dOne := dMap fun _ => PUnit.unit

/-- There is one map to a point. -/
theorem dHom_ext {X : Dis} (f g : X ⟶ dOne) : f = g :=
  Discrete.ext (TypeCat.Hom.ext (by ext))

/-- The two points of the two-element set differ. -/
theorem isEmpty_dPoints :
    IsEmpty ((dMap fun _ => true : dOne ⟶ dBool) ⟶ (dMap fun _ => false : dOne ⟶ dBool)) :=
  ⟨fun θ => Bool.noConfusion (congrArg (fun w : dOne ⟶ dBool => w.as PUnit.unit)
    (LocallyDiscrete.eq_of_hom θ))⟩

/-- Non-instance: the two-element set is no object of cospans of a point. -/
theorem not_isCospanObject_bool : ¬ IsCospanObject (𝟙 (𝟙 dOne)) dBang dBang := fun h => by
  obtain ⟨θ, -⟩ := h.isWeakCommaSquare.lift₂ dOne (dMap fun _ => true) (dMap fun _ => false)
    (eqToHom (dHom_ext _ _)) (eqToHom (dHom_ext _ _)) (Subsingleton.elim _ _)
  exact isEmpty_dPoints.false θ

/-- Non-instance: nor is it an object of spans of a point. -/
theorem not_isSpanObject_bool : ¬ IsSpanObject (𝟙 (𝟙 dOne)) dBang dBang := fun h => by
  obtain ⟨θ, -⟩ := h.isWeakCommaSquare.lift₂ dOne (dMap fun _ => true) (dMap fun _ => false)
    (eqToHom (dHom_ext _ _)) (eqToHom (dHom_ext _ _)) (Subsingleton.elim _ _)
  exact isEmpty_dPoints.false θ

/-- Non-instance: the two-element set is no object of arrows of a point, although it would then be
its own object of cospans. -/
theorem not_isCospanObject_arrows : ¬ IsCospanObject (𝟙 dBang) (𝟙 _) (𝟙 _) := fun h => by
  obtain ⟨θ, -⟩ := h.isGenericArrow.lift₂ dOne (dMap fun _ => true) (dMap fun _ => false)
    (eqToHom (dHom_ext _ _)) (eqToHom (dHom_ext _ _)) (Subsingleton.elim _ _)
  exact isEmpty_dPoints.false θ

/-- Non-instance: the exchange of the two elements does not give constant cospans. -/
theorem not_isConstantPair_not :
    ¬ IsConstantPair (𝟙 (𝟙 dBool)) (𝟙 _) (𝟙 _) (dMap not : dBool ⟶ dBool) := by
  rintro ⟨i, h₀, -, -, rfl, -⟩
  exact Bool.noConfusion (congrArg (fun w : dBool ⟶ dBool => w.as true) h₀)

end Sets

end PullbackSanity

end

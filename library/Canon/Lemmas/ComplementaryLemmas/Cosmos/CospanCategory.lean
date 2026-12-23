import Canon.Lemmas.ComplementaryLemmas.Cosmos.Pushouts
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Cospan

/-!
# The categories of arrows, cospans and spans

For a category, as an object of the 2-category of categories, the category of arrows is the object
of arrows and the categories of cospans and spans are the objects of cospans and spans.  With them,
pullbacks and pushouts in the sense of ∞-cosmology are pullback and pushout squares.

## Main results

* `ComplementaryLemmas.CategoryComma.isGenericArrow_cat_iff`: the objects of arrows are the categories that
  are equivalent to the comma category of the identity with itself.
* `ComplementaryLemmas.CategoryComma.isCospanObject_cat`, `isSpanObject_cat`
* `ComplementaryLemmas.CategoryComma.isPullbackOfDiagram_cat_iff`, `isPushoutOfDiagram_cat_iff`
-/

universe v u

open CategoryTheory Bicategory Limits

namespace ComplementaryLemmas.CategoryComma

/-- A map is the same with identities added. -/
theorem id_comp_ids {C : Type*} [Category* C] {x y : C} (k : x ⟶ y) :
    𝟙 x ≫ k = (𝟙 x ≫ k ≫ 𝟙 y) ≫ 𝟙 y := by
  simp

/-- A pullback square is the same with identities added. -/
theorem isPullback_ids {C : Type*} [Category* C] {w x y z : C} {f : w ⟶ x} {g : w ⟶ y} {h : x ⟶ z}
    {k : y ⟶ z} : IsPullback (𝟙 w ≫ f) (𝟙 w ≫ g) h (k ≫ 𝟙 z) ↔ IsPullback f g h k := by
  simp

/-- A pushout square is the same with identities added. -/
theorem isPushout_ids {C : Type*} [Category* C] {w x y z : C} {f : w ⟶ x} {g : w ⟶ y} {h : x ⟶ z}
    {k : y ⟶ z} : IsPushout f (𝟙 w ≫ g) (h ≫ 𝟙 z) (k ≫ 𝟙 z) ↔ IsPushout f g h k := by
  simp

variable (A : Cat.{v, max u v})

/-- The arrow category `A^𝟚 = Arrow A`, in `Cat.{v, max u v}`. -/
abbrev catArr : Cat.{v, max u v} := Cat.of (Arrow A)

/-- `dom : A^𝟚 ⟶ A`, Mathlib's `Arrow.leftFunc`. -/
abbrev catDom : catArr A ⟶ A := (Arrow.leftFunc : Arrow A ⥤ A).toCatHom

/-- `cod : A^𝟚 ⟶ A`, Mathlib's `Arrow.rightFunc`. -/
abbrev catCod : catArr A ⟶ A := (Arrow.rightFunc : Arrow A ⥤ A).toCatHom

/-- The generic arrow `κ : dom ⟶ cod`, Mathlib's `Arrow.leftToRight`. -/
abbrev catκ : catDom A ⟶ catCod A :=
  ⟨(Arrow.leftToRight : (Arrow.leftFunc : Arrow A ⥤ A) ⟶ _)⟩

/-- The cospan category `A^⌟ = (WalkingCospan ⥤ A)`. -/
abbrev catCsp : Cat.{v, max u v} := Cat.of (WalkingCospan ⥤ A)

/-- The span category `A^⌜ = (WalkingSpan ⥤ A)`. -/
abbrev catSpn : Cat.{v, max u v} := Cat.of (WalkingSpan ⥤ A)

/-- Restriction of a cospan diagram to its arm `e : j ⟶ one`. -/
def cospanArm {j : WalkingCospan} (e : j ⟶ WalkingCospan.one) :
    (WalkingCospan ⥤ A) ⥤ Arrow A where
  obj D := Arrow.mk (D.map e)
  map α := Arrow.homMk (α.app j) (α.app _) (α.naturality e).symm

/-- Restriction of a span diagram to its arm `e : zero ⟶ j`. -/
def spanArm {j : WalkingSpan} (e : WalkingSpan.zero ⟶ j) :
    (WalkingSpan ⥤ A) ⥤ Arrow A where
  obj D := Arrow.mk (D.map e)
  map α := Arrow.homMk (α.app _) (α.app j) (α.naturality e).symm

/-- The left cospan arm `l : A^⌟ ⟶ A^𝟚`. -/
abbrev catL : catCsp A ⟶ catArr A := (cospanArm A WalkingCospan.Hom.inl).toCatHom

/-- The right cospan arm `r : A^⌟ ⟶ A^𝟚`. -/
abbrev catR : catCsp A ⟶ catArr A := (cospanArm A WalkingCospan.Hom.inr).toCatHom

/-- The left span arm `l : A^⌜ ⟶ A^𝟚`. -/
abbrev catSL : catSpn A ⟶ catArr A := (spanArm A WalkingSpan.Hom.fst).toCatHom

/-- The right span arm `r : A^⌜ ⟶ A^𝟚`. -/
abbrev catSR : catSpn A ⟶ catArr A := (spanArm A WalkingSpan.Hom.snd).toCatHom

/-- The constant cospan functor `δ : A ⟶ A^⌟`. -/
abbrev catδ : A ⟶ catCsp A := (Functor.const WalkingCospan : A ⥤ _).toCatHom

/-- The constant span functor `δ : A ⟶ A^⌜`. -/
abbrev catSδ : A ⟶ catSpn A := (Functor.const WalkingSpan : A ⥤ _).toCatHom

/-- The arrow category is the object of arrows. -/
theorem isGenericArrow_cat : IsGenericArrow (catκ A) :=
  isWeakCommaSquare_of_existsUnique _
    (fun m n h => ⟨Arrow.homMk m n (comp_id_ids.1 h), ⟨rfl, rfl⟩, fun _ ho =>
      Arrow.hom_ext _ _ ho.1 ho.2⟩)
    (fun k => ⟨Arrow.mk k, Iso.refl _, Iso.refl _, id_comp_ids k⟩)

/-- An object of arrows of a category `A` is the same as a category that is equivalent to the comma
category of the identity of `A` with itself. -/
theorem isGenericArrow_cat_iff {e : Cat.{v, max u v}} {d c : e ⟶ A} (κ : d ⟶ c) : IsGenericArrow κ ↔
    (toComma (f := 𝟙 A) (g := 𝟙 A) ((ρ_ d).hom ≫ κ ≫ (ρ_ c).inv)).IsEquivalence :=
  isWeakCommaSquare_iff_isEquivalence _

/-- The category of cospans is the object of cospans. -/
theorem isCospanObject_cat : IsCospanObject (catκ A) (catL A) (catR A) where
  isGenericArrow := isGenericArrow_cat A
  comp_cod := rfl
  isWeakCommaSquare := isWeakCommaSquare_of_existsUnique _
    (fun {X Y} m n h => by
      let n' : Arrow.mk (X.map WalkingCospan.Hom.inl) ⟶ Arrow.mk (Y.map WalkingCospan.Hom.inl) := n
      have h' : m ≫ 𝟙 _ ≫ Y.map WalkingCospan.Hom.inr ≫ 𝟙 _ =
        (𝟙 _ ≫ X.map WalkingCospan.Hom.inr ≫ 𝟙 _) ≫ n'.right := h
      refine ⟨cospanHomMk n'.right n'.left m n'.w.symm (comp_id_ids.1 h').symm, ⟨rfl, rfl⟩,
        fun o ho => NatTrans.ext (funext ?_)⟩
      rintro (_ | _ | _)
      exacts [congrArg CommaMorphism.right ho.2, congrArg CommaMorphism.left ho.2, ho.1])
    (fun {_ D} k => ⟨cospan D.hom k, Iso.refl _, Iso.refl _, id_comp_ids k⟩)

/-- The category of spans is the object of spans. -/
theorem isSpanObject_cat : IsSpanObject (catκ A) (catSL A) (catSR A) where
  isGenericArrow := isGenericArrow_cat A
  comp_dom := rfl
  isWeakCommaSquare := isWeakCommaSquare_of_existsUnique _
    (fun {X Y} m n h => by
      let m' : Arrow.mk (X.map WalkingSpan.Hom.fst) ⟶ Arrow.mk (Y.map WalkingSpan.Hom.fst) := m
      have h' : m'.left ≫ 𝟙 _ ≫ Y.map WalkingSpan.Hom.snd ≫ 𝟙 _ =
        (𝟙 _ ≫ X.map WalkingSpan.Hom.snd ≫ 𝟙 _) ≫ n := h
      refine ⟨spanHomMk m'.left m'.right n m'.w.symm (comp_id_ids.1 h').symm, ⟨rfl, rfl⟩,
        fun o ho => NatTrans.ext (funext ?_)⟩
      rintro (_ | _ | _)
      exacts [congrArg CommaMorphism.left ho.1, congrArg CommaMorphism.right ho.1, ho.2])
    (fun {C _} k => ⟨span C.hom k, Iso.refl _, Iso.refl _, id_comp_ids k⟩)

/-- The constant cospans. -/
theorem isConstantPair_cat : IsConstantPair (catκ A) (catL A) (catR A) (catδ A) :=
  ⟨catδ A ≫ catL A, rfl, rfl, rfl, rfl, rfl⟩

/-- The constant spans. -/
theorem isConstantPair_cat_span : IsConstantPair (catκ A) (catSL A) (catSR A) (catSδ A) :=
  ⟨catSδ A ≫ catSL A, rfl, rfl, rfl, rfl, rfl⟩

variable {A} {X : Cat.{v, max u v}}

/-- **Pullbacks in a category**: a lifting of a family of cospans is a pullback of it exactly if
each of its squares is a pullback. -/
theorem isPullbackOfDiagram_cat_iff {d : X ⟶ catCsp A} (t : RightLift (catδ A) d) :
    IsPullbackOfDiagram (catκ A) (catL A) (catR A) (catδ A) t ↔ ∀ x : X, IsPullback
      ((t.counit.toNatTrans.app x).app .left) ((t.counit.toNatTrans.app x).app .right)
      ((d.toFunctor.obj x).map WalkingCospan.Hom.inl)
      ((d.toFunctor.obj x).map WalkingCospan.Hom.inr) :=
  (isPullbackOfDiagram_iff t (isCospanObject_cat A) (isConstantPair_cat A)).trans
    (forall_congr' fun _ => isPullback_ids)

/-- **Pushouts in a category**: a lifting of a family of spans is a pushout of it exactly if each of
its squares is a pushout. -/
theorem isPushoutOfDiagram_cat_iff {d : X ⟶ catSpn A} (t : LeftLift (catSδ A) d) :
    IsPushoutOfDiagram (catκ A) (catSL A) (catSR A) (catSδ A) t ↔ ∀ x : X, IsPushout
      ((d.toFunctor.obj x).map WalkingSpan.Hom.fst) ((d.toFunctor.obj x).map WalkingSpan.Hom.snd)
      ((t.unit.toNatTrans.app x).app .left) ((t.unit.toNatTrans.app x).app .right) :=
  (isPushoutOfDiagram_iff t (isSpanObject_cat A) (isConstantPair_cat_span A)).trans
    (forall_congr' fun _ => isPushout_ids)

end ComplementaryLemmas.CategoryComma

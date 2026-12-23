/-
Labels of transversely oriented points.
-/
import Canon.BlobComplex.Circle.Evaluation
import Canon.CategoryTheory.Dagger.Basic

/-!
# Labels of transversely oriented points

In a category with an involution the points of a field on a 1-manifold are transversely oriented.
The label of a point is a morphism from the object on one side, its domain, to the object on the
other side, its range, and the label `f` is identified with `f†` at the point with the opposite
transverse orientation.  On an oriented arc or circle every field has exactly one representative
whose labels all run along the orientation, and these representatives are the markings.

## Main definitions and results

* `BlobComplex.Circle.TransverseLabel`: the labels of a transversely oriented point.
* `BlobComplex.Circle.existsUnique_labels`: the representative along the orientation, for the points
  of an arc or of the circle.
* `BlobComplex.Circle.existsUnique_arcMarking`: the fields on an arc.
-/

open CategoryTheory Function Relation

universe u v w

noncomputable section

namespace BlobComplex.Circle

variable {C : Type u} [Category.{v} C]

/-- The labels of a transversely oriented point with the object `a` just before it and `b` just
after it: a morphism from `a` to `b` if its transverse orientation is that of the 1-manifold, and
one from `b` to `a` if it is the opposite one. -/
abbrev TransverseLabel (a b : C) : Type v := (a ⟶ b) ⊕ (b ⟶ a)

variable [DaggerCategory C]

/-- The label `f†` of the point with the opposite transverse orientation. -/
def TransverseLabel.reverse {a b : C} : TransverseLabel a b → TransverseLabel a b :=
  Sum.elim (fun f => .inr f†) fun f => .inl f†

/-- The label along the orientation. -/
def TransverseLabel.forward {a b : C} : TransverseLabel a b → (a ⟶ b) :=
  Sum.elim id DaggerCategory.dagger

theorem TransverseLabel.forward_reverse {a b : C} (l : TransverseLabel a b) :
    l.reverse.forward = l.forward := by
  rcases l with f | f
  · exact DaggerCategory.dagger_dagger f
  · rfl

section Labels

variable {ι : Type w} {s t : ι → C}

/-- The labels `l'` arise from the labels `l` by reversing the transverse orientation of one
point. -/
def IsReversal (l l' : ∀ i, TransverseLabel (s i) (t i)) : Prop :=
  ∃ i, l' i = (l i).reverse ∧ ∀ j ≠ i, l' j = l j

theorem IsReversal.forward_eq {l l' : ∀ i, TransverseLabel (s i) (t i)} (h : IsReversal l l')
    (j : ι) : (l' j).forward = (l j).forward := by
  obtain ⟨i, hi, h⟩ := h
  by_cases hj : j = i
  · subst hj
    rw [hi, TransverseLabel.forward_reverse]
  · rw [h j hj]

/-- All points can be oriented along the 1-manifold. -/
theorem eqvGen_forward [Finite ι] (l : ∀ i, TransverseLabel (s i) (t i)) :
    EqvGen IsReversal (fun i => .inl (l i).forward) l := by
  classical
  have := Fintype.ofFinite ι
  suffices ∀ S : Finset ι, EqvGen IsReversal (fun i => if i ∈ S then .inl (l i).forward else l i) l
    by simpa using this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => simpa using EqvGen.refl l
  | insert i S hi ih =>
    refine .trans _ _ _ ?_ ih
    rcases h : l i with f | f
    · convert EqvGen.refl _ using 1
      funext j
      by_cases hj : j = i
      · subst hj
        simp [hi, h, TransverseLabel.forward]
      · simp [hj]
    · refine .symm _ _ (.rel _ _ ⟨i, ?_, fun j hj => by simp [hj]⟩)
      simp [hi, h, TransverseLabel.forward, TransverseLabel.reverse]

/-- **The representative along the orientation.**  Up to reversing transverse orientations and
replacing labels by their adjoints there is exactly one way to label the points by morphisms along
the orientation of the 1-manifold.  Here `s i` and `t i` are the objects just before and just after
the point `i`. -/
theorem existsUnique_labels [Finite ι] (l : ∀ i, TransverseLabel (s i) (t i)) :
    ∃! f : ∀ i, s i ⟶ t i, EqvGen IsReversal (fun i => .inl (f i)) l := by
  refine ⟨fun i => (l i).forward, eqvGen_forward l, fun f hf => funext fun i => ?_⟩
  have key : ∀ l l' : ∀ i, TransverseLabel (s i) (t i), EqvGen IsReversal l l' →
      (l i).forward = (l' i).forward := fun l l' h => by
    induction h with
    | rel _ _ h => exact (h.forward_eq i).symm
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  exact key _ _ hf

end Labels

variable {J : Arc} {a b : C}

/-- A field on an arc with transversely oriented points. -/
structure TransverseMarking (J : Arc) (a b : C) where
  /-- The points and the objects between them. -/
  shape : ArcShape J a b
  /-- The labels of the points. -/
  label : ∀ i : Fin shape.num, TransverseLabel (shape.obj i.castSucc) (shape.obj i.succ)

/-- A marking, with the points oriented along the arc. -/
def ArcMarking.transverse (M : ArcMarking J a b) : TransverseMarking J a b :=
  ⟨M.shape, fun i => .inl (M.label i)⟩

/-- Reversing the transverse orientation of one point. -/
inductive TransverseMarking.IsReversal : TransverseMarking J a b → TransverseMarking J a b → Prop
  | mk (P : ArcShape J a b) (l l' : ∀ i : Fin P.num,
      TransverseLabel (P.obj i.castSucc) (P.obj i.succ)) (h : Circle.IsReversal l l') :
      IsReversal ⟨P, l⟩ ⟨P, l'⟩

/-- **The fields on an arc.**  Up to reversing transverse orientations, a field with transversely
oriented points is exactly one marking. -/
theorem existsUnique_arcMarking (X : TransverseMarking J a b) :
    ∃! M : ArcMarking J a b, EqvGen TransverseMarking.IsReversal M.transverse X := by
  obtain ⟨P, l⟩ := X
  have lift : ∀ l l' : ∀ i : Fin P.num, TransverseLabel (P.obj i.castSucc) (P.obj i.succ),
      EqvGen IsReversal l l' → EqvGen TransverseMarking.IsReversal ⟨P, l⟩ ⟨P, l'⟩ := by
    intro l l' h
    induction h with
    | rel _ _ h => exact .rel _ _ ⟨P, _, _, h⟩
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'
  refine ⟨⟨P, fun i => (l i).forward⟩, lift _ _ (eqvGen_forward l), fun M hM => ?_⟩
  let N : TransverseMarking J a b → ArcMarking J a b := fun Y =>
    ⟨Y.shape, fun i => (Y.label i).forward⟩
  have key : ∀ Y Z, EqvGen TransverseMarking.IsReversal Y Z → N Y = N Z := fun Y Z h => by
    induction h with
    | rel _ _ h =>
      obtain ⟨Q, m, m', h⟩ := h
      exact congrArg (ArcMarking.mk Q) (funext fun i => (h.forward_eq i).symm)
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  exact key _ _ hM

end BlobComplex.Circle

end

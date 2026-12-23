/-
Tests for the disjoint union of labelled marked surfaces.
-/
import Canon.Bordism.LabeledMarkedSurface.Sanity
import Canon.Lemmas.Bordism.LabeledUnion

/-!
# Tests for the disjoint union of labelled marked surfaces

* The two surfaces include into `X ⊔ Y` with their orientations, their marked points and their
  labels, there are no other marked points, and `X ⊔ Y` is the only labelling of the disjoint union
  of the marked surfaces which restricts to the labellings of `X` and `Y`.
* Numbers: the marked points with a given label add up.  So there is no morphism from `X ⊔ Y` to `X`
  if `Y` has a marked point.
* Disjoint union is an operation on the category: two morphisms of marked surfaces preserve the
  labels exactly when their disjoint union does.
* The example of the source: two spheres with two labelled marked points each.  Their disjoint union
  has the four labels, and changes with each of them.
-/

noncomputable section

namespace BordismB.LabeledUnionSanity

open CategoryTheory LabeledMarkedSurfaceSanity MarkedSurface
open scoped Manifold ContDiff

variable {Λ : Type}

section Parts

/-- **The marked surface of a disjoint union** is the disjoint union of the two marked surfaces,
with the marked points and the tangent rays of both. -/
theorem toMarkedSurface_sum (X Y : Labeled Λ) :
    (X.sum Y).toMarkedSurface = X.toMarkedSurface.union Y.toMarkedSurface :=
  rfl

/-- **Both surfaces keep their orientations**: the inclusions of the two surfaces into the disjoint
union preserve orientation. -/
theorem preserves_inl_inr (X Y : Labeled Λ) :
    X.toMarkedSurface.surface.orientation.Preserves
        (X.sum Y).toMarkedSurface.surface.orientation Sum.inl ∧
      Y.toMarkedSurface.surface.orientation.Preserves
        (X.sum Y).toMarkedSurface.surface.orientation Sum.inr :=
  ⟨Manifold.Orientation.preserves_inl _ _, Manifold.Orientation.preserves_inr _ _⟩

/-- **The marked points** of the disjoint union are those of the two surfaces: they are as many as
those of both together. -/
theorem card_points_sum (X Y : Labeled Λ) :
    (X.sum Y).toMarkedSurface.points.card =
      X.toMarkedSurface.points.card + Y.toMarkedSurface.points.card :=
  Finset.card_disjSum _ _

/-- **The marked points keep their labels**: the label in the disjoint union of a marked point of
`X` or of `Y` is its label in `X` or in `Y`. -/
theorem label_sum (X Y : Labeled Λ) :
    (∀ (a : X.toMarkedSurface.surface.carrier) (h : a ∈ X.toMarkedSurface.points) h',
        (X.sum Y).label ⟨Sum.inl a, h'⟩ = X.label ⟨a, h⟩) ∧
      ∀ (b : Y.toMarkedSurface.surface.carrier) (h : b ∈ Y.toMarkedSurface.points) h',
        (X.sum Y).label ⟨Sum.inr b, h'⟩ = Y.label ⟨b, h⟩ :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩

/-- **The labels of the parts determine the disjoint union**: a labelling of the disjoint union of
the two marked surfaces which restricts to the labellings of `X` and `Y` is that of `X ⊔ Y`. -/
theorem eq_sum_of_label_eq (X Y : Labeled Λ)
    (l : (X.toMarkedSurface.union Y.toMarkedSurface).points → Λ)
    (hX : ∀ (a : X.toMarkedSurface.surface.carrier) (h : a ∈ X.toMarkedSurface.points) h',
      l ⟨Sum.inl a, h'⟩ = X.label ⟨a, h⟩)
    (hY : ∀ (b : Y.toMarkedSurface.surface.carrier) (h : b ∈ Y.toMarkedSurface.points) h',
      l ⟨Sum.inr b, h'⟩ = Y.label ⟨b, h⟩) :
    Labeled.mk (X.toMarkedSurface.union Y.toMarkedSurface) l = X.sum Y := by
  refine congrArg (Labeled.mk _) (funext ?_)
  rintro ⟨a | b, h⟩
  · exact hX a (Finset.inl_mem_disjSum.1 h) h
  · exact hY b (Finset.inr_mem_disjSum.1 h) h

end Parts

section Numbers

/-- **The marked points with a given label add up.** -/
theorem card_label_sum (X Y : Labeled Λ) (a : Λ) :
    Nat.card {p // (X.sum Y).label p = a} =
      Nat.card {p // X.label p = a} + Nat.card {p // Y.label p = a} := by
  rw [← Nat.card_sum]
  refine Nat.card_congr
    { toFun := ?_
      invFun := Sum.elim (fun p => ⟨⟨Sum.inl p.1.1, Finset.inl_mem_disjSum.2 p.1.2⟩, p.2⟩)
        fun p => ⟨⟨Sum.inr p.1.1, Finset.inr_mem_disjSum.2 p.1.2⟩, p.2⟩
      left_inv := ?_
      right_inv := ?_ }
  · rintro ⟨⟨p | p, h⟩, hp⟩
    · exact Sum.inl ⟨⟨p, Finset.inl_mem_disjSum.1 h⟩, hp⟩
    · exact Sum.inr ⟨⟨p, Finset.inr_mem_disjSum.1 h⟩, hp⟩
  · rintro ⟨⟨p | p, h⟩, hp⟩ <;> rfl
  · rintro (⟨⟨p, h⟩, hp⟩ | ⟨⟨p, h⟩, hp⟩) <;> rfl

/-- Labelled marked surfaces with a morphism between them have the same number of marked points. -/
theorem card_points_eq_of_hom {X Y : Labeled Λ} (f : X ⟶ Y) :
    X.toMarkedSurface.points.card = Y.toMarkedSurface.points.card := by
  obtain ⟨⟨c, s⟩, hf⟩ := f
  induction c using Quot.ind with | mk φ => ?_
  rw [← Nat.card_eq_finsetCard, ← Nat.card_eq_finsetCard]
  exact Nat.card_congr (φ.1.toEquiv.subtypeEquiv fun x => (φ.2.apply_mem_points_iff x).symm)

/-- **A marked point more is another surface**: if `Y` has a marked point, there is no morphism
from `X ⊔ Y` to `X`. -/
theorem isEmpty_hom_sum_left (X Y : Labeled Λ) (h : Y.toMarkedSurface.points.Nonempty) :
    IsEmpty (X.sum Y ⟶ X) :=
  ⟨fun f => by
    have h1 := card_points_eq_of_hom f
    have h2 := card_points_sum X Y
    have h3 := h.card_pos
    omega⟩

end Numbers

section Morphisms

variable {X X' Y Y' : Labeled Λ}

/-- **Disjoint union is an operation on the category of labelled marked surfaces**: the disjoint
union `f ⊔ g` of two morphisms of marked surfaces is a morphism from `X ⊔ Y` to `X' ⊔ Y'` exactly
when `f` is one from `X` to `X'` and `g` one from `Y` to `Y'`. -/
theorem exists_hom_sum_iff (f : Morphism X.toMarkedSurface X'.toMarkedSurface)
    (g : Morphism Y.toMarkedSurface Y'.toMarkedSurface) :
    (∃ h : X.sum Y ⟶ X'.sum Y', h.toMorphism = f.sum g) ↔
      (∃ f' : X ⟶ X', f'.toMorphism = f) ∧ ∃ g' : Y ⟶ Y', g'.toMorphism = g := by
  obtain ⟨c, s⟩ := f
  obtain ⟨d, t⟩ := g
  induction c using Quot.ind with | mk φ => ?_
  induction d using Quot.ind with | mk ψ => ?_
  constructor
  · rintro ⟨h, hh⟩
    have key := h.preservesLabels (φ.sum ψ) (by rw [hh]; rfl)
    exact ⟨⟨⟨⟨_, s⟩, Morphism.preservesLabels_of_mk φ rfl fun p =>
        key ⟨Sum.inl p.1, Finset.inl_mem_disjSum.2 p.2⟩⟩, rfl⟩,
      ⟨⟨⟨_, t⟩, Morphism.preservesLabels_of_mk ψ rfl fun p =>
        key ⟨Sum.inr p.1, Finset.inr_mem_disjSum.2 p.2⟩⟩, rfl⟩⟩
  · rintro ⟨⟨f, hf⟩, ⟨g, hg⟩⟩
    refine ⟨⟨⟨_, s + t⟩, Morphism.preservesLabels_of_mk (φ.sum ψ) rfl ?_⟩, rfl⟩
    rintro ⟨a | b, h⟩
    · exact f.preservesLabels φ (by rw [hf]) ⟨a, Finset.inl_mem_disjSum.1 h⟩
    · exact g.preservesLabels ψ (by rw [hg]) ⟨b, Finset.inr_mem_disjSum.1 h⟩

end Morphisms

section Spheres

variable {v w : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) (hw : w ≠ 0)

/-- **The example of the source: two labelled spheres.**  The disjoint union of the sphere with the
labels `a` and `b` at its poles and of the sphere with the labels `c` and `d` has four marked
points, and their labels are `a` and `b` on the first sphere and `c` and `d` on the second. -/
theorem label_labeledSphere_sum (a b c d : Λ) :
    ((labeledSphere hv hw a b).sum (labeledSphere hv hw c d)).toMarkedSurface.points.card = 4 ∧
      (∀ h, ((labeledSphere hv hw a b).sum (labeledSphere hv hw c d)).label
          ⟨Sum.inl sphereNorth, h⟩ = a) ∧
        (∀ h, ((labeledSphere hv hw a b).sum (labeledSphere hv hw c d)).label
          ⟨Sum.inl sphereSouth, h⟩ = b) ∧
          (∀ h, ((labeledSphere hv hw a b).sum (labeledSphere hv hw c d)).label
            ⟨Sum.inr sphereNorth, h⟩ = c) ∧
            ∀ h, ((labeledSphere hv hw a b).sum (labeledSphere hv hw c d)).label
              ⟨Sum.inr sphereSouth, h⟩ = d := by
  exact ⟨(card_points_sum _ _).trans (congrArg₂ (· + ·) card_spherePoles card_spherePoles),
    fun _ => if_pos rfl, fun _ => if_neg sphereNorth_ne_sphereSouth.symm, fun _ => if_pos rfl,
    fun _ => if_neg sphereNorth_ne_sphereSouth.symm⟩

/-- **The disjoint union changes with each label**: for different labels `a` and `b` there is no
morphism from the disjoint union of two spheres with the label `a` at all poles to the one in which
the south pole of the second sphere has the label `b`. -/
theorem isEmpty_hom_labeledSphere_sum {a b : Λ} (h : a ≠ b) :
    IsEmpty ((labeledSphere hv hw a a).sum (labeledSphere hv hw a a) ⟶
      (labeledSphere hv hw a a).sum (labeledSphere hv hw a b)) := by
  refine ⟨fun f => ?_⟩
  have hs : (Sum.inr sphereSouth : _ ⊕ _) ∈
      ((labeledSphere hv hw a a).sum (labeledSphere hv hw a b)).toMarkedSurface.points :=
    Finset.inr_mem_disjSum.2 (mem_spherePoles.2 (Or.inr rfl))
  have hb := (label_labeledSphere_sum hv hw a a a b).2.2.2.2 hs
  have hr : b ∈ Set.range ((labeledSphere hv hw a a).sum (labeledSphere hv hw a a)).label :=
    range_label_eq f ▸ ⟨_, hb⟩
  obtain ⟨⟨p | p, hp⟩, hpb⟩ := hr
  · exact h ((ite_self a).symm.trans hpb)
  · exact h ((ite_self a).symm.trans hpb)

end Spheres

end BordismB.LabeledUnionSanity

end

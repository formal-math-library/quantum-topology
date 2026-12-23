/-
Labelled codes of numbered plane diagrams.
-/
import Canon.Lemmas.Diagram.LabelledMovie
import Canon.Lemmas.Diagram.PlaneMovie
import Canon.Lemmas.Diagram.FramedOfPresents
import Canon.Lemmas.Diagram.PresentsPlanar
import Canon.Lemmas.Diagram.Presents

/-!
# Labelled codes of numbered plane diagrams

The components of a plane diagram are numbered; a code of the diagram forgets the numbering.  A
labelled code (`Diagram.PD.LabelledCode`) of a plane diagram whose components carry labels keeps
track of them: every component of the code carries the label of the curve that it is read off.

## Main definitions

* `Diagram.PlaneDiagram.IsCodeOf D ℓ X`: the labelled code `X` is a code of the plane diagram
  `D`, the component read off the curve `i` being labelled `ℓ i`.

## Main results

* `Diagram.PlaneDiagram.exists_isCodeOf`: every plane diagram with labelled components has a
  labelled code.
* `Diagram.PlaneDiagram.IsCodeOf.isPlanar`, `Diagram.PlaneDiagram.IsCodeOf.numComponents_eq`,
  `Diagram.PlaneDiagram.IsCodeOf.isDiagramOf`: a labelled code of a plane diagram is planar, has
  as many components as the diagram, and is a diagram of every link of which the plane diagram is
  one.
-/

open scoped Manifold ContDiff

namespace Diagram

namespace PlaneDiagram

variable {ι : Type*} {n : ℕ}

/-- The labelled code `X` is a code of the plane diagram `D` whose `i`-th curve carries the label
`ℓ i`: the darts of the code can be placed on the curves of `D` as in `Diagram.PD.IsMarking`, a
dart placed on the curve `i` lies on a component labelled `ℓ i`, and the labels of the code are
the labels of the curves; so the components of the code without crossings are labelled by the
curves without crossings. -/
def IsCodeOf (D : PlaneDiagram n) (ℓ : Fin n → ι) (X : PD.LabelledCode ι) : Prop :=
  ∃ (comp : X.code.Dart → Fin n) (par : X.code.Dart → ℝ),
    X.code.IsMarking X.orient D comp par ∧ (∀ d, X.dartLabel d = ℓ (comp d)) ∧
      Set.range X.label = Set.range ℓ

variable {D : PlaneDiagram n} {ℓ : Fin n → ι} {X : PD.LabelledCode ι}

/-- A labelled code of a plane diagram is a code of the diagram. -/
theorem IsCodeOf.presents (h : D.IsCodeOf ℓ X) : X.code.Presents X.orient D := by
  obtain ⟨comp, par, hm, -⟩ := h
  exact ⟨comp, par, hm⟩

/-- A labelled code of a plane diagram is planar. -/
theorem IsCodeOf.isPlanar (h : D.IsCodeOf ℓ X) : X.code.IsPlanar :=
  h.presents.isPlanar

/-- A labelled code of a plane diagram with `n` curves has `n` components. -/
theorem IsCodeOf.numComponents_eq (h : D.IsCodeOf ℓ X) : X.code.numComponentsB = n :=
  h.presents.numComponents_eq

/-- The labels of a labelled code of a plane diagram are the labels of the curves. -/
theorem IsCodeOf.range_label (h : D.IsCodeOf ℓ X) : Set.range X.label = Set.range ℓ := by
  obtain ⟨comp, par, -, -, hr⟩ := h
  exact hr

/-- A labelled code of a plane diagram of a link is a diagram of the link. -/
theorem IsCodeOf.isDiagramOf (h : D.IsCodeOf ℓ X)
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hL : D.IsDiagramOf L) : X.code.IsDiagramOf X.orient L :=
  ⟨D, h.presents, hL⟩

/-- Every plane diagram whose curves carry different labels has a labelled code. -/
theorem exists_isCodeOf (D : PlaneDiagram n) {ℓ : Fin n → ι} (hℓ : Function.Injective ℓ) :
    ∃ X : PD.LabelledCode ι, D.IsCodeOf ℓ X := by
  obtain ⟨P, o, comp, par, hm⟩ := PD.exists_presents D
  obtain ⟨e, he⟩ := hm.exists_componentEquiv
  refine ⟨⟨P, o, ℓ ∘ e, hℓ.comp e.injective⟩, comp, par, hm, fun d => congrArg ℓ (he d), ?_⟩
  exact e.surjective.range_comp ℓ

/-- The components of a labelled code of a plane diagram correspond to the curves of the
diagram, by a bijection that carries the labels and the places of the darts. -/
theorem IsCodeOf.exists_equiv (h : D.IsCodeOf ℓ X) (hℓ : Function.Injective ℓ) :
    ∃ e : X.code.Component ≃ Fin n, ∀ C, X.label C = ℓ (e C) := by
  have hr := h.range_label
  have hsurj : ∀ C, ∃ i, ℓ i = X.label C := fun C => by
    have : X.label C ∈ Set.range ℓ := hr ▸ Set.mem_range_self C
    exact this
  choose f hf using hsurj
  have hinj : Function.Injective f := fun C C' hCC' =>
    X.label_injective (by rw [← hf C, ← hf C', hCC'])
  have hsur : Function.Surjective f := fun i => by
    have : ℓ i ∈ Set.range X.label := hr ▸ Set.mem_range_self i
    obtain ⟨C, hC⟩ := this
    exact ⟨C, hℓ ((hf C).trans hC)⟩
  exact ⟨Equiv.ofBijective f ⟨hinj, hsur⟩, fun C => (hf C).symm⟩

end PlaneDiagram

end Diagram

/-
The diffeomorphisms that give morphisms of labelled marked surfaces.
-/
import Canon.Bordism.LabeledMarkedSurface

/-!
# Morphisms of labelled marked surfaces

A morphism of labelled marked surfaces is an isotopy class of diffeomorphisms with an integer, and
all diffeomorphisms of the class respect the labels.  It is enough that one of them does.

## Main result

* `BordismB.MarkedSurface.Labeled.exists_hom_iff`
-/

namespace BordismB.MarkedSurface

/-- **A diffeomorphism of marked surfaces gives a morphism** of labelled marked surfaces if and only
if it carries each marked point to one with the same label. -/
theorem Labeled.exists_hom_iff {Λ : Type*} {X Y : Labeled Λ}
    (φ : Morphism.MarkedDiffeo X.toMarkedSurface Y.toMarkedSurface) (s : ℤ) :
    (∃ f : Labeled.category.Hom X Y, Labeled.Hom.toMorphism f = ⟨Quot.mk _ φ, s⟩) ↔
      ∀ p : X.toMarkedSurface.points,
        Y.label ⟨φ.1 p, (φ.2.apply_mem_points_iff p).2 p.2⟩ = X.label p := by
  refine ⟨fun ⟨f, hf⟩ p => ?_, fun h => ⟨⟨_, Morphism.preservesLabels_of_mk φ rfl h⟩, rfl⟩⟩
  exact Labeled.Hom.preservesLabels f φ (congrArg Morphism.isotopyClass hf).symm p

end BordismB.MarkedSurface

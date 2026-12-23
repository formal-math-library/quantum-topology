/-
The vanishing of the contact class of an overtwisted contact structure: proof.
-/
import Canon.HeegaardFloer.Contact.Statements
import Canon.Lemmas.FurtherProofs.ContactClass.Diagram.Proofs.Existence
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.NullTotalClass
import Canon.Lemmas.FurtherProofs.ContactClass.Pinned.Proofs.Boundary
import Canon.Lemmas.FurtherProofs.ContactClass.Proofs.Overtwisted

/-!
# Overtwisted contact structures have vanishing contact class

## Main results

* `HeegaardFloer.isBoundaryGenerator_of_isOvertwisted_proved`.
-/

open scoped Manifold ContDiff

-- The complex numbers are a normed ring through their field structure, as in the statement.
attribute [local instance 10] CommCStarAlgebra.toNormedCommRing

namespace HeegaardFloer

open FurtherProofs.ContactClass

/-- **Overtwisted contact structures have vanishing contact class.**

Route: departs from the proof of Ozsváth and Szabó, who take an open book with a left-handed trefoil
summand and so use naturality under connected sums, the homology of the trefoil, Giroux's
correspondence and Eliashberg's classification.  Of these only one half of Giroux's correspondence
is used here, the existence of a supporting open book (`ContactOpenBook.exists_supportingOpenBook`),
for a contact diagram (`exists_isContactDiagram`).  For the vanishing the open book of the given
diagram is kept, with smooth strips (`exists_isStripBook`).  The boundary of an overtwisted disc is
moved to a knot that is threaded through the book, with a field along which its push is
null-homotopic off the knot (`exists_isThreadedKnot`).  Half twists of the book put the knot on a
page, and moves of Heegaard diagrams carry the classes on the distinguished generator along
(`IsStripBook.exists_shareClasses`).  An annulus of the page about such a knot is also a part of a
page of another open book (`IsStripBook.exists_isParted`), which has a diagram with no generator
there (`HasNullKnot.ae_exists_related`), and so the classes are zero.  `IsKnotBook.hasNullClass`
puts these steps together, and for generic paths it says that the generator is a boundary
(`holdsForGenericPath_isBoundaryGenerator`).

Over the integers the same half twists and the same moves lead to the diagram without a generator
there.  The moves restrict to the complexes on the generators through the middles of the strips, and
the distinguished generator spans the homology of such a complex, so its class is zero for every
system of orientations (`isNullGenerator_of_isOvertwisted`). -/
theorem isBoundaryGenerator_of_isOvertwisted_proved
    (Y : Type) [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    (o : Manifold.Orientation (𝓡 3) Y)
    (α : (x : Y) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
    (hα : Manifold3.IsContactForm o α) (hot : Manifold3.IsOvertwisted α) :
    (∃ (D : AnalyticDiagram (-o))
        (x : ↥(torus (Set.range ∘ D.lower) ∩ torus (Set.range ∘ D.upper))),
      Manifold3.IsAdmissibleDiagram (D.lowerBody ∩ D.upperBody)
          (fun i => D.inclusion ∘ D.lower i) (fun i => D.inclusion ∘ D.upper i)
          {D.inclusion D.basepoint} ∧
        IsContactDiagram o α D x) ∧
    ∀ (D : AnalyticDiagram (-o))
      (x : ↥(torus (Set.range ∘ D.lower) ∩ torus (Set.range ∘ D.upper))),
      Manifold3.IsAdmissibleDiagram (D.lowerBody ∩ D.upperBody)
        (fun i => D.inclusion ∘ D.lower i) (fun i => D.inclusion ∘ D.upper i)
        {D.inclusion D.basepoint} →
      IsContactDiagram o α D x →
      letI := SymmetricProductSpace.holomorphicStructure D.Surface (D.genus + 1 - 1)
      Nonempty D.Orientations ∧ D.HoldsForGenericPath fun
        (J : ℝ → ∀ y : SymmetricProductSpace D.Surface (D.genus + 1 - 1),
          TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) y →L[ℝ]
            TangentSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) y) =>
        (∀ or : D.Orientations,
          IsGeneratorClass
            (⟨x, trivial⟩ :
              (Set.univ : Set ↥(torus (Set.range ∘ D.lower) ∩ torus (Set.range ∘ D.upper))))
            (0 : D.integralHomology or J ⟨{0}, Or.inl rfl⟩ Set.univ)) ∧
        IsBoundaryGenerator (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.basepoint J x :=
  ⟨exists_isContactDiagram hα, fun D _ hadm hx => ⟨D.nonempty_orientations,
    AnalyticDiagram.holdsForGenericPath_and
      (holdsForGenericPath_isGeneratorClass_zero hx hadm fun _ _ _ hy =>
        isNullGenerator_of_isOvertwisted hot hy)
      (holdsForGenericPath_isBoundaryGenerator hx hadm fun _ _ _ hy _ _ he =>
        eq_zero_of_isOvertwisted hot hy he)⟩⟩

end HeegaardFloer

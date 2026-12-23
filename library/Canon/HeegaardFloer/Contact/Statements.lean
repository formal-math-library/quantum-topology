/-
The vanishing of the contact class of an overtwisted contact structure: statement.
-/
import Canon.Geometry.Manifold.SymmetricProduct.HolomorphicStructure
import Canon.HeegaardFloer.ContactClass
import Canon.HeegaardFloer.IntegralHomology

/-!
# Overtwisted contact structures have vanishing contact class

The contact class is formed in `ĤF(-Y)`, summed over all `Spin^c` structures, from a supporting open
book and a basis of arcs of a page: over the integers, where it is determined up to sign, and over
the field with two elements.

## Main statement

* `HeegaardFloer.isBoundaryGenerator_of_isOvertwisted`: for an overtwisted structure the
  distinguished generator of such a diagram is null-homologous, with either coefficients.
-/

open scoped Manifold ContDiff

namespace HeegaardFloer

/-- **Overtwisted contact structures have vanishing contact class.**  Let `Y` be a closed
connected oriented three-manifold and `ξ = ker α` a positive overtwisted contact structure.  The
structure has an admissible diagram of `-Y` with a distinguished generator, from a supporting
open book and a basis of arcs of a page.  Every such diagram has coherent systems of orientations,
and for a generic path of almost complex structures the generator is a cycle whose class in `ĤF(-Y)`
is zero, over the integers for every such system and over the field with two elements.

Catalogue: qt-thm-w-overtwisted-contact-structures-have-vanishing-oz
Convention: the class is stated for every choice of open book, arcs and admissible diagram, and the existence of one is part of the statement; admissible means for all `Spin^c` structures; over ℤ a class is zero just if its negative is, so no sign is chosen.
First proved or stated (we believe): Ozsváth, Szabó (2002), Heegaard Floer homologies and contact structures. -/
theorem isBoundaryGenerator_of_isOvertwisted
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
  sorry

end HeegaardFloer

import Canon.AlgebraicTopology.Spectrum.Diagram.Level

namespace PositiveGeneratingSetsWidening

open CategoryTheory HomotopicalAlgebra.DiagramSpace

/-- On unbased graded spaces `Discrete ℕ ⥤ TopCat`: `F_1(∂𝔻⁰ → 𝔻⁰)` lies in `F⁺I` and
`F_1(i₀ : 𝔻⁰ → 𝔻⁰ × I)` in `F⁺J`, and for every space `A` the level `0` of `F_1(A)` is empty, so
the objects are not levelwise based and MMSS's standing assumption (`D`-spectra) fails of them. -/
theorem graded_positiveGeneratingSets :
    positiveGeneratingQCofibrations
        (fun n => (evaluation (Discrete ℕ) TopCat.{0}).obj ⟨n⟩)
        (fun n => evaluationLeftAdjoint TopCat.{0} (⟨n⟩ : Discrete ℕ))
        (fun n => evaluationAdjunctionRight TopCat.{0} (⟨n⟩ : Discrete ℕ))
        ((evaluationLeftAdjoint TopCat.{0} (⟨1⟩ : Discrete ℕ)).map
          (TopCat.diskBoundaryInclusion.{0} 0)) ∧
      positiveGeneratingAcyclicQCofibrations
        (fun n => (evaluation (Discrete ℕ) TopCat.{0}).obj ⟨n⟩)
        (fun n => evaluationLeftAdjoint TopCat.{0} (⟨n⟩ : Discrete ℕ))
        (fun n => evaluationAdjunctionRight TopCat.{0} (⟨n⟩ : Discrete ℕ))
        ((evaluationLeftAdjoint TopCat.{0} (⟨1⟩ : Discrete ℕ)).map
          (TopCat.diskCylinderInclusion.{0} 0)) ∧
      ∀ A : TopCat.{0},
        IsEmpty (((evaluationLeftAdjoint TopCat.{0} (⟨1⟩ : Discrete ℕ)).obj A).obj ⟨0⟩) := by
  refine ⟨⟨1, Nat.one_pos, ⟨⟨0⟩⟩⟩, ⟨1, Nat.one_pos, ⟨⟨0⟩⟩⟩, fun A => ⟨fun z => ?_⟩⟩
  obtain ⟨i, -⟩ := (TopCat.sigmaIsoSigma.{0, 0}
    (fun _ : (⟨1⟩ : Discrete ℕ) ⟶ ⟨0⟩ => A)).hom.hom z
  exact absurd (Discrete.eq_of_hom i) one_ne_zero

end PositiveGeneratingSetsWidening

import Canon.AlgebraicTopology.Spectrum.Diagram.Level

namespace GeneratingSetsWidening

open CategoryTheory HomotopicalAlgebra.DiagramSpace

/-- Over `D = Discrete Bool` with `skD = {true}`: `F_true(∂𝔻⁰ → 𝔻⁰)` lies in `FI` and
`F_true(i₀ : 𝔻⁰ → 𝔻⁰ × I)` in `FJ`, and `{true}` meets no object isomorphic to `false`, so it is
no skeleton of `D` and MMSS's standing assumption fails of it. -/
theorem bool_true_generatingSets :
    generatingQCofibrations (fun d : Bool => (evaluation (Discrete Bool) TopCat.{0}).obj ⟨d⟩)
        {true} (fun d => evaluationLeftAdjoint TopCat.{0} (⟨d⟩ : Discrete Bool))
        (fun d => evaluationAdjunctionRight TopCat.{0} (⟨d⟩ : Discrete Bool))
        ((evaluationLeftAdjoint TopCat.{0} (⟨true⟩ : Discrete Bool)).map
          (TopCat.diskBoundaryInclusion.{0} 0)) ∧
      generatingAcyclicQCofibrations
        (fun d : Bool => (evaluation (Discrete Bool) TopCat.{0}).obj ⟨d⟩)
        {true} (fun d => evaluationLeftAdjoint TopCat.{0} (⟨d⟩ : Discrete Bool))
        (fun d => evaluationAdjunctionRight TopCat.{0} (⟨d⟩ : Discrete Bool))
        ((evaluationLeftAdjoint TopCat.{0} (⟨true⟩ : Discrete Bool)).map
          (TopCat.diskCylinderInclusion.{0} 0)) ∧
      ¬ ∀ d : Discrete Bool, ∃ d' : Discrete Bool,
        d'.as ∈ ({true} : Set Bool) ∧ Nonempty (d ≅ d') := by
  refine ⟨⟨true, Set.mem_singleton _, ⟨⟨0⟩⟩⟩, ⟨true, Set.mem_singleton _, ⟨⟨0⟩⟩⟩, fun h => ?_⟩
  obtain ⟨d', hd', ⟨e⟩⟩ := h ⟨false⟩
  exact Bool.false_ne_true ((Discrete.eq_of_hom e.hom).trans (Set.mem_singleton_iff.1 hd'))

/-- The printed case back: over `D = Discrete Bool` with `skD = Set.univ`, a skeleton of `D`,
`FI` holds `F_false(∂𝔻⁰ → 𝔻⁰)` too, and `Set.univ` meets every isomorphism class. -/
theorem bool_univ_generatingQCofibrations :
    generatingQCofibrations (fun d : Bool => (evaluation (Discrete Bool) TopCat.{0}).obj ⟨d⟩)
        Set.univ (fun d => evaluationLeftAdjoint TopCat.{0} (⟨d⟩ : Discrete Bool))
        (fun d => evaluationAdjunctionRight TopCat.{0} (⟨d⟩ : Discrete Bool))
        ((evaluationLeftAdjoint TopCat.{0} (⟨false⟩ : Discrete Bool)).map
          (TopCat.diskBoundaryInclusion.{0} 0)) ∧
      ∀ d : Discrete Bool, ∃ d' : Discrete Bool,
        d'.as ∈ (Set.univ : Set Bool) ∧ Nonempty (d ≅ d') :=
  ⟨⟨false, Set.mem_univ _, ⟨⟨0⟩⟩⟩, fun d => ⟨d, Set.mem_univ _, ⟨Iso.refl d⟩⟩⟩

end GeneratingSetsWidening

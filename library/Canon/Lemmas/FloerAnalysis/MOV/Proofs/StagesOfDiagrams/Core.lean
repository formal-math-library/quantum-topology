/-
Definitions and first lemmas: diagrams of a manifold as stages.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.KnotDiagramPlaced
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.Stages

/-!
# Diagrams of a manifold as stages: definitions and first lemmas

## Main definitions

* `FloerAnalysis.MOV.Stage.ofDiagram`: the stage of a diagram of the manifold.
-/

noncomputable section

open Set Function Metric Topology Canon
open scoped Manifold ContDiff

namespace FloerAnalysis.MOV

variable {M : Canon.ClosedOrientedManifold 3} {D D' : PointedDiagram}
  {H₁ H₂ H₁' H₂' : Set M.carrier} {ι : D.Surface → M.carrier} {ι' : D'.Surface → M.carrier}

/-- A diagram of the manifold is placed at the interior of its lower handlebody. -/
theorem isPlaced_of_isComplexHeegaardDiagram
    (hD : HeegaardFloer.IsComplexHeegaardDiagram (_root_.Manifold.Orientation.ofOther M.orientation)
      D.genus D.k H₁ H₂ (fun i => ι ∘ D.lower (Fin.cast D.genus_add_k_sub_one i))
      (fun i => ι ∘ D.upper (Fin.cast D.genus_add_k_sub_one i)) (ι ∘ D.w) ι) :
    IsPlaced D ∅ (interior H₁) ι := by
  have h := hD.complexStructure
  obtain ⟨hcl, hfr⟩ := closure_interior_fst h.isHeegaardSplitting
  have hU : (interior H₁)ᶜ = H₂ := by
    rw [interior_fst_eq h.isHeegaardSplitting, compl_compl]
  refine ⟨h.isEmbedding, h.contMDiff, h.injective_mfderiv, h.range_eq.trans hfr.symm,
    isPositiveFrame_of_isSurfaceComplexStructure h, fun i => ?_, fun i => ?_⟩
  · obtain ⟨F, hF, hFA, -, hFe⟩ :=
      hD.isPointed.lower_bounds (Fin.cast D.genus_add_k_sub_one.symm i)
    refine ⟨⟨F, hF.continuous⟩, ?_, fun ζ u hu => ?_⟩
    · rw [hcl, sdiff_empty]
      exact hFA
    · simpa using hFe ζ u hu
  · obtain ⟨F, hF, hFA, -, hFe⟩ :=
      hD.isPointed.upper_bounds (Fin.cast D.genus_add_k_sub_one.symm i)
    refine ⟨⟨F, hF.continuous⟩, ?_, fun ζ u hu => ?_⟩
    · rw [hU, sdiff_empty]
      exact hFA
    · simpa using hFe ζ u hu

/-- The stage of a diagram of the manifold on its Heegaard surface. -/
def Stage.ofDiagram (hk : D.k = 1)
    (hD : HeegaardFloer.IsComplexHeegaardDiagram (_root_.Manifold.Orientation.ofOther M.orientation)
      D.genus D.k H₁ H₂ (fun i => ι ∘ D.lower (Fin.cast D.genus_add_k_sub_one i))
      (fun i => ι ∘ D.upper (Fin.cast D.genus_add_k_sub_one i)) (ι ∘ D.w) ι) : Stage M where
  diagram := D
  k_eq_one := hk
  side := interior H₁
  isOpen_side := isOpen_interior
  map := ι
  placed := isPlaced_of_isComplexHeegaardDiagram hD

end FloerAnalysis.MOV

end

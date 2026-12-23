/-
Vanishing differentials by joining systems of circles.
-/
import Canon.Lemmas.FloerAnalysis.HAT.DiagramCurves
import Canon.Lemmas.FloerAnalysis.INV.Chain
import Canon.Lemmas.FloerAnalysis.INV.GenusZero
import Canon.Lemmas.FloerAnalysis.MOV.AdmissibleIsotopy
import Canon.Lemmas.FloerAnalysis.MOV.DiagramsJoined

/-!
# Diagrams with as many classes as generators

A finite complex whose homology has as many dimensions as it has generators has zero differential.
So when the systems of circles of an admissible diagram with one basepoint are joined off the
basepoint with those of one whose differential vanishes, and the two have as many generators,
the first differential vanishes too: along the moves the homology does not change.

## Main results

* `FloerAnalysis.Surgery.eq_zero_of_card_le_finrank`: the complex.
* `FloerAnalysis.Surgery.holdsForGenericPath_hatDifferential_eq_zero`: the diagrams.
-/

open Set Function Module HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Surgery

/-- A finite complex whose homology has at least as many dimensions as it has generators has
zero differential. -/
theorem eq_zero_of_card_le_finrank {G : Type*} [Finite G]
    {δ : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)}
    (h : Nat.card G ≤ finrank (ZMod 2) (differentialHomology δ)) : δ = 0 := by
  have := Fintype.ofFinite G
  have hG : Nat.card G = finrank (ZMod 2) (G →₀ ZMod 2) := by
    rw [Nat.card_eq_fintype_card, finrank_finsupp_self]
  refine LinearMap.ker_eq_top.1 (Submodule.eq_top_of_finrank_eq
    (le_antisymm (Submodule.finrank_le _) ?_))
  rw [← hG]
  exact h.trans (LinearMap.finrank_le_finrank_of_surjective (homologyMk_surjective δ))

variable {D D₀ : PointedDiagram}

/-- **A vanishing differential spreads along joined systems** to diagrams with as many
generators. -/
theorem holdsForGenericPath_hatDifferential_eq_zero (I : BP.MoveInputs) (hk : D.k = 1)
    (hk₀ : D₀.k = 1) (hd : D.d = D₀.d) (hD : D.IsAdmissible) (hD₀ : D₀.IsAdmissible)
    (φ : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D₀.Surface) (hφ : IsOrientationPreservingOn φ univ)
    (hw : φ '' range D.w = range D₀.w)
    (hl : MOV.SystemsJoined (range D₀.w) (fun i => φ ∘ D.lower i)
      fun i => D₀.lower (Fin.cast hd i))
    (hu : MOV.SystemsJoined (range D₀.w) (fun i => φ ∘ D.upper i)
      fun i => D₀.upper (Fin.cast hd i))
    (hcard : Nat.card D.Generator = Nat.card D₀.Generator) (A₀ : AnalyticData D₀)
    (h₀ : A₀.HoldsForGenericPath fun J => D₀.hatDifferential J = 0) (A : AnalyticData D) :
    A.HoldsForGenericPath fun J => D.hatDifferential J = 0 := by
  have : Finite D.Generator := D.finite_generator
  have : Finite D₀.Generator := D₀.finite_generator
  have hj : D.AreJoinedByAdmissibleMoves ∅ D₀ ∅ :=
    MOV.areJoined_of_diffeomorph hk hk₀ hd hD hD₀ (fun i => disjoint_empty _)
      (fun i => disjoint_empty _) (fun i => disjoint_empty _) (fun i => disjoint_empty _) φ hφ hw
      (image_empty _) (MOV.exists_admissiblePartner hk₀ finite_empty)
      (by simpa using hl) (by simpa using hu)
  have hV : A₀.HoldsForGenericPath fun J => Nonempty (hatFloerHomology (range ∘ D₀.lower)
      (range ∘ D₀.upper) D₀.w J ≃ₗ[ZMod 2] (D₀.Generator →₀ ZMod 2)) := by
    obtain ⟨G, hG, hGd, h⟩ := h₀
    exact ⟨G, hG, hGd, fun J hJ => (congrArg (fun X : ModuleCat (ZMod 2) =>
      Nonempty (X ≃ₗ[ZMod 2] (D₀.Generator →₀ ZMod 2)))
        (INV.hatFloerHomology_diagram_eq D₀ J.1)).mpr
          (INV.nonempty_differentialHomology_zero (h J hJ))⟩
  obtain ⟨G, hG, hGd, h⟩ := INV.holdsForGenericPath_homology_of_joined I hj A A₀ hV
  refine ⟨G, hG, hGd, fun J hJ => eq_zero_of_card_le_finrank ?_⟩
  obtain ⟨e⟩ := (congrArg (fun X : ModuleCat (ZMod 2) =>
    Nonempty (X ≃ₗ[ZMod 2] (D₀.Generator →₀ ZMod 2)))
      (INV.hatFloerHomology_diagram_eq D J.1)).mp (h J hJ)
  have := Fintype.ofFinite D₀.Generator
  rw [e.finrank_eq, finrank_finsupp_self, hcard, Nat.card_eq_fintype_card]

end FloerAnalysis.Surgery

end

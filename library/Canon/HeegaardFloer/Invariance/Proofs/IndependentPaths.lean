/-
The invariance of Heegaard Floer homology with independent generic sets of paths.
-/
import Canon.Lemmas.HeegaardFloer.Invariance.Proofs.FromSteps

/-!
# Independent generic sets of paths

The statement of invariance chooses one generic set of paths for each diagram, so that every pair
of paths from the two sets gives isomorphic homologies.  It follows from the nested form, for a
generic path of the first and then a generic path of the second: two generic paths of the first
are compared through a path of the second generic for both.  So the theorem of Ozsváth and Szabó,
*Holomorphic disks and topological invariants for closed three-manifolds*, Theorem 1.1, follows
from its behaviour under one step between stages.

## Main results

* `HeegaardFloer.AnalyticDiagram.exists_sets_of_nested`: generic sets from the nested form.
* `HeegaardFloer.exists_linearEquiv_homology_independentPaths`: invariance from one step.
-/

open scoped Manifold ContDiff Polynomial
open Set FloerAnalysis

noncomputable section

namespace HeegaardFloer

namespace AnalyticDiagram

variable {M M' : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [TopologicalSpace M'] [T2Space M']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M']
  {o : Manifold.Orientation (𝓡 3) M} {o' : Manifold.Orientation (𝓡 3) M'}
  {D : AnalyticDiagram o} {D' : AnalyticDiagram o'}
  {R : D.StructurePath → D'.StructurePath → Prop}

/-- **Generic sets from the nested form**: a relation that holds for a generic first path and then
a generic second one holds for all pairs from two generic sets, once it is transitive through a
common second path. -/
theorem exists_sets_of_nested
    (htrans : ∀ J J₀ K K', R J K → R J₀ K → R J₀ K' → R J K')
    (h : D.HoldsForGenericPath fun J => D'.HoldsForGenericPath fun J' => R J J') :
    ∃ (P : D.StructurePath → Prop) (P' : D'.StructurePath → Prop),
      D.HoldsForGenericPath P ∧ D'.HoldsForGenericPath P' ∧ ∀ J J', P J → P' J' → R J J' := by
  obtain ⟨J₀, hJ₀⟩ := AnalyticBridge.exists_of_holdsForGenericPath h
  refine ⟨_, _, h, hJ₀, fun J J' hJ hJ' => ?_⟩
  obtain ⟨K, hK, hK₀⟩ :=
    AnalyticBridge.exists_of_holdsForGenericPath (holdsForGenericPath_and hJ hJ₀)
  exact htrans J J₀ K J' hK hK₀ hJ'

end AnalyticDiagram

/-- **Invariance with independent generic sets from one step**: the conclusion of the theorem,
granted that every step of a chain of stages matches the systems with isomorphic homologies. -/
theorem exists_linearEquiv_homology_independentPaths
    {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {o : Manifold.Orientation (𝓡 3) Y} {f : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) Y}
    (hstep : ∀ A B : AnalyticDiagram o,
      IsStageStep { carrier := Y, orientation := o.toOther } f s A B →
        HaveMatchedHomologies A B f s)
    {Y' : Type} [TopologicalSpace Y'] [T2Space Y'] [CompactSpace Y']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
    {o' : Manifold.Orientation (𝓡 3) Y'} (Φ : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y') (hΦ : o.Preserves o' Φ)
    {s' : Manifold.VectorFieldClass (𝓡 3) Y'} (hs : IsCarriedBy Φ s s')
    {D : AnalyticDiagram o} {D' : AnalyticDiagram o'} (hg : 0 < D.genus) (hg' : 0 < D'.genus)
    (hD : D.IsAdmissibleFor f s) (hD' : D'.IsAdmissibleFor f s') :
    Nonempty D.Orientations ∧
    (Set.Nonempty (α := ↥(torus (Set.range ∘ D.lower) ∩ torus (Set.range ∘ D.upper)))
        (D.spinGenerators s) →
      (∀ or or₂ : D.Orientations, ∃! δ : C(Y, Circle) →* ℤˣ,
        AnalyticDiagram.HasOrientationDifference or or₂ (D.spinGenerators s) δ) ∧
      (∀ (or : D.Orientations) (δ : C(Y, Circle) →* ℤˣ), ∃ or₂ : D.Orientations,
        AnalyticDiagram.HasOrientationDifference or or₂ (D.spinGenerators s) δ) ∧
      ∀ or or₂ : D.Orientations, D.AreEquivalent or or₂ (D.spinGenerators s) ↔
        AnalyticDiagram.HasOrientationDifference or or₂ (D.spinGenerators s) 1) ∧
    (∃ match' : D.Orientations → D'.Orientations,
      (Set.Nonempty (α := ↥(torus (Set.range ∘ D.lower) ∩ torus (Set.range ∘ D.upper)))
        (D.spinGenerators s) →
        ∀ (or or₂ : D.Orientations) (δ : C(Y, Circle) →* ℤˣ),
          AnalyticDiagram.HasOrientationDifference or or₂ (D.spinGenerators s) δ →
          AnalyticDiagram.HasOrientationDifference (match' or) (match' or₂) (D'.spinGenerators s')
            (δ.comp (ContinuousMap.compMonoidHom' ⟨Φ, Φ.continuous⟩))) ∧
      ∃ (P : (ℝ → SymmetricProductSpace D.Surface (D.genus + 1 - 1) →
          (Fin (D.genus + 1 - 1) → ℂ) →L[ℝ] Fin (D.genus + 1 - 1) → ℂ) → Prop)
        (P' : (ℝ → SymmetricProductSpace D'.Surface (D'.genus + 1 - 1) →
          (Fin (D'.genus + 1 - 1) → ℂ) →L[ℝ] Fin (D'.genus + 1 - 1) → ℂ) → Prop),
        D.HoldsForGenericPath P ∧ D'.HoldsForGenericPath P' ∧
        ∀ J J', P J → P' J' →
          Nonempty (D.homology J f (D.spinGenerators s) ≃ₗ[(ZMod 2)[X]]
            D'.homology J' f (D'.spinGenerators s')) ∧
          ∀ or : D.Orientations,
            Nonempty (D.integralHomology or J f (D.spinGenerators s) ≃ₗ[ℤ[X]]
              D'.integralHomology (match' or) J' f (D'.spinGenerators s'))) ∧
    ∀ or or₂ : D.Orientations, D.AreEquivalent or or₂ (D.spinGenerators s) →
      ∃ P : (ℝ → SymmetricProductSpace D.Surface (D.genus + 1 - 1) →
          (Fin (D.genus + 1 - 1) → ℂ) →L[ℝ] Fin (D.genus + 1 - 1) → ℂ) → Prop,
        D.HoldsForGenericPath P ∧
        ∀ J J₂, P J → P J₂ →
          Nonempty (D.integralHomology or J f (D.spinGenerators s) ≃ₗ[ℤ[X]]
            D.integralHomology or₂ J₂ f (D.spinGenerators s)) := by
  obtain ⟨hne, htor, ⟨m, hm, hiso⟩, heq⟩ :=
    exists_linearEquiv_homology_of_stageSteps hstep Φ hΦ hs hg hg' hD hD'
  refine ⟨hne, htor, ⟨m, hm, AnalyticDiagram.exists_sets_of_nested ?_ hiso⟩, fun or or₂ he => ?_⟩
  · rintro J J₀ K K' ⟨⟨a⟩, ha⟩ ⟨⟨b⟩, hb⟩ ⟨⟨c⟩, hc⟩
    exact ⟨⟨a.trans (b.symm.trans c)⟩, fun or => (ha or).elim fun a => (hb or).elim fun b =>
      (hc or).map fun c => a.trans (b.symm.trans c)⟩
  · obtain ⟨P, P₂, hP, hP₂, h⟩ := AnalyticDiagram.exists_sets_of_nested
      (fun J J₀ K K' ⟨a⟩ ⟨b⟩ ⟨c⟩ => ⟨a.trans (b.symm.trans c)⟩) (heq or or₂ he)
    exact ⟨_, AnalyticDiagram.holdsForGenericPath_and hP hP₂,
      fun J J₂ hJ hJ₂ => h J J₂ hJ.1 hJ₂.2⟩

end HeegaardFloer

end

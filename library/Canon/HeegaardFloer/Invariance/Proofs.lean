/-
Proof of the topological invariance of Heegaard Floer homology.
-/
import Canon.HeegaardFloer.Invariance.Proofs.IndependentPaths
import Canon.HeegaardFloer.Invariance.Statements
import Canon.Lemmas.FloerTheory.HFInvariance.Finger.Proofs.GuardedFinger
import Canon.Lemmas.FloerTheory.HFInvariance.Isotopy.Proofs.IsotopicMatched
import Canon.Lemmas.FloerTheory.HFInvariance.Proofs.BendSteps
import Canon.Lemmas.FloerTheory.HFInvariance.Proofs.DiagramData
import Canon.Lemmas.FloerTheory.HFInvariance.Proofs.SameStage
import Canon.Lemmas.FloerTheory.Invariance.Dual.Proofs.ThinExitLower
import Canon.Lemmas.FloerTheory.Invariance.Slide.Proofs.ThinExit
import Canon.Lemmas.HeegaardFloer.Invariance.Proofs.StepCases
import Canon.Lemmas.Manifold.Orientation.Diffeomorph

/-!
# Topological invariance of Heegaard Floer homology, proved

Admissible diagrams are joined by steps between stages, and every step matches the systems of
orientations with isomorphic homologies in each of the four flavours.

## Main results

* `FloerTheory.haveMatchedHomologies_of_step`: one step.
* `HeegaardFloer.exists_linearEquiv_homology_of_diffeomorph_proved`: the invariance.
-/

open Set Function Canon HeegaardFloer FloerAnalysis FloerAnalysis.MOV
open scoped Manifold ContDiff Polynomial

noncomputable section

namespace FloerTheory

variable {M : Canon.ClosedOrientedManifold 3} [ConnectedSpace M.carrier] {f : Flavour}
  {s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier}
  {X Y : AnalyticDiagram (_root_.Manifold.Orientation.ofOther M.orientation)}

/-- **A step between stages matches homologies**, in every flavour. -/
theorem haveMatchedHomologies_of_step (h : IsStageStep M f s X Y) :
    HaveMatchedHomologies X Y f s :=
  have hiso := stageMatched_of_isotopic_of_guardedFingers
    (o := _root_.Manifold.Orientation.ofOther M.orientation) (f := f) (s := s)
    fun _ hC => isGuardedFingerInvariant_stageMatched hC
  haveMatchedHomologies_of_isStageStep
    (fun _ _ _ hX hY hXA hYA => haveMatchedHomologies_of_sameStage hX hY hXA hYA)
    (fun _ _ _ _ hX hY hXA hYB hAB => haveMatchedHomologies_of_isCircleStep hiso
      (fun C _ _ _ _ g g' hg hg' hl hs => stageMatched_of_isSmoothHandleslide (hiso C)
        (isThinSlideMatched _ f s hg.1) g g' hg hg' hl hs)
      (fun C _ _ _ _ g g' hg hg' hl hs => stageMatched_of_isSmoothHandleslide_lower (hiso C)
        (isThinLowerSlideMatched _ f s hg.1) g g' hg hg' hl hs) hX hY hXA hYB hAB)
    HFInvariance.haveMatchedHomologies_of_isBendStep h

end FloerTheory

namespace HeegaardFloer

-- the instances on `ℂ` with which the statement elaborates
attribute [local instance 2100] Real.normedCommRing
attribute [local instance 2000] Complex.instNormedField NormedField.toNormedCommRing
attribute [local instance 50] DivisionSemiring.toSemiring Semifield.toCommSemiring

/-- **Topological invariance of Heegaard Floer homology**, proved.

Route: Theorem 11.1 of Ozsváth and Szabó combines Proposition 7.2 (`reflTransGen_isStageStep`),
Theorem 6.1 (`haveMatchedHomologies_of_sameStage`,
`signedMatched_of_isPointedDiffeomorphism_of_admitsFlavour`), Theorem 7.3
(`FloerTheory.stageMatched_of_isotopic_of_guardedFingers`,
`FloerTheory.isGuardedFingerInvariant_stageMatched`), Theorem 9.5 (`FloerTheory.isThinSlideMatched`,
`FloerTheory.isThinLowerSlideMatched`, brought to thin slides by
`FloerTheory.stageMatched_of_isSmoothHandleslide` and its twin for the first system) and Theorems
10.1 and 10.2 (`FloerTheory.HFInvariance.haveMatchedHomologies_of_isBendStep`).  The systems of
orientations, their torsor and their correspondence come from
`exists_linearEquiv_homology_of_stageSteps`.  Departures: isotopies are cut into diffeotopies and
small guarded fingers, matched by triangle maps in place of continuation maps; weakly admissible
diagrams are treated directly in each flavour, not through Lemma 5.8 and Theorem 7.5; and the
generic sets of paths of the two diagrams are made independent by
`AnalyticDiagram.exists_sets_of_nested`, and that of the first is fixed before the second by
comparing the first with itself.  Data exist over every diagram by
`FloerTheory.exists_analyticDiagram_of_isComplexHeegaardDiagram`: a complex structure generic for the
crossings, after Lemma 3.13. -/
theorem exists_linearEquiv_homology_of_diffeomorph_proved
    (Y : Type) [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    (Y' : Type) [TopologicalSpace Y'] [T2Space Y'] [CompactSpace Y'] [ConnectedSpace Y']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
    (o : Manifold.Orientation (𝓡 3) Y) (o' : Manifold.Orientation (𝓡 3) Y')
    (Φ : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y') (hΦ : o.Preserves o' Φ)
    (u : ∀ q : Y, TangentSpace (𝓡 3) q)
    (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u)
    (u' : ∀ q : Y', TangentSpace (𝓡 3) q)
    (hu' : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u')
    (huu' : ∀ q, u' (Φ q) = mfderiv (𝓡 3) (𝓡 3) Φ q (u q))
    (s : SmoothEulerStructure (𝓡 3) Y) (hs : SmoothEulerStructure.mk u hu = s)
    (s' : SmoothEulerStructure (𝓡 3) Y') (hs' : SmoothEulerStructure.mk u' hu' = s')
    (f : Flavour) :
    (∀ (g : ℕ) (H₁ H₂ : Set Y') (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S]
      [RiemannSurface S] (ι : S → Y') (α β : Fin (g + 1 - 1) → Circle → Y') (z : Y'),
      IsComplexHeegaardDiagram o' g 1 H₁ H₂ α β (fun _ => z) ι →
      ∃ E : AnalyticDiagram o', E.genus = g ∧ E.lowerBody = H₁ ∧ E.upperBody = H₂ ∧
        E.inclusion E.basepoint = z ∧ (fun i => E.inclusion ∘ E.lower i) ≍ α ∧
        (fun i => E.inclusion ∘ E.upper i) ≍ β) ∧
    ∀ (D : AnalyticDiagram o), 0 < D.genus → D.IsAdmissibleFor f s →
      Nonempty D.Orientations ∧
      (Set.Nonempty (α := ↥(torus (Set.range ∘ D.lower) ∩ torus (Set.range ∘ D.upper)))
          (D.spinGenerators s) →
        (∀ or or₂ : D.Orientations, ∃! δ : C(Y, Circle) →* ℤˣ,
          AnalyticDiagram.HasOrientationDifference or or₂ (D.spinGenerators s) δ) ∧
        (∀ (or : D.Orientations) (δ : C(Y, Circle) →* ℤˣ), ∃ or₂ : D.Orientations,
          AnalyticDiagram.HasOrientationDifference or or₂ (D.spinGenerators s) δ) ∧
        ∀ or or₂ : D.Orientations, D.AreEquivalent or or₂ (D.spinGenerators s) ↔
          AnalyticDiagram.HasOrientationDifference or or₂ (D.spinGenerators s) 1) ∧
      ∃ P : (ℝ → SymmetricProductSpace D.Surface (D.genus + 1 - 1) →
          (Fin (D.genus + 1 - 1) → ℂ) →L[ℝ] Fin (D.genus + 1 - 1) → ℂ) → Prop,
        D.HoldsForGenericPath P ∧ Exists P ∧
        ∀ (D' : AnalyticDiagram o'), 0 < D'.genus → D'.IsAdmissibleFor f s' →
          ∃ match' : D.Orientations → D'.Orientations,
            (Set.Nonempty (α := ↥(torus (Set.range ∘ D.lower) ∩ torus (Set.range ∘ D.upper)))
              (D.spinGenerators s) →
              ∀ (or or₂ : D.Orientations) (δ : C(Y, Circle) →* ℤˣ),
                AnalyticDiagram.HasOrientationDifference or or₂ (D.spinGenerators s) δ →
                AnalyticDiagram.HasOrientationDifference (match' or) (match' or₂)
                  (D'.spinGenerators s')
                  (δ.comp (ContinuousMap.compMonoidHom' ⟨Φ, Φ.continuous⟩))) ∧
            ∃ P' : (ℝ → SymmetricProductSpace D'.Surface (D'.genus + 1 - 1) →
                (Fin (D'.genus + 1 - 1) → ℂ) →L[ℝ] Fin (D'.genus + 1 - 1) → ℂ) → Prop,
              D'.HoldsForGenericPath P' ∧ Exists P' ∧
              ∀ J J₂, P J → P J₂ →
                (∀ or or₂ : D.Orientations, D.AreEquivalent or or₂ (D.spinGenerators s) →
                  Nonempty (D.integralHomology or J f (D.spinGenerators s) ≃ₗ[ℤ[X]]
                    D.integralHomology or₂ J₂ f (D.spinGenerators s))) ∧
                ∀ J', P' J' →
                  Nonempty (D.homology J f (D.spinGenerators s) ≃ₗ[(ZMod 2)[X]]
                    D'.homology J' f (D'.spinGenerators s')) ∧
                  ∀ or : D.Orientations,
                    Nonempty (D.integralHomology or J f (D.spinGenerators s) ≃ₗ[ℤ[X]]
                      D'.integralHomology (match' or) J' f (D'.spinGenerators s')) := by
  refine ⟨fun g H₁ H₂ S _ _ _ ι α β z h =>
      FloerTheory.exists_analyticDiagram_of_isComplexHeegaardDiagram h,
    fun D hg hf => ?_⟩
  have hstep : ∀ A B : AnalyticDiagram o,
      IsStageStep { carrier := Y, orientation := o.toOther } f s A B →
        HaveMatchedHomologies A B f s :=
    fun A B h => FloerTheory.haveMatchedHomologies_of_step h
  -- the diagram against itself fixes its generic set of paths
  obtain ⟨hne, htor, ⟨m₀, -, P₀, P₀', hP₀, hP₀', hiso₀⟩, heq⟩ :=
    exists_linearEquiv_homology_independentPaths hstep (Diffeomorph.refl (𝓡 3) Y ∞)
      (Manifold.Orientation.preserves_diffeomorph_refl o)
      ⟨u, hu, u, hu, hs, hs, fun q => by simp [mfderiv_id]; rfl⟩ hg hg hf hf
  refine ⟨hne, htor, P₀, hP₀, AnalyticBridge.exists_of_holdsForGenericPath hP₀,
    fun D' hg' hf' => ?_⟩
  obtain ⟨-, -, ⟨m, hm, P, P', hP, hP', hiso⟩, -⟩ :=
    exists_linearEquiv_homology_independentPaths hstep Φ hΦ
      ⟨u, hu, u', hu', hs, hs', huu'⟩ hg hg' hf hf'
  obtain ⟨L, hL⟩ := AnalyticBridge.exists_of_holdsForGenericPath hP₀'
  refine ⟨m, hm, P', hP', AnalyticBridge.exists_of_holdsForGenericPath hP',
    fun J J₂ hJ hJ₂ => ⟨fun or or₂ he => ?_, fun J' hJ' => ?_⟩⟩
  · -- through a path `K` that is generic for the equivalent systems too
    obtain ⟨Q, hQ, hQiso⟩ := heq or or₂ he
    obtain ⟨K, hK, hKQ⟩ := AnalyticBridge.exists_of_holdsForGenericPath
      (AnalyticDiagram.holdsForGenericPath_and hP₀ hQ)
    obtain ⟨a⟩ := (hiso₀ J L hJ hL).2 or
    obtain ⟨b⟩ := (hiso₀ K L hK hL).2 or
    obtain ⟨c⟩ := hQiso K K hKQ hKQ
    obtain ⟨d⟩ := (hiso₀ K L hK hL).2 or₂
    obtain ⟨e⟩ := (hiso₀ J₂ L hJ₂ hL).2 or₂
    exact ⟨a.trans (b.symm.trans (c.trans (d.trans e.symm)))⟩
  · -- from `J` to a path `K` that is generic for the pair of diagrams
    obtain ⟨K, hK₀, hK⟩ := AnalyticBridge.exists_of_holdsForGenericPath
      (AnalyticDiagram.holdsForGenericPath_and hP₀ hP)
    obtain ⟨⟨a⟩, ha⟩ := hiso₀ J L hJ hL
    obtain ⟨⟨b⟩, hb⟩ := hiso₀ K L hK₀ hL
    obtain ⟨⟨c⟩, hc⟩ := hiso K J' hK hJ'
    exact ⟨⟨a.trans (b.symm.trans c)⟩, fun or => (ha or).elim fun a => (hb or).elim fun b =>
      (hc or).map fun c => a.trans (b.symm.trans c)⟩

end HeegaardFloer

end

/-
The classes do not drop over a step at generic paths of all data.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.MiddleRanks

/-!
# The step between neighbouring winding diagrams

Let some data of two neighbouring winding diagrams have, among the paths of any generic properties,
two at which no class of the first has more rank than the matching class of the second.  As the
ranks of the classes depend neither on the regular path nor on the data, this holds at generic
paths of all data of the two diagrams: the last clause of the comparison of classes.

## Main result

* `FloerAnalysis.Surgery.WindingFrame.holdsForGenericPath_step_ranks`: all data.
-/

open Set Function Module HeegaardFloer
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis.Surgery.WindingFrame

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {F : WindingFrame S d} {a b a' b' : ℕ} {M : Fin d → ℝ × ℝ → ℝ}
  {Hw Hw' : Fin d → ℝ → ℝ}

/-- **No drop at all data from one choice.**  Two winding diagrams whose classes, shifted by `C`
and `C'`, do not drop at some paths of any generic properties of one choice of data have this at
generic paths of all data. -/
theorem holdsForGenericPath_step_ranks (hHw : F.IsWindingLifts a b M Hw)
    (hHw' : F.IsWindingLifts a' b' M Hw') (hadm : (F.windingDiagram a b).IsAdmissible)
    (hadm' : (F.windingDiagram a' b').IsAdmissible) {C C' : ℤ}
    {A₀ : AnalyticData (F.windingDiagram a b)} {A₀' : AnalyticData (F.windingDiagram a' b')}
    (h : ∀ P P', A₀.HoldsForGenericPath P → A₀'.HoldsForGenericPath P' → ∃ J J', P J ∧ P' J' ∧
      let lab := fun x : (F.windingDiagram a b).Generator =>
        surgeryLabel (a + b + 1) (F.winding a b) Hw x.1
      let lab' := fun x : (F.windingDiagram a' b').Generator =>
        surgeryLabel (a' + b' + 1) (F.winding a' b') Hw' x.1
      ∀ t : ℤ, finrank (ZMod 2) (differentialHomology (levelComponent lab lab
          {((C - t : ℤ) : ZMod (a + b + 1))} ((F.windingDiagram a b).hatDifferential J))) ≤
        finrank (ZMod 2) (differentialHomology (levelComponent lab' lab'
          {((C' - t : ℤ) : ZMod (a' + b' + 1))} ((F.windingDiagram a' b').hatDifferential J'))))
    (A : AnalyticData (F.windingDiagram a b)) (A' : AnalyticData (F.windingDiagram a' b')) :
    A.HoldsForGenericPath fun J => A'.HoldsForGenericPath fun J' =>
      let lab := fun x : (F.windingDiagram a b).Generator =>
        surgeryLabel (a + b + 1) (F.winding a b) Hw x.1
      let lab' := fun x : (F.windingDiagram a' b').Generator =>
        surgeryLabel (a' + b' + 1) (F.winding a' b') Hw' x.1
      ∀ t : ℤ, finrank (ZMod 2) (differentialHomology (levelComponent lab lab
          {((C - t : ℤ) : ZMod (a + b + 1))} ((F.windingDiagram a b).hatDifferential J))) ≤
        finrank (ZMod 2) (differentialHomology (levelComponent lab' lab'
          {((C' - t : ℤ) : ZMod (a' + b' + 1))}
          ((F.windingDiagram a' b').hatDifferential J'))) := by
  obtain ⟨G, hG, hd, hGJ⟩ := A.holdsForGenericPath_haveIsomorphicClasses A₀ hadm
  obtain ⟨G', hG', hd', hGJ'⟩ := A'.holdsForGenericPath_haveIsomorphicClasses A₀' hadm'
  refine ⟨G, hG, hd, fun J hJ => ⟨G', hG', hd', fun J' hJ' => ?_⟩⟩
  obtain ⟨J₀, J₀', hiso, hiso', hle⟩ := h _ _ (hGJ J hJ) (hGJ' J' hJ')
  intro lab lab' t
  exact (hiso.finrank_eq _ (fun x y φ _ => hHw.surgeryLabel_eq φ) _).trans_le
    ((hle t).trans_eq (hiso'.finrank_eq _ (fun x y φ _ => hHw'.surgeryLabel_eq φ) _).symm)

end FloerAnalysis.Surgery.WindingFrame

end

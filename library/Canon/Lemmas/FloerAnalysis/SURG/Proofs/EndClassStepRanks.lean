/-
A step between neighbouring winding diagrams through a middle diagram.
-/
import Canon.FloerAnalysis.Domain
import Canon.FloerAnalysis.HatComplex
import Canon.Lemmas.FloerAnalysis.CONT.Proofs.SamePaths
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.LargeSurgeryAssembly
import Canon.Lemmas.FloerAnalysis.SURG.WindingAssembly
import Canon.Lemmas.FloerAnalysis.SURG.WindingFrame

/-!
# A step through the middle diagram

Let a third diagram have classes that do not drop from those of the winding diagram with `a` and
`b + 1` turns, their labels one less, and that are those of the winding diagram with `a + 1` and
`b` turns, each at some paths of any generic sets.  As the middle ranks are those of any regular
path, the classes do not drop along the step.

## Main results

* `FloerAnalysis.Surgery.finrank_classHomology_congr`: classes cut out alike have one rank.
* `FloerAnalysis.Surgery.WindingFrame.exists_step_ranks`: the step.
-/

open Set Function Module HeegaardFloer
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis.Surgery

/-- Classes of two labellings that hold the same generators have one rank. -/
theorem finrank_classHomology_congr {G Γ Γ' : Type*} {A : G → Γ} {A' : G → Γ'} {C : Set Γ}
    {C' : Set Γ'} (h : ∀ x, A x ∈ C ↔ A' x ∈ C') (δ : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)) :
    finrank (ZMod 2) (differentialHomology (levelComponent A A C δ)) =
      finrank (ZMod 2) (differentialHomology (levelComponent A' A' C' δ)) := by
  suffices ∀ (P P' : G → Prop), P = P' →
      finrank (ZMod 2) (differentialHomology (levelComponent P P {q | q} δ)) =
        finrank (ZMod 2) (differentialHomology (levelComponent P' P' {q | q} δ)) from
    this (fun x => A x ∈ C) (fun x => A' x ∈ C') (funext fun x => propext (h x))
  rintro P _ rfl
  rfl

namespace WindingFrame

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {F : WindingFrame S d} {a b : ℕ} {Hw Hw' : Fin d → ℝ → ℝ}

/-- **The step through a middle diagram.**  Its classes, for labels one below those with `a` and
`b + 1` turns, are below those of the middle diagram and these are those with `a + 1` and `b`
turns; then the classes do not drop along the step, for every shift. -/
theorem exists_step_ranks {Dm : PointedDiagram} (hDm : Dm.IsAdmissible) (Am : AnalyticData Dm)
    {labm : Dm.Generator → ZMod (a + 1 + b + 1)}
    (hlabm : ∀ (x y : Dm.Generator) (φ : WhitneyClass (torus (range ∘ Dm.lower))
      (torus (range ∘ Dm.upper)) x.1 y.1), IsWFree (range ∘ Dm.lower) (range ∘ Dm.upper) Dm.w φ →
        labm y = labm x)
    (A₀ : AnalyticData (F.windingDiagram a (b + 1)))
    (A₀' : AnalyticData (F.windingDiagram (a + 1) b))
    (hquad : ∀ P Q, A₀.HoldsForGenericPath P → Am.HoldsForGenericPath Q → ∃ J J₂, P J ∧ Q J₂ ∧
      let lab := fun x : (F.windingDiagram a (b + 1)).Generator =>
        surgeryLabel (a + 1 + b + 1) (F.winding a (b + 1)) Hw x.1 - 1
      ∀ l : ZMod (a + 1 + b + 1), finrank (ZMod 2) (differentialHomology (levelComponent lab lab
          {l} ((F.windingDiagram a (b + 1)).hatDifferential J))) ≤
        finrank (ZMod 2) (differentialHomology (levelComponent labm labm
          {l} (Dm.hatDifferential J₂))))
    (hmid : ∀ P' Q, A₀'.HoldsForGenericPath P' → Am.HoldsForGenericPath Q → ∃ J' J₂, P' J' ∧
      Q J₂ ∧
      let lab' := fun x : (F.windingDiagram (a + 1) b).Generator =>
        surgeryLabel (a + 1 + b + 1) (F.winding (a + 1) b) Hw' x.1
      ∀ l : ZMod (a + 1 + b + 1), finrank (ZMod 2) (differentialHomology (levelComponent lab' lab'
          {l} ((F.windingDiagram (a + 1) b).hatDifferential J'))) =
        finrank (ZMod 2) (differentialHomology (levelComponent labm labm
          {l} (Dm.hatDifferential J₂))))
    (C : ℤ) {P P'} (hP : A₀.HoldsForGenericPath P) (hP' : A₀'.HoldsForGenericPath P') :
    ∃ J J', P J ∧ P' J' ∧
      let lab := fun x : (F.windingDiagram a (b + 1)).Generator =>
        surgeryLabel (a + (b + 1) + 1) (F.winding a (b + 1)) Hw x.1
      let lab' := fun x : (F.windingDiagram (a + 1) b).Generator =>
        surgeryLabel (a + 1 + b + 1) (F.winding (a + 1) b) Hw' x.1
      ∀ t : ℤ, finrank (ZMod 2) (differentialHomology (levelComponent lab lab
          {((C - a - t : ℤ) : ZMod (a + (b + 1) + 1))}
          ((F.windingDiagram a (b + 1)).hatDifferential J))) ≤
        finrank (ZMod 2) (differentialHomology (levelComponent lab' lab'
          {((C - (a + 1 : ℕ) - t : ℤ) : ZMod (a + 1 + b + 1))}
          ((F.windingDiagram (a + 1) b).hatDifferential J'))) := by
  have hm := Am.holdsForGenericPath_haveIsomorphicClasses Am hDm
  obtain ⟨J', J₂', hJ', hJ₂', heq⟩ := hmid P' _ hP' hm
  obtain ⟨J, J₂, hJ, hJ₂, hle⟩ := hquad P _ hP hJ₂'
  refine ⟨J, J', hJ, hJ', ?_⟩
  intro lab lab' t
  set l : ZMod (a + 1 + b + 1) := ((C - (a + 1 : ℕ) - t : ℤ) : ZMod (a + 1 + b + 1)) with hl
  refine le_trans (le_of_eq ?_) ((hle l).trans_eq
    ((hJ₂.finrank_eq labm hlabm _).symm.trans (heq l).symm))
  -- the classes with one label less
  have key : ∀ N, N = a + 1 + b + 1 → ∀ x : (F.windingDiagram a (b + 1)).Generator,
      surgeryLabel N (F.winding a (b + 1)) Hw x.1 ∈ ({((C - a - t : ℤ) : ZMod N)} : Set (ZMod N)) ↔
        surgeryLabel (a + 1 + b + 1) (F.winding a (b + 1)) Hw x.1 - 1 ∈ ({l} : Set _) := by
    rintro N rfl x
    simp only [mem_singleton_iff, hl, sub_eq_iff_eq_add]
    push_cast
    constructor <;> intro h <;> linear_combination h
  exact finrank_classHomology_congr (key _ (by omega)) _

end WindingFrame

end FloerAnalysis.Surgery

end

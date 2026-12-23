/-
The homology class of a closed curve in the two parts of the library.
-/
import Canon.Bridge.Proofs.Manifold.FirstHomology
import Canon.Skein.Curves

/-!
# The homology class of a closed curve

`Canon.loopHomologyClass`, the Hurewicz image of the based loop of a curve, is
`Canon.Skein.homologyClass`, the class of the singular simplex that runs once along it.
-/

open CategoryTheory

noncomputable section

namespace Canon

variable {X : Type} [TopologicalSpace X]

/-- The two homology classes of a closed curve agree. -/
theorem loopHomologyClass_eq_homologyClass (c : C(Circle, X)) :
    loopHomologyClass c = Skein.homologyClass c := by
  refine EulerChain.homologyClassHom_injective ?_
  refine (homologyClassHom_loopCycleClass (circlePath.map c.continuous)).trans (Eq.symm ?_)
  have hz : Hurewicz.chain (Hurewicz.pathSimplex (circlePath.map c.continuous)) ∈
      singularCycles X 0 := loopChain_mem_singularCycles _
  have h : Skein.homologyClass c = cycleClass X 0 ⟨_, hz⟩ := rfl
  rw [h]
  exact EulerChain.homologyClassHom_cycleClass _

end Canon

import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.CellQuotient
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.CellSegal

/-!
# Monads acting alike on one module are homotopic

Two strict right modules with equal rows are given, with a class of 2-morphisms between their
actions. If whiskering by the module followed by the action is bijective on these classes up to a
congruence at the module's steps, their monads are homotopic: the classes have the product
property, so they have a section over the cells of the monad.

## Main results

* `HigherFusion.π₀_mk_monad_eq_of_whiskerComp`
-/

open CategoryTheory Simplicial Opposite HigherCat

noncomputable section

namespace HigherFusion

/-- **Monads acting alike on one module are homotopic.** The classes over the module's steps are
only compared up to a congruence `R`, which can be equality. -/
theorem π₀_mk_monad_eq_of_whiskerComp {X : NUpleSimplicialSpace.{0} 2} (hX : IsNUpleSegal X)
    (μ μ' : rightModuleCells₂ ⋙ discrete ⟶ X)
    (h : ∀ k, k.unop 0 = ⦋0⦌ ∨ k.unop 1 = ⦋0⦌ → μ.app k = μ'.app k)
    (hstep : IsWeakEquivalence (toComponentsSSet.app
      ((cellPaths μ μ' h).obj (op (biIndex 1 1)))))
    {R : (cellClasses μ μ' h).obj (op (biIndex 1 1)) →
      (cellClasses μ μ' h).obj (op (biIndex 1 1)) → Prop}
    (hR : CellElements.IsStepCongruence (cellClassesπ μ μ' h) R)
    (a : (cellClasses μ μ' h).obj (op (biIndex 1 1)))
    (ha : HasShape ((cellClassesπ μ μ' h).app _ a) 2 1 0)
    (hbij : ∀ (n : ℕ) (d : (cellClasses μ μ' h).obj (op (biIndex 1 1))),
      HasShape ((cellClassesπ μ μ' h).app _ d) 2 n 0 →
        ∃! c : (cellClasses μ μ' h).obj (op (biIndex 1 1)),
          HasShape ((cellClassesπ μ μ' h).app _ c) 1 n 1 ∧
            ∃ d', IsWhiskerComp a c d' ∧ R d' d) :
    SSet.π₀.mk (coherentNat.ofNatTrans (Functor.whiskerRight monadCells₂Incl discrete ≫ μ)) =
      SSet.π₀.mk
        (coherentNat.ofNatTrans (Functor.whiskerRight monadCells₂Incl discrete ≫ μ')) := by
  have hS : IsNUpleSegal (n := 2) (rightModuleCells₂ ⋙ discrete) :=
    isNUpleSegal_moduleCells₂ fun e => e rfl
  have hC := hasConstantColumns_moduleCells₂ ({0}ᶜ : Set (Fin 3))
  obtain ⟨s, hs⟩ := exists_section_monadCells₂_of_congruence (cellClassesπ μ μ' h)
    (isProductOverSteps_cellClassesπ μ μ' h hX hS hC hstep) hR a ha hbij
  exact π₀_mk_ofNatTrans_eq_of_cellSection μ μ' h (fun k => hX.kanComplex_obj 0 k.unop)
    (isWeakEquivalence_toComponents_cellPaths μ μ' h hX hS hC hstep) monadCells₂Incl s hs

end HigherFusion

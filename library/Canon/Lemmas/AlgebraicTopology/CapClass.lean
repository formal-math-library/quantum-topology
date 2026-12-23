import Canon.Lemmas.AlgebraicTopology.CapCycle
import Canon.Lemmas.AlgebraicTopology.CapLeibniz
import Canon.Lemmas.SingularHomology.ChainHom

/-!
# The homology class of the cap product of a cocycle with a cycle

The cap product `α ∩ μ` of an integral singular cocycle with a singular cycle is a cycle.  Its
homology class depends only on the cohomology class of `α` and on the homology class of `μ`,
and it is the class of every cycle of the singular chain complex on which each integral cochain
`φ` takes the value of the cup product `φ ⌣ α` on `μ`.

## Main results

* `AlgebraicTopology.homologyπ_eq_cycleClass_capChain`: a cycle of the singular chain complex on
  which every cochain `φ` takes the value of `φ ⌣ α` on `μ` has the class of `α ∩ μ`.
* `AlgebraicTopology.exists_cycles_iCycles_eq_symm`: a finitely supported chain with vanishing
  boundary is a cycle of the singular chain complex, with its class as image in homology.
* `AlgebraicTopology.exists_cycles_singularChainEval_eq_cochainCup`: for a cocycle `α` and a
  cycle `μ` there is such a cycle of the singular chain complex.
* `AlgebraicTopology.cycleClass_capChain_eq`: cohomologous cocycles and homologous cycles have
  homologous cap products.
-/

open CategoryTheory

namespace AlgebraicTopology

universe u

variable {X : Type u} [TopologicalSpace X] {p q : ℕ}

/-- A cycle of the singular chain complex on which every integral cochain `φ` takes the value of
the cup product `φ ⌣ α` on `μ` has the homology class of the cap product `α ∩ μ`. -/
theorem homologyπ_eq_cycleClass_capChain (α : singularCochain X ℤ q)
    (μ : singularChain X (p + q)) (c : (singularChainComplexB ℤ X).cycles p)
    (h : ∀ φ : singularCochain X ℤ p,
      singularChainEval ℤ p φ (((singularChainComplexB ℤ X).iCycles p).hom c) =
        Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) p q φ α) μ) :
    ((singularChainComplexB ℤ X).homologyπ p).hom c =
      cycleClass ℤ (singularChainComplexB ℤ X) p
        ((singularChainLinearEquivFinsupp ℤ X p).symm (capChain p q (p + q) α μ)) := by
  have h1 := singularChainLinearEquivFinsupp_eq_capChain α μ _ h
  rw [← h1, LinearEquiv.symm_apply_apply]
  have hx : IsCycle ℤ (singularChainComplexB ℤ X) p
      (((singularChainComplexB ℤ X).iCycles p).hom c) := by
    have h2 := (singularChainComplexB ℤ X).iCycles_d p ((ComplexShape.down ℕ).next p)
    exact congrArg (fun f => f.hom c) h2
  rw [cycleClass_of_isCycle ℤ p _ hx]
  congr 1
  apply (ModuleCat.mono_iff_injective ((singularChainComplexB ℤ X).iCycles p)).1 inferInstance
  rw [iCycles_moduleCatCyclesIso_inv]

/-- A finitely supported singular chain with vanishing boundary is a cycle of the singular
chain complex, whose image in homology is its class. -/
theorem exists_cycles_iCycles_eq_symm (z : singularChain X p)
    (hz : singularChainBoundary X p z = 0) :
    ∃ c : (singularChainComplexB ℤ X).cycles p,
      ((singularChainComplexB ℤ X).iCycles p).hom c =
          (singularChainLinearEquivFinsupp ℤ X p).symm z ∧
        ((singularChainComplexB ℤ X).homologyπ p).hom c =
          cycleClass ℤ (singularChainComplexB ℤ X) p
            ((singularChainLinearEquivFinsupp ℤ X p).symm z) := by
  have hx := isCycle_singularChainLinearEquivFinsupp_symm z hz
  exact ⟨((singularChainComplexB ℤ X).sc p).moduleCatCyclesIso.inv.hom ⟨_, hx⟩,
    iCycles_moduleCatCyclesIso_inv ℤ p _ hx, (cycleClass_of_isCycle ℤ p _ hx).symm⟩

/-- For a cocycle `α` and a cycle `μ`, there is a cycle of the singular chain complex on which
every integral cochain `φ` takes the value of the cup product `φ ⌣ α` on `μ`; its class is the
class of the cap product `α ∩ μ`. -/
theorem exists_cycles_singularChainEval_eq_cochainCup (α : singularCochain X ℤ q)
    (hα : singularCoboundary ℤ X ℤ q α = 0) (μ : singularChain X (p + q))
    (hμ : singularChainBoundary X (p + q) μ = 0) :
    ∃ c : (singularChainComplexB ℤ X).cycles p,
      (∀ φ : singularCochain X ℤ p,
        singularChainEval ℤ p φ (((singularChainComplexB ℤ X).iCycles p).hom c) =
          Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) p q φ α) μ) ∧
      ((singularChainComplexB ℤ X).homologyπ p).hom c =
        cycleClass ℤ (singularChainComplexB ℤ X) p
          ((singularChainLinearEquivFinsupp ℤ X p).symm (capChain p q (p + q) α μ)) := by
  obtain ⟨c, hc, hcl⟩ := exists_cycles_iCycles_eq_symm (capChain p q (p + q) α μ)
    (singularChainBoundary_capChain_eq_zero p q (p + q) rfl α hα μ hμ)
  refine ⟨c, fun φ => ?_, hcl⟩
  rw [hc, singularChainEval_symm_apply, linearCombination_capChain_eq_cochainCupAux,
    cochainCup_eq_cochainCupAux]

/-- **The class of the cap product depends only on the classes of the cocycle and of the
cycle**: if the cocycles `α` and `α'` differ by a coboundary and the cycles `μ` and `μ'` differ
by a boundary, then `α ∩ μ` and `α' ∩ μ'` have the same homology class. -/
theorem cycleClass_capChain_eq {α α' : singularCochain X ℤ q}
    (hα : singularCoboundary ℤ X ℤ q α = 0) (hα' : singularCoboundary ℤ X ℤ q α' = 0)
    (h : α - α' ∈ singularCoboundariesB ℤ X ℤ q) {μ μ' : singularChain X (p + q)}
    (hμ : singularChainBoundary X (p + q) μ = 0) (hμ' : singularChainBoundary X (p + q) μ' = 0)
    (hw : ∃ w : singularChain X (p + q + 1), singularChainBoundary X (p + q + 1) w = μ - μ') :
    cycleClass ℤ (singularChainComplexB ℤ X) p
        ((singularChainLinearEquivFinsupp ℤ X p).symm (capChain p q (p + q) α μ)) =
      cycleClass ℤ (singularChainComplexB ℤ X) p
        ((singularChainLinearEquivFinsupp ℤ X p).symm (capChain p q (p + q) α' μ')) := by
  rw [cycleClass_symm_eq_iff _ _ (singularChainBoundary_capChain_eq_zero p q (p + q) rfl α hα μ hμ)
    (singularChainBoundary_capChain_eq_zero p q (p + q) rfl α' hα' μ' hμ')]
  obtain ⟨a, ha⟩ := exists_singularChainBoundary_eq_capChain_sub_left p q (p + q) rfl h μ hμ
  obtain ⟨b, hb⟩ := exists_singularChainBoundary_eq_capChain_sub_right p q (p + q) rfl α' hα' hw
  exact ⟨a + b, by rw [map_add, ha, hb]; abel⟩

end AlgebraicTopology

/-
Υ on grid diagrams, from the comparison of CF⁻ with the grid complex.
-/
import Canon.Grid.KnotFloer.Proofs
import Canon.KnotFloer.Upsilon.Proofs.Comparison

/-!
# Υ on grid diagrams

By the comparison of `CF⁻` with the grid complex, `-Υ(t) / 2` is the least weight of a class on
every grid diagram of the knot.

## Main results

* `KnotFloer.isUpsilon_agreement`: `Υ` on grid diagrams.
-/

open scoped Manifold
open Metric HeegaardFloer

namespace KnotFloer

/-- **Υ on grid diagrams**: every knot has a `Υ`, and every such function is piecewise linear,
`0` at `0`, and minus twice the least weight of a class on any grid diagram of the knot. -/
theorem isUpsilon_agreement (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    {n : ℕ} (G : Grid.Diagram n) (μ : Fin n) (hG : G.Presents K) :
    (∃ f, IsUpsilon K f) ∧ ∀ f, IsUpsilon K f →
      f ∈ piecewiseLinearFunctions 0 2 ∧ f ⟨0, Set.left_mem_Icc.2 zero_le_two⟩ = 0 ∧
        ∀ t : Set.Icc (0 : ℝ) 2, 0 < (t : ℝ) →
          IsLeast {s | G.HasLevelClass μ t s} (-(f t) / 2) :=
  isUpsilon_agreement_of_comparison (hgrid := fun L {n} G start hG =>
    ⟨(gridHomology_equiv_hatHomologyTensorV_and_filteredQuasiIsomorphic_proved L le_rfl G start
        hG).1,
      fun g H₁ H₂ α β w z hL hm ha hcr S _ _ _ _ ι a b w' z' hc hl hwz =>
        let h := (gridHomology_equiv_hatHomologyTensorV_and_filteredQuasiIsomorphic_proved L le_rfl
          G start hG).2 g H₁ H₂ α β w z hL hm ha hcr S ι a b w' z' hc hl hwz
        ⟨h.1, fun B W η hT hB hW => by
          obtain ⟨U, hU, hUd, hP⟩ := h.2 B W η hT hB hW
          refine ⟨U, hU, hUd, fun J hJ => ?_⟩
          obtain ⟨M, A, hMA, h1, h2⟩ := hP J hJ
          exact ⟨M, A, hMA, h1 rfl, h2⟩⟩⟩) K G μ hG

end KnotFloer

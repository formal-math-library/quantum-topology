import Canon.Export.CGP.SpaceGraph
import Canon.CGP.RenormalizedGraph

/-!
# Local relations of the renormalised invariant

Statement that a linear relation between the evaluations of the parts of ribbon graphs in a cube
is a linear relation between their renormalised invariants.
-/

open CategoryTheory MonoidalCategory QuantumGroup UnrolledSl2

namespace Export

/-- **Local relations.** Let closed ribbon graphs `G i` coloured by weight modules coincide
outside a cube in which `G i` is drawn by the sliced diagram `D i` from the sequence `s` of ends
to the sequence `t`, some end of which has a projective colour.  If the Reshetikhin–Turaev
evaluations satisfy `∑ a i • F(D i) = 0`, then every `G i` has a value of the renormalised
invariant and the values `x i` satisfy `∑ a i * x i = 0`.

Catalogue: qt-thm-w-export-sum-mul-value-eq-zero-of-substitution
Convention: space is the open cube and the cube any oriented embedded one; a sequence of ends is a row bracketed to the right and closed by the empty row; `r ≥ 2`, below which `F'` is not defined. -/
theorem sum_mul_value_eq_zero_of_substitution {r : ℕ} [NeZero r] (hr : 2 ≤ r) {n : ℕ}
    (G : Fin n → RibbonGraphB.Diagram (∅ : RibbonGraphB.Boundary (WeightModuleB r)) ∅)
    (a : Fin n → ℂ) (s t : List (WeightModuleB r × Bool))
    (ε : ℝ × ℝ × ℝ → (ℝ × ℝ) × ℝ)
    (D : Fin n → RibbonDiagramB (WeightModuleB r)
      (s.foldr (fun e X => (FreeMonoidalCategory.of e).tensor X) FreeMonoidalCategory.unit)
      (t.foldr (fun e X => (FreeMonoidalCategory.of e).tensor X) FreeMonoidalCategory.unit))
    (hG : IsDrawnInSpaceCube ε D G)
    (hproj : ∃ e ∈ s ++ t, Projective e.1)
    (hsum : ∑ i, a i • RibbonDiagramB.eval (WeightModuleB.twist r) (D i) = 0) :
    (∀ i, ∃ x, CGP.IsRenormalizedValue r (G i) x) ∧
      ∀ x : Fin n → ℂ, (∀ i, CGP.IsRenormalizedValue r (G i) (x i)) →
        ∑ i, a i * x i = 0 := sorry

end Export

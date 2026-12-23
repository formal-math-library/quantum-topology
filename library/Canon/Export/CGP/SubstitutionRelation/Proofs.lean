import Canon.Export.CGP.SubstitutionRelation.Statements
import Canon.Lemmas.Export.CGP.ValueSubstitution

/-!
# Proof of the local relations of the renormalised invariant
-/

open CategoryTheory MonoidalCategory QuantumGroup UnrolledSl2

noncomputable section

namespace Export

universe u

/-- The entries of a sequence of ends bracketed to the right are the sequence. -/
theorem ends_foldr_row {C : Type u} : ∀ s : List (C × Bool),
    RibbonDiagramB.ends
      (s.foldr (fun e X => (FreeMonoidalCategory.of e).tensor X) FreeMonoidalCategory.unit) = s
  | [] => rfl
  | e :: s => congrArg (e :: ·) (ends_foldr_row s)

/-- Proof of `Export.sum_mul_value_eq_zero_of_substitution`.

Route: compare `Canon.SpaceRibbonGraph.sum_mul_value_eq_zero_of_substitution`.  It is
proved as follows: the picture in the cube is lifted to
one expression through a row beside the cube (`Export.isCubePicture_liftDiagram_of_parts`), the
expression is cut at that row, where the modified trace of the cut is linear in the part inside
(`Export.sum_mul_eq_zero_of_isRenormalizedValue`), and every presentation has a value
(`Export.exists_value_and_sum_mul_eq_zero`). -/
theorem sum_mul_value_eq_zero_of_substitution_proved {r : ℕ} [NeZero r] (hr : 2 ≤ r) {n : ℕ}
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
        ∑ i, a i * x i = 0 := by
  choose E E' hdef hfig hin using hG.2.1
  have key := exists_value_and_sum_mul_eq_zero (ε := ε) (T := G) (D := D) (E := E) hr
    (by rwa [ends_foldr_row, ends_foldr_row]) (fun i => ⟨E' i, hdef i, hfig i⟩)
    ⟨hG.1, hin, hG.2.2⟩
  exact ⟨key.1, fun x hx => key.2 a x hx hsum⟩

end Export

end

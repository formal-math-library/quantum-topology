import Canon.FiniteTypeFoundations.SymplecticJacobi.Phi
import Canon.Lemmas.FiniteTypeFoundations.SymplecticJacobi.Symmetrisation

/-!
# Diagrams with two kinds of legs as symplectic Jacobi diagrams

The diagrams with legs of the colours `i⁺` and `i⁻` become symplectic Jacobi diagrams when the legs
`i⁻` are put before the legs `j⁺`, the colours are replaced by the vectors of a symplectic basis,
and the inverse of the symmetrisation is applied, after a sign. This is the map
`SymplecticJacobi.Space.chiInverseSPhi`.

## Main result

* `SymplecticJacobi.Space.exists_symmetrisation_chiInverseSPhi`
-/

noncomputable section

namespace FiniteTypeFoundations

namespace SymplecticJacobi

open Jacobi Function

namespace Space

variable {H : Type} [AddCommGroup H] [Module ℚ H] {ω : H →ₗ[ℚ] H →ₗ[ℚ] ℚ} {g : ℕ}

/-- The formula of `χ⁻¹` does not change when points with orthogonal colours are put in order. -/
theorem chiInverse_congr {L : Type} [Fintype L] [DecidableEq L] {r r' : L → L → Prop} {c : L → H}
    (h : ∀ a b, ω (c a) (c b) ≠ 0 → (r a b ↔ r' a b)) : chiInverse ω r c = chiInverse ω r' c := by
  rw [chiInverse, chiInverse, contraction, contraction]
  congr 1
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [pairWeight, pairWeight]
  congr 1
  refine Finset.prod_congr rfl fun p _ => ?_
  rcases eq_or_ne (ω (c p.1) (c p.2)) 0 with h0 | h0
  · rw [h0, mul_zero, mul_zero]
  · by_cases hr : r p.1 p.2
    · rw [precedingHalf_of hr, precedingHalf_of ((h _ _ h0).1 hr)]
    · rw [precedingHalf_of_not hr, precedingHalf_of_not fun hr' => hr ((h _ _ h0).2 hr')]

/-- **`chiInverseSPhi` is the composite `χ⁻¹ ∘ s ∘ φ`.**  Let `ω` be zero on any two of the vectors
`α i` and on any two of the vectors `β i`, as for a symplectic basis.  Let `D` be a diagram with the
legs `0 < 1 < ⋯ < m - 1`, in which the legs with colours `i⁻` come before those with colours `j⁺`.
With the colours `α i` and `β j` in place of `i⁻` and `j⁺`, and after the sign `s`, it is an element
of the space of the diagrams with ordered and coloured legs modulo the relations `R`: there is no
strut, a diagram is linear in the colours, and exchanging two neighbours `a < b` of colours `x` and
`y` changes it by `ω x y` times the diagram in which these two legs are glued.  The symmetrisation
`χ`, which sends a diagram to the average of all orders of its legs, is an isomorphism onto this
space, and it takes the value of `chiInverseSPhi` to this element. -/
theorem exists_symmetrisation_chiInverseSPhi (hω : ∀ x, ω x x = 0) {α β : Fin g → H}
    (hα : ∀ i j, ω (α i) (α j) = 0) (hβ : ∀ i j, ω (β i) (β j) = 0)
    {R : Submodule ℚ (Coloured H)}
    (hR : R = Submodule.span ℚ (
      {x | ∃ (n m : ℕ) (D : Diagram (Fin n) (Fin m)) (c : Fin m → H),
        ¬ D.LegsOnVertices ∧ x = coloured c (Jacobi.Space.of ℚ n D)} ∪
      {x | ∃ (m : ℕ) (c : Fin m → H) (l : Fin m) (r : ℚ) (a b : H) (y : Jacobi.Space ℚ (Fin m)),
        x = coloured (update c l (r • a + b)) y - r • coloured (update c l a) y -
          coloured (update c l b) y} ∪
      {x | ∃ (n m k : ℕ) (D : Diagram (Fin n) (Fin m)) (c : Fin m → H) (a b : Fin m)
        (e : {l // Equiv.swap a b l = l} ≃o Fin k), D.LegsOnVertices ∧ a ⋖ b ∧
        x = coloured c (Jacobi.Space.of ℚ n D) - coloured (c ∘ Equiv.swap a b)
            (Jacobi.Space.relabelLegs ℚ (Equiv.swap a b) (Jacobi.Space.of ℚ n D)) -
          ω (c a) (c b) • coloured (fun i => c (e.symm i)) (Jacobi.Space.relabelLegs ℚ e.toEquiv
            (Jacobi.Space.contract ℚ 0 (Equiv.swap a b) (Equiv.swap_apply_self a b)
              (Jacobi.Space.of ℚ n D)))})) :
    ∃ χ : Space H ≃ₗ[ℚ] Coloured H ⧸ R,
      (∀ (n m : ℕ) (D : Diagram (Fin n) (Fin m)) (c : Fin m → H), χ (ofFin D c) =
        (m.factorial : ℚ)⁻¹ • ∑ π : Equiv.Perm (Fin m), R.mkQ (coloured (c ∘ π)
          (Jacobi.Space.relabelLegs ℚ π.symm (Jacobi.Space.of ℚ n D)))) ∧
      ∀ (n m : ℕ) (D : Diagram (Fin n) (Fin m)) (col : Fin m → Fin g ⊕ Fin g),
        (∀ a b, (col a).isRight → (col b).isLeft → a < b) →
          χ (chiInverseSPhi ω α β (DiagramSpace.of ℚ D col)) =
            R.mkQ (coloured (fun l => Sum.elim β α (col l))
              (eulerSign (Jacobi.Space.of ℚ n D))) := by
  obtain ⟨χ, hχ, hχ'⟩ := exists_symmetrisation hω hR
  refine ⟨χ, hχ, fun n m D col hcol => ?_⟩
  rw [← LinearEquiv.eq_symm_apply, hχ', phi_of, phiPoints, LinearMap.comp_apply, Diagram.cls_fin]
  refine LinearMap.congr_fun (chiInverse_congr fun a b hab => ?_) _
  have h1 := hcol a b
  have h2 := hcol b a
  rw [minusBeforePlus]
  rcases ha : col a with i | i <;> rcases hb : col b with j | j <;> rw [ha, hb] at hab h1 h2
  · exact (hab (hβ i j)).elim
  · simpa using (h2 rfl rfl).le
  · simpa using h1 rfl rfl
  · exact (hab (hα i j)).elim

end Space

end SymplecticJacobi

end FiniteTypeFoundations

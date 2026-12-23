/-
The vertical segments of a component of the link drawn by a grid diagram.
-/
import Canon.Grid.Link

/-!
# Vertical segments of a grid diagram

In the picture of a grid diagram the link runs above the plane along its vertical segments alone.
So the number of `O`s on a component is the number of its vertical segments, and these numbers add
up to the size of the diagram.

See more: Manolescu–Ozsváth–Szabó–Thurston, *On combinatorial link Floer homology*,
Proposition 6.2.

## Main results

* `Checks.GridSegments.ncard_columns_above`: the vertical segments of a component.
* `Checks.GridSegments.sum_numO`: the segments of all components.
-/

namespace Checks.GridSegments

open Grid Diagram

variable {n : ℕ} {G : Diagram n}

/-- Every column holds one vertical segment. -/
theorem sum_numO : ∑ c, G.numO c = n := by
  simp only [numO, columns]
  rw [← Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin]

/-- **The vertical segments of a component**: there are `numO` columns over which the curve that
draws the component runs above the plane. -/
theorem ncard_columns_above {i : Fin n} {c : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : G.IsGridCurve i c) :
    {j : Fin n | ∃ s, c s 0 = (j : ℕ) + 1 / 2 ∧ 0 < c s 2}.ncard = G.numO (G.comp i) := by
  have hp : 0 < Real.pi / Function.minimalPeriod G.next i := div_pos Real.pi_pos (Nat.cast_pos.2
    (Function.minimalPeriod_pos_of_mem_periodicPts (G.next.injective.mem_periodicPts i)))
  have hcomp (q : ℤ) : G.comp ((G.next ^ q) i) = G.comp i :=
    (Quotient.sound (s := Equiv.Perm.SameCycle.setoid G.next) ⟨q, rfl⟩).symm
  rw [numO, ← Set.ncard_coe_finset]
  congr 1
  ext j
  simp only [columns, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨s, hj, hs⟩
    have hcol (q : ℤ) (hq : c s 0 = ((G.next ^ q) i : ℕ) + 1 / 2) : G.comp j = G.comp i := by
      have e := Nat.cast_injective (add_right_cancel (hj.symm.trans hq))
      rw [Fin.ext e, hcomp]
    have h1 := (le_div_iff₀ hp).1 (Int.floor_le (s / (Real.pi / Function.minimalPeriod G.next i)))
    have h2 := (div_lt_iff₀ hp).1 (Int.lt_floor_add_one
      (s / (Real.pi / Function.minimalPeriod G.next i)))
    generalize ⌊s / (Real.pi / Function.minimalPeriod G.next i)⌋ = m at h1 h2
    obtain ⟨q, rfl | rfl⟩ := m.even_or_odd'
    · exact hcol q ((h q).1 s ⟨by exact_mod_cast h1, by exact_mod_cast h2.le⟩)
    · push_cast at h1 h2
      rcases h1.eq_or_lt with e | e
      · exact hcol q ((h q).1 s ⟨by nlinarith, e.ge⟩)
      · exact absurd ((h q).2.2.2 s ⟨e, by linarith⟩).2 hs.not_gt
  · intro hj
    obtain ⟨q, rfl⟩ : ∃ q : ℤ, (G.next ^ q) i = j :=
      (Quotient.exact (s := Equiv.Perm.SameCycle.setoid G.next) hj).symm
    exact ⟨(2 * q + 1 / 2) * (Real.pi / Function.minimalPeriod G.next i),
      (h q).1 _ ⟨by nlinarith, by nlinarith⟩, ((h q).2.1 _ ⟨by nlinarith, by nlinarith⟩).2⟩

end Checks.GridSegments

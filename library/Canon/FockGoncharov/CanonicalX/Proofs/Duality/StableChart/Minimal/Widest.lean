import Canon.FockGoncharov.CanonicalX.Proofs.Duality.StableChart.Exists
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.StableChart.Lane
import Mathlib.Data.Int.LeastGreatest

/-!
# The least total width and the widest edges

Without negative corners the total width of a point is not negative in any chart, so it has a
least value over the charts reached by flips on its support. Taking one from the widest edges
makes no corner negative.

## Main definitions

* `widest`: one at the edges of width `M`, zero at the others.

## Main results

* `exists_least`: a chart of least width among the words on the support.
* `hasNonnegCorners_sub_widest`: the rest after taking one from the widest edges.
-/

namespace ConjectureProofs.FGDuality.StableChart

open FockGoncharov FockGoncharov.TrivalentRibbonGraph AtomicX

variable {E : Type*} {Γ : TrivalentRibbonGraph E} {g : E → ℤ} {M : ℤ}

/-- One at the edges of width `M`, zero at the others. -/
def widest (g : E → ℤ) (M : ℤ) (e : E) : ℤ :=
  if g e = M then 1 else 0

/-- Taking one from the widest edges makes no corner negative. -/
theorem hasNonnegCorners_sub_widest (hg : HasNonnegCorners Γ g) (hM : ∀ e, g e ≤ M)
    (hpos : 0 < M) : HasNonnegCorners Γ (g - widest g M) := by
  intro d
  have h0 := hg d
  have hp := hg.nonneg (Γ.rot d).1
  have hq := hg.nonneg (Γ.rot (Γ.rot d)).1
  have hd := hM d.1
  simp only [Pi.sub_apply, widest]
  split_ifs <;> omega

variable [DecidableEq E]

variable [Fintype E]

/-- **A chart of least total width among the words on the support.** -/
theorem exists_least (hg : HasNonnegCorners Γ g) :
    ∃ w, (∀ k ∈ w, g k ≠ 0) ∧ Least (flips Γ w) (tropAChart Γ g w) ∧
      ∑ e, tropAChart Γ g w e ≤ ∑ e, g e := by
  obtain ⟨t, ⟨w, hw, rfl⟩, hmin⟩ := Int.exists_least_of_bdd
    (P := fun t => ∃ w : List E, (∀ k ∈ w, g k ≠ 0) ∧ t = ∑ e, tropAChart Γ g w e)
    ⟨0, by
      rintro t ⟨w, -, rfl⟩
      exact Finset.sum_nonneg fun e _ => (hasNonnegCorners_tropAChart w hg).nonneg e⟩
    ⟨_, [], by simp, rfl⟩
  refine ⟨w, hw, fun v hv => ?_, hmin _ ⟨[], by simp, rfl⟩⟩
  refine (hmin _ ⟨w ++ v, fun k hk => ?_, rfl⟩).trans_eq (by rw [tropAChart_append])
  rcases List.mem_append.1 hk with h | h
  · exact hw k h
  · intro h0
    refine hv k h ?_
    by_cases hkw : k ∈ w
    · exact absurd h0 (hw k hkw)
    · rw [tropAChart_apply_of_notMem g w hkw, h0]

end ConjectureProofs.FGDuality.StableChart

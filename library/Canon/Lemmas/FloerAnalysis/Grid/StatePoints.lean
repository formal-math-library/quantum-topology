/-
Grid states as sets of crossing points of the grid circles.
-/
import Canon.Lemmas.FloerAnalysis.Grid.TorusStates

/-!
# Grid states on the torus

A set of crossing points of the horizontal and the vertical grid circles that has exactly one point
on every circle is the set of points of exactly one grid state.

## Main results

* `FloerAnalysis.Grid.existsUnique_state_iff`
-/

open Set HeegaardFloer

namespace FloerAnalysis.Grid

variable {n : ℕ}

/-- **Grid states are sets of crossing points with one point on every circle**: a set of points of
the torus consists of the points of a grid state, then of exactly one, if and only if each of its
points lies on a horizontal and on a vertical circle and every circle of either kind has exactly
one of its points. -/
theorem existsUnique_state_iff {s : Set AngleTorus} :
    (∃! x : _root_.Grid.State n, s = range (stateTuple n x)) ↔
      (∀ p ∈ s, (∃ j, p ∈ range (horizontal n j)) ∧ ∃ i, p ∈ range (vertical n i)) ∧
        (∀ j, ∃! p, p ∈ s ∧ p ∈ range (horizontal n j)) ∧
          ∀ i, ∃! p, p ∈ s ∧ p ∈ range (vertical n i) := by
  simp only [mem_range_horizontal, mem_range_vertical]
  constructor
  · rintro ⟨x, rfl, -⟩
    refine ⟨?_, fun j => ⟨stateTuple n x (x.symm j), ⟨⟨_, rfl⟩, ?_⟩, ?_⟩, fun i =>
      ⟨stateTuple n x i, ⟨⟨i, rfl⟩, rfl⟩, ?_⟩⟩
    · rintro _ ⟨i, rfl⟩
      exact ⟨⟨x i, rfl⟩, i, rfl⟩
    · show gridAngle n ((x (x.symm j) : ℕ) : ℝ) = _
      rw [Equiv.apply_symm_apply]
    · rintro _ ⟨⟨i, rfl⟩, h⟩
      rw [← (gridAngle_natCast_injective h : x i = j), Equiv.symm_apply_apply]
    · rintro _ ⟨⟨k, rfl⟩, h⟩
      rw [(gridAngle_natCast_injective h : k = i)]
  · rintro ⟨hs, hh, hv⟩
    choose f hf hf' using fun i => (hv i)
    choose g hg using fun i => (hs (f i) (hf i).1).1
    have hfg : ∀ i, f i = gridPoint n (((i : ℕ) : ℝ), ((g i : ℕ) : ℝ)) := fun i =>
      Prod.ext (hf i).2 (hg i)
    have hinj : Function.Injective g := fun i k h => (gridPoint_natCast_inj
      ((hfg i).symm.trans (((hh (g i)).unique ⟨(hf i).1, hg i⟩ ⟨(hf k).1, h ▸ hg k⟩).trans
        (hfg k)))).1
    refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.1 hinj), ?_, fun y hy => ?_⟩
    · ext p
      refine ⟨fun hp => ?_, ?_⟩
      · obtain ⟨i, hi⟩ := (hs p hp).2
        exact ⟨i, (hfg i).symm.trans (hf' i p ⟨hp, hi⟩).symm⟩
      · rintro ⟨i, rfl⟩
        exact Set.mem_of_eq_of_mem (hfg i).symm (hf i).1
    · refine Equiv.ext fun i => ?_
      obtain ⟨k, hk⟩ := (hy ▸ (hf i).1 : f i ∈ range (stateTuple n y))
      obtain ⟨rfl, h⟩ := gridPoint_natCast_inj (hk.trans (hfg i))
      exact h

end FloerAnalysis.Grid

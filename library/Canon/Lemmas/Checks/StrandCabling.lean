import Canon.Lemmas.StrandChord.Cabling

/-!
# Chord diagrams on strands without a copy

A cabling map `StrandChord.ChordAlgebra.pull` replaces the strands of a chord diagram by copies. A
diagram with an endpoint on a strand that has no copy is sent to zero.

## Main results

* `Checks.pull_of_eq_zero`
-/

namespace Checks

open StrandChord StrandChord.Diagram StrandChord.ChordAlgebra

variable (R : Type*) [CommRing R] {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] [Fintype κ]

/-- **A diagram with an endpoint on a strand without a copy** is sent to zero. -/
theorem pull_of_eq_zero {f : κ → Option ι} {j : ι} (hj : ∀ a, f a ≠ some j) {D : Diagram ι}
    (hD : D.count j ≠ 0) : pull R f (of R ι D) = 0 := by
  obtain ⟨x, h⟩ := Finset.card_ne_zero.1 hD
  obtain ⟨hx, rfl⟩ := Finset.mem_filter.1 h
  obtain ⟨d, hd, hxd⟩ := Raw.mem_points.1 hx
  have h : rawLifts f D.chords = ∅ := Finset.eq_empty_of_forall_notMem fun S hS => by
    obtain ⟨c, -, hc⟩ := exists_over_of_mem f hS hd
    obtain ⟨y, -, hy⟩ := Sym2.mem_map.1 (hc ▸ Sym2.mem_map.2 ⟨x, hxd, rfl⟩)
    exact hj y.1 (congrArg Prod.fst hy)
  rw [pull_of, lifts, h]
  rfl

end Checks

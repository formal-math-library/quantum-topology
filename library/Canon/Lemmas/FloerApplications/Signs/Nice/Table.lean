/-
The domains of index one of the core of the nice model, in a list.
-/
import Canon.Lemmas.FloerAnalysis.HS.NiceModelCore

/-!
# The domains of index one of the core

The core of the nice model of a handleslide has sixteen non-negative domains of index one.  With
the list at hand finite statements about them are decided quickly.

## Main results

* `FarFloer.Signs.indexOne_eq`: the domains between two generators are those in the list.
-/

open FloerAnalysis.NiceModel

namespace FarFloer.Signs

/-- The non-negative domains of index one of the core, after their two generators. -/
def coreDomains : List (Gen × Gen × Coeff) :=
  [(genPF true true, genPF true false, ⟨0, 0, 1, 0, 0, 0, 0⟩),
    (genPF true true, genPF false true, ⟨1, 0, 0, 0, 0, 0, 0⟩),
    (genPF true true, genQE true true, ⟨0, 0, 0, 0, 0, 1, 0⟩),
    (genPF true false, genPF false false, ⟨1, 0, 0, 0, 0, 0, 0⟩),
    (genPF true false, genQE true false, ⟨0, 0, 0, 0, 1, 1, 0⟩),
    (genPF false true, genPF false false, ⟨0, 0, 1, 0, 0, 0, 0⟩),
    (genPF false true, genQE true false, ⟨0, 0, 0, 1, 0, 1, 0⟩),
    (genQE true true, genQE true false, ⟨0, 0, 1, 0, 1, 0, 0⟩),
    (genQE true true, genQE true false, ⟨1, 0, 0, 1, 0, 0, 0⟩),
    (genQE false true, genPF true false, ⟨0, 0, 0, 1, 0, 0, 1⟩),
    (genQE false true, genPF false true, ⟨0, 0, 0, 0, 1, 0, 1⟩),
    (genQE false true, genQE true true, ⟨0, 1, 0, 0, 0, 0, 0⟩),
    (genQE false true, genQE false false, ⟨0, 0, 1, 0, 1, 0, 0⟩),
    (genQE false true, genQE false false, ⟨1, 0, 0, 1, 0, 0, 0⟩),
    (genQE false false, genPF false false, ⟨0, 0, 0, 0, 0, 0, 1⟩),
    (genQE false false, genQE true false, ⟨0, 1, 0, 0, 0, 0, 0⟩)]

set_option maxRecDepth 100000 in
/-- The domains of index one between two generators are those in the list. -/
theorem indexOne_eq (x y : Gen) : indexOne x y =
    ((coreDomains.filter fun t => t.1 = x ∧ t.2.1 = y).map fun t => t.2.2).toFinset := by
  have h : ∀ x y : Gen, ∀ c ∈ candidates x y, IsNonneg c → indexFour x y c = 4 →
      (x, y, c) ∈ coreDomains := by decide +kernel
  have h' : ∀ t ∈ coreDomains,
      IsCoreDomain t.1 t.2.1 t.2.2 ∧ IsNonneg t.2.2 ∧ indexFour t.1 t.2.1 t.2.2 = 4 := by
    decide +kernel
  ext c
  rw [mem_indexOne, List.mem_toFinset]
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · exact fun hc => ⟨_, ⟨h x y c (mem_candidates hc.1 hc.2.1) hc.2.1 hc.2.2, rfl, rfl⟩, rfl⟩
  · rintro ⟨⟨_, _, _⟩, ⟨ht, rfl, rfl⟩, rfl⟩
    exact h' _ ht

end FarFloer.Signs

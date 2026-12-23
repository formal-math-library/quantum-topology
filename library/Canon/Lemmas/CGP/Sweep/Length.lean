/-
The transfer of a sweep keeps the length of the labellings.
-/
import Canon.Lemmas.CGP.Sweep.Support

/-!
# The length of the labellings along a sweep

A labelling of a row of `n` strands has `n + 1` marks.  The transfer of an event, and of a
sweep, sends the combinations of labellings of its source row to combinations of labellings of
its target row.  The transfer of two sweeps, one after the other, is the composite of their
transfers.
-/

universe u

namespace RibbonDiagramB

variable {C : Type u} {R : Type*} [CommRing R]

/-- A combination of vectors that are combinations of lists of length `m`, with coefficients
supported on the lists of length `n`, is a combination of lists of length `m`. -/
theorem linearCombination_mem_supported {v : List Bool → (List Bool →₀ R)} {n m : ℕ}
    (hv : ∀ u : List Bool, u.length = n →
      v u ∈ Finsupp.supported R R {w : List Bool | w.length = m})
    {z : List Bool →₀ R} (hz : z ∈ Finsupp.supported R R {u : List Bool | u.length = n}) :
    Finsupp.linearCombination R v z ∈ Finsupp.supported R R {w : List Bool | w.length = m} := by
  rw [Finsupp.linearCombination_apply]
  exact Submodule.sum_mem _ fun u hu => Submodule.smul_mem _ _ (hv u (hz (Finset.mem_coe.2 hu)))

/-- The transfer of an event sends the combinations of labellings of its source row to
combinations of labellings of its target row. -/
theorem SweepStep.op_mem_supported (t : C → Rˣ) {r r' : List (C × Bool)} (s : SweepStep C r r')
    {z : List Bool →₀ R}
    (hz : z ∈ Finsupp.supported R R {u : List Bool | u.length = r.length + 1}) :
    s.op t z ∈ Finsupp.supported R R {u : List Bool | u.length = r'.length + 1} := by
  refine linearCombination_mem_supported (fun u hu => list_sum_mem fun v hv => ?_) hz
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hv
  exact Finsupp.single_mem_supported R _ (SweepStep.moves_spec t s u hu q hq).1

/-- The transfer of a sweep sends the combinations of labellings of its source row to
combinations of labellings of its target row. -/
theorem Sweep.op_mem_supported (t : C → Rˣ) : ∀ {r r' : List (C × Bool)} (S : Sweep C r r')
    {z : List Bool →₀ R}, z ∈ Finsupp.supported R R {u : List Bool | u.length = r.length + 1} →
    S.op t z ∈ Finsupp.supported R R {u : List Bool | u.length = r'.length + 1}
  | _, _, Sweep.nil _, _, hz => hz
  | _, _, Sweep.cons s S, _, hz => Sweep.op_mem_supported t S (s.op_mem_supported t hz)

/-- The transfer of a sweep followed by another one is the composite of the two transfers. -/
theorem Sweep.op_append (t : C → Rˣ) : ∀ {r r' r'' : List (C × Bool)} (S : Sweep C r r')
    (S' : Sweep C r' r''), (S.append S').op (R := R) t = (S'.op t).comp (S.op t)
  | _, _, _, Sweep.nil _, _ => rfl
  | _, _, _, Sweep.cons s S, S' => by
    rw [Sweep.append, Sweep.op, Sweep.op, Sweep.op_append t S S', LinearMap.comp_assoc]

end RibbonDiagramB

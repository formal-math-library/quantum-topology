/-
Cycles modulo two on a planar arc diagram are reductions of integral cycles.
-/
import Canon.Lemmas.BarNatan.PlanarEuler

/-!
# Cycles modulo two on planar arc diagrams

A cycle modulo two on a planar arc diagram is the difference along the arcs of a function on the
regions with two values.  With the values zero and one in the integers, the difference is an
integral cycle.

## Main results

* `BarNatan.ArcDiagram.IsDrawable.exists_int_cycle`
-/

open CombinatorialMapB

namespace BarNatan.ArcDiagram

variable {k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ}

/-- A cycle modulo two on a planar arc diagram is the reduction of an integral cycle. -/
theorem IsDrawable.exists_int_cycle {G : ArcDiagram ι ks k} (hG : G.IsDrawable)
    {z : ArcEnd ι ks k → ZMod 2} (hz : z ∈ oneCycles (ZMod 2) (rotPerm ι ks k) G.pairPerm) :
    ∃ Z : ArcEnd ι ks k → ℤ, (∀ x, Z (G.pair x) = -Z x) ∧ ∑ q : Fin k, Z (Sum.inl q) = 0 ∧
      (∀ i, ∑ p : Fin (ks i), Z (Sum.inr ⟨i, p⟩) = 0) ∧ ∀ x, (Z x : ZMod 2) = z x := by
  obtain ⟨g, h1, h2⟩ := exists_face_potential (K := ZMod 2) (rotPerm ι ks k) G.pairPerm G.pair_pair
    G.pair_ne ((isDrawable_iff_euler G).1 hG) z
    (apply_of_mem_oneCycles G.pair_pair G.pair_ne hz)
    (sum_mul_eq_zero_of_mem_oneCycles hz)
  have h3 : ∀ x, g (G.pair x) = g (rotPerm ι ks k x) := fun x =>
    (h1 (G.pair x)).symm.trans (congrArg (fun y => g (rotPerm ι ks k y)) (G.pair_pair x))
  refine ⟨fun x => (g x).val - (g (G.pair x)).val, fun x => ?_, ?_, fun i => ?_, fun x => ?_⟩
  · simp only [G.pair_pair]
    ring
  · simp only [h3, Finset.sum_sub_distrib]
    exact sub_eq_zero.2 (Equiv.sum_comp (finRotate k).symm fun q => ((g (Sum.inl q)).val : ℤ)).symm
  · simp only [h3, Finset.sum_sub_distrib]
    exact sub_eq_zero.2
      (Equiv.sum_comp (finRotate (ks i)) fun p => ((g (Sum.inr ⟨i, p⟩)).val : ℤ)).symm
  · rw [h2]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rfl

end BarNatan.ArcDiagram

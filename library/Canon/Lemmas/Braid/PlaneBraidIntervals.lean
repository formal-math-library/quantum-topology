/-
Braids as unions of disjoint intervals that meet every level once.
-/
import Canon.Braid.PlaneBraid

/-!
# Braids as embedded intervals

A braid is the union of `n` disjoint closed intervals in `ℂ × [0, 1]` such that each of them meets
each level in exactly one point.

## Main results

* `Braid.PlaneBraid.exists_carrier_eq_iff`
-/

open Function Set Topology unitInterval

namespace Braid.PlaneBraid

variable {n : ℕ}

/-- **Braids are tangles that go up:** a subset of `ℂ × [0, 1]` is a braid if and only if it is the
image of `n` disjoint closed intervals, each meeting each level in exactly one point, and its ends
are `1, …, n`. -/
theorem exists_carrier_eq_iff {S : Set (ℂ × I)} :
    (∃ β : PlaneBraid n, β.carrier = S) ↔ ∃ g : Fin n × I → ℂ × I, IsEmbedding g ∧ range g = S ∧
      (∀ i t, ∃! s, (g (i, s)).2 = t) ∧ {z | (z, 0) ∈ S} = braidEnds n ∧
        {z | (z, 1) ∈ S} = braidEnds n := by
  constructor
  · rintro ⟨β, rfl⟩
    obtain ⟨f, hf, h⟩ := β.exists_strands
    have hg : Continuous fun p : Fin n × I => (f p.1 p.2, p.2) :=
      continuous_prod_of_discrete_left.2 fun i => (hf.continuous i).prodMk continuous_id
    refine ⟨_, (hg.isClosedEmbedding fun p q e => ?_).isEmbedding, h ▸ ?_, fun i t =>
      ⟨t, rfl, fun _ => id⟩, h ▸ hf.range_zero, h ▸ hf.range_one⟩
    · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
      exact Prod.ext (hf.injective q.2 (by simpa [← show p.2 = q.2 from e₂] using e₁)) e₂
    · ext ⟨z, t⟩
      simp [strandGraph]
  · rintro ⟨g, hg, rfl, hlevel, h₀, h₁⟩
    choose s hs hs' using hlevel
    have hcont : ∀ i, Continuous fun t => g (i, t) := fun i =>
      hg.continuous.comp (.prodMk_right i)
    have hsc : ∀ i, Continuous (s i) := fun i =>
      (Continuous.homeoOfEquivCompactToT2 (f := ⟨fun t => (g (i, t)).2, s i, fun t =>
        (hs' i _ t rfl).symm, hs i⟩) (continuous_snd.comp (hcont i))).symm.continuous
    have hmem : ∀ z t, (z, t) ∈ range g ↔ ∃ i, (g (i, s i t)).1 = z := fun z t => by
      constructor
      · rintro ⟨⟨i, u⟩, h⟩
        exact ⟨i, by rw [← hs' i t u (congrArg Prod.snd h), h]⟩
      · rintro ⟨i, rfl⟩
        exact ⟨(i, s i t), Prod.ext rfl (hs i t)⟩
    refine ⟨ofStrands (f := fun i t => (g (i, s i t)).1) ⟨fun i => continuous_fst.comp
      ((hcont i).comp (hsc i)), fun t i j h => ?_, ?_, ?_⟩, ?_⟩
    · exact congrArg Prod.fst (hg.injective (Prod.ext h ((hs i t).trans (hs j t).symm)))
    · rw [← h₀]
      exact Set.ext fun z => (hmem z 0).symm
    · rw [← h₁]
      exact Set.ext fun z => (hmem z 1).symm
    · exact Set.ext fun p => (hmem p.1 p.2).symm

end Braid.PlaneBraid

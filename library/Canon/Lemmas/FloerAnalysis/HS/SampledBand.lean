/-
Domains in a band round a circle, tested on two segments across the band.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Real.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Periodic domains in a band

Near a circle small translates of it are crossed by two segments in opposite orders: two graphs
of sines at opposite angles, two circles of one shift at the two ends of a diameter.  A periodic
domain that vanishes outside has on each segment as values the sums of the jumps below the point.
When it is non-negative on both, all its jumps are zero.

## Main results

* `FloerAnalysis.HS.eq_zero_of_reversed_samples`: the jumps of a non-negative domain in a band
  vanish.
-/

open Set Filter Topology Finset

namespace FloerAnalysis.HS

variable {κ : Type*} [Fintype κ]

/-- **Two segments kill the jumps.**  If two segments meet distinct translates at heights `u` and
`v` in opposite orders, the jumps `c` have total zero and the sums from below at all heights are
non-negative on both segments, then all jumps are zero. -/
theorem eq_zero_of_reversed_samples (c : κ → ℤ) {u v : κ → ℝ} (hinj : Function.Injective u)
    (hrev : ∀ k l, u k < u l → v l < v k) (htot : ∑ k, c k = 0)
    (hu : ∀ x, x ∉ range u → 0 ≤ ∑ k with u k < x, c k)
    (hv : ∀ x, x ∉ range v → 0 ≤ ∑ k with v k < x, c k) (k : κ) : c k = 0 := by
  classical
  have key : ∀ x, x ∉ range u → ∑ k with u k < x, c k = 0 := by
    intro x hx
    refine le_antisymm ?_ (hu x hx)
    set s : Finset κ := {k | u k < x}
    rcases s.eq_empty_or_nonempty with he | hs
    · rw [he, Finset.sum_empty]
    rcases sᶜ.eq_empty_or_nonempty with he | hs'
    · rw [(Finset.compl_eq_empty_iff _).1 he, htot]
    obtain ⟨a, ha, hmax⟩ := sᶜ.exists_max_image v hs'
    obtain ⟨b, hb, hmin⟩ := s.exists_min_image v hs
    have hxa : x < u a := lt_of_le_of_ne
      (not_lt.1 fun h => Finset.mem_compl.1 ha (by simpa [s] using h)) fun h => hx ⟨a, h.symm⟩
    have hab : v a < v b := hrev b a ((by simpa [s] using hb : u b < x).trans hxa)
    set y := (v a + v b) / 2 with hy
    have hlo : ∀ k, k ∉ s → v k < y := fun k hk => by
      linarith [hmax k (Finset.mem_compl.2 hk)]
    have hhi : ∀ k ∈ s, y < v k := fun k hk => by linarith [hmin k hk]
    have hy' : y ∉ range v := by
      rintro ⟨k, hk⟩
      by_cases h : k ∈ s
      · linarith [hhi k h]
      · linarith [hlo k h]
    have hset : ({k | v k < y} : Finset κ) = sᶜ := by
      ext k
      rw [Finset.mem_compl, Finset.mem_filter]
      exact ⟨fun h hk => (hhi k hk).not_gt h.2, fun h => ⟨Finset.mem_univ k, hlo k h⟩⟩
    have h1 := hv y hy'
    rw [hset] at h1
    have h2 := Finset.sum_add_sum_compl s c
    linarith
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ∀ l, l ≠ k → ε < |u l - u k| := by
    refine (eventually_mem_nhdsWithin.mono fun ε h => h).and (eventually_all.2 fun l => ?_)
    by_cases hl : l = k
    · exact Eventually.of_forall fun ε h => absurd hl h
    · filter_upwards [(gt_mem_nhds (abs_pos.2 (sub_ne_zero.2 fun h => hl (hinj h)))).filter_mono
        nhdsWithin_le_nhds] with ε h _
      exact h
  obtain ⟨ε, hε, hgap⟩ := hev.exists
  have hcase : ∀ l, l ≠ k → u l < u k - ε ∨ u k + ε < u l := fun l hl =>
    (lt_abs.1 (hgap l hl)).elim (fun h => Or.inr (by linarith)) fun h => Or.inl (by linarith)
  have hne : u k - ε ∉ range u ∧ u k + ε ∉ range u := by
    constructor <;> rintro ⟨l, hl⟩ <;> rcases eq_or_ne l k with rfl | h
    · linarith
    · rcases hcase l h with h' | h' <;> linarith
    · linarith
    · rcases hcase l h with h' | h' <;> linarith
  have hins : ({l | u l < u k + ε} : Finset κ) = insert k ({l | u l < u k - ε} : Finset κ) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    rcases eq_or_ne l k with rfl | h
    · simp [hε]
    · rcases hcase l h with h' | h'
      · exact iff_of_true (by linarith) (Or.inr h')
      · exact iff_of_false (by linarith) (by simp only [h, false_or]; linarith)
  have h1 := key _ hne.2
  rw [hins, Finset.sum_insert (by simp [hε.le]), key _ hne.1, add_zero] at h1
  exact h1

end FloerAnalysis.HS

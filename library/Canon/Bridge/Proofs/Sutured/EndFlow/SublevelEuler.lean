/-
The Euler characteristics of the sublevel sets of a height along a flow with linear rest points.
-/
import Canon.Bridge.Proofs.Sutured.EndFlow.LevelEuler

/-!
# The Euler characteristic along a height

On a compact space with a height that increases along a flow, let the fixed points between two
levels be linear rest points.  Passing their levels one after another, the Euler characteristic of
the sublevel set changes by the alternating count of the contracted dimensions.

## Main results

* `Sutured.EndFlow.hasFiniteEuler_sublevel`: the count between two levels.
-/

open Set Module HandleCalculus
open Canon.FlowAttractor

noncomputable section

namespace Sutured.EndFlow

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] {φ : Flow ℝ X} {f : X → ℝ}
  {J : Type} [Fintype J] {p : J → X} {Eu Es : J → Type}
  [∀ j, NormedAddCommGroup (Eu j)] [∀ j, NormedSpace ℝ (Eu j)]
  [∀ j, NormedAddCommGroup (Es j)] [∀ j, NormedSpace ℝ (Es j)]
  [∀ j, FiniteDimensional ℝ (Eu j)] [∀ j, FiniteDimensional ℝ (Es j)]

/-- If the fixed points between the levels `a` and `b` are linear rest points `p j` strictly
between them, then the Euler characteristic of the sublevel set grows from `a` to `b` by `(-1)^k`
for each of them, with `k` its number of contracted directions. -/
theorem hasFiniteEuler_sublevel (ψ : ∀ j, LinearRestPoint φ (p j) (Eu j) (Es j))
    (hf : Continuous f) (hφ : φ.Increases f) (hp : Function.Injective p) {a b : ℝ} (hab : a ≤ b)
    (hlevel : ∀ j, f (p j) ∈ Ioo a b)
    (hfix : ∀ z, (∀ t, φ t z = z) → f z ∈ Icc a b → z ∈ range p) {e : ℤ}
    (ha : HasFiniteEuler {x | f x ≤ a} e) :
    HasFiniteEuler {x | f x ≤ b} (e + ∑ j, (-1) ^ finrank ℝ (Es j)) := by
  classical
  suffices key : ∀ S : Finset ℝ, ∀ d, a ≤ d → d ≤ b →
      (∀ j, f (p j) ≤ d → f (p j) ∈ S ∧ f (p j) < d) → HasFiniteEuler {x | f x ≤ d}
        (e + ∑ j ∈ Finset.univ.filter fun j => f (p j) ≤ d, (-1) ^ finrank ℝ (Es j)) by
    have := key (Finset.univ.image fun j => f (p j)) b hab le_rfl
      fun j _ => ⟨Finset.mem_image_of_mem _ (Finset.mem_univ j), (hlevel j).2⟩
    rwa [Finset.filter_true_of_mem fun j _ => (hlevel j).2.le] at this
  intro S
  induction S using Finset.induction_on_max with
  | empty =>
    intro d had hdb hd
    have hno : ∀ j, ¬ f (p j) ≤ d := fun j hj => by simpa using (hd j hj).1
    rw [Finset.filter_false_of_mem fun j _ => hno j, Finset.sum_empty, add_zero]
    exact (hφ.deformsTo_of_band hf (fun x hx => (show f x ≤ a from hx).trans had) subset_rfl
      (fun x hx t ht => (hφ.le_self (by linarith) x).trans hx) fun z hz h => by
        obtain ⟨j, rfl⟩ := hfix z hz ⟨h.1, h.2.trans hdb⟩
        exact hno j h.2).hasFiniteEuler ha
  | insert c S hmax ih =>
    intro d had hdb hd
    by_cases hc : ∃ j, f (p j) = c ∧ f (p j) ≤ d
    swap
    · refine ih d had hdb fun j hj => ⟨?_, (hd j hj).2⟩
      rcases Finset.mem_insert.1 (hd j hj).1 with h | h
      · exact absurd ⟨j, h, hj⟩ hc
      · exact h
    obtain ⟨j₀, hj₀, hj₀d⟩ := hc
    have hcd : c < d := hj₀ ▸ (hd j₀ hj₀d).2
    have hac : a < c := hj₀ ▸ (hlevel j₀).1
    obtain ⟨d', hd'c, had', hd'⟩ : ∃ d' < c, a ≤ d' ∧ ∀ s ∈ S, s < d' := by
      obtain ⟨m, hm, hmle⟩ := (insert a S).finite_toSet.isCompact.exists_forall_le'
        (f := fun s => -s) (by fun_prop) (a := -c) fun s hs => by
          rcases Finset.mem_insert.1 hs with rfl | hs
          · exact neg_lt_neg hac
          · exact neg_lt_neg (hmax s hs)
      have hle : ∀ s ∈ insert a S, s < (-m + c) / 2 := fun s hs => by
        linarith [hmle s hs]
      exact ⟨(-m + c) / 2, by linarith, (hle a (Finset.mem_insert_self a S)).le,
        fun s hs => hle s (Finset.mem_insert_of_mem hs)⟩
    have hrest : ∀ j, f (p j) ≤ d → f (p j) ≠ c → f (p j) < d' := fun j hj hne =>
      hd' _ ((Finset.mem_insert.1 (hd j hj).1).resolve_left hne)
    have hbelow := ih d' had' (hd'c.le.trans (hcd.le.trans hdb)) fun j hj =>
      have hne : f (p j) ≠ c := by linarith
      ⟨(Finset.mem_insert.1 (hd j (hj.trans (hd'c.trans hcd).le)).1).resolve_left hne,
        hrest j (hj.trans (hd'c.trans hcd).le) hne⟩
    have hstep := hasFiniteEuler_sublevel_of_level (J := {j // f (p j) = c})
      (fun j => ψ j) hf hφ hd'c hcd (hp.comp Subtype.val_injective) (fun j => j.2)
      (fun z hz h => by
        obtain ⟨j, rfl⟩ := hfix z hz ⟨had'.trans h.1, h.2.trans hdb⟩
        exact ⟨⟨j, by_contra fun hne => absurd h.1 (not_le.2 (hrest j h.2 hne))⟩, rfl⟩) hbelow
    convert hstep using 1
    rw [add_assoc]
    congr 1
    rw [← Finset.sum_subtype (Finset.univ.filter fun j => f (p j) = c) (by simp)
      (fun j => (-1 : ℤ) ^ finrank ℝ (Es j)), ← Finset.sum_union (Finset.disjoint_filter.2
      fun j _ h1 h2 => by linarith)]
    refine Finset.sum_congr (Finset.ext fun j => ?_) fun _ _ => rfl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    refine ⟨fun h => or_iff_not_imp_right.2 fun hne => (hrest j h hne).le, ?_⟩
    rintro (h | h) <;> linarith

end Sutured.EndFlow

end

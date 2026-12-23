/-
Finite type invariants of long virtual knots and the universal one among them.
-/
import Canon.GaussDiagram.Formula.LongVirtualKnot
import Canon.Lemmas.GaussDiagram.Formula.Inversion

/-!
# The universal finite type invariant of long virtual knots

An invariant of long virtual knots is of finite type of order at most `n` exactly when it factors
through the sum of the subdiagrams with at most `n` arrows: there is a function of based Gauss
diagrams, zero on all diagrams with more than `n` arrows, whose sum over the subdiagrams of every
diagram is the invariant.  The function is unique, and every function whose sums the Reidemeister
moves preserve arises.  In other words, the sum of the subdiagrams, taken in the quotient by the
Reidemeister relations and the diagrams with more than `n` arrows, is the universal invariant of
order `n`.

## Main results

* `Checks.isFiniteTypeLE_iff_existsUnique`: the function of an invariant of order at most `n`.
* `Checks.existsUnique_isFiniteTypeLE`: the invariant of a function.
-/

open Finset BasedGaussDiagram Virtual Virtual.VirtualLongKnot

namespace Checks

variable {A : Type*} [AddCommGroup A]

/-- The number of arrows of a subdiagram. -/
theorem arrows_restrict (D : BasedGaussDiagram) {S : Finset (Fin (2 * D.arrows))}
    (hS : S ⊆ D.heads) : (D.restrict S).arrows = S.card :=
  congrArg card (filter_true_of_mem fun _ hi => (mem_filter.1 (hS hi)).2)

/-- Inversion: a function of based Gauss diagrams is recovered from its sums over subdiagrams. -/
theorem eq_sum_neg_one_pow (c : BasedGaussDiagram → A) (D : BasedGaussDiagram) :
    c D = ∑ S ∈ D.heads.powerset, (-1 : ℤ) ^ (D.heads \ S).card •
      ∑ T ∈ (D.restrict S).heads.powerset, c ((D.restrict S).restrict T) := by
  have h := congrArg (Finsupp.linearCombination ℤ c) (subdiagramMap_signedSum_single D)
  simp only [signedSum_single, map_sum, map_smul, subdiagramMap_single_eq_sum,
    Finsupp.linearCombination_single, one_smul] at h
  exact h.symm

/-- Inversion: a function of based Gauss diagrams is the sum over the subdiagrams of its alternating
sums. -/
theorem sum_sum_neg_one_pow (f : BasedGaussDiagram → A) (D : BasedGaussDiagram) :
    ∑ S ∈ D.heads.powerset, ∑ T ∈ (D.restrict S).heads.powerset,
      (-1 : ℤ) ^ ((D.restrict S).heads \ T).card • f ((D.restrict S).restrict T) = f D := by
  have h := congrArg (Finsupp.linearCombination ℤ f) (signedSum_subdiagramMap_single D)
  simp only [signedSum_single, map_sum, map_smul, subdiagramMap_single_eq_sum,
    Finsupp.linearCombination_single, one_smul] at h
  exact h

/-- The alternating sum over the deletions of the arrows in `S` of the sums over the subdiagrams
leaves the subdiagrams that contain `S`. -/
theorem sum_deletions (c : BasedGaussDiagram → A) (D : BasedGaussDiagram)
    (S : Finset (Fin (2 * D.arrows))) :
    ∑ T ∈ S.powerset, (-1 : ℤ) ^ T.card •
        ∑ U ∈ (D.restrict (D.heads \ T)).heads.powerset, c ((D.restrict (D.heads \ T)).restrict U) =
      ∑ U ∈ D.heads.powerset.filter (S ⊆ ·), c (D.restrict U) := by
  rw [sum_congr rfl fun T _ => by rw [sum_restrict_restrict c D sdiff_subset, smul_sum],
    sum_comm' (t' := D.heads.powerset) (s' := fun U => (S \ U).powerset), sum_filter]
  · refine sum_congr rfl fun U _ => ?_
    rw [← sum_smul, sum_powerset_neg_one_pow_card]
    simp only [sdiff_eq_empty_iff_subset, ite_smul, one_smul, zero_smul]
  · intro T U
    simp only [mem_powerset, subset_sdiff]
    exact ⟨fun h => ⟨⟨h.1, h.2.2.symm⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, h.1.2.symm⟩⟩

/-- **The function of an invariant of finite type.**  An invariant `v` of long virtual knots is of
order at most `n` exactly when it is the sum over the subdiagrams of a function of based Gauss
diagrams that is zero on all diagrams with more than `n` arrows.  There is only one such
function. -/
theorem isFiniteTypeLE_iff_existsUnique (n : ℕ) (v : VirtualLongKnot → A) :
    IsFiniteTypeLE n v ↔ ∃! c : BasedGaussDiagram → A, (∀ D, n < D.arrows → c D = 0) ∧
      ∀ D, v (ofDiagram D) = ∑ S ∈ D.heads.powerset, c (D.restrict S) := by
  constructor
  · intro hv
    refine ⟨fun D => ∑ S ∈ D.heads.powerset, (-1 : ℤ) ^ (D.heads \ S).card •
      v (ofDiagram (D.restrict S)), ⟨fun D hD => ?_, fun D => ?_⟩, fun c ⟨_, hc⟩ => ?_⟩
    · have h := hv D D.heads subset_rfl (by
        rw [← arrows_restrict D subset_rfl, restrict_heads]; exact hD)
      rw [← h]
      refine sum_bij' (fun S _ => D.heads \ S) (fun S _ => D.heads \ S)
        (fun S _ => mem_powerset.2 sdiff_subset) (fun S _ => mem_powerset.2 sdiff_subset)
        (fun S hS => Finset.sdiff_sdiff_eq_self (mem_powerset.1 hS))
        (fun S hS => Finset.sdiff_sdiff_eq_self (mem_powerset.1 hS)) fun S hS => ?_
      rw [Finset.sdiff_sdiff_eq_self (mem_powerset.1 hS)]
    · exact (sum_sum_neg_one_pow (fun D => v (ofDiagram D)) D).symm
    · funext D
      rw [eq_sum_neg_one_pow c D]
      exact sum_congr rfl fun S _ => by rw [hc]
  · rintro ⟨c, ⟨hc, h⟩, -⟩ D S hS hn
    simp only [h]
    rw [sum_deletions c D S]
    refine sum_eq_zero fun U hU => hc _ ?_
    obtain ⟨hU, hSU⟩ := mem_filter.1 hU
    rw [arrows_restrict D (mem_powerset.1 hU)]
    exact hn.trans_le (card_le_card hSU)

/-- **Every such function arises.**  If a function of based Gauss diagrams is zero on all diagrams
with more than `n` arrows and its sums over the subdiagrams are preserved by the Reidemeister moves,
these sums are an invariant of long virtual knots of order at most `n`. -/
theorem existsUnique_isFiniteTypeLE (n : ℕ) (c : BasedGaussDiagram → A)
    (hc : ∀ D, n < D.arrows → c D = 0)
    (hm : ∀ D D', IsReidemeisterMove D D' →
      ∑ S ∈ D.heads.powerset, c (D.restrict S) = ∑ S ∈ D'.heads.powerset, c (D'.restrict S)) :
    ∃! v : VirtualLongKnot → A, IsFiniteTypeLE n v ∧
      ∀ D, v (ofDiagram D) = ∑ S ∈ D.heads.powerset, c (D.restrict S) := by
  refine ⟨Quot.lift _ hm, ⟨(isFiniteTypeLE_iff_existsUnique n _).2 ⟨c, ⟨hc, fun _ => rfl⟩,
    fun c' ⟨_, h'⟩ => ?_⟩, fun _ => rfl⟩, fun v ⟨_, hv⟩ => funext fun x => ?_⟩
  · funext D
    rw [eq_sum_neg_one_pow c' D, eq_sum_neg_one_pow c D]
    exact sum_congr rfl fun S _ => congrArg _ (h' (D.restrict S)).symm
  · obtain ⟨D, rfl⟩ := Quot.exists_rep x
    exact hv D

end Checks

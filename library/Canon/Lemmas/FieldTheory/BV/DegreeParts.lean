/-
The functionals on fields are the sums of functionals of one degree.
-/
import Canon.Lemmas.FieldTheory.BV.Slot

/-!
# The parts of a functional in the various degrees

The functionals with compact support are graded by their degree, as the graded dual of the sections
is: each is in exactly one way a finite sum of functionals of one degree.

## Main results

* `BVTheory.restrictDegree_eq_self_iff`, `BVTheory.existsUnique_sum_isOfDegree`
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M} {k : ℕ} {F : Functional E k}

/-- The restriction of a functional to the sections in total degree `-d` has degree `d`. -/
theorem isOfDegree_restrictDegree (hF : IsDistribution F) (d : ℤ) :
    IsOfDegree (restrictDegree (fun e => ∑ i, e i + d = 0) F) d := fun s hs h0 => by
  rw [restrictDegree_apply _ F hs.1, show degreeMask (fun e => ∑ i, e i + d = 0) s = 0 from
    funext fun x => funext fun α => by
      rw [degreeMask, Pi.zero_apply, Pi.zero_apply]
      split_ifs with h
      exacts [h0 x α h, rfl]]
  exact hF.map_zero

variable [T2Space M] [IsManifold (𝓡 n) ∞ M]

/-- **A functional has degree `d` exactly when it sees only the part in degree `-d`** of every
section. -/
theorem restrictDegree_eq_self_iff (hF : IsDistribution F) (hFc : IsCompact (distSupport F))
    (d : ℤ) : restrictDegree (fun e => ∑ i, e i + d = 0) F = F ↔ IsOfDegree F d :=
  ⟨fun h => h ▸ isOfDegree_restrictDegree hF d, fun h => h.restrictDegree_eq_self hF hFc⟩

/-- **The functionals with compact support are graded by the degree**: each is in exactly one way a
finite sum of functionals of one degree. -/
theorem existsUnique_sum_isOfDegree (hF : IsDistribution F) (hFc : IsCompact (distSupport F)) :
    ∃! G : ℤ →₀ Functional E k, (∀ d, IsDistribution (G d) ∧ IsCompact (distSupport (G d)) ∧
      IsOfDegree (G d) d) ∧ G.sum (fun _ g => g) = F := by
  classical
  set P : ℤ → (Fin k → ℤ) → Prop := fun d e => ∑ i, e i + d = 0 with hP
  have hm {d e : ℤ} (h : d ≠ e) (w : Kernel E k) (x α) (hα : E.wordDegree α + e = 0) :
      degreeMask (P d) w x α = 0 := by
    rw [degreeMask, if_neg]
    exact fun h' => h (add_left_cancel (h'.trans hα.symm))
  let S : Finset ℤ := Finset.univ.image fun α : Fin k → Fin E.size => -E.wordDegree α
  have hS (α : Fin k → Fin E.size) : -E.wordDegree α ∈ S :=
    Finset.mem_image_of_mem _ (Finset.mem_univ α)
  have hmask {d : ℤ} (hd : d ∉ S) (w : Kernel E k) : degreeMask (P d) w = 0 :=
    funext fun x => funext fun α => by
      rw [degreeMask, if_neg]
      · rfl
      · exact fun h => hd (neg_eq_of_add_eq_zero_right h ▸ hS α)
  refine ⟨Finsupp.onFinset S (fun d => restrictDegree (P d) F) fun d hd => by_contra fun h => hd
    (funext fun w => ?_), ⟨fun d => ?_, ?_⟩, fun G ⟨hG, hs⟩ => ?_⟩
  · by_cases hw : IsSmoothKernel w
    · rw [restrictDegree_apply _ F hw, hmask h, hF.map_zero]
      rfl
    · exact if_neg hw
  · obtain ⟨h1, h2⟩ := restrictDegree_spec (P d) hF hFc
    exact ⟨h1, hFc.of_isClosed_subset (isClosed_distSupport _) h2, isOfDegree_restrictDegree hF d⟩
  · rw [Finsupp.onFinset_sum _ fun _ => rfl]
    funext w
    rw [Finset.sum_apply]
    by_cases hw : IsSmoothKernel w
    · simp only [restrictDegree_apply _ F hw]
      rw [← hF.map_sum hFc S fun b _ => hw.degreeMask _]
      congr 1
      funext x α
      rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single (-E.wordDegree α)]
      · rw [degreeMask, if_pos]
        exact add_neg_cancel (E.wordDegree α)
      · exact fun b _ hb => hm hb w x α (add_neg_cancel (E.wordDegree α))
      · exact fun h => absurd (hS α) h
    · exact (Finset.sum_eq_zero fun b _ => if_neg hw).trans
        (hF.apply_of_not_isAdmissible w fun ha => hw ha.1).symm
  · ext1 d
    refine ((hG d).2.2.restrictDegree_eq_self (hG d).1 (hG d).2.1).symm.trans (funext fun w => ?_)
    change restrictDegree (P d) (G d) w = restrictDegree (P d) F w
    by_cases hw : IsSmoothKernel w
    · rw [restrictDegree_apply _ _ hw, restrictDegree_apply _ _ hw, ← hs, Finsupp.sum,
        Finset.sum_apply]
      refine (Finset.sum_eq_single (f := fun e => G e (degreeMask (P d) w)) d (fun e _ he => ?_)
        fun h => ?_).symm
      · exact (hG e).2.2.apply_eq_zero (hG e).1 (hG e).2.1 (hw.degreeMask _) (hm he.symm w)
      · rw [Finsupp.notMem_support_iff.1 h]
        rfl
    · exact (if_neg hw).trans (if_neg hw).symm

end BVTheory

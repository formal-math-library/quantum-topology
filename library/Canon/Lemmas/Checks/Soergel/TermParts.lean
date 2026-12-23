/-
The parts of the elements of a complex of graded bimodules in its terms.
-/
import Canon.Lemmas.Checks.Soergel.BimoduleTerms
import Canon.Lemmas.Soergel.Internal

/-!
# The projections onto the terms

The projection of a complex of graded bimodules onto its term of homological degree `b` commutes
with the actions of the variables, and every element is the sum of its parts in the terms.

## Main definitions

* `Checks.Hochschild.termPart M b`: the projection onto the term of homological degree `b`.
-/

open Soergel BimoduleComplex

noncomputable section

namespace Checks.Hochschild

variable {k : Type} [CommRing k] {n : ℕ} (M : BimoduleComplex k n)

/-- The projection onto the term of homological degree `b`. -/
def termPart (b : ℤ) : Module.End k M.carrier :=
  Internal.scale (fun p : ℤ × ℤ => M.piece p.1 p.2) M.isInternal fun p => if p.2 = b then 1 else 0

variable {M}

/-- The projection onto the term of homological degree `b` keeps the elements of the pieces of this
degree and kills those of the other pieces. -/
theorem termPart_of_mem_piece {a b b' : ℤ} {m : M.carrier} (hm : m ∈ M.piece a b') :
    termPart M b m = if b' = b then m else 0 := by
  refine (Internal.scale_of_mem (fun p : ℤ × ℤ => M.piece p.1 p.2) M.isInternal _
    (i := (a, b')) hm).trans ?_
  split <;> simp [*]

/-- An element of the term of homological degree `b` is its own part in this term. -/
theorem termPart_of_mem {b : ℤ} {m : M.carrier} (hm : m ∈ ⨆ a, M.piece a b) :
    termPart M b m = m :=
  (iSup_le fun _ _ hm => (termPart_of_mem_piece hm).trans (if_pos rfl) :
    ⨆ a, M.piece a b ≤ LinearMap.eqLocus (termPart M b) LinearMap.id) hm

/-- An element of one term has no part in another term. -/
theorem termPart_of_mem_ne {b b' : ℤ} (h : b' ≠ b) {m : M.carrier} (hm : m ∈ ⨆ a, M.piece a b') :
    termPart M b m = 0 :=
  (iSup_le fun _ _ hm => (termPart_of_mem_piece hm).trans (if_neg h) :
    ⨆ a, M.piece a b' ≤ LinearMap.ker (termPart M b)) hm

/-- The part in the term of homological degree `b` lies in this term. -/
theorem termPart_mem (b : ℤ) (m : M.carrier) : termPart M b m ∈ ⨆ a, M.piece a b := by
  refine Internal.induction_of_isInternal (fun p : ℤ × ℤ => M.piece p.1 p.2) M.isInternal
    (motive := fun m => termPart M b m ∈ ⨆ a, M.piece a b) (by simp) (fun p m hm => ?_)
    (fun v w hv hw => by rw [map_add]; exact add_mem hv hw) m
  rw [termPart_of_mem_piece hm]
  split
  next h => exact Submodule.mem_iSup_of_mem p.1 (h ▸ hm)
  next => exact zero_mem _

/-- The projection onto a term commutes with the differences of the two actions. -/
theorem theta_termPart (b : ℤ) (i : Fin n) (m : M.carrier) :
    M.theta i (termPart M b m) = termPart M b (M.theta i m) := by
  refine LinearMap.congr_fun (f := M.theta i ∘ₗ termPart M b) (g := termPart M b ∘ₗ M.theta i)
    (Internal.ext_of_isInternal (fun p : ℤ × ℤ => M.piece p.1 p.2) M.isInternal fun p m hm => ?_) m
  have hθ : M.theta i m ∈ M.piece (p.1 + 2) p.2 :=
    sub_mem (M.xl_mem i p.1 p.2 m hm) (M.xr_mem i p.1 p.2 m hm)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, termPart_of_mem_piece hm,
    termPart_of_mem_piece hθ]
  split
  · rfl
  · exact map_zero _

/-- Every element is the sum of its parts in the terms. -/
theorem exists_sum_termPart (m : M.carrier) :
    ∃ s : Finset ℤ, ∀ t, s ⊆ t → ∑ b ∈ t, termPart M b m = m := by
  classical
  refine Internal.induction_of_isInternal (fun p : ℤ × ℤ => M.piece p.1 p.2) M.isInternal
    (motive := fun m => ∃ s : Finset ℤ, ∀ t, s ⊆ t → ∑ b ∈ t, termPart M b m = m)
    ⟨∅, fun t _ => by simp⟩ (fun p m hm => ⟨{p.2}, fun t ht => ?_⟩) ?_ m
  · rw [Finset.sum_congr rfl fun b _ => termPart_of_mem_piece hm, Finset.sum_ite_eq,
      if_pos (ht (Finset.mem_singleton_self _))]
  · rintro m m' ⟨s, hs⟩ ⟨s', hs'⟩
    refine ⟨s ∪ s', fun t ht => ?_⟩
    simp only [map_add, Finset.sum_add_distrib]
    rw [hs t (Finset.union_subset_left ht), hs' t (Finset.union_subset_right ht)]

end Checks.Hochschild

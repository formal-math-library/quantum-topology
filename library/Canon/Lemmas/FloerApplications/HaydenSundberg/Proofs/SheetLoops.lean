/-
Strands through the bores of the sheet model from closed curves and the times of their passages.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.SheetHomology
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Loops through the bores

Closed curves in a part of the slab are cut at given times into passages through the bores and arcs
that miss the middles of the bores.  A passage is weighted by its sign times a coefficient of its
curve; then the weights close up by themselves, and they pass each bore once when the coefficients
invert the table of signed numbers of passages.  So that table is all that the generation of the
first homology of the slab needs from the curves.

## Main results

* `FarFloer.HaydenSundberg.SheetData.IsGood.exists_strands_of_loops`.
-/

open Set

noncomputable section

namespace FarFloer.HaydenSundberg

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- A curve that stays in a set between two times joins there the points at these times. -/
private theorem joinedIn_of_forall_uIcc {X : Type*} [TopologicalSpace X] {c : ℝ → X} {W : Set X}
    (hc : Continuous c) {a b : ℝ} (h : ∀ t ∈ uIcc a b, c t ∈ W) : JoinedIn W (c a) (c b) :=
  (((convex_uIcc a b).isPathConnected nonempty_uIcc).image hc).joinedIn _
    (mem_image_of_mem c left_mem_uIcc) _ (mem_image_of_mem c right_mem_uIcc)
    |>.mono (image_subset_iff.2 h)

namespace SheetData.IsGood

variable {S : SheetData} (H : S.IsGood)

include H in
/-- **Strands from closed curves.**  The curve `c j` passes the bore `![2, 3] (bore j i)` between
the times `u j i` and `v j i`, from above the sheet if `sgn j i` is one and from below if it is
minus one, and meets the middle of no bore from `v j i` to `u j (i + 1)`.  The passages are then
strands of `Z` with weights that pass each bore once and close up. -/
theorem exists_strands_of_loops {Z : Set E3} (hZ : Z ⊆ {x | S.slabFun x < 2}) {n : ℕ}
    {m : Fin n → ℕ} (c : Fin n → ℝ → E3) (hc : ∀ j, Continuous (c j))
    (hmid : ∀ j t, c j t ∈ Z)
    (u v : Fin n → ℕ → ℝ) (hclosed : ∀ j, c j (u j (m j)) = c j (u j 0))
    (bore : (j : Fin n) → Fin (m j) → Fin 2) (sgn : (j : Fin n) → Fin (m j) → ℤ)
    (hsgn : ∀ j i, sgn j i = 1 ∨ sgn j i = -1)
    (hpass : ∀ j, ∀ i : Fin (m j), ∀ t ∈ uIcc (u j i) (v j i),
      c j t ∈ S.bore (![2, 3] (bore j i)))
    (hside : ∀ j, ∀ i : Fin (m j), 0 < (sgn j i : ℝ) * S.across (c j (u j i)) ∧
      (sgn j i : ℝ) * S.across (c j (v j i)) < 0)
    (hout : ∀ j, ∀ i : Fin (m j), ∀ t ∈ uIcc (v j i) (u j ((i : ℕ) + 1)), ∀ k : Fin 2,
      c j t ∈ S.bore (![2, 3] k) → S.across (c j t) ≠ 0)
    (coef : Fin 2 → Fin n → ℤ)
    (hinv : ∀ k l : Fin 2, ∑ j, coef l j * (∑ i, if bore j i = k then sgn j i else 0) =
      if k = l then 1 else 0) :
    ∃ (σ : Type) (_ : Fintype σ) (_ : DecidableEq σ) (strand : σ → Fin 2) (p q rep : σ → E3)
      (src tgt : σ → σ) (w : Fin 2 → σ → ℤ),
      (∀ s, 0 < S.across (p s)) ∧ (∀ s, S.across (q s) < 0) ∧
      (∀ s, JoinedIn (Z ∩ S.bore (![2, 3] (strand s))) (p s) (q s)) ∧
      (∀ s, JoinedIn (Z ∩ S.core) (p s) (rep (src s))) ∧
      (∀ s, JoinedIn (Z ∩ S.core) (q s) (rep (tgt s))) ∧
      (∀ i j, ∑ s, (if strand s = i then w j s else 0) = if i = j then 1 else 0) ∧
      ∀ j l, ∑ s, (if src s = l then w j s else 0) = ∑ s, if tgt s = l then w j s else 0 := by
  classical
  have harc : ∀ j, ∀ i : Fin (m j), ∀ t ∈ uIcc (v j i) (u j ((i : ℕ) + 1)), c j t ∈ S.core :=
    fun j i t ht => H.mem_core_of_slab (hZ (hmid j t)) (hout j i t ht)
  let σ := (j : Fin n) × Fin (m j)
  let rot : σ ≃ σ := Equiv.sigmaCongrRight fun j => finRotate (m j)
  let before : σ → σ := rot.symm
  let p : σ → E3 := fun s => if sgn s.1 s.2 = 1 then c s.1 (u s.1 s.2) else c s.1 (v s.1 s.2)
  let q : σ → E3 := fun s => if sgn s.1 s.2 = 1 then c s.1 (v s.1 s.2) else c s.1 (u s.1 s.2)
  let rep : σ → E3 := fun s => c s.1 (v s.1 s.2)
  let src : σ → σ := fun s => if sgn s.1 s.2 = 1 then before s else s
  let tgt : σ → σ := fun s => if sgn s.1 s.2 = 1 then s else before s
  have hnext : ∀ j (i : Fin (m j)),
      c j (u j (finRotate (m j) i : ℕ)) = c j (u j ((i : ℕ) + 1)) := by
    intro j i
    obtain ⟨k, hk⟩ : ∃ k, m j = k + 1 := ⟨m j - 1, by have := i.isLt; omega⟩
    revert i
    rw [hk]
    intro i
    rw [coe_finRotate]
    split_ifs with h
    · rw [h, Fin.val_last, ← hk, hclosed]
    · rfl
  have hmid' : ∀ j t (W : Set E3), c j t ∈ W → c j t ∈ Z ∩ W :=
    fun j t W h => ⟨hmid j t, h⟩
  have hprev : ∀ s : σ, JoinedIn (Z ∩ S.core)
      (c s.1 (u s.1 s.2)) (rep (before s)) := fun s => by
    obtain ⟨s', rfl⟩ : ∃ s', rot s' = s := ⟨rot.symm s, rot.apply_symm_apply s⟩
    show JoinedIn _ (c s'.1 (u s'.1 (finRotate (m s'.1) s'.2 : ℕ))) (rep (rot.symm (rot s')))
    rw [rot.symm_apply_apply, hnext]
    exact (joinedIn_of_forall_uIcc (hc s'.1) fun t ht =>
      hmid' _ _ _ (harc s'.1 s'.2 t ht)).symm
  have hself : ∀ s : σ, JoinedIn (Z ∩ S.core)
      (c s.1 (v s.1 s.2)) (rep s) := fun s =>
    JoinedIn.refl (hmid' _ _ _ (harc s.1 s.2 _ left_mem_uIcc))
  have hneg : ∀ j i, sgn j i ≠ 1 → sgn j i = -1 := fun j i h => (hsgn j i).resolve_left h
  refine ⟨σ, inferInstance, inferInstance, fun s => bore s.1 s.2, p, q, rep, src, tgt,
    fun l s => coef l s.1 * sgn s.1 s.2, fun s => ?_, fun s => ?_, fun s => ?_, fun s => ?_,
    fun s => ?_, fun k l => ?_, fun l a => ?_⟩
  · obtain ⟨h₁, h₂⟩ := hside s.1 s.2
    by_cases h : sgn s.1 s.2 = 1
    · simpa [p, h] using h₁
    · simp only [p, if_neg h]
      rw [hneg _ _ h] at h₂
      push_cast at h₂
      linarith
  · obtain ⟨h₁, h₂⟩ := hside s.1 s.2
    by_cases h : sgn s.1 s.2 = 1
    · simpa [q, h] using h₂
    · simp only [q, if_neg h]
      rw [hneg _ _ h] at h₁
      push_cast at h₁
      linarith
  · have hJ := joinedIn_of_forall_uIcc (hc s.1) fun t ht =>
      hmid' _ _ _ (hpass s.1 s.2 t ht)
    by_cases h : sgn s.1 s.2 = 1
    · simpa [p, q, h] using hJ
    · simpa [p, q, h] using hJ.symm
  · by_cases h : sgn s.1 s.2 = 1
    · simpa [p, src, h] using hprev s
    · simpa [p, src, h] using hself s
  · by_cases h : sgn s.1 s.2 = 1
    · simpa [q, tgt, h] using hself s
    · simpa [q, tgt, h] using hprev s
  · rw [← hinv k l, Fintype.sum_sigma]
    simp only [Finset.mul_sum, mul_ite, mul_zero]
  · -- a passage and the one after it meet in an arc with opposite weights
    have key : ∀ s : σ, (if src s = a then coef l s.1 * sgn s.1 s.2 else 0) -
        (if tgt s = a then coef l s.1 * sgn s.1 s.2 else 0) =
          (if before s = a then coef l s.1 else 0) - (if s = a then coef l s.1 else 0) := by
      intro s
      simp only [src, tgt]
      by_cases h : sgn s.1 s.2 = 1
      · simp [h]
      · simp only [if_neg h]
        rw [hneg _ _ h]
        split_ifs <;> ring
    have hbefore : ∑ s : σ, (if before s = a then coef l s.1 else 0) = coef l a.1 := by
      rw [Finset.sum_eq_single (rot a) (fun s _ hs => if_neg fun h => hs (by rw [← h]; exact
        (rot.apply_symm_apply s).symm)) (by simp)]
      rw [if_pos (show before (rot a) = a from rot.symm_apply_apply a)]
      rfl
    dsimp only
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun s _ => key s,
      Finset.sum_sub_distrib, hbefore, Finset.sum_ite_eq', if_pos (Finset.mem_univ a), sub_self]

end SheetData.IsGood

end FarFloer.HaydenSundberg

end

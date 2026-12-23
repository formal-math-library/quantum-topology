/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.FiniteType.Basic
import Canon.Lemmas.Cluster.FiniteType.ColumnFrame
import Canon.Lemmas.Cluster.FiniteType.TypeUnique

/-!
# The Cartan matrix along a mutation class of finite type

The columns of the frames reached from the simple roots are the images of the simple roots under
an automorphism of the lattice that respects the divisibilities of the roots. At a matrix whose
Cartan counterpart is again a positive Cartan matrix this automorphism shows, by the uniqueness
of root bases, that the two Cartan matrices differ only by a renumbering.
-/

namespace Cluster

namespace PosCartan

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (M : PosCartan ι)

/-- A frame made of the images of the simple roots under an automorphism respecting the
divisibilities, with the squares of the simple roots. -/
def IsFrameBasis (r : ι → ℕ) (B : Matrix ι ι ℤ) (φ : (ι → ℤ) ≃ₗ[ℤ] (ι → ℤ)) : Prop :=
  IntegralMap M.d φ ∧ IntegralMap M.d φ.symm ∧ FiniteType.Symmetrizes M.d B ∧
    M.Frame r B (fun j => φ (simpleRoot ι j)) ∧
    ∀ j, M.form (φ (simpleRoot ι j)) (φ (simpleRoot ι j)) = 2 * M.d j

/-- A frame basis can be mutated in every direction. -/
theorem IsFrameBasis.mutate {r : ι → ℕ} {B : Matrix ι ι ℤ} {φ : (ι → ℤ) ≃ₗ[ℤ] (ι → ℤ)}
    (h : M.IsFrameBasis r B φ) (hr : r.Injective) (k : ι) :
    ∃ φ', M.IsFrameBasis r (matrixMutation id B k) φ' := by
  obtain ⟨hint, hint', hB, hF, hn⟩ := h
  set s := columnSign (φ (simpleRoot ι k)) with hs
  set m : ι → ℤ := fun j => max (s * B k j) 0 with hmdef
  have hm : m k = 0 := by simp [hmdef, hB.diag]
  have hdvd : ∀ j, M.d j ∣ M.d k * m j := fun j => by
    rcases max_choice (s * B k j) 0 with h0 | h0 <;> simp only [hmdef, h0]
    · exact ⟨-(s * B j k), by linear_combination s * hB.2 k j⟩
    · simp
  have hop := integralMap_columnOp hm hdvd
  have hcol : (fun j => ((columnOp k m hm).trans φ) (simpleRoot ι j)) =
      columnMutation B k (fun j => φ (simpleRoot ι j)) := by
    funext j
    rcases eq_or_ne j k with rfl | hj
    · simp [columnOp_simpleRoot_self, columnMutation_self, LinearEquiv.trans_apply]
    · rw [LinearEquiv.trans_apply, columnOp_simpleRoot_of_ne hj, map_add, map_smul]
      simp [columnMutation, hj, hmdef, hs]
  have hF' := hF.mutation hr k
  rw [← hcol] at hF'
  refine ⟨(columnOp k m hm).trans φ, hint.comp hop, ?_, hB.mutate k, hF', fun j => ?_⟩
  · rw [LinearEquiv.trans_symm, columnOp_symm]
    exact hop.comp hint'
  · rcases eq_or_ne j k with rfl | hj
    · simp [LinearEquiv.trans_apply, columnOp_simpleRoot_self, M.form_neg_neg, hn]
    by_cases hkj : B k j = 0
    · simp [LinearEquiv.trans_apply, columnOp_simpleRoot_of_ne hj, hmdef, hkj, hn]
    · have e1 : matrixMutation id B k k j = -B k j := by simp [matrixMutation]
      have e2 : matrixMutation id B k j k = -B j k := by simp [matrixMutation]
      have h1 := hF'.exchange_skew k j
      rw [e1, e2] at h1
      have hk : M.form (((columnOp k m hm).trans φ) (simpleRoot ι k))
          (((columnOp k m hm).trans φ) (simpleRoot ι k)) = 2 * M.d k := by
        simp [LinearEquiv.trans_apply, columnOp_simpleRoot_self, M.form_neg_neg, hn]
      rw [hk] at h1
      have hjk : B j k ≠ 0 := fun h0 => hkj ((hB.eq_zero_iff j k).1 h0)
      refine mul_right_cancel₀ hjk ?_
      linear_combination -h1 - 2 * hB.2 k j

/-- The simple roots make a frame basis of an acyclic matrix with the given Cartan counterpart. -/
theorem isFrameBasis_simpleRoot {r : ι → ℕ} (hr : r.Injective) {B : Matrix ι ι ℤ}
    (hB : FiniteType.Symmetrizes M.d B) (hA : ∀ i j, i ≠ j → M.A i j = -|B i j|)
    (horder : ∀ i j, 0 < B i j → r i < r j) : M.IsFrameBasis r B (LinearEquiv.refl ℤ _) := by
  refine ⟨integralMap_id M.d, integralMap_id M.d, hB,
    M.frame_simpleRoot hr hB.2 hA fun i j hij => horder j i ?_, fun j => M.form_simpleRoot_self j⟩
  exact (hB.pos_iff j i).2 hij

/-- At two columns of a frame the form and the skew product agree up to sign. -/
theorem Frame.abs_form {r : ι → ℕ} (hr : r.Injective) {B : Matrix ι ι ℤ} {C : ι → ι → ℤ}
    (h : M.Frame r B C) {i j : ι} (hij : i ≠ j) :
    2 * |M.form (C i) (C j)| = |M.form (C i) (C i) * B i j| := by
  rw [h.exchange, abs_mul, abs_two, ← M.euler_add_euler hr (C i) (C j)]
  suffices H : M.euler r (C i) (C j) = 0 ∨ M.euler r (C j) (C i) = 0 by
    rcases H with H | H <;> rw [H] <;> simp
  obtain ⟨key, hkey⟩ := M.exists_isRootKey hr
  have hpp : ∀ a b, M.IsRoot a → IsPosVec a → M.IsRoot b → IsPosVec b → a ≠ b →
      M.euler r a b ≤ 0 → M.euler r b a ≤ 0 → M.euler r a b = 0 ∨ M.euler r b a = 0 := by
    intro a b ha hpa hb hpb hne h1 h2
    rcases lt_trichotomy (key a) (key b) with hk | hk | hk
    · exact Or.inl (le_antisymm h1 ((hkey a b ha hpa hb hpb).2 hk).1)
    · exact absurd ((hkey a b ha hpa hb hpb).1 hk) hne
    · exact Or.inr (le_antisymm h2 ((hkey b a hb hpb ha hpa).2 hk).1)
  have hne' : C i ≠ C j := fun e => (h.ne_and_ne_neg hij 0).1 (by simpa using e)
  by_cases hi : IsPosVec (C i) <;> by_cases hj : IsPosVec (C j)
  · exact hpp _ _ (h.root i) hi (h.root j) hj hne' (h.same i j hij (iff_of_true hi hj))
      (h.same j i hij.symm (iff_of_true hj hi))
  · exact Or.inl (h.opposite i j hi (h.neg_of_not_pos hj))
  · exact Or.inr (h.opposite j i hj (h.neg_of_not_pos hi))
  · have hi' := isPosVec_neg.2 (h.neg_of_not_pos hi)
    have hj' := isPosVec_neg.2 (h.neg_of_not_pos hj)
    have := hpp (-C i) (-C j) (h.root i).neg hi' (h.root j).neg hj'
      (fun e => hne' (neg_injective e)) (by simpa using h.same i j hij (iff_of_false hi hj))
      (by simpa using h.same j i hij.symm (iff_of_false hj hi))
    simpa using this

/-- Positive Cartan matrices that are the Cartan counterparts of two mutation equivalent
matrices, with one symmetrizer, differ only by a renumbering of the indices. -/
theorem exists_equiv_of_reach (M' : PosCartan ι) (hd : M'.d = M.d) {r : ι → ℕ}
    (hr : r.Injective) {B B' : Matrix ι ι ℤ} (hB : FiniteType.Symmetrizes M.d B)
    (hA : ∀ i j, i ≠ j → M.A i j = -|B i j|) (horder : ∀ i j, 0 < B i j → r i < r j)
    (hreach : Quiv.Reach B B') (hA' : ∀ i j, i ≠ j → M'.A i j = -|B' i j|) :
    ∃ e : ι ≃ ι, ∀ i j, M'.A i j = M.A (e i) (e j) := by
  have key : ∃ φ, M.IsFrameBasis r B' φ := by
    clear hA'
    induction hreach with
    | refl => exact ⟨_, M.isFrameBasis_simpleRoot hr hB hA horder⟩
    | tail _ hst ih =>
      obtain ⟨φ, hφ⟩ := ih
      obtain ⟨k, rfl⟩ := hst
      exact hφ.mutate M hr k
  obtain ⟨φ, hint, hint', -, hF, hn⟩ := key
  refine M.exists_equiv_of_abs_form (M' := M') hd φ hint hint' hn fun i j hij => ?_
  have h := Frame.abs_form M hr hF hij
  rw [hn, mul_assoc, abs_mul, abs_two] at h
  rw [hA' i j hij, mul_neg, abs_neg, abs_mul, abs_abs]
  rw [abs_mul] at h
  omega

end PosCartan

end Cluster

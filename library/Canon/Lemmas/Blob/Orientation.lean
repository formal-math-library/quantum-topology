import Canon.Lemmas.Blob.Oriented
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Sort

/-! # Tuples as oriented chains

A tuple `v` with coefficient `x` gives the oriented chain on the set of its entries with the sign
that sorts it. It is zero when an entry repeats, changes by the sign of a permutation of the
entries, and its boundary deletes the entries with alternating signs.
-/

namespace BlobComplex

open Finsupp

variable (k : Type*) {β M : Type*} [CommRing k] [LinearOrder β] [AddCommGroup M] [Module k M]

variable (M) in
/-- The oriented chain of a tuple. -/
noncomputable def orient : ∀ {m : ℕ}, (Fin m → β) → M →ₗ[k] (Finset β →₀ M)
  | 0, _ => Finsupp.lsingle ∅
  | _ + 1, v => (insertVertex k M (v 0)).comp (orient (Fin.tail v))

/-- The oriented chain of a tuple is supported on the set of its entries, with a sign. -/
theorem orient_eq_single {m : ℕ} (v : Fin m → β) :
    ∃ e : k, ∀ x : M, orient k M v x = single (Finset.univ.image v) (e • x) ∧
      (Function.Injective v → e * e = 1) := by
  induction m with
  | zero => exact ⟨1, fun x ↦ ⟨by simp [orient], fun _ ↦ one_mul 1⟩⟩
  | succ m ih =>
    obtain ⟨e, he⟩ := ih (Fin.tail v)
    have himg : Finset.univ.image v = insert (v 0) (Finset.univ.image (Fin.tail v)) := by
      ext b
      simp [Fin.exists_fin_succ, Fin.tail, eq_comm]
    by_cases h : v 0 ∈ Finset.univ.image (Fin.tail v)
    · refine ⟨0, fun x ↦ ⟨?_, fun hv ↦ ?_⟩⟩
      · simp [orient, (he x).1, insertVertex_single_of_mem h]
      · obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h
        exact absurd (hv hi) (Fin.succ_ne_zero i)
    · refine ⟨placeSign k (Finset.univ.image (Fin.tail v)) (v 0) * e, fun x ↦ ⟨?_, fun hv ↦ ?_⟩⟩
      · simp [orient, (he x).1, insertVertex_single_of_notMem h, himg, mul_smul]
      · rw [mul_mul_mul_comm, placeSign_mul_self, (he x).2 (hv.comp (Fin.succ_injective _)),
          one_mul]

/-- Exchanging two neighbouring entries negates the chain. -/
theorem orient_swap {m : ℕ} (i : Fin m) (v : Fin (m + 1) → β) (x : M) :
    orient k M (v ∘ Equiv.swap i.castSucc i.succ) x = -orient k M v x := by
  induction m with
  | zero => exact i.elim0
  | succ m ih =>
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · have h : Fin.tail (Fin.tail (v ∘ Equiv.swap (0 : Fin (m + 2)) 1)) =
          Fin.tail (Fin.tail v) := by
        funext l
        simp only [Fin.tail, Function.comp_apply]
        rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)]
        simp [Fin.ext_iff]
      simp only [orient, LinearMap.comp_apply, Fin.castSucc_zero, Fin.succ_zero_eq_one, h]
      simp only [Fin.tail, Function.comp_apply, Fin.succ_zero_eq_one, Equiv.swap_apply_left,
        Equiv.swap_apply_right]
      exact insertVertex_anticomm _ _ _
    · have h : Fin.tail (v ∘ Equiv.swap j.succ.castSucc j.succ.succ) =
          Fin.tail v ∘ Equiv.swap j.castSucc j.succ := by
        funext l
        simp only [Fin.tail, Function.comp_apply, Fin.castSucc_succ]
        rw [(Fin.succ_injective _).swap_apply]
      have h0 : (v ∘ Equiv.swap j.succ.castSucc j.succ.succ) 0 = v 0 := by
        rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne]
        · simp [Fin.ext_iff]
        · exact (Fin.succ_ne_zero _).symm
      rw [orient, LinearMap.comp_apply, h, h0, ih, map_neg]
      rfl

/-- Permuting the entries multiplies the chain by the sign of the permutation. -/
theorem orient_comp_perm {m : ℕ} (σ : Equiv.Perm (Fin m)) (v : Fin m → β) (x : M) :
    orient k M (v ∘ σ) x = (Equiv.Perm.sign σ : ℤ) • orient k M v x := by
  cases m with
  | zero => simp [Subsingleton.elim σ 1]
  | succ m =>
    have hσ : σ ∈ Submonoid.closure (Set.range fun i : Fin m ↦ Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]
      exact Submonoid.mem_top σ
    induction hσ using Submonoid.closure_induction generalizing v with
    | mem s hs =>
      obtain ⟨i, rfl⟩ := hs
      rw [orient_swap, Equiv.Perm.sign_swap (Fin.castSucc_lt_succ).ne]
      simp
    | one => simp
    | mul s t _ _ hs ht =>
      rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, ht, hs, smul_smul, map_mul, Units.val_mul,
        mul_comm]

/-- The boundary of the chain of a tuple deletes its entries with alternating signs. -/
theorem boundary_orient {m : ℕ} (v : Fin (m + 1) → β) (x : M) :
    boundary k β M (orient k M v x) =
      ∑ i : Fin (m + 1), (-1 : k) ^ (i : ℕ) • orient k M (v ∘ i.succAbove) x := by
  induction m with
  | zero => simp [orient, insertVertex_single_of_notMem, boundary_single, placeSign,
      Finset.filter_singleton]
  | succ m ih =>
    rw [orient, LinearMap.comp_apply,
      eq_sub_of_add_eq (boundary_insertVertex (k := k) (v 0) _), ih]
    conv_rhs => rw [Fin.sum_univ_succ]
    have h : ∀ i : Fin (m + 1), orient k M (v ∘ i.succ.succAbove) x =
        insertVertex k M (v 0) (orient k M (Fin.tail v ∘ i.succAbove) x) := by
      intro i
      rw [orient, LinearMap.comp_apply]
      have ht : Fin.tail (v ∘ i.succ.succAbove) = Fin.tail v ∘ i.succAbove := by
        funext l
        simp [Fin.tail]
      rw [ht]
      simp
    simp only [h, map_sum, map_smul, Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ,
      mul_neg, mul_one, neg_smul, Finset.sum_neg_distrib, ← sub_eq_add_neg]
    congr 2

/-- An oriented simplex is the chain of the tuple listing its elements in increasing order. -/
theorem orient_orderEmbOfFin (S : Finset β) {m : ℕ} (h : S.card = m) (x : M) :
    orient k M (S.orderEmbOfFin h) x = single S x := by
  induction m generalizing S with
  | zero => simp [orient, Finset.card_eq_zero.1 h]
  | succ m ih =>
    have hne : S.Nonempty := Finset.card_pos.1 (by omega)
    have h' : (S.erase (S.min' hne)).card = m := by
      rw [Finset.card_erase_of_mem (S.min'_mem hne), h, Nat.add_sub_cancel]
    have h0 : S.orderEmbOfFin h 0 = S.min' hne := Finset.orderEmbOfFin_zero h (Nat.succ_pos _)
    have ht : Fin.tail (S.orderEmbOfFin h) = (S.erase (S.min' hne)).orderEmbOfFin h' := by
      refine Finset.orderEmbOfFin_unique h' (fun i ↦ Finset.mem_erase.2
        ⟨?_, Finset.orderEmbOfFin_mem _ _ _⟩) ((OrderEmbedding.strictMono _).comp Fin.strictMono_succ)
      rw [← h0]
      exact fun he ↦ Fin.succ_ne_zero i ((S.orderEmbOfFin h).injective he)
    have hsign : placeSign k (S.erase (S.min' hne)) (S.min' hne) = 1 := by
      rw [placeSign, Finset.filter_false_of_mem, Finset.card_empty, pow_zero]
      intro b hb
      exact not_lt.2 (S.min'_le b (Finset.mem_of_mem_erase hb))
    rw [orient, LinearMap.comp_apply, ht, ih _ h', h0,
      insertVertex_single_of_notMem (Finset.notMem_erase _ _),
      Finset.insert_erase (S.min'_mem hne), hsign, one_smul]

end BlobComplex

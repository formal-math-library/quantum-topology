/-
Sign coherence of the c-vectors of a skew-symmetrisable matrix.
-/
import Canon.Bridge.Proofs.Cluster.ThetaBases.Principal
import Canon.Lemmas.Checks.Cluster.AdjacentChamber

/-!
# Sign coherence of c-vectors

The c-vectors of a seed with principal coefficients are the columns of the lower half of its
exchange matrix.  Every one of them has only non-negative or only non-positive entries, for every
skew-symmetrisable matrix: the entries in a column are the coordinates at one index of the chamber
vectors of the first seed as seen from the last one.

## Main definitions

* `Checks.CVectors.seedAfter`: the seed after a list of mutations.
* `Checks.CVectors.cVector`: its c-vectors.

## Main statements

* `Checks.CVectors.exists_sign_cVector`: Corollary 5.5 of Gross, Hacking, Keel and Kontsevich.
-/

noncomputable section

open Cluster Cluster.SkewSymmetrizableSeed Matrix
open Checks.ClusterChamber (dir)

namespace Checks.CVectors

variable {n : ℕ}

/-- The seed with principal coefficients after the mutations of the list, the first one first. -/
def seedAfter (ε : Matrix (Fin n) (Fin n) ℤ) (ks : List (Fin n)) :=
  ks.foldl (fun T k => mutationAt (dir k) T.1 T.2) (principalInitialSeed ε)

/-- The upper half of the exchange matrix of the seed after the mutations of the list. -/
def exchangeBlock (ε : Matrix (Fin n) (Fin n) ℤ) (ks : List (Fin n)) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => (seedAfter ε ks).2 (Fin.castAdd n i) (dir j)

/-- The c-vectors of the seed after the mutations of the list: the columns of the lower half of
its exchange matrix. -/
def cVector (ε : Matrix (Fin n) (Fin n) ℤ) (ks : List (Fin n)) (i a : Fin n) : ℤ :=
  (seedAfter ε ks).2 (Fin.natAdd n a) (dir i)

variable (ε : Matrix (Fin n) (Fin n) ℤ) (ks : List (Fin n))

/-- One mutation more at the end of the list mutates the last seed. -/
theorem seedAfter_append (k : Fin n) : seedAfter ε (ks ++ [k]) =
    mutationAt (dir k) (seedAfter ε ks).1 (seedAfter ε ks).2 := by
  simp [seedAfter]

/-- Different indices give different exchangeable indices of the seeds with principal coefficients.
-/
theorem dir_eq_dir_iff {i k : Fin n} : dir i = dir k ↔ i = k := by
  rw [Subtype.ext_iff]
  exact (Fin.castAdd_injective n n).eq_iff

/-- The index of a coefficient is never an exchangeable one. -/
theorem natAdd_ne_castAdd (a k : Fin n) : Fin.natAdd n a ≠ Fin.castAdd n k := fun h => by
  have := congrArg Fin.val h
  simp at this
  omega

/-- The upper half follows the mutations. -/
theorem exchangeBlock_append (k : Fin n) :
    exchangeBlock ε (ks ++ [k]) = matrixMutation id (exchangeBlock ε ks) k := by
  ext i j
  simp [exchangeBlock, seedAfter_append, mutationAt, matrixMutation, dir_eq_dir_iff]

/-- Before any mutation the upper half of the exchange matrix is the transpose of `ε`. -/
theorem exchangeBlock_nil : exchangeBlock ε [] = εᵀ := by
  ext i j
  simp [exchangeBlock, seedAfter, principalInitialSeed]

/-- Before any mutation the c-vectors are the unit vectors. -/
theorem cVector_nil (i a : Fin n) : cVector ε [] i a = if a = i then 1 else 0 := by
  simp only [cVector, seedAfter, List.foldl_nil, principalInitialSeed, Matrix.of_apply,
    finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_symm_apply_castAdd, Sum.elim_inr,
    Sum.elim_inl, id]

/-- A mutation at `k` changes the sign of the c-vector at `k`. -/
theorem cVector_append_self (k a : Fin n) : cVector ε (ks ++ [k]) k a = -cVector ε ks k a := by
  rw [cVector, seedAfter_append]
  exact matrixMutation_of_eq _ _ _ _ _ (Or.inr rfl)

/-- A product with the positive part of an entry, by the sign of the factor. -/
theorem max_mul_add_mul_max {x y s : ℤ} (hs : s = 1 ∨ s = -1) (h : 0 ≤ s * x) :
    max x 0 * y + x * max (-y) 0 = max (s * y) 0 * x := by
  rcases hs with rfl | rfl
  · rw [one_mul] at h
    rw [max_eq_left h, one_mul]
    linear_combination -x * max_zero_sub_max_neg_zero y
  · have h' : x ≤ 0 := by omega
    rw [max_eq_right h', neg_one_mul]
    ring

/-- If the sign `s` times the entry `a` of the c-vector at `k` is not negative, then a mutation at
`k` adds to the entry `a` of the c-vector at `i ≠ k` the one at `k`, multiplied by the positive part
of `s` times the entry `(k, i)` of the upper half. -/
theorem cVector_append_of_ne {i k : Fin n} (hi : i ≠ k) {s : ℤ} (hs : s = 1 ∨ s = -1) {a : Fin n}
    (h : 0 ≤ s * cVector ε ks k a) : cVector ε (ks ++ [k]) i a =
      cVector ε ks i a + max (s * exchangeBlock ε ks k i) 0 * cVector ε ks k a := by
  rw [← max_mul_add_mul_max hs h, cVector, seedAfter_append]
  refine (matrixMutation_of_ne _ _ _ _ _ (fun e => ?_) fun e => hi (dir_eq_dir_iff.1 e)).trans
    (add_assoc _ _ _)
  exact natAdd_ne_castAdd a k e

variable {ε} {d : Fin n → ℕ+}

/-- The multipliers symmetrise the exchange matrices of all seeds. -/
theorem exchangeBlock_skew (hε : ∀ i j, ((d i : ℕ) : ℤ) * ε i j = -(((d j : ℕ) : ℤ) * ε j i))
    (i j : Fin n) : ((d j : ℕ) : ℤ) * exchangeBlock ε ks i j =
      -(((d i : ℕ) : ℤ) * exchangeBlock ε ks j i) := by
  induction ks using List.reverseRecOn generalizing i j with
  | nil => simpa only [exchangeBlock_nil, transpose_apply] using hε j i
  | append_singleton ks k ih =>
    rw [exchangeBlock_append]
    by_cases h : i = k ∨ j = k
    · rw [matrixMutation_of_eq id _ k i j h, matrixMutation_of_eq id _ k j i h.symm, mul_neg, ih]
      ring
    · rw [not_or] at h
      rw [matrixMutation_of_ne id _ k i j h.1 h.2, matrixMutation_of_ne id _ k j i h.2 h.1]
      simp only [id]
      set η := exchangeBlock ε ks
      have hd : (0 : ℤ) < (d k : ℕ) := by exact_mod_cast (d k).pos
      have hp : ∀ a, ((d k : ℕ) : ℤ) * max (η a k) 0 = ((d a : ℕ) : ℤ) * max (-η k a) 0 := by
        intro a
        rw [mul_max_of_nonneg _ _ hd.le, mul_max_of_nonneg _ _ (Int.natCast_nonneg _), ih a k,
          mul_neg, mul_zero, mul_zero]
      refine mul_left_cancel₀ hd.ne' ?_
      linear_combination ((d k : ℕ) : ℤ) * ih i j + ((d j : ℕ) : ℤ) * η k j * hp i +
        ((d i : ℕ) : ℤ) * max (-η k i) 0 * ih k j + ((d j : ℕ) : ℤ) * max (-η k j) 0 * ih i k +
        ((d i : ℕ) : ℤ) * η k i * hp j

/-- The factors `D / d i` of the coordinates symmetrise them from the other side. -/
theorem multiplierLcm_div_mul_exchangeBlock
    (hε : ∀ i j, ((d i : ℕ) : ℤ) * ε i j = -(((d j : ℕ) : ℤ) * ε j i)) (i j : Fin n) :
    ((multiplierLcm d / d i : ℕ) : ℤ) * exchangeBlock ε ks i j =
      -(((multiplierLcm d / d j : ℕ) : ℤ) * exchangeBlock ε ks j i) := by
  have hD : ∀ i, ((d i : ℕ) : ℤ) * (multiplierLcm d / d i : ℕ) = multiplierLcm d := fun i => by
    exact_mod_cast Nat.mul_div_cancel' (coe_dvd_multiplierLcm d i)
  refine mul_left_cancel₀ (mul_ne_zero (a := ((d i : ℕ) : ℤ)) (b := ((d j : ℕ) : ℤ))
    (by exact_mod_cast (d i).ne_zero) (by exact_mod_cast (d j).ne_zero)) ?_
  linear_combination (multiplierLcm d : ℤ) * exchangeBlock_skew ks hε i j +
    ((d j : ℕ) : ℤ) * exchangeBlock ε ks i j * hD i +
    ((d i : ℕ) : ℤ) * exchangeBlock ε ks j i * hD j

/-- Mutation commutes with transposition. -/
theorem matrixMutation_transpose {κ : Type*} [DecidableEq κ] (A : Matrix κ κ ℤ) (k : κ) :
    matrixMutation id Aᵀ k = (matrixMutation id A k)ᵀ := by
  ext i j
  simp only [matrixMutation, transpose_apply, of_apply, id, or_comm (a := i = k)]
  congr 3
  ring

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι} {d' : ι → ℕ+}

/-- The entries of the c-vectors are the coordinates of the chamber vectors of the first seed seen
from the last one, in every matrix of full rank whose exchangeable block is the transpose of that
of the last seed. -/
theorem exists_isChamberVectors_cVector (e : Fin n ≃ ex) (ε : Matrix (Fin n) (Fin n) ℤ)
    (ks : List (Fin n)) : ∀ B : Matrix ι ex ℤ, IsScaledFullRank d' B →
      (∀ i j, B (e i) (e j) = exchangeBlock ε ks j i) →
      ∃ v : ι → ι → ℤ, (∀ a i, v (e a) (e i) = cVector ε ks i a) ∧
        ∀ x : ι → ℝ, (∀ a, 0 < x a) → ∃ S, IsChamberVectors S x B v := by
  induction ks using List.reverseRecOn with
  | nil =>
    exact fun B _ _ => ⟨_, fun a i => by
      simp [cVector_nil, Pi.single_apply, Subtype.ext_iff.symm, eq_comm],
      fun x _ => ⟨x, .refl B⟩⟩
  | append_singleton ks k ih =>
    intro B hB hsq
    set B' := matrixMutation (fun j : ex => (j : ι)) B (e k)
    have hsq' : ∀ i j, B' (e i) (e j) = exchangeBlock ε ks j i := fun i j => by
      have h1 : B' (e i) (e j) = matrixMutation id (Matrix.of fun i j => B (e i) (e j)) k i j := by
        simp [B', matrixMutation, e.injective.eq_iff]
      rw [h1, show Matrix.of (fun i j => B (e i) (e j)) = (exchangeBlock ε (ks ++ [k]))ᵀ from
        Matrix.ext hsq, matrixMutation_transpose, exchangeBlock_append,
        matrixMutation_matrixMutation, transpose_apply]
    obtain ⟨v, hrun, hv⟩ := ih B' (hB.matrixMutation _) hsq'
    obtain ⟨S₀, hS₀⟩ := hv _ fun _ => one_pos
    obtain ⟨f, hf, hsign⟩ := hS₀.exists_sign (hB.matrixMutation _) (e k)
    refine ⟨fun a => shearPoint (e k : ι) (exchangeShift B (e k) f) (v a), fun a i => ?_,
      fun x hx => ?_⟩
    · beta_reduce
      have ha : 0 ≤ -f * cVector ε ks k a := by
        have h := hsign (e a)
        rw [hrun] at h
        linarith
      by_cases hi : i = k
      · subst hi
        simp [shearPoint, cVector_append_self, hrun]
      · rw [cVector_append_of_ne ε ks hi (s := -f) (by omega) ha, shearPoint,
          Function.update_of_ne (fun h => hi (e.injective (Subtype.ext h)))]
        have hb : exchangeBlock ε ks k i = -B (e i) (e k) := by
          rw [← hsq']
          exact matrixMutation_of_eq _ B (e k) (e i : ι) (e k) (.inr rfl)
        simp [exchangeShift, hrun, hb]
    · set y := (∏ i, x i ^ (B i (e k)).toNat + ∏ i, x i ^ (-B i (e k)).toNat) / x (e k)
      have hy : 0 < y := div_pos (add_pos (Finset.prod_pos fun i _ => pow_pos (hx i) _)
        (Finset.prod_pos fun i _ => pow_pos (hx i) _)) (hx _)
      obtain ⟨S, hS⟩ := hv (Function.update x (e k) y) fun a => by
        rcases eq_or_ne a (e k : ι) with rfl | ha
        · rwa [Function.update_self]
        · rw [Function.update_of_ne ha]
          exact hx a
      exact ⟨S, .step (e k) f hf (fun a => (hx a).ne') hy.ne' (mul_div_cancel₀ _ (hx _).ne')
        hS hsign⟩

end General

/-- **Sign coherence** (Corollary 5.5 of the source): every c-vector has only non-negative or only
non-positive entries. -/
theorem exists_sign_cVector (hε : ∀ i j, ((d i : ℕ) : ℤ) * ε i j = -(((d j : ℕ) : ℤ) * ε j i))
    (k : Fin n) : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ∀ a, 0 ≤ s * cVector ε ks k a := by
  obtain ⟨e, he⟩ : ∃ e : Fin n ≃ ((Finset.univ : Finset (Fin n)).map Function.Embedding.inl :
      Finset (Fin n ⊕ Fin n)), ∀ i, (e i : Fin n ⊕ Fin n) = Sum.inl i :=
    ⟨Equiv.ofBijective (fun i => ⟨Sum.inl i, Finset.mem_map_of_mem _ (Finset.mem_univ i)⟩)
      ⟨fun a b h => Sum.inl_injective (Subtype.ext_iff.1 h), fun j => by
        obtain ⟨a, -, ha⟩ := Finset.mem_map.1 j.2
        exact ⟨a, Subtype.ext ha⟩⟩, fun _ => rfl⟩
  have hB := isScaledFullRank_principalExchangeMatrix (ex := Finset.univ)
    (d := fun i => ⟨multiplierLcm d / d i,
      Nat.pos_of_ne_zero (by exact_mod_cast multiplierLcm_div_ne_zero d i)⟩)
    fun i j _ => multiplierLcm_div_mul_exchangeBlock ks hε i j
  obtain ⟨v, hrun, hv⟩ := exists_isChamberVectors_cVector e ε ks _ hB fun i j => by
    simp [principalExchangeMatrix, he]
  obtain ⟨S, hS⟩ := hv _ fun _ => one_pos
  obtain ⟨f, hf, hsign⟩ := hS.exists_sign hB (e k)
  refine ⟨-f, by omega, fun a => ?_⟩
  have h := hsign (e a)
  rw [hrun] at h
  linarith

end Checks.CVectors

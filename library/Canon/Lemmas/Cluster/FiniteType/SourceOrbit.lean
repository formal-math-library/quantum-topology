import Canon.Lemmas.Cluster.FiniteType.ReachAcyclic
import Canon.Lemmas.Cluster.FiniteType.RealExchange
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# A periodic orbit of the source sequence

The exchange relations evaluated at positive real numbers, with all coefficients equal to one.
If the exchange orbits are finite, then mutating again and again at
the sources of an acyclic part gives a periodic sequence, and the sums of the logarithms over a
period form a positive vector that shows the part to be dominant.
-/

namespace Cluster.FiniteType

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℤ} {B : Matrix ι ι ℤ}

/-- A list of mutations of an exchange matrix together with a tuple of positive numbers. -/
noncomputable def evalList (p : Matrix ι ι ℤ × (ι → ℝ)) : List ι → Matrix ι ι ℤ × (ι → ℝ)
  | [] => p
  | k :: ks => evalList (matrixMutation id p.1 k, realExchange p.1 p.2 k) ks

/-- An evaluated list of mutations ends in the orbit of the tuple it starts from. -/
theorem evalList_mem_realOrbit (B : Matrix ι ι ℤ) (z : ι → ℝ) (ks : List ι) :
    (evalList (B, z) ks).2 ∈ realOrbit B z := by
  suffices ∀ (ks : List ι) (p : Matrix ι ι ℤ × (ι → ℝ)),
      Relation.ReflTransGen RealStep (z, B) (p.2, p.1) →
        (evalList p ks).2 ∈ realOrbit B z from this ks _ Relation.ReflTransGen.refl
  intro ks
  induction ks with
  | nil => exact fun p hp => ⟨_, hp, rfl⟩
  | cons k ks ih => exact fun p hp => ih _ (hp.tail ⟨k, rfl⟩)

/-- Two lists of evaluated mutations in succession. -/
theorem evalList_append (p : Matrix ι ι ℤ × (ι → ℝ)) (ks ls : List ι) :
    evalList p (ks ++ ls) = evalList (evalList p ks) ls := by
  induction ks generalizing p with
  | nil => rfl
  | cons k ks ih => exact ih _

/-- One round of mutations at the indices of an acyclic part, taken in the order of a rank:
the matrix on the part comes back, and the logarithms follow the source recurrence. -/
theorem evalList_round (hB : Symmetrizes d B) {S : Finset ι} (r : ι → ℤ)
    (hr : ∀ i ∈ S, ∀ j ∈ S, 0 < B i j → r i < r j) :
    ∀ (l : List ι) (P : Finset ι) (C : Matrix ι ι ℤ) (z : ι → ℝ),
      l.Nodup → l.Pairwise (fun a b => r a ≤ r b) → (∀ k ∈ l, k ∉ P) →
      (∀ i, i ∈ S ↔ i ∈ P ∨ i ∈ l) → (∀ i ∈ P, ∀ k ∈ l, r i ≤ r k) →
      (∀ i ∈ S, ∀ j ∈ S, C i j = if i ∈ P ↔ j ∈ P then B i j else -B i j) →
      (∀ i, 0 < z i) → (∀ i, i ∉ S → z i = 1) →
      (∀ i ∈ S, ∀ j ∈ S, (evalList (C, z) l).1 i j = B i j) ∧
      (∀ i, 0 < (evalList (C, z) l).2 i) ∧
      (∀ i, i ∉ l → (evalList (C, z) l).2 i = z i) ∧
      ∀ k ∈ l, Real.log ((evalList (C, z) l).2 k) + Real.log (z k) =
        Real.log (1 + Real.exp (∑ i ∈ S, |(B i k : ℝ)| *
          Real.log (if r i < r k then (evalList (C, z) l).2 i else z i))) := by
  intro l
  induction l with
  | nil =>
    intro P C z _ _ _ hS _ hC hz _
    refine ⟨fun i hi j hj => ?_, hz, fun _ _ => rfl, fun k hk => absurd hk List.not_mem_nil⟩
    have hiP : i ∈ P := ((hS i).1 hi).resolve_right List.not_mem_nil
    have hjP : j ∈ P := ((hS j).1 hj).resolve_right List.not_mem_nil
    show C i j = B i j
    rw [hC i hi j hj, if_pos (iff_of_true hiP hjP)]
  | cons k l ih =>
    intro P C z hnd hpw hdisj hS hPl hC hz hz1
    obtain ⟨hkl, hnd'⟩ := List.nodup_cons.1 hnd
    obtain ⟨hkr, hpw'⟩ := List.pairwise_cons.1 hpw
    have hkP : k ∉ P := hdisj k List.mem_cons_self
    have hkS : k ∈ S := (hS k).2 (Or.inr List.mem_cons_self)
    -- `k` is a source of the current matrix on `S`
    have hsrc : ∀ j ∈ S, C j k ≤ 0 := by
      intro j hj
      rw [hC j hj k hkS]
      by_cases hjP : j ∈ P
      · rw [if_neg fun h => hkP (h.1 hjP)]
        have : ¬ 0 < B k j := fun hp => absurd (hr k hkS j hj hp)
          (not_lt.2 (hPl j hjP k List.mem_cons_self))
        have := hB.pos_iff k j
        omega
      · rw [if_pos (iff_of_false hjP hkP)]
        by_contra hc
        have hlt := hr j hj k hkS (by omega)
        rcases List.mem_cons.1 (((hS j).1 hj).resolve_left hjP) with rfl | hjl
        · exact lt_irrefl _ hlt
        · exact absurd (hkr j hjl) (not_le.2 hlt)
    have habs : ∀ j ∈ S, ((-C j k).toNat : ℝ) = |(B j k : ℝ)| := by
      intro j hj
      have h1 : ((-C j k).toNat : ℤ) = |B j k| := by
        have := hsrc j hj
        rw [Int.toNat_of_nonneg (by omega)]
        have h2 := hC j hj k hkS
        split at h2
        · rw [h2] at this ⊢
          rw [abs_of_nonpos this]
        · rw [h2] at this ⊢
          rw [abs_of_nonneg (by omega), neg_neg]
      rw [← Int.cast_abs, ← h1]
      norm_cast
    set z1 := realExchange C z k with hz1def
    set C1 := matrixMutation id C k with hC1def
    have hz1pos : ∀ i, 0 < z1 i := by
      intro i
      exact realExchange_pos C hz k i
    have hz1ne : ∀ i, i ≠ k → z1 i = z i := fun i hik => by
      rw [hz1def, realExchange_of_ne C z hik]
    have hlog : Real.log (z1 k) + Real.log (z k) =
        Real.log (1 + Real.exp (∑ i ∈ S, |(B i k : ℝ)| * Real.log (z i))) := by
      have hp1 : ∏ j, z j ^ (C j k).toNat = 1 := by
        refine Finset.prod_eq_one fun j _ => ?_
        by_cases hj : j ∈ S
        · rw [Int.toNat_of_nonpos (hsrc j hj), pow_zero]
        · rw [hz1 j hj, one_pow]
      have hp2 : ∏ j, z j ^ (-C j k).toNat = ∏ j ∈ S, z j ^ (-C j k).toNat := by
        refine (Finset.prod_subset (Finset.subset_univ S) fun j _ hj => ?_).symm
        rw [hz1 j hj, one_pow]
      have hp3 : 0 < ∏ j ∈ S, z j ^ (-C j k).toNat := Finset.prod_pos fun j _ => pow_pos (hz j) _
      rw [hz1def, realExchange_self, hp1, hp2,
        Real.log_div (by positivity) (hz k).ne', sub_add_cancel]
      congr 2
      rw [← Real.exp_log hp3, Real.log_prod fun j _ => (pow_pos (hz j) _).ne']
      refine congrArg Real.exp (Finset.sum_congr rfl fun j hj => ?_)
      rw [Real.log_pow, habs j hj]
    obtain ⟨hM, hpos, hout, hrec⟩ := ih (insert k P) C1 z1 hnd' hpw'
      (fun x hx h => (Finset.mem_insert.1 h).elim (fun h => hkl (h ▸ hx))
        (hdisj x (List.mem_cons_of_mem _ hx)))
      (fun i => by rw [hS i, List.mem_cons, Finset.mem_insert]; tauto)
      (fun i hi x hx => (Finset.mem_insert.1 hi).elim (fun h => h ▸ hkr x hx)
        (fun h => hPl i h x (List.mem_cons_of_mem _ hx)))
      (fun i hi j hj => by
        by_cases hik : i = k
        · rw [hC1def, matrixMutation_of_eq id C k i j (Or.inl hik), hC i hi j hj, hik]
          by_cases hjk : j = k
          · simp [hjk, hB.diag]
          · by_cases hjP : j ∈ P <;> simp [hjP, hkP, hjk]
        · by_cases hjk : j = k
          · rw [hC1def, matrixMutation_of_eq id C k i j (Or.inr hjk), hC i hi j hj, hjk]
            by_cases hiP : i ∈ P <;> simp [hiP, hkP, hik]
          · rw [hC1def, matrixMutation_of_ne id C k i j hik hjk, hC i hi j hj]
            have h1 : max (C i k) 0 = 0 := max_eq_right (hsrc i hi)
            have h2 : max (-C k j) 0 = 0 := by
              refine max_eq_right ?_
              have := hsrc j hj
              rw [hC k hkS j hj]
              rw [hC j hj k hkS] at this
              have := hB.pos_iff j k
              have := hB.pos_iff k j
              by_cases hjP : j ∈ P <;> simp [hjP, hkP] at * <;> omega
            simp [h1, h2, hik, hjk])
      hz1pos (fun i hi => by rw [hz1ne i fun h => hi (h ▸ hkS), hz1 i hi])
    have hkk : (evalList (C1, z1) l).2 k = z1 k := hout k hkl
    refine ⟨hM, hpos, fun i hi => ?_, fun m hm => ?_⟩
    · rw [List.mem_cons, not_or] at hi
      exact (hout i hi.2).trans (hz1ne i hi.1)
    · change Real.log ((evalList (C1, z1) l).2 m) + Real.log (z m) = Real.log (1 + Real.exp
        (∑ i ∈ S, |(B i m : ℝ)| *
          Real.log (if r i < r m then (evalList (C1, z1) l).2 i else z i)))
      rcases List.mem_cons.1 hm with rfl | hml
      · rw [hkk, hlog]
        congr 3
        refine Finset.sum_congr rfl fun i hi => ?_
        by_cases him : r i < r m
        · have hil : i ∉ l := fun h => absurd (hkr i h) (not_le.2 him)
          rw [if_pos him, hout i hil, hz1ne i (fun h => lt_irrefl _ (h ▸ him))]
        · rw [if_neg him]
      · have hmk : m ≠ k := fun h => hkl (h ▸ hml)
        rw [← hz1ne m hmk, hrec m hml]
        congr 3
        refine Finset.sum_congr rfl fun i hi => ?_
        by_cases him : r i < r m
        · rw [if_pos him, if_pos him]
        · rw [if_neg him, if_neg him]
          by_cases hik : i = k
          · have hz0 : B i m = 0 := by
              by_contra hne
              have hmS : m ∈ S := (hS m).2 (Or.inr hm)
              rcases lt_or_gt_of_ne hne with hneg | hpos'
              · have := hr m hmS i hi ((hB.pos_iff m i).2 hneg)
                have := hkr m hml
                rw [hik] at *
                omega
              · exact him (hr i hi m hmS hpos')
            simp [hz0]
          · rw [hz1ne i hik]

/-- An acyclic part is dominant when the exchange orbits are finite. -/
theorem dominantOn_of_finiteRealOrbits (hB : Symmetrizes d B) (hfin : FiniteRealOrbits B)
    {S : Finset ι} (hS : AcyclicOn B S) : DominantOn B S := by
  obtain ⟨r, hr⟩ := hS
  set l := S.toList.mergeSort (fun a b => decide (r a ≤ r b)) with hl
  have hperm : l.Perm S.toList := List.mergeSort_perm _ _
  have hmem : ∀ i, i ∈ l ↔ i ∈ S := fun i => by rw [hperm.mem_iff, Finset.mem_toList]
  have hnd : l.Nodup := hperm.nodup_iff.2 S.nodup_toList
  have hpw : l.Pairwise (fun a b => r a ≤ r b) := by
    have := List.pairwise_mergeSort (le := fun a b => decide (r a ≤ r b))
      (fun a b c hab hbc => by simp at hab hbc ⊢; omega)
      (fun a b => by simp; omega) S.toList
    exact this.imp fun h => by simpa using h
  set seq : ℕ → Matrix ι ι ℤ × (ι → ℝ) := fun t =>
    evalList (B, fun _ => 1) (List.replicate t l).flatten with hseq
  have hstep : ∀ t, seq (t + 1) = evalList (seq t) l := fun t => by
    simp only [hseq, List.replicate_succ', List.flatten_append, List.flatten_singleton,
      evalList_append]
  have hinv : ∀ t, (∀ i ∈ S, ∀ j ∈ S, (seq t).1 i j = B i j) ∧ (∀ i, 0 < (seq t).2 i) ∧
      (∀ i, i ∉ S → (seq t).2 i = 1) := by
    intro t
    induction t with
    | zero => exact ⟨fun _ _ _ _ => rfl, fun _ => zero_lt_one, fun _ _ => rfl⟩
    | succ t ih =>
      obtain ⟨h1, h2, h3, -⟩ := evalList_round hB r hr l ∅ (seq t).1 (seq t).2 hnd hpw
        (by simp) (fun i => by simp [hmem i]) (by simp)
        (fun i hi j hj => by simp [ih.1 i hi j hj]) ih.2.1 ih.2.2
      rw [hstep]
      exact ⟨h1, h2, fun i hi => (h3 i fun h => hi ((hmem i).1 h)).trans (ih.2.2 i hi)⟩
  have hrec : ∀ t, ∀ k ∈ S, Real.log ((seq (t + 1)).2 k) + Real.log ((seq t).2 k) =
      Real.log (1 + Real.exp (∑ i ∈ S, |(B i k : ℝ)| *
        Real.log (if r i < r k then (seq (t + 1)).2 i else (seq t).2 i))) := by
    intro t k hk
    obtain ⟨-, -, -, h⟩ := evalList_round hB r hr l ∅ (seq t).1 (seq t).2 hnd hpw
      (by simp) (fun i => by simp [hmem i]) (by simp)
      (fun i hi j hj => by simp [(hinv t).1 i hi j hj]) (hinv t).2.1 (hinv t).2.2
    rw [hstep]
    exact h k ((hmem k).2 hk)
  have hval : ∀ t, (seq t).2 ∈ realOrbit B (fun _ => 1) :=
    fun t => evalList_mem_realOrbit _ _ _
  obtain ⟨a, b, hab, heq⟩ :=
    Set.Finite.exists_lt_map_eq_of_forall_mem hval (hfin _ fun _ => zero_lt_one)
  set W : ι → ℝ := fun i => ∑ t ∈ Finset.Ico a b, Real.log ((seq t).2 i) with hW
  have hW' : ∀ i, ∑ t ∈ Finset.Ico a b, Real.log ((seq (t + 1)).2 i) = W i := by
    intro i
    have h := Finset.sum_Ico_sub (fun t => Real.log ((seq t).2 i)) hab.le
    rw [Finset.sum_sub_distrib] at h
    have h0 : Real.log ((seq b).2 i) - Real.log ((seq a).2 i) = 0 := by
      rw [congrFun heq i, sub_self]
    linarith
  have hkey : ∀ k ∈ S, 0 < W k ∧ ∑ i ∈ S, |(B i k : ℝ)| * W i < 2 * W k := by
    intro k hk
    have hne : (Finset.Ico a b).Nonempty := Finset.nonempty_Ico.2 hab
    have h2 : 2 * W k = ∑ t ∈ Finset.Ico a b,
        Real.log (1 + Real.exp (∑ i ∈ S, |(B i k : ℝ)| *
          Real.log (if r i < r k then (seq (t + 1)).2 i else (seq t).2 i))) := by
      rw [← Finset.sum_congr rfl fun t _ => hrec t k hk, Finset.sum_add_distrib, hW' k]
      ring
    refine ⟨?_, ?_⟩
    · have : (0 : ℝ) < 2 * W k := by
        rw [h2]
        exact Finset.sum_pos (fun t _ => Real.log_pos (lt_add_of_pos_right _ (Real.exp_pos _))) hne
      linarith
    · have h3 : ∑ i ∈ S, |(B i k : ℝ)| * W i = ∑ t ∈ Finset.Ico a b, ∑ i ∈ S, |(B i k : ℝ)| *
          Real.log (if r i < r k then (seq (t + 1)).2 i else (seq t).2 i) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.mul_sum]
        congr 1
        by_cases him : r i < r k
        · simp only [if_pos him, hW']
        · simp only [if_neg him, hW]
      rw [h2, h3]
      refine Finset.sum_lt_sum_of_nonempty hne fun t _ => ?_
      calc _ = Real.log (Real.exp _) := (Real.log_exp _).symm
        _ < _ := Real.log_lt_log (Real.exp_pos _) (lt_add_of_pos_left _ zero_lt_one)
  refine ⟨fun i => if i ∈ S then W i / d i else 1, fun i => ?_, fun i hi => ?_⟩
  · by_cases hi : i ∈ S
    · simp only [if_pos hi]
      exact div_pos (hkey i hi).1 (by exact_mod_cast hB.1 i)
    · simp only [if_neg hi, zero_lt_one]
  · have hdi : (0 : ℝ) < d i := by exact_mod_cast hB.1 i
    simp only [if_pos hi]
    rw [← mul_div_assoc, lt_div_iff₀ hdi, Finset.sum_mul]
    refine lt_of_le_of_lt (le_of_eq (Finset.sum_congr rfl fun j hj => ?_)) (hkey i hi).2
    have hdj : (0 : ℝ) < d j := by exact_mod_cast hB.1 j
    simp only [if_pos hj]
    have he : (d i : ℝ) * |(B i j : ℝ)| = d j * |(B j i : ℝ)| := by
      have := congrArg abs (hB.2 i j)
      rw [abs_neg, abs_mul, abs_mul, abs_of_pos (hB.1 i), abs_of_pos (hB.1 j)] at this
      exact_mod_cast this
    field_simp
    linear_combination W j * he

/-- If the exchange orbits are finite, then every acyclic part of every reachable matrix is
dominant. -/
theorem hereditary_of_finiteRealOrbits (hB : Symmetrizes d B) (hfin : FiniteRealOrbits B) :
    Hereditary B := by
  intro B' hr S hS
  suffices Symmetrizes d B' ∧ FiniteRealOrbits B' from
    dominantOn_of_finiteRealOrbits this.1 this.2 hS
  clear hS
  induction hr with
  | refl => exact ⟨hB, hfin⟩
  | tail _ hstep ih =>
    obtain ⟨k, rfl⟩ := hstep
    exact ⟨ih.1.mutate k, ih.2.mutate (ih.1.diag k)⟩

end Cluster.FiniteType

import Canon.Lemmas.Cluster.FiniteType.Basic

/-!
# The neighbours of a source vertex

If every acyclic part of an exchange matrix is dominant, then two neighbours of a vertex that is
a source relative to a part `T` are never joined within `T`: a shortest chain between them would
close with the vertex an acyclic part in which every vertex has two neighbours, and such a part is
not dominant.
-/

namespace Cluster.FiniteType

open Matrix

variable {ι : Type*} [DecidableEq ι] {d : ι → ℤ} {B : Matrix ι ι ℤ}

/-- A nonempty part in which every index is linked to two others is not dominant. -/
theorem not_dominantOn_of_two_links (hB : Symmetrizes d B) {S : Finset ι} (hS : S.Nonempty)
    (h2 : ∀ i ∈ S, ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ B i a ≠ 0 ∧ B i b ≠ 0) : ¬DominantOn B S := by
  rintro ⟨z, hz, hdom⟩
  set F : ι → ι → ℝ := fun i j => |(B i j : ℝ)| * z j / z i with hF
  have hlt : ∑ i ∈ S, ∑ j ∈ S, F i j < ∑ _i ∈ S, (2 : ℝ) := by
    refine Finset.sum_lt_sum_of_nonempty hS fun i hi => ?_
    simp only [hF, ← Finset.sum_div]
    rw [div_lt_iff₀ (hz i)]
    exact hdom i hi
  have hFnn : ∀ i j, 0 ≤ F i j := fun i j => by
    simp only [hF]
    have := hz i; have := hz j
    positivity
  have hpair : ∀ i j, B i j ≠ 0 → 2 ≤ F i j + F j i := by
    intro i j hne
    have hne' : B j i ≠ 0 := mt (hB.eq_zero_iff i j).2 hne
    have hd : (1 : ℝ) ≤ |(B i j : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    have hd' : (1 : ℝ) ≤ |(B j i : ℝ)| := by exact_mod_cast Int.one_le_abs hne'
    simp only [hF]
    have hi := hz i; have hj := hz j
    rw [div_add_div _ _ hi.ne' hj.ne', le_div_iff₀ (mul_pos hi hj)]
    nlinarith [sq_nonneg (z i - z j), mul_nonneg (sub_nonneg.2 hd) (sq_nonneg (z j)),
      mul_nonneg (sub_nonneg.2 hd') (sq_nonneg (z i))]
  have hsym : ∑ i ∈ S, ∑ j ∈ S, (F i j + F j i) = 2 * ∑ i ∈ S, ∑ j ∈ S, F i j := by
    simp only [Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j => F j i)]
    ring
  have hge : ∑ _i ∈ S, (4 : ℝ) ≤ ∑ i ∈ S, ∑ j ∈ S, (F i j + F j i) := by
    refine Finset.sum_le_sum fun i hi => ?_
    obtain ⟨a, ha, b, hb, hab, hia, hib⟩ := h2 i hi
    calc (4 : ℝ) ≤ (F i a + F a i) + (F i b + F b i) := by
          linarith [hpair i a hia, hpair i b hib]
      _ = ∑ j ∈ ({a, b} : Finset ι), (F i j + F j i) := by rw [Finset.sum_pair hab]
      _ ≤ ∑ j ∈ S, (F i j + F j i) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (by simp [Finset.insert_subset_iff, ha, hb])
            fun j _ _ => add_nonneg (hFnn i j) (hFnn j i)
  simp only [Finset.sum_const, nsmul_eq_mul] at hlt hge
  linarith

/-- A chain within `T` of length `k` from `u` to `w`. -/
def IsChain (B : Matrix ι ι ℤ) (T : Finset ι) (u w : ι) (k : ℕ) (f : ℕ → ι) : Prop :=
  f 0 = u ∧ f k = w ∧ ∀ i < k, LinkOn B T (f i) (f (i + 1))

omit [DecidableEq ι] in
/-- Indices joined within `T` have a chain between them. -/
theorem exists_isChain {T : Finset ι} {u w : ι} (h : ConnOn B T u w) :
    ∃ k f, IsChain B T u w k f := by
  induction h with
  | refl => exact ⟨0, fun _ => u, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | @tail b c _ hl ih =>
    obtain ⟨k, f, h0, hk, hs⟩ := ih
    refine ⟨k + 1, fun i => if i ≤ k then f i else c, by simpa using h0, by simp, fun i hi => ?_⟩
    by_cases hik : i = k
    · subst hik
      simpa [hk] using hl
    · have h1 : i ≤ k := by omega
      have h2 : i + 1 ≤ k := by omega
      simpa [h1, h2] using hs i (by omega)

/-- Two neighbours of a relative source that are joined within `T` are equal, when every acyclic
part inside `insert v T` is dominant. -/
theorem eq_of_connOn_of_source (hB : Symmetrizes d B) {v : ι} {T : Finset ι} (hv : v ∉ T)
    (hgood : ∀ S ⊆ insert v T, AcyclicOn B S → DominantOn B S)
    (hsrc : ∀ j ∈ T, 0 ≤ B v j) {u w : ι} (hvu : B v u ≠ 0)
    (hvw : B v w ≠ 0) (hconn : ConnOn B T u w) : u = w := by
  classical
  by_contra huw
  have hex : ∃ k, ∃ f, IsChain B T u w k f := exists_isChain hconn
  obtain ⟨f, h0, hk, hs⟩ := Nat.find_spec hex
  set k := Nat.find hex
  have hmin : ∀ m < k, ¬∃ g, IsChain B T u w m g := fun m hm => Nat.find_min hex hm
  have hkpos : 0 < k := by
    by_contra h
    have hk0 : k = 0 := by omega
    rw [hk0, h0] at hk
    exact huw hk
  have hfT : ∀ i ≤ k, f i ∈ T := by
    intro i hi
    rcases Nat.lt_or_ge i k with h | h
    · exact (hs i h).1
    · have h' : i = k - 1 + 1 := by omega
      rw [h']
      exact (hs (k - 1) (by omega)).2.1
  -- no chord
  have hchord : ∀ i j, i + 1 < j → j ≤ k → B (f i) (f j) = 0 := by
    intro i j hij hjk
    by_contra hne
    refine hmin (k - (j - i - 1)) (by omega) ⟨fun t => if t ≤ i then f t else f (t + (j - i - 1)),
      by simpa using h0, ?_, fun t ht => ?_⟩
    · have : ¬ k - (j - i - 1) ≤ i := by omega
      simp only [this, if_false]
      rw [show k - (j - i - 1) + (j - i - 1) = k by omega, hk]
    · by_cases h1 : t + 1 ≤ i
      · have h2 : t ≤ i := by omega
        simpa [h1, h2] using hs t (by omega)
      · by_cases h2 : t ≤ i
        · have h3 : t = i := by omega
          subst h3
          simp only [le_refl, if_true, h1, if_false]
          rw [show t + 1 + (j - t - 1) = j by omega]
          exact ⟨hfT t (by omega), hfT j hjk, hne⟩
        · simp only [h1, h2, if_false]
          rw [show t + 1 + (j - i - 1) = t + (j - i - 1) + 1 by omega]
          exact hs _ (by omega)
  have hinj : ∀ i j, i < j → j ≤ k → f i ≠ f j := by
    intro i j hij hjk heq
    by_cases h1 : j = i + 1
    · have := (hs i (by omega)).2.2
      rw [← h1, ← heq, hB.diag] at this
      exact this rfl
    · by_cases h2 : j < k
      · have h3 := hchord i (j + 1) (by omega) (by omega)
        have := (hs j h2).2.2
        rw [← heq] at this
        exact this h3
      · have hj : j = k := by omega
        subst hj
        exact hmin i hij ⟨f, h0, by rw [heq, hk], fun t ht => hs t (by omega)⟩
  have hadj : ∀ i j, i ≤ k → j ≤ k → B (f i) (f j) ≠ 0 → j = i + 1 ∨ i = j + 1 := by
    intro i j hi hj hne
    rcases lt_trichotomy i j with h | h | h
    · by_contra hc
      exact hne (hchord i j (by omega) hj)
    · subst h
      exact absurd (hB.diag _) hne
    · by_contra hc
      exact hne ((hB.eq_zero_iff _ _).2 (hchord j i (by omega) hi))
  set P : Finset ι := insert v ((Finset.range (k + 1)).image f) with hP
  have hmem : ∀ x, x ∈ P ↔ x = v ∨ ∃ i, i ≤ k ∧ f i = x := by
    intro x
    simp [hP]
  have hsub : P ⊆ insert v T := by
    intro x hx
    rcases (hmem x).1 hx with rfl | ⟨i, hi, rfl⟩
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (hfT i hi)
  -- a rank on the indices of the chain
  let R : ℕ → ℤ := fun i => ∑ t ∈ Finset.range i, if 0 < B (f t) (f (t + 1)) then 1 else -1
  let r : ι → ℤ := fun x =>
    if h : ∃ i, i ≤ k ∧ f i = x then R h.choose else -(k + 1 : ℤ)
  have hr : ∀ i ≤ k, r (f i) = R i := by
    intro i hi
    have hh : ∃ j, j ≤ k ∧ f j = f i := ⟨i, hi, rfl⟩
    simp only [r, dif_pos hh]
    obtain ⟨hc1, hc2⟩ := hh.choose_spec
    have : hh.choose = i := by
      rcases lt_trichotomy hh.choose i with h | h | h
      · exact absurd hc2 (hinj _ _ h hi)
      · exact h
      · exact absurd hc2.symm (hinj _ _ h hc1)
    rw [this]
  have hRlow : ∀ i ≤ k, -(k : ℤ) ≤ R i := by
    intro i hi
    have : ∑ _t ∈ Finset.range i, (-1 : ℤ) ≤ R i := Finset.sum_le_sum fun t _ => by split <;> omega
    simp at this
    omega
  have hrv : r v = -(k + 1 : ℤ) := by
    have : ¬∃ i, i ≤ k ∧ f i = v := fun ⟨i, hi, he⟩ => hv (he ▸ hfT i hi)
    simp only [r, dif_neg this]
  have hacyc : AcyclicOn B P := by
    refine ⟨r, fun x hx y hy hpos => ?_⟩
    rcases (hmem x).1 hx with rfl | ⟨i, hi, rfl⟩ <;>
      rcases (hmem y).1 hy with rfl | ⟨j, hj, rfl⟩
    · rw [hB.diag] at hpos; omega
    · rw [hrv, hr j hj]
      have := hRlow j hj
      omega
    · have := hsrc _ (hfT i hi)
      have := (hB.pos_iff _ _).1 hpos
      omega
    · rw [hr i hi, hr j hj]
      rcases hadj i j hi hj (by omega) with rfl | rfl
      · simp only [R, Finset.sum_range_succ, hpos, if_true]
        omega
      · have hneg : ¬ 0 < B (f j) (f (j + 1)) := by
          have := (hB.pos_iff _ _).1 hpos
          omega
        simp only [R, Finset.sum_range_succ, hneg, if_false]
        omega
  refine not_dominantOn_of_two_links hB (Finset.insert_nonempty _ _) ?_ (hgood P hsub hacyc)
  intro x hx
  have hfP : ∀ i ≤ k, f i ∈ P := fun i hi => (hmem _).2 (Or.inr ⟨i, hi, rfl⟩)
  have hne : ∀ i ≤ k, f i ≠ v := fun i hi he => hv (he ▸ hfT i hi)
  rcases (hmem x).1 hx with rfl | ⟨i, hi, rfl⟩
  · exact ⟨f 0, hfP 0 (by omega), f k, hfP k le_rfl, hinj 0 k hkpos le_rfl, by rwa [h0],
      by rwa [hk]⟩
  · have hprev : 0 < i → B (f i) (f (i - 1)) ≠ 0 := fun hp => by
      have := (hs (i - 1) (by omega)).2.2
      rw [show i - 1 + 1 = i by omega] at this
      exact mt (hB.eq_zero_iff _ _).1 this
    by_cases hi0 : i = 0
    · subst hi0
      exact ⟨f 1, hfP 1 (by omega), v, (hmem v).2 (Or.inl rfl), hne 1 (by omega),
        (hs 0 hkpos).2.2, by rw [h0]; exact mt (hB.eq_zero_iff _ _).1 hvu⟩
    · by_cases hik : i = k
      · subst hik
        exact ⟨f (k - 1), hfP _ (by omega), v, (hmem v).2 (Or.inl rfl), hne _ (by omega),
          hprev (by omega), by rw [hk]; exact mt (hB.eq_zero_iff _ _).1 hvw⟩
      · exact ⟨f (i - 1), hfP _ (by omega), f (i + 1), hfP _ (by omega),
          hinj _ _ (by omega) (by omega), hprev (by omega), (hs i (by omega)).2.2⟩

end Cluster.FiniteType

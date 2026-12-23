import Canon.Lemmas.Cluster.MutationFinite.Basic

/-!
# An entry of absolute value three makes the mutation class infinite

A connected skew-symmetric matrix on at least three indices with an entry of absolute value at
least three has an infinite mutation class, so a connected matrix of finite class on at least
three indices has all entries in its class bounded by two.
-/

namespace Cluster.Quiv

variable {V : Type*} [DecidableEq V] {A : Matrix V V ℤ}

/-- Mutation at the middle of a directed path `p → q → r`. -/
theorem mutate_path (hA : Skew A) {p q r : V} (hpq : 0 < A p q) (hqr : 0 < A q r) :
    matrixMutation id A q p r = A p r + A p q * A q r ∧
      matrixMutation id A q r q = A q r ∧ matrixMutation id A q q p = A p q := by
  have hp : p ≠ q := by rintro rfl; rw [hA.diag] at hpq; omega
  have hr : r ≠ q := by rintro rfl; rw [hA.diag] at hqr; omega
  refine ⟨?_, ?_, ?_⟩
  · rw [matrixMutation_of_ne id A q p r hp hr]
    simp [max_eq_left hpq.le, max_eq_right (show -A q r ≤ 0 by omega)]
  · rw [matrixMutation_of_eq id A q r q (Or.inr rfl), hA q r, neg_neg]
  · rw [matrixMutation_of_eq id A q q p (Or.inl rfl), hA p q, neg_neg]

/-- A directed triangle with a weight at least three yields another one of larger total weight. -/
theorem exists_larger_triangle (hA : Skew A) {p q r : V} (hpq : 3 ≤ A p q) (hqr : 0 < A q r)
    (hrp : 0 < A r p) : ∃ (B : Matrix V V ℤ) (s t u : V), Reach A B ∧ 3 ≤ B s t ∧ 0 < B t u ∧
      0 < B u s ∧ A p q + A q r + A r p < B s t + B t u + B u s := by
  rcases le_or_gt (A r p) (A q r) with h | h
  · obtain ⟨h1, h2, h3⟩ := mutate_path hA (show 0 < A p q by omega) hqr
    refine ⟨_, q, p, r, Reach.step A q, ?_, ?_, ?_, ?_⟩
    all_goals rw [hA r p] at h1
    all_goals nlinarith
  · obtain ⟨h1, h2, h3⟩ := mutate_path hA hrp (show 0 < A p q by omega)
    refine ⟨_, q, p, r, Reach.step A p, ?_, ?_, ?_, ?_⟩
    all_goals rw [hA q r] at h1
    all_goals nlinarith

/-- A directed triangle with a weight at least three makes the class infinite. -/
theorem not_isMutationFinite_of_triangle [Finite V] (hA : Skew A) {p q r : V} (hpq : 3 ≤ A p q)
    (hqr : 0 < A q r) (hrp : 0 < A r p) : ¬ IsMutationFinite A := by
  intro hfin
  have key : ∀ n : ℕ, ∃ (B : Matrix V V ℤ) (s t u : V), Reach A B ∧ 3 ≤ B s t ∧ 0 < B t u ∧
      0 < B u s ∧ (n : ℤ) ≤ B s t + B t u + B u s := by
    intro n
    induction n with
    | zero => exact ⟨A, p, q, r, Reach.refl A, hpq, hqr, hrp, by simp; omega⟩
    | succ n ih =>
      obtain ⟨B, s, t, u, hB, h1, h2, h3, h4⟩ := ih
      obtain ⟨C, s', t', u', hC, g1, g2, g3, g4⟩ :=
        exists_larger_triangle (hA.of_reach hB) h1 h2 h3
      exact ⟨C, s', t', u', hB.trans hC, g1, g2, g3, by push_cast; omega⟩
  obtain ⟨N, hN⟩ := (hfin.prod (Set.finite_univ (α := V × V × V))).image
    (fun x : Matrix V V ℤ × (V × V × V) =>
      x.1 x.2.1 x.2.2.1 + x.1 x.2.2.1 x.2.2.2 + x.1 x.2.2.2 x.2.1) |>.bddAbove
  obtain ⟨B, s, t, u, hB, -, -, -, h4⟩ := key (N.toNat + 1)
  have := hN ⟨(B, s, t, u), ⟨hB, trivial⟩, rfl⟩
  simp only at this
  push_cast at h4
  omega

/-- A directed path with an entry at least three reaches a directed triangle with such an
entry. -/
theorem exists_triangle_of_path (hA : Skew A) {p q r : V} (hpq : 0 < A p q) (hqr : 0 < A q r)
    (h3 : 3 ≤ A p q ∨ 3 ≤ A q r) : ∃ (B : Matrix V V ℤ) (s t u : V),
      Reach A B ∧ 3 ≤ B s t ∧ 0 < B t u ∧ 0 < B u s := by
  by_cases hrp : 0 < A r p
  · rcases h3 with h | h
    · exact ⟨A, p, q, r, Reach.refl A, h, hqr, hrp⟩
    · exact ⟨A, q, r, p, Reach.refl A, h, hrp, hpq⟩
  · obtain ⟨h1, h2, h4⟩ := mutate_path hA hpq hqr
    have hpr : 0 < matrixMutation id A q p r := by
      rw [h1]; rw [hA r p]; nlinarith
    rcases h3 with h | h
    · exact ⟨_, q, p, r, Reach.step A q, by omega, hpr, by omega⟩
    · exact ⟨_, r, q, p, Reach.step A q, by omega, by omega, hpr⟩

/-- An entry of absolute value at least three next to a nonzero entry makes the class
infinite. -/
theorem not_isMutationFinite_of_adjacent [Finite V] (hA : Skew A) {i j k : V} (h : 3 ≤ |A i j|)
    (hk : A j k ≠ 0) (hki : k ≠ i) : ¬ IsMutationFinite A := by
  intro hfin
  suffices ∃ (B : Matrix V V ℤ) (p q r : V), Reach A B ∧ 0 < B p q ∧ 0 < B q r ∧
      (3 ≤ B p q ∨ 3 ≤ B q r) by
    obtain ⟨B, p, q, r, hB, h1, h2, h3⟩ := this
    obtain ⟨C, s, t, u, hC, g1, g2, g3⟩ := exists_triangle_of_path (hA.of_reach hB) h1 h2 h3
    exact not_isMutationFinite_of_triangle ((hA.of_reach hB).of_reach hC) g1 g2 g3
      (hfin.of_reach (hB.trans hC))
  have hji := hA i j
  have hkj := hA j k
  have hki' := hA i k
  have hij : i ≠ j := by
    rintro rfl
    rw [hA.diag] at h
    simp at h
  have hjk : j ≠ k := by
    rintro rfl
    exact hk (hA.diag j)
  rcases lt_trichotomy (A i k) 0 with hik | hik | hik
  · rcases le_or_gt 0 (A i j) with hp | hp
    · rw [abs_of_nonneg hp] at h
      exact ⟨A, k, i, j, Reach.refl A, by omega, by omega, Or.inr h⟩
    · rw [abs_of_neg hp] at h
      rcases lt_or_gt_of_ne hk with hn | hn
      · exact ⟨A, k, j, i, Reach.refl A, by omega, by omega, Or.inr (by omega)⟩
      · obtain ⟨h1, -, h3⟩ := mutate_path hA (p := j) (q := k) (r := i) hn (by omega)
        exact ⟨_, k, j, i, Reach.step A k, h3 ▸ hn, by rw [h1]; nlinarith,
          Or.inr (by rw [h1]; nlinarith)⟩
  · rcases le_or_gt 0 (A i j) with hp | hp
    · rw [abs_of_nonneg hp] at h
      rcases lt_or_gt_of_ne hk with hn | hn
      · refine ⟨_, k, j, i, Reach.step A i, ?_, ?_, Or.inr ?_⟩
        all_goals simp [matrixMutation, hij.symm, hki, hik, hki']
        all_goals omega
      · exact ⟨A, i, j, k, Reach.refl A, by omega, hn, Or.inl h⟩
    · rw [abs_of_neg hp] at h
      rcases lt_or_gt_of_ne hk with hn | hn
      · exact ⟨A, k, j, i, Reach.refl A, by omega, by omega, Or.inr (by omega)⟩
      · refine ⟨_, i, j, k, Reach.step A i, ?_, ?_, Or.inl ?_⟩
        all_goals simp [matrixMutation, hij.symm, hki, hik]
        all_goals omega
  · rcases le_or_gt 0 (A i j) with hp | hp
    · rw [abs_of_nonneg hp] at h
      rcases lt_or_gt_of_ne hk with hn | hn
      · obtain ⟨h1, -, h3⟩ := mutate_path hA (p := i) (q := k) (r := j) hik (by omega)
        exact ⟨_, k, i, j, Reach.step A k, h3 ▸ hik, by rw [h1]; nlinarith,
          Or.inr (by rw [h1]; nlinarith)⟩
      · exact ⟨A, i, j, k, Reach.refl A, by omega, hn, Or.inl h⟩
    · rw [abs_of_neg hp] at h
      exact ⟨A, j, i, k, Reach.refl A, by omega, hik, Or.inl (by omega)⟩

/-- A mutation keeps the graph of nonzero entries connected. -/
theorem _root_.Cluster.IsConnectedQuiver.mutate (hc : IsConnectedQuiver A) (k : V) : IsConnectedQuiver (matrixMutation id A k) := by
  have : Nonempty V := hc.nonempty
  set G := SimpleGraph.fromRel fun i j => matrixMutation id A k i j ≠ 0 with hG
  suffices H : ∀ i j, i ≠ j → A i j ≠ 0 → G.Reachable i j by
    refine SimpleGraph.connected_iff_exists_forall_reachable _ |>.2
      ⟨Classical.arbitrary V, fun w => ?_⟩
    obtain ⟨p⟩ := hc.preconnected (Classical.arbitrary V) w
    suffices ∀ {a b : V} (_ : (SimpleGraph.fromRel fun i j => A i j ≠ 0).Walk a b),
        G.Reachable a b from this p
    intro a b q
    induction q with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons a b c hab _ ih =>
      rw [SimpleGraph.fromRel_adj] at hab
      exact (hab.2.elim (H a b hab.1) fun h => (H b a hab.1.symm h).symm).trans ih
  intro i j hij hA
  by_cases hk : i = k ∨ j = k
  · refine (show G.Adj i j from ?_).reachable
    rw [hG, SimpleGraph.fromRel_adj]
    exact ⟨hij, Or.inl (by rw [matrixMutation_of_eq id A k i j hk]; simpa using hA)⟩
  · rw [not_or] at hk
    by_cases h0 : matrixMutation id A k i j = 0
    · have hik : A i k ≠ 0 := by
        intro h
        rw [matrixMutation_of_ne id A k i j hk.1 hk.2] at h0
        simp [h, hA] at h0
      have hkj : A k j ≠ 0 := by
        intro h
        rw [matrixMutation_of_ne id A k i j hk.1 hk.2] at h0
        simp [h, hA] at h0
      refine SimpleGraph.Reachable.trans (v := k) (SimpleGraph.Adj.reachable ?_)
        (SimpleGraph.Adj.reachable ?_)
      · rw [hG, SimpleGraph.fromRel_adj]
        exact ⟨hk.1, Or.inl (by rw [matrixMutation_of_eq id A k i k (Or.inr rfl)]; simpa using hik)⟩
      · rw [hG, SimpleGraph.fromRel_adj]
        exact ⟨fun h => hk.2 h.symm,
          Or.inl (by rw [matrixMutation_of_eq id A k k j (Or.inl rfl)]; simpa using hkj)⟩
    · refine (show G.Adj i j from ?_).reachable
      rw [hG, SimpleGraph.fromRel_adj]
      exact ⟨hij, Or.inl h0⟩

/-- Connectedness passes along reachability. -/
theorem _root_.Cluster.IsConnectedQuiver.of_reach (hc : IsConnectedQuiver A) {B : Matrix V V ℤ} (h : Reach A B) : IsConnectedQuiver B := by
  induction h with
  | refl => exact hc
  | tail _ hXY ih =>
    obtain ⟨k, rfl⟩ := hXY
    exact ih.mutate k

/-- The class of a connected skew-symmetric matrix of finite class on at least three indices has
all entries bounded by two. -/
theorem _root_.Cluster.IsMutationFinite.boundedTwo [Fintype V] (hfin : IsMutationFinite A) (hA : Skew A) (hc : IsConnectedQuiver A)
    (h3 : 3 ≤ Fintype.card V) : BoundedTwo A := by
  intro B hB i j
  by_contra hcon
  rw [not_le] at hcon
  have hBs := hA.of_reach hB
  have hij : i ≠ j := by
    rintro rfl
    simp [hBs.diag] at hcon
  obtain ⟨l, hli, hlj⟩ : ∃ l, l ≠ i ∧ l ≠ j := by
    by_contra hno
    push Not at hno
    have hsub : (Finset.univ : Finset V) ⊆ {i, j} := fun l _ => by
      by_cases hl : l = i
      · simp [hl]
      · simp [hno l hl]
    have := (Finset.card_le_card hsub).trans Finset.card_le_two
    rw [Finset.card_univ] at this
    omega
  obtain ⟨p⟩ := (hc.of_reach hB).preconnected l i
  suffices ∀ {x y : V}
      (_ : (SimpleGraph.fromRel fun a b => B a b ≠ 0).Walk x y), (y = i ∨ y = j) →
      x ≠ i → x ≠ j → ¬ IsMutationFinite B from this p (Or.inl rfl) hli hlj (hfin.of_reach hB)
  intro x y q
  induction q with
  | nil => intro h h1 h2; exact absurd h (by tauto)
  | @cons a b c hab _ ih =>
    intro hy ha1 ha2
    by_cases hb : b = i ∨ b = j
    · rw [SimpleGraph.fromRel_adj] at hab
      have hne : B b a ≠ 0 := hab.2.elim (fun h => by rw [hBs a b]; omega) id
      rcases hb with rfl | rfl
      · refine not_isMutationFinite_of_adjacent hBs (i := j) (j := b) (k := a) ?_ hne ha2
        rw [hBs b j, abs_neg]; omega
      · exact not_isMutationFinite_of_adjacent hBs (i := i) (j := b) (k := a) (by omega) hne ha1
    · rw [not_or] at hb
      exact ih hy hb.1 hb.2

end Cluster.Quiv

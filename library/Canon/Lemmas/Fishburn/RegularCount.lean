import Canon.Lemmas.Fishburn.Matching
import Canon.Topology.Knot.FiniteType.ChordDiagram.Adams

/-!
# The bound on the number of regular linearised chord diagrams

The regular linearised chord diagrams of degree `n` inject into the regular matchings of
`0, …, 2 n - 1`, so their number `ξ_n` is at most a constant times `n! √n (6 / π ^ 2) ^ n`.

* `LinearChordDiagram.exists_regularCount_le`: the bound.
-/

namespace LinearChordDiagram

/-- The partner of an endpoint is an endpoint. -/
theorem pair_lt_two_mul_degree (D : LinearChordDiagram) {i : ℕ} (hi : i < 2 * D.degree) :
    D.pair i < 2 * D.degree := by
  refine lt_of_not_ge fun h => ?_
  have h1 := (D.pair_eq_self _).2 h
  rw [D.pair_pair] at h1
  omega

/-- A regular linearised chord diagram restricts to a regular matching of its endpoints. -/
theorem isRegularMatching_pair (D : LinearChordDiagram) {n : ℕ} (hn : D.degree = n)
    (hD : D.IsRegular) : Fishburn.IsRegularMatching fun i : Fin (2 * n) =>
      (⟨D.pair i, lt_of_lt_of_eq (pair_lt_two_mul_degree D (lt_of_lt_of_eq i.isLt
        (congrArg (2 * ·) hn.symm))) (congrArg (2 * ·) hn)⟩ : Fin (2 * n)) := by
  refine ⟨fun i => Fin.ext (D.pair_pair i), fun i h => ?_, fun i j hij => ?_⟩
  · have h1 := (D.pair_eq_self i).1 (congrArg Fin.val h)
    have := i.isLt
    omega
  · have h := hD i.val (by have := j.isLt; omega)
    simp only [Fin.lt_def, hij]
    exact ⟨fun h' => h.1 ⟨h'.2.1, h'.2.2⟩, fun h' => h.2 ⟨h'.2.2, h'.1⟩⟩

open Classical in
/-- There are at most as many regular linearised chord diagrams as regular matchings. -/
theorem regularCount_le_card (n : ℕ) :
    regularCount n ≤ (Finset.univ.filter (Fishburn.IsRegularMatching (n := n))).card := by
  rw [regularCount, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  refine Nat.card_le_card_of_injective (fun D => ⟨_, Finset.mem_filter.2
    ⟨Finset.mem_univ _, isRegularMatching_pair D.1 D.2.1 D.2.2⟩⟩) fun D E h => ?_
  have hf := congrArg Subtype.val h
  simp only at hf
  obtain ⟨⟨d, p, hp, hs⟩, rfl, hD⟩ := D
  obtain ⟨⟨d', p', hp', hs'⟩, hd', hE⟩ := E
  simp only at hd'
  subst hd'
  have : p = p' := by
    funext i
    by_cases hi : i < 2 * d'
    · exact congrArg Fin.val (congrFun hf ⟨i, hi⟩)
    · rw [(hs i).2 (Nat.le_of_not_lt hi), (hs' i).2 (Nat.le_of_not_lt hi)]
  subst this
  rfl

/-- **The upper bound of Stoimenow and Zagier** on the number of regular linearised chord
diagrams. -/
theorem exists_regularCount_le : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
    (regularCount n : ℝ) ≤ C * n.factorial * Real.sqrt n * (6 / Real.pi ^ 2) ^ n := by
  obtain ⟨C, hC, hb⟩ := Fishburn.exists_card_regularMatchings_le
  exact ⟨C, hC, fun n hn => le_trans (Nat.cast_le.2 (regularCount_le_card n)) (hb n hn)⟩

end LinearChordDiagram

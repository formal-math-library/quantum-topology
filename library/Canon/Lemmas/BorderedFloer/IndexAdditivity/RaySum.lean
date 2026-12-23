/-
The alternating products of chord numbers at the marked points add up to the linking.
-/
import Canon.Lemmas.BorderedFloer.ChordIota
import Canon.Lemmas.BorderedFloer.IndexAdditivity.Puncture

/-!
# Linking from the chord numbers beside the marked points

The linking of two sequences of sets of chords pairs the ends of the chords of the first with the
multiplicities of the second.  Summed over the marked points, the alternating products of the
numbers of chords just clockwise and just counterclockwise give minus this linking.

## Main results

* `BorderedFloer.IndexAdditivity.sum_rayForm`: the sum of the alternating products.
-/

noncomputable section

namespace BorderedFloer.IndexAdditivity

variable {n : ℕ}

/-- The number of the points of a range of indices. -/
theorem card_filter_Ico (lo hi : ℕ) (h : hi ≤ n) :
    (Finset.univ.filter fun q : Fin n => lo ≤ (q : ℕ) ∧ (q : ℕ) < hi).card = hi - lo := by
  rw [← Nat.card_Ico lo hi, ← Finset.card_map Fin.valEmbedding]
  congr 1
  ext m
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico,
    Fin.valEmbedding_apply]
  exact ⟨fun ⟨q, hq, he⟩ => he ▸ hq, fun hm => ⟨⟨m, hm.2.trans_le h⟩, hm, rfl⟩⟩

/-- Two chords. -/
theorem sum_chord_pair {a b : Fin n × Fin n} (ha : a.1 < a.2) (hb : b.1 < b.2) :
    ∑ q : Fin n, ((if a.1 ≤ q ∧ q < a.2 then (1 : ℤ) else 0) *
          (if b.1 < q ∧ q ≤ b.2 then 1 else 0) -
        (if a.1 < q ∧ q ≤ a.2 then (1 : ℤ) else 0) * if b.1 ≤ q ∧ q < b.2 then 1 else 0) =
      -(twiceMultiplicity b a.2 - twiceMultiplicity b a.1) := by
  rcases a with ⟨⟨a, ha₁⟩, ⟨a', ha₂⟩⟩
  rcases b with ⟨⟨b, hb₁⟩, ⟨b', hb₂⟩⟩
  simp only [Fin.mk_lt_mk] at ha hb
  have h1 := card_filter_Ico (n := n) (max a (b + 1)) (min a' (b' + 1)) (by omega)
  have h2 := card_filter_Ico (n := n) (max (a + 1) b) (min (a' + 1) b') (by omega)
  simp only [ite_zero_mul_ite_zero, mul_one, Finset.sum_sub_distrib, Finset.sum_boole]
  rw [show (Finset.univ.filter fun q : Fin n =>
      ((⟨a, ha₁⟩ : Fin n) ≤ q ∧ q < ⟨a', ha₂⟩) ∧ (⟨b, hb₁⟩ : Fin n) < q ∧ q ≤ ⟨b', hb₂⟩) =
      Finset.univ.filter (fun q : Fin n =>
        max a (b + 1) ≤ (q : ℕ) ∧ (q : ℕ) < min a' (b' + 1)) from
    Finset.filter_congr fun q _ => by simp only [Fin.le_def, Fin.lt_def]; omega,
    show (Finset.univ.filter fun q : Fin n =>
      ((⟨a, ha₁⟩ : Fin n) < q ∧ q ≤ ⟨a', ha₂⟩) ∧ (⟨b, hb₁⟩ : Fin n) ≤ q ∧ q < ⟨b', hb₂⟩) =
      Finset.univ.filter (fun q : Fin n =>
        max (a + 1) b ≤ (q : ℕ) ∧ (q : ℕ) < min (a' + 1) b') from
    Finset.filter_congr fun q _ => by simp only [Fin.le_def, Fin.lt_def]; omega, h1, h2]
  simp only [twiceMultiplicity, Fin.lt_def, Fin.ext_iff]
  split_ifs <;> omega

/-- The numbers on the clockwise side of a longer sequence. -/
theorem cwCount_cons (ρ : Finset (Fin n × Fin n)) (l : List (Finset (Fin n × Fin n))) (q : Fin n) :
    (cwCount (ρ :: l) q : ℤ) =
      (∑ c ∈ ρ, if c.1 ≤ q ∧ q < c.2 then (1 : ℤ) else 0) + cwCount l q := by
  rw [cwCount, cwCount, List.map_cons, List.sum_cons, Nat.cast_add, Finset.sum_boole]

/-- The numbers on the counterclockwise side of a longer sequence. -/
theorem ccwCount_cons (ρ : Finset (Fin n × Fin n)) (l : List (Finset (Fin n × Fin n))) (q : Fin n) :
    (ccwCount (ρ :: l) q : ℤ) =
      (∑ c ∈ ρ, if c.1 < q ∧ q ≤ c.2 then (1 : ℤ) else 0) + ccwCount l q := by
  rw [ccwCount, ccwCount, List.map_cons, List.sum_cons, Nat.cast_add, Finset.sum_boole]

/-- One set of chords against a sequence. -/
theorem sum_rayForm_single {ρ : Finset (Fin n × Fin n)} (hρ : ∀ c ∈ ρ, c.1 < c.2) :
    ∀ {σs : List (Finset (Fin n × Fin n))}, (∀ σ ∈ σs, ∀ c ∈ σ, c.1 < c.2) →
      ∑ q, ((∑ c ∈ ρ, if c.1 ≤ q ∧ q < c.2 then (1 : ℤ) else 0) * ccwCount σs q -
          (∑ c ∈ ρ, if c.1 < q ∧ q ≤ c.2 then (1 : ℤ) else 0) * cwCount σs q) =
        -(σs.map (twiceLink ρ)).sum
  | [], _ => by simp [cwCount, ccwCount]
  | σ :: σs, h => by
    have ih := sum_rayForm_single hρ fun τ hτ => h τ (List.mem_cons_of_mem _ hτ)
    simp only [cwCount_cons, ccwCount_cons, mul_add, List.map_cons, List.sum_cons, neg_add, ← ih,
      add_sub_add_comm, Finset.sum_add_distrib]
    congr 1
    simp only [Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
    rw [twiceLink, ← Finset.sum_neg_distrib, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [← Finset.sum_neg_distrib, Finset.sum_comm]
    exact Finset.sum_congr rfl fun b hb => sum_chord_pair (hρ a ha) (h σ List.mem_cons_self b hb)

/-- **The linking from the points**: the sum of the alternating products. -/
theorem sum_rayForm : ∀ {ρs σs : List (Finset (Fin n × Fin n))},
    (∀ ρ ∈ ρs, ∀ c ∈ ρ, c.1 < c.2) → (∀ σ ∈ σs, ∀ c ∈ σ, c.1 < c.2) →
      ∑ q, rayForm ρs σs q = -(ρs.map fun ρ => (σs.map (twiceLink ρ)).sum).sum
  | [], _, _, _ => by simp [rayForm, cwCount, ccwCount]
  | ρ :: ρs, σs, hρ, hσ => by
    have ih := sum_rayForm (fun τ hτ => hρ τ (List.mem_cons_of_mem _ hτ)) hσ
    rw [List.map_cons, List.sum_cons, neg_add, ← ih,
      ← sum_rayForm_single (hρ ρ List.mem_cons_self) hσ, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [rayForm, cwCount_cons, ccwCount_cons]
    ring

end BorderedFloer.IndexAdditivity

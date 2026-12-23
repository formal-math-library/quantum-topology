/-
Systems of exchanges of rank two with a cycle of four maximal sets.
-/
import Canon.Lemmas.Cluster.SemifieldSeed.FlipSystem

/-!
# Four maximal pairs in a cycle

In a system of exchanges on two indices, four labels whose cyclically consecutive pairs are
maximal account for all maximal sets.

* `Cluster.FlipSystem.HasExchanges.eq_of_pair`, `eq_pair_of_cycle`, `isMaxCompatible_pair`.
-/

open Set Function

namespace Cluster.FlipSystem

variable {A : Type*} {r : A → A → Prop}

/-- In rank two a compatible pair of different labels is maximal. -/
theorem HasExchanges.isMaxCompatible_pair (hr : HasExchanges r (Fin 2)) {a b : A} (hab : a ≠ b)
    (h : r a b) : IsMaxCompatible r {a, b} := by
  classical
  obtain ⟨X, hX, hsub⟩ := hr.exists_superset {a, b} (by
    rw [Finset.coe_pair, pairwise_pair]
    exact fun _ => ⟨h, hr.symm h⟩)
  rw [Finset.coe_pair] at hsub
  obtain ⟨T, hT, rfl⟩ := hr.exists_labelling hX
  rwa [eq_of_subset_of_ncard_le hsub
    (by rw [ncard_range_of_injective hT, Nat.card_fin, ncard_pair hab]) (finite_range T)]

/-- The partner of a label in a maximal pair has one exchange. -/
theorem HasExchanges.eq_of_pair (hr : HasExchanges r (Fin 2)) {a b c y : A} (hab : a ≠ b)
    (hcb : c ≠ b) (hyb : y ≠ b) (hb : IsMaxCompatible r {a, b}) (hc : IsMaxCompatible r {a, c})
    (hy : IsMaxCompatible r {a, y}) : y = c := by
  have hrange : ∀ z : A, range (update ![a, b] 1 z) = {a, z} := fun z => by
    ext w
    simp [Fin.exists_fin_two, eq_comm]
  have hT : IsLabelling r ![a, b] := by
    refine ⟨fun i j e => ?_, ?_⟩
    · fin_cases i <;> fin_cases j <;> simp_all
    · rwa [Matrix.range_cons_cons_empty]
  exact (hr.existsUnique_exchange hT 1).unique ⟨by simpa using hyb, by rwa [hrange]⟩
    ⟨by simpa using hcb, by rwa [hrange]⟩

/-- A cycle of four maximal pairs accounts for all maximal sets. -/
theorem HasExchanges.eq_pair_of_cycle (hr : HasExchanges r (Fin 2)) {f : Fin 4 → A}
    (hf : Injective f) (hmax : ∀ i, IsMaxCompatible r {f i, f (i + 1)}) {X : Set A}
    (hX : IsMaxCompatible r X) : ∃ i, X = {f i, f (i + 1)} := by
  have hne : ∀ i : Fin 4, i ≠ i + 1 ∧ i + 1 + 1 ≠ i ∧ i - 1 ≠ i + 1 ∧ i - 1 + 1 = i := by decide
  induction hr.connected (hmax 0) hX with
  | refl => exact ⟨0, rfl⟩
  | @tail Y Z _ hstep ih =>
    obtain ⟨i, rfl⟩ := ih hstep.1
    obtain ⟨-, hZ, x, hx, y, hy, rfl⟩ := hstep
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hx hy
    rcases hx with rfl | rfl
    · rw [insert_sdiff_self_of_notMem (by simpa using hf.ne (hne i).1), pair_comm] at hZ
      obtain rfl := hr.eq_of_pair (hf.ne (hne i).1.symm) (hf.ne (hne i).2.1) hy.1
        (pair_comm (f i) _ ▸ hmax i) (hmax (i + 1)) hZ
      refine ⟨i + 1, ?_⟩
      rw [insert_sdiff_self_of_notMem (by simpa using hf.ne (hne i).1), pair_comm]
    · rw [pair_comm (f i), insert_sdiff_self_of_notMem (by simpa using hf.ne (hne i).1.symm),
        pair_comm] at hZ
      have hprev := hmax (i - 1)
      rw [(hne i).2.2.2, pair_comm] at hprev
      obtain rfl := hr.eq_of_pair (hf.ne (hne i).1) (hf.ne (hne i).2.2.1) hy.2 (hmax i) hprev hZ
      refine ⟨i - 1, ?_⟩
      rw [(hne i).2.2.2, pair_comm (f i), insert_sdiff_self_of_notMem
        (by simpa using hf.ne (hne i).1.symm)]

end Cluster.FlipSystem

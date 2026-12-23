import Canon.Lemmas.Braid.DualSimplesBands
import Canon.Lemmas.Combinatorics.NoncrossingPartition

/-!
# Dual simple elements are noncrossing partitions

For `n ≥ 1` strands the cycles of the permutation give an isomorphism from the simple elements
of the dual Garside structure, with the prefix order, to the noncrossing partitions with
refinement; the exponent sum goes to `n` minus the number of blocks.

## Main results

* `Braid.DualSimples.exists_equiv_noncrossingPartition`: the isomorphism, with its rank.
* `Braid.DualSimples.exists_partition_lattice_and_equiv`: lattice and isomorphism together.
-/

open Equiv

namespace Braid.DualSimples

open BraidGroup

variable {n : ℕ}

/-- The cycles of the permutation of a simple element are noncrossing. -/
theorem isNoncrossing_setoid {s : BraidGroup n}
    (hs : s ∈ Garside.simples (bandGenerators n) (dualGarside n)) :
    (Perm.SameCycle.setoid (toPerm n s)).IsNoncrossing := by
  intro a b c d hab hbc hcd hac hbd
  have hle : dualPrefixLE (band c a) s :=
    (band_le_iff_sameCycle hs c a).2 (Perm.SameCycle.symm hac)
  have h1b : dualPrefixLE 1 (band c a) := one_le_iff.2 (band_mem_bandSubmonoid c a)
  have hs' := inv_mul_mem_simples hs h1b hle (dualPrefixLE_refl s)
  obtain ⟨-, hup⟩ := sameCycle_band_mul_iff (hab.trans hbc).ne' (one_le_iff.2 hs'.1)
    (by rwa [mul_inv_cancel_left])
  simp only [mul_inv_cancel_left] at hup
  have hkeep : Perm.SameCycle.setoid (toPerm n ((band c a)⁻¹ * s)) ≤
      Perm.SameCycle.setoid (toPerm n ((band c a)⁻¹ * dualGarside n)) := by
    refine setoid_le_of_dualPrefixLE (one_le_iff.2 hs'.1) ?_ ?_
    · exact inv_mul_mem_simples (dual_dualGarside_mem_simples n) h1b
        (dualPrefixLE_trans hle (mem_simples_iff.1 hs).2) (dualPrefixLE_refl _)
    · rw [dualPrefixLE, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]
      exact hs.2
  rcases (hup b d).1 hbd with h | ⟨hb, -⟩ | ⟨hb, -⟩
  · exfalso
    have := (sameCycle_band_inv_mul_dualGarside (hab.trans hbc) (hkeep h)).1 ⟨hab, hbc.le⟩
    exact absurd this.2 (not_le.2 hcd)
  · exact (Perm.SameCycle.trans hac ((hup b c).2 (Or.inl hb)).symm : (toPerm n s).SameCycle a b)
  · exact (((hup b a).2 (Or.inl hb)).symm : (toPerm n s).SameCycle a b)

/-- Finitely many band generators have a least common multiple below `δ`. -/
theorem exists_lcm_bands (l : Finset (Fin n × Fin n)) :
    ∃ m ∈ Garside.simples (bandGenerators n) (dualGarside n),
      (∀ a ∈ l, dualPrefixLE (band a.1 a.2) m) ∧
        ∀ z ∈ bandSubmonoid n, (∀ a ∈ l, dualPrefixLE (band a.1 a.2) z) → dualPrefixLE m z := by
  classical
  induction l using Finset.induction_on with
  | empty => exact ⟨1, dual_one_mem_simples n, by simp, fun z hz _ => one_le_iff.2 hz⟩
  | insert a l _ ih =>
    obtain ⟨m, hm, hml, hmin⟩ := ih
    obtain ⟨w, hw1, hw2, hwmin⟩ := bandSubmonoid_exists_lcm
      ⟨m, hm.1⟩ ⟨band a.1 a.2, band_mem_bandSubmonoid _ _⟩
    have hwmin' : ∀ z ∈ bandSubmonoid n, dualPrefixLE m z → dualPrefixLE (band a.1 a.2) z →
        dualPrefixLE (w : BraidGroup n) z := fun z hz h1 h2 =>
      (bandSubmonoid_dvd_iff w ⟨z, hz⟩).1 (hwmin ⟨z, hz⟩
        ((bandSubmonoid_dvd_iff _ _).2 h1) ((bandSubmonoid_dvd_iff _ _).2 h2))
    refine ⟨w, mem_simples_iff.2 ⟨one_le_iff.2 w.2, hwmin' _ (dualGarside_mem_bandSubmonoid n)
      (mem_simples_iff.1 hm).2 (mem_simples_iff.1 (band_mem_simples _ _)).2⟩, ?_, ?_⟩
    · intro b hb
      rcases Finset.mem_insert.1 hb with rfl | hb
      · exact (bandSubmonoid_dvd_iff _ _).1 hw2
      · exact dualPrefixLE_trans (hml b hb) ((bandSubmonoid_dvd_iff _ _).1 hw1)
    · intro z hz hall
      exact hwmin' z hz (hmin z hz fun b hb => hall b (Finset.mem_insert_of_mem hb))
        (hall a (Finset.mem_insert_self a l))

/-- Every noncrossing partition consists of the cycles of a simple element. -/
theorem exists_setoid_eq (p : NoncrossingPartition n) :
    ∃ s ∈ Garside.simples (bandGenerators n) (dualGarside n),
      Perm.SameCycle.setoid (toPerm n s) = p.1 := by
  classical
  obtain ⟨m, hm, hml, hmin⟩ :=
    exists_lcm_bands (Finset.univ.filter fun a : Fin n × Fin n => p.1 a.1 a.2)
  refine ⟨m, hm, Setoid.ext fun x y => ⟨fun h => ?_, fun h => ?_⟩⟩
  · by_contra hne
    obtain ⟨a, b, hab, hu, hsep⟩ := p.exists_Ioc_separating hne
    have ht : (band b a)⁻¹ * dualGarside n ∈ Garside.simples (bandGenerators n) (dualGarside n) :=
      inv_mul_mem_simples (dual_dualGarside_mem_simples n)
        (one_le_iff.2 (band_mem_bandSubmonoid b a)) (mem_simples_iff.1 (band_mem_simples b a)).2
        (dualPrefixLE_refl _)
    have hmt : dualPrefixLE m ((band b a)⁻¹ * dualGarside n) := hmin _ ht.1 fun c hc =>
      (band_le_iff_sameCycle ht c.1 c.2).2 ((sameCycle_band_inv_mul_dualGarside_iff hab _ _).2
        (hu _ _ (Finset.mem_filter.1 hc).2))
    exact hsep ((sameCycle_band_inv_mul_dualGarside_iff hab x y).1
      (setoid_le_of_dualPrefixLE (one_le_iff.2 hm.1) ht hmt h))
  · exact sameCycle_of_band_le hm (hml (x, y) (by simpa using h))

/-- The simple elements of the dual structure, with the prefix order, are the noncrossing
partitions with refinement, and the exponent sum is `n` minus the number of blocks. -/
theorem exists_equiv_noncrossingPartition (hn : 0 < n) :
    ∃ e : Garside.simples (bandGenerators n) (dualGarside n) ≃ NoncrossingPartition n,
      (∀ s t, e s ≤ e t ↔ dualPrefixLE (s : BraidGroup n) t) ∧
      ∀ s : Garside.simples (bandGenerators n) (dualGarside n),
        dualRank (s : BraidGroup n) + Nat.card (Quotient (e s).1) = n := by
  let f : Garside.simples (bandGenerators n) (dualGarside n) → NoncrossingPartition n :=
    fun s => ⟨Perm.SameCycle.setoid (toPerm n (s : BraidGroup n)), isNoncrossing_setoid s.2⟩
  have hle : ∀ s t, f s ≤ f t ↔ dualPrefixLE (s : BraidGroup n) t := fun s t =>
    (dualPrefixLE_iff_setoid_le s.2 t.2).symm
  have hf : Function.Bijective f := by
    refine ⟨fun s t h => Subtype.ext ?_, fun p => ?_⟩
    · have h1 := (hle s t).1 h.le
      have h2 := (hle t s).1 h.ge
      refine inv_mul_eq_one.1 (DualGarside.eq_one_of_mem_of_inv_mem h1 ?_)
      rw [mul_inv_rev, inv_inv]
      exact h2
    · obtain ⟨s, hs, he⟩ := exists_setoid_eq p
      exact ⟨⟨s, hs⟩, Subtype.ext he⟩
  refine ⟨Equiv.ofBijective f hf, hle, fun s => ?_⟩
  rw [add_comm]
  exact card_cycles_add_dualRank hn s.2

/-- The noncrossing partitions form a lattice, a copy of the dual simple elements. -/
theorem exists_partition_lattice_and_equiv (hn : 0 < n) :
    (∀ p q : NoncrossingPartition n, (∃ m, IsLUB {p, q} m) ∧ ∃ m, IsGLB {p, q} m) ∧
      ∃ e : Garside.simples (bandGenerators n) (dualGarside n) ≃ NoncrossingPartition n,
        ∀ s t, e s ≤ e t ↔ dualPrefixLE (s : BraidGroup n) t := by
  refine ⟨fun p q => ⟨p.exists_isLUB q, p.exists_isGLB q⟩, ?_⟩
  obtain ⟨e, he, -⟩ := exists_equiv_noncrossingPartition hn
  exact ⟨e, he⟩

end Braid.DualSimples

import Canon.Lemmas.Combinatorics.NoncrossingRank
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Order.Bounds.Basic

/-!
# The lattice of noncrossing partitions

The meet of noncrossing partitions is their intersection, so they form a lattice, the partition
into one block being on top. Two points in different blocks are separated by an interval that is
a union of blocks.

## Main results

* `NoncrossingPartition.exists_isGLB`, `NoncrossingPartition.exists_isLUB`: the lattice.
* `NoncrossingPartition.exists_Ioc_separating`: the separating interval.
-/

namespace NoncrossingPartition

variable {n : ℕ}

/-- Two noncrossing partitions have a greatest lower bound, their intersection. -/
theorem exists_isGLB (p q : NoncrossingPartition n) : ∃ m, IsGLB {p, q} m := by
  refine ⟨p.meet q, fun r hr => ?_, fun r hr => le_meet_iff.2 ⟨hr (Or.inl rfl), hr (Or.inr rfl)⟩⟩
  rcases hr with h | h <;> rw [h]
  exacts [(le_meet_iff.1 le_rfl).1, (le_meet_iff.1 le_rfl).2]

/-- Two noncrossing partitions have a least upper bound, the intersection of their upper
bounds. -/
theorem exists_isLUB (p q : NoncrossingPartition n) : ∃ m, IsLUB {p, q} m := by
  refine ⟨⟨sInf {r | r.IsNoncrossing ∧ p.1 ≤ r ∧ q.1 ≤ r}, fun a b c d hab hbc hcd h1 h2 r hr =>
    hr.1 a b c d hab hbc hcd (h1 r hr) (h2 r hr)⟩, ?_, fun r hr => ?_⟩
  · intro r hr
    rcases hr with h | h <;> rw [h] <;> intro u v huv s hs
    · exact hs.2.1 huv
    · exact hs.2.2 huv
  · intro u v huv
    exact huv r.1 ⟨r.2, (hr (Or.inl rfl) : p ≤ r), (hr (Or.inr rfl) : q ≤ r)⟩

/-- Two points in different blocks of a noncrossing partition are separated by an interval
`(a, b]` that is a union of blocks or the complement of one. -/
theorem exists_Ioc_separating (p : NoncrossingPartition n) {x y : Fin n} (h : ¬ p.1 x y) :
    ∃ a b : Fin n, a < b ∧ (∀ u v, p.1 u v → (a < u ∧ u ≤ b ↔ a < v ∧ v ≤ b)) ∧
      ¬ (a < x ∧ x ≤ b ↔ a < y ∧ y ≤ b) := by
  classical
  wlog hxy : x < y generalizing x y
  · have hne : x ≠ y := fun e => h (e ▸ p.1.refl x)
    obtain ⟨a, b, hab, hu, hsep⟩ := this (fun e => h (p.1.symm e))
      (lt_of_le_of_ne (le_of_not_gt hxy) hne.symm)
    exact ⟨a, b, hab, hu, fun e => hsep e.symm⟩
  -- it suffices to treat one direction
  have half : ∀ a b : Fin n, (∀ u v, p.1 u v → a < u ∧ u ≤ b → a < v ∧ v ≤ b) →
      ∀ u v, p.1 u v → (a < u ∧ u ≤ b ↔ a < v ∧ v ≤ b) :=
    fun a b H u v huv => ⟨H u v huv, H v u (p.1.symm huv)⟩
  let block : Finset (Fin n) := Finset.univ.filter fun z => p.1 x z
  have mem_block : ∀ z, z ∈ block ↔ p.1 x z := fun z => by simp [block]
  by_cases hbig : ∃ z, p.1 x z ∧ y < z
  · -- the gap of the block of `x` around `y`
    let low := block.filter (· < y)
    let high := block.filter (y < ·)
    have hlow : low.Nonempty := ⟨x, by simp [low, mem_block, hxy]⟩
    have hhigh : high.Nonempty := by
      obtain ⟨z, hz⟩ := hbig
      exact ⟨z, by simp [high, mem_block, hz.1, hz.2]⟩
    obtain ⟨hA, hAy⟩ : p.1 x (low.max' hlow) ∧ low.max' hlow < y := by
      simpa [low, mem_block] using Finset.max'_mem low hlow
    obtain ⟨hC, hyC⟩ : p.1 x (high.min' hhigh) ∧ y < high.min' hhigh := by
      simpa [high, mem_block] using Finset.min'_mem high hhigh
    obtain ⟨A, hAdef⟩ : ∃ A, A = low.max' hlow := ⟨_, rfl⟩
    obtain ⟨C, hCdef⟩ : ∃ C, C = high.min' hhigh := ⟨_, rfl⟩
    rw [← hAdef] at hA hAy
    rw [← hCdef] at hC hyC
    have gap : ∀ z, p.1 x z → ¬ (A < z ∧ z < C) := by
      intro z hz hzAC
      rcases lt_trichotomy z y with hzy | rfl | hzy
      · exact not_le.2 hzAC.1 (hAdef ▸ Finset.le_max' low z (by simp [low, mem_block, hz, hzy]))
      · exact h hz
      · exact not_le.2 hzAC.2 (hCdef ▸ Finset.min'_le high z (by simp [high, mem_block, hz, hzy]))
    have hC0 : 0 < C.val := by
      have : y.val < C.val := hyC
      omega
    have hlt : C.val - 1 < n := by have := C.isLt; omega
    have hb : ∀ z : Fin n, z ≤ ⟨C.val - 1, hlt⟩ ↔ z < C := fun z => by
      simp only [Fin.le_def, Fin.lt_def]; omega
    refine ⟨A, ⟨C.val - 1, hlt⟩, ?_, half _ _ fun u v huv hu => ?_, ?_⟩
    · exact hAy.trans_le ((hb y).2 hyC)
    · rw [hb] at hu ⊢
      have hxu : ¬ p.1 x u := fun hxu => gap u hxu hu
      by_contra hv
      rcases lt_trichotomy v A with hvA | rfl | hvA
      · exact hxu (p.1.trans hA (p.1.trans (p.1.symm (p.2 v A u C hvA hu.1 hu.2 (p.1.symm huv)
          (p.1.trans (p.1.symm hA) hC))) (p.1.symm huv)))
      · exact hxu (p.1.trans hA (p.1.symm huv))
      · rcases lt_trichotomy v C with hvC | rfl | hvC
        · exact hv ⟨hvA, hvC⟩
        · exact hxu (p.1.trans hC (p.1.symm huv))
        · exact hxu (p.1.trans hA (p.2 A u C v hu.1 hu.2 hvC
            (p.1.trans (p.1.symm hA) hC) huv))
    · rw [hb, hb]
      intro e
      exact gap x (p.1.refl x) (e.2 ⟨hAy, hyC⟩)
  · -- the smallest interval that contains the block of `x`
    have hne : block.Nonempty := ⟨x, (mem_block x).2 (p.1.refl x)⟩
    obtain ⟨M, hMdef⟩ : ∃ M, M = block.max' hne := ⟨_, rfl⟩
    obtain ⟨m, hmdef⟩ : ∃ m, m = block.min' hne := ⟨_, rfl⟩
    have hM : p.1 x M := hMdef ▸ (mem_block _).1 (Finset.max'_mem _ _)
    have hm : p.1 x m := hmdef ▸ (mem_block _).1 (Finset.min'_mem _ _)
    have bounds : ∀ z, p.1 x z → m ≤ z ∧ z ≤ M := fun z hz =>
      ⟨hmdef ▸ Finset.min'_le _ _ ((mem_block z).2 hz),
        hMdef ▸ Finset.le_max' _ _ ((mem_block z).2 hz)⟩
    have hMy : M < y := by
      rcases lt_trichotomy M y with h' | rfl | h'
      · exact h'
      · exact absurd hM h
      · exact absurd ⟨M, hM, h'⟩ hbig
    have closed : ∀ u v, p.1 u v → m ≤ u ∧ u ≤ M → m ≤ v ∧ v ≤ M := by
      intro u v huv hu
      by_cases hxu : p.1 x u
      · exact bounds v (p.1.trans hxu huv)
      have hmu : m < u := lt_of_le_of_ne hu.1 fun e => hxu (e ▸ hm)
      have huM : u < M := lt_of_le_of_ne hu.2 fun e => hxu (e.symm ▸ hM)
      have hmM : p.1 m M := p.1.trans (p.1.symm hm) hM
      by_contra hv
      rcases lt_or_ge v m with hvm | hvm
      · have := p.2 v m u M hvm hmu huM (p.1.symm huv) hmM
        exact hxu (p.1.trans hm (p.1.trans (p.1.symm this) (p.1.symm huv)))
      · exact hxu (p.1.trans hm (p.2 m u M v hmu huM (lt_of_not_ge fun e => hv ⟨hvm, e⟩) hmM huv))
    have hx : m ≤ x ∧ x ≤ M := bounds x (p.1.refl x)
    by_cases hm0 : m.val = 0
    · -- the interval starts at the first point: its complement serves
      have hlt : n - 1 < n := by have := x.isLt; omega
      have hb : ∀ z : Fin n, (M < z ∧ z ≤ ⟨n - 1, hlt⟩) ↔ ¬ (m ≤ z ∧ z ≤ M) := fun z => by
        simp only [Fin.le_def, Fin.lt_def]
        have := z.isLt
        omega
      refine ⟨M, ⟨n - 1, hlt⟩, ?_, half _ _ fun u v huv hu => ?_, ?_⟩
      · have hMy' : M.val < y.val := hMy
        exact Fin.lt_def.2 (by simp only; omega)
      · rw [hb] at hu ⊢
        exact fun hv => hu (closed v u (p.1.symm huv) hv)
      · rw [hb, hb]
        exact fun e => e.2 (fun hy => not_le.2 hMy hy.2) hx
    · have hlt : m.val - 1 < n := by omega
      have hb : ∀ z : Fin n, ⟨m.val - 1, hlt⟩ < z ↔ m ≤ z := fun z => by
        simp only [Fin.le_def, Fin.lt_def]; omega
      refine ⟨⟨m.val - 1, hlt⟩, M, (hb M).2 (hx.1.trans hx.2), half _ _ fun u v huv hu => ?_, ?_⟩
      · rw [hb] at hu ⊢
        exact closed u v huv hu
      · rw [hb, hb]
        exact fun e => not_le.2 hMy (e.1 hx).2

end NoncrossingPartition

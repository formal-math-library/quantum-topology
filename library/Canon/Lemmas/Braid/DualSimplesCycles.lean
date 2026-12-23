import Canon.Braid.OrthoschemeComplex
import Canon.Lemmas.Braid.DualGarsideValues
import Canon.Lemmas.Perm.CycleCount
import Canon.Lemmas.Perm.SwapCycles

/-!
# Cycles of the permutations of the dual simple elements

The permutation of a simple element `s` of the dual Garside structure on `n` strands has
`n - ℓ s` cycles, `ℓ` being the exponent sum. So each band generator in a factorisation of a
simple element joins two cycles, and the cycles grow along the prefix order. The cycles of the
permutation of `a⁻¹ δ`, for the band generator `a` of `q > p`, respect the interval `(p, q]`.

## Main results

* `Braid.DualSimples.card_cycles_add_dualRank`: the number of cycles.
* `Braid.DualSimples.setoid_le_of_dualPrefixLE`: monotonicity.
* `Braid.DualSimples.sameCycle_band_mul_iff`: left multiplication by a band generator.
* `Braid.DualSimples.sameCycle_band_inv_mul_dualGarside`: the cycles of `a⁻¹ δ`.
* `Braid.DualSimples.mem_Ioc_iff_of_mul_mem_simples`: which products of two band generators are
  simple.
-/

open Equiv

namespace Braid.DualSimples

open BraidGroup

variable {n : ℕ}

/-- The exponent sum is additive. -/
theorem dualRank_mul (a b : BraidGroup n) : dualRank (a * b) = dualRank a + dualRank b :=
  toAdd_exponentSum_mul a b

/-- The exponent sum of the trivial braid is zero. -/
theorem dualRank_one : dualRank (1 : BraidGroup n) = 0 := by
  simp [dualRank]

/-- The exponent sum of a band generator is one. -/
theorem dualRank_band {i j : Fin n} (h : i ≠ j) : dualRank (band i j) = 1 := by
  simp [dualRank, exponentSum_band h]

/-- The exponent sum of `a⁻¹ b` is the difference of those of `b` and `a`. -/
theorem dualRank_inv_mul (a b : BraidGroup n) :
    dualRank (a⁻¹ * b) = dualRank b - dualRank a := by
  have h := dualRank_mul a (a⁻¹ * b)
  rw [mul_inv_cancel_left] at h
  omega

/-- The prefix order between the trivial braid and a braid is membership in the monoid. -/
theorem one_le_iff {g : BraidGroup n} : dualPrefixLE 1 g ↔ g ∈ bandSubmonoid n := by
  rw [dualPrefixLE, inv_one, one_mul]

/-- A simple element is a braid between `1` and `δ`. -/
theorem mem_simples_iff {s : BraidGroup n} :
    s ∈ Garside.simples (bandGenerators n) (dualGarside n) ↔
      dualPrefixLE 1 s ∧ dualPrefixLE s (dualGarside n) := by
  simp [dualPrefixLE, Garside.simples, bandSubmonoid]

/-- A factor of a simple element cut out by two prefixes is simple. -/
theorem inv_mul_mem_simples {x y z : BraidGroup n}
    (hz : z ∈ Garside.simples (bandGenerators n) (dualGarside n))
    (hx : dualPrefixLE 1 x) (hxy : dualPrefixLE x y) (hyz : dualPrefixLE y z) :
    x⁻¹ * y ∈ Garside.simples (bandGenerators n) (dualGarside n) :=
  mem_simples_of_between (a := 1) (by rwa [inv_one, one_mul]) hx hxy hyz

/-- A prefix of a simple element is simple. -/
theorem mem_simples_of_le {x z : BraidGroup n}
    (hz : z ∈ Garside.simples (bandGenerators n) (dualGarside n)) (hx : dualPrefixLE 1 x)
    (hxz : dualPrefixLE x z) : x ∈ Garside.simples (bandGenerators n) (dualGarside n) :=
  mem_simples_iff.2 ⟨hx, dualPrefixLE_trans hxz (mem_simples_iff.1 hz).2⟩

/-- A band generator is a prefix of `δ`, also when its two strands agree. -/
theorem band_mem_simples (i j : Fin n) :
    band i j ∈ Garside.simples (bandGenerators n) (dualGarside n) := by
  refine mem_simples_iff.2 ⟨one_le_iff.2 (band_mem_bandSubmonoid i j), ?_⟩
  rcases lt_trichotomy j i with h | rfl | h
  · exact DualGarside.band_inv_mul_dualGarside_mem h
  · rw [band_self]
    exact one_le_iff.2 (dualGarside_mem_bandSubmonoid n)
  · rw [band_comm]
    exact DualGarside.band_inv_mul_dualGarside_mem h

/-- Multiplying by a positive band braid lowers the number of cycles by at most its length. -/
theorem card_cycles_le {q : BraidGroup n} (hq : q ∈ bandSubmonoid n) :
    ∀ x, (Nat.card (Quotient (Perm.SameCycle.setoid (toPerm n x))) : ℤ) ≤
      Nat.card (Quotient (Perm.SameCycle.setoid (toPerm n (x * q)))) + dualRank q := by
  induction hq using Submonoid.closure_induction with
  | mem q hq =>
    intro x
    obtain ⟨t, s, hst, rfl⟩ := hq
    rw [map_mul, toPerm_band, dualRank_band hst.ne']
    by_cases h : (toPerm n x).SameCycle t s
    · have := Perm.card_cycles_mul_swap_of_sameCycle _ h hst.ne'
      omega
    · have := Perm.card_cycles_mul_swap_of_not_sameCycle _ h
      omega
  | one => intro x; rw [mul_one, dualRank_one, add_zero]
  | mul a b _ _ iha ihb =>
    intro x
    have h1 := iha x
    have h2 := ihb (x * a)
    rw [dualRank_mul, ← mul_assoc]
    omega

/-- Every point is on the cycle of `0` in the permutation of `δ`. -/
theorem sameCycle_zero_dualGarside (hn : 0 < n) (x : Fin n) :
    (toPerm n (dualGarside n)).SameCycle ⟨0, hn⟩ x := by
  obtain ⟨k, hk⟩ := x
  induction k with
  | zero => rfl
  | succ k ih =>
    have h := toPerm_dualGarside_apply_pos (⟨k + 1, hk⟩ : Fin n) (Nat.succ_pos k)
    have h' : (toPerm n (dualGarside n)) ⟨k + 1, hk⟩ = ⟨k, by omega⟩ := by
      rw [h]
      exact Fin.ext (by simp)
    exact Perm.sameCycle_apply_right.1 (h'.symm ▸ ih (by omega))

/-- The permutation of `δ` has one cycle. -/
theorem card_cycles_dualGarside (hn : 0 < n) :
    Nat.card (Quotient (Perm.SameCycle.setoid (toPerm n (dualGarside n)))) = 1 := by
  have : Subsingleton (Quotient (Perm.SameCycle.setoid (toPerm n (dualGarside n)))) :=
    ⟨fun a b => Quotient.inductionOn₂ a b fun x y => Quotient.sound
      ((sameCycle_zero_dualGarside hn x).symm.trans (sameCycle_zero_dualGarside hn y))⟩
  have : Nonempty (Quotient (Perm.SameCycle.setoid (toPerm n (dualGarside n)))) :=
    ⟨Quotient.mk _ ⟨0, hn⟩⟩
  exact Nat.card_of_subsingleton (Classical.arbitrary _)

/-- The permutation of a simple element has as many cycles as `n` exceeds its length. -/
theorem card_cycles_add_dualRank (hn : 0 < n) {s : BraidGroup n}
    (hs : s ∈ Garside.simples (bandGenerators n) (dualGarside n)) :
    (Nat.card (Quotient (Perm.SameCycle.setoid (toPerm n s))) : ℤ) + dualRank s = n := by
  have h1 := card_cycles_le hs.1 1
  rw [one_mul, map_one, Perm.card_cycles_one, Nat.card_fin] at h1
  have h2 := card_cycles_le hs.2 s
  rw [mul_inv_cancel_left, card_cycles_dualGarside hn, dualRank_inv_mul,
    show dualRank (dualGarside n) = ((n - 1 : ℕ) : ℤ) from
      toAdd_exponentSum_dualGarside n] at h2
  omega

/-- The two strands of a band generator that extends a simple element to a simple element lie
on different cycles. -/
theorem not_sameCycle_of_mul_band {s : BraidGroup n} {i j : Fin n} (hij : i ≠ j)
    (hs : s ∈ Garside.simples (bandGenerators n) (dualGarside n))
    (hsb : s * band i j ∈ Garside.simples (bandGenerators n) (dualGarside n)) :
    ¬ (toPerm n s).SameCycle i j := fun h => by
  have h1 := card_cycles_add_dualRank i.pos hs
  have h2 := card_cycles_add_dualRank i.pos hsb
  have h3 := Perm.card_cycles_mul_swap_of_sameCycle _ h hij
  rw [map_mul, toPerm_band, dualRank_mul, dualRank_band hij] at h2
  omega

/-- The cycles grow along the prefix order. -/
theorem setoid_le_of_dualPrefixLE {s t : BraidGroup n} (hs : dualPrefixLE 1 s)
    (ht : t ∈ Garside.simples (bandGenerators n) (dualGarside n)) (hst : dualPrefixLE s t) :
    Perm.SameCycle.setoid (toPerm n s) ≤ Perm.SameCycle.setoid (toPerm n t) := by
  have key : ∀ q ∈ bandSubmonoid n, ∀ x : BraidGroup n, dualPrefixLE 1 x →
      x * q ∈ Garside.simples (bandGenerators n) (dualGarside n) →
      Perm.SameCycle.setoid (toPerm n x) ≤ Perm.SameCycle.setoid (toPerm n (x * q)) := by
    intro q hq
    induction hq using Submonoid.closure_induction with
    | mem q hq =>
      intro x hx hxq u v huv
      obtain ⟨i, j, hji, rfl⟩ := hq
      have hx' : x ∈ Garside.simples (bandGenerators n) (dualGarside n) :=
        mem_simples_of_le hxq hx (by
          rw [dualPrefixLE, inv_mul_cancel_left]
          exact band_mem_bandSubmonoid i j)
      rw [map_mul, toPerm_band]
      exact (Perm.sameCycle_mul_swap_iff_of_not_sameCycle
        (not_sameCycle_of_mul_band hji.ne' hx' hxq) u v).2 (Or.inl huv)
    | one => intro x _ _; rw [mul_one]
    | mul a b ha hb iha ihb =>
      intro x hx hxab
      rw [← mul_assoc] at hxab ⊢
      have hxa : dualPrefixLE 1 (x * a) :=
        one_le_iff.2 (mul_mem (one_le_iff.1 hx) ha)
      refine (iha x hx ?_).trans (ihb _ hxa hxab)
      exact mem_simples_of_le hxab hxa (by rw [dualPrefixLE, inv_mul_cancel_left]; exact hb)
  have h := key _ hst s hs (by rwa [mul_inv_cancel_left])
  rwa [mul_inv_cancel_left] at h

/-- The two strands of a band generator that is a prefix of a simple element lie on one cycle. -/
theorem sameCycle_of_band_le {t : BraidGroup n} {i j : Fin n}
    (ht : t ∈ Garside.simples (bandGenerators n) (dualGarside n))
    (h : dualPrefixLE (band i j) t) : (toPerm n t).SameCycle i j := by
  refine setoid_le_of_dualPrefixLE (one_le_iff.2 (band_mem_bandSubmonoid i j)) ht h ?_
  show (toPerm n (band i j)).SameCycle i j
  rw [toPerm_band]
  exact ⟨1, by simp⟩

/-- A band generator in front of a simple element, the product being simple, merges the cycles
of its two strands. -/
theorem sameCycle_band_mul_iff {s : BraidGroup n} {i j : Fin n} (hij : i ≠ j)
    (hs : dualPrefixLE 1 s)
    (hbs : band i j * s ∈ Garside.simples (bandGenerators n) (dualGarside n)) :
    ¬ (toPerm n s).SameCycle i j ∧ ∀ u v, (toPerm n (band i j * s)).SameCycle u v ↔
      (toPerm n s).SameCycle u v ∨ ((toPerm n s).SameCycle u i ∧ (toPerm n s).SameCycle v j) ∨
        ((toPerm n s).SameCycle u j ∧ (toPerm n s).SameCycle v i) := by
  have hs' : s ∈ Garside.simples (bandGenerators n) (dualGarside n) := by
    have h := inv_mul_mem_simples hbs (x := band i j) (y := band i j * s)
      (one_le_iff.2 (band_mem_bandSubmonoid i j))
      (by rw [dualPrefixLE, inv_mul_cancel_left]; exact one_le_iff.1 hs) (dualPrefixLE_refl _)
    rwa [inv_mul_cancel_left] at h
  have hn : ¬ (toPerm n s).SameCycle i j := fun h => by
    have h1 := card_cycles_add_dualRank i.pos hs'
    have h2 := card_cycles_add_dualRank i.pos hbs
    have h3 := Perm.card_cycles_swap_mul_of_sameCycle _ h hij
    rw [map_mul, toPerm_band, dualRank_mul, dualRank_band hij] at h2
    omega
  refine ⟨hn, fun u v => ?_⟩
  rw [map_mul, toPerm_band]
  have hg := Perm.sameCycle_swap_mul_of_not_sameCycle _ hn
  have hle := Perm.sameCycle_setoid_le_swap_mul _ hg
  refine ⟨fun h => Perm.merge_of_sameCycle_swap_mul _ i j (Perm.SameCycle.setoid _) le_rfl h, ?_⟩
  rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
  · exact hle h
  · exact ((hle h1).trans hg).trans (hle h2).symm
  · exact ((hle h1).trans hg.symm).trans (hle h2).symm

/-- For `p < q` the permutation of `a⁻¹ δ`, where `a` is the band generator of `q` and `p`,
keeps the interval `(p, q]`. -/
theorem sameCycle_band_inv_mul_dualGarside {p q : Fin n} (hpq : p < q) {x y : Fin n}
    (h : (toPerm n ((band q p)⁻¹ * dualGarside n)).SameCycle x y) :
    (p < x ∧ x ≤ q ↔ p < y ∧ y ≤ q) := by
  refine Perm.SameCycle.rel_of_forall_rel_apply
    (r := fun x y : Fin n => (p < x ∧ x ≤ q) ↔ (p < y ∧ y ≤ q))
    ⟨fun _ => Iff.rfl, Iff.symm, Iff.trans⟩ (fun z => ?_) h
  rw [map_mul, map_inv, toPerm_band, Equiv.swap_inv, Perm.mul_apply]
  have hpq' : p.val < q.val := hpq
  have hq := q.isLt
  have hz := z.isLt
  obtain hz0 | hz0 := Nat.eq_zero_or_pos z.val
  · rw [show z = ⟨0, q.pos⟩ from Fin.ext hz0, toPerm_dualGarside_apply_zero, Equiv.swap_apply_def]
    split_ifs with h1 h2 <;> simp only [Fin.ext_iff, Fin.lt_def, Fin.le_def] at * <;> omega
  · rw [toPerm_dualGarside_apply_pos z hz0, Equiv.swap_apply_def]
    split_ifs with h1 h2 <;> simp only [Fin.ext_iff, Fin.lt_def, Fin.le_def] at * <;> omega

/-- For `p < q`, if the product of the band generators of `q, p` and of `x, y` is simple, the
interval `(p, q]` does not separate `x` from `y`. -/
theorem mem_Ioc_iff_of_mul_mem_simples {p q x y : Fin n} (hpq : p < q)
    (h : band q p * band x y ∈ Garside.simples (bandGenerators n) (dualGarside n)) :
    (p < x ∧ x ≤ q ↔ p < y ∧ y ≤ q) := by
  refine sameCycle_band_inv_mul_dualGarside hpq (sameCycle_of_band_le ?_ ?_)
  · exact inv_mul_mem_simples (dual_dualGarside_mem_simples n)
      (one_le_iff.2 (band_mem_bandSubmonoid q p)) (mem_simples_iff.1 (band_mem_simples q p)).2
      (dualPrefixLE_refl _)
  · have h2 := h.2
    rwa [dualPrefixLE, ← mul_assoc, ← mul_inv_rev]

end Braid.DualSimples

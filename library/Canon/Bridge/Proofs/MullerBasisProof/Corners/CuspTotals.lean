/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.MullerBasisProof.Corners.Totals
import Canon.Lemmas.Skein.MullerBasisProof.Corners.Cusps

/-!
# The excesses of edge numbers

The excesses of edge numbers at the corners determine the numbers, and their sum is twice the
sum of the numbers less the numbers on the boundary sides.  So numbers with two ends on the
boundary, with at most one more than `n` crossings in all and with positive even excesses at
the `n` corners of a fan, have the excess `2` at these corners and `0` at all others.

## Main statements

* `Surface.eq_of_cornerExcess_eq`: the excesses determine the numbers.
* `Surface.sum_cornerExcess_add`: the sum of the excesses.
* `Surface.IdealRealization.cornerExcess_eq_ite`: the numbers of a single arc around a fan.
-/

universe u t

open Set

noncomputable section

namespace Surface

open IdealRealization (IsBoundarySide)

variable {F : Type u} {E : Type t} {side : F → Fin 3 → E}

/-- The excesses at the corners determine the numbers: the excesses at the two corners of a side
add up to twice its number. -/
theorem eq_of_cornerExcess_eq (hsurj : ∀ e, ∃ f k, side f k = e) {ν ν' : E → ℤ}
    (h : ∀ c, cornerExcess side ν c = cornerExcess side ν' c) : ν = ν' := by
  funext l
  obtain ⟨f, k, rfl⟩ := hsurj l
  have h0 := h (f, k)
  have h1 := h (f, k + 1)
  change ν (side f k) + ν (side f (k + 2)) - ν (side f (k + 1)) =
    ν' (side f k) + ν' (side f (k + 2)) - ν' (side f (k + 1)) at h0
  change ν (side f (k + 1)) + ν (side f (k + 1 + 2)) - ν (side f (k + 1 + 1)) =
    ν' (side f (k + 1)) + ν' (side f (k + 1 + 2)) - ν' (side f (k + 1 + 1)) at h1
  rw [add_assoc k 1 2, add_assoc k 1 1, show (1 + 2 : Fin 3) = 0 from rfl,
    show (1 + 1 : Fin 3) = 2 from rfl, add_zero] at h1
  omega

/-- **The sum of the excesses**, together with the numbers on the boundary sides, is twice the
sum of the numbers. -/
theorem sum_cornerExcess_add [Fintype F] [Fintype E] (hs : SideLeTwo side)
    (hsurj : ∀ e, ∃ f k, side f k = e) [Fintype (BoundarySide side)] (ν : E → ℤ) :
    ∑ c : F × Fin 3, cornerExcess side ν c + ∑ b : BoundarySide side, ν (side b.1.1 b.1.2) =
      2 * ∑ l, ν l := by
  classical
  have h1 : ∑ c : F × Fin 3, cornerExcess side ν c = ∑ c : F × Fin 3, ν (side c.1 c.2) := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun f _ => ?_
    have e : ∀ i : Fin 3, cornerExcess side ν (f, i) =
        ν (side f i) + ν (side f (i + 2)) - ν (side f (i + 1)) := fun i => rfl
    simp only [Fin.sum_univ_three, e, show (0 + 2 : Fin 3) = 2 from rfl,
      show (0 + 1 : Fin 3) = 1 from rfl, show (1 + 2 : Fin 3) = 0 from rfl,
      show (1 + 1 : Fin 3) = 2 from rfl, show (2 + 2 : Fin 3) = 1 from rfl,
      show (2 + 1 : Fin 3) = 0 from rfl]
    ring
  have h2 : ∑ b : BoundarySide side, ν (side b.1.1 b.1.2) =
      ∑ c : F × Fin 3, if IsBoundarySide side c.1 c.2 then ν (side c.1 c.2) else 0 := by
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype _ (by simp) fun c : F × Fin 3 => ν (side c.1 c.2)).symm
  rw [h1, h2, ← Finset.sum_add_distrib, ← Finset.sum_fiberwise Finset.univ
    (fun c : F × Fin 3 => side c.1 c.2), Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  obtain ⟨f, k, rfl⟩ := hsurj l
  by_cases hb : IsBoundarySide side f k
  · have hf : Finset.univ.filter (fun c : F × Fin 3 => side c.1 c.2 = side f k) = {(f, k)} := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨hb c, fun h => h ▸ rfl⟩
    rw [hf, Finset.sum_singleton, if_pos hb, two_mul]
  · obtain ⟨p, hp, hne⟩ : ∃ p : F × Fin 3, side p.1 p.2 = side f k ∧ p ≠ (f, k) := by
      simpa [IsBoundarySide] using hb
    have hf : Finset.univ.filter (fun c : F × Fin 3 => side c.1 c.2 = side f k) =
        {p, (f, k)} := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      refine ⟨fun hc => ?_, fun h => by rcases h with rfl | rfl <;> [exact hp; rfl]⟩
      rcases hs c p (f, k) (hc.trans hp.symm) hp with h | h | h
      exacts [Or.inl h, absurd h hne, Or.inr h]
    have hbp : ¬IsBoundarySide side p.1 p.2 := fun h => hne (h (f, k) hp.symm).symm
    rw [hf, Finset.sum_pair hne, if_neg hbp, if_neg hb, add_zero, add_zero, hp, two_mul]

namespace IdealRealization

open scoped Classical in
/-- **The numbers of a single arc around a fan.**  Numbers with two ends on the boundary sides,
at most `n + 1` in all, whose excesses are non-negative and even, and positive at the `n`
corners of a fan, have the excess `2` at the corners of this fan and `0` at all others. -/
theorem cornerExcess_eq_ite [Finite F] [Fintype E] [Fintype (BoundarySide side)]
    (hs : SideLeTwo side) (hsurj : ∀ e, ∃ f k, side f k = e) {c₀ : (F ⊕ F) × Fin 3} {n : ℕ}
    {a : ℕ → F} {k : ℕ → Fin 3} (h : IsBoundaryFan hs c₀ n a k) {b : BoundarySide side}
    (hb : (a 0, k 0) = b.1) {ν : E → ℤ}
    (heven : ∀ c, ∃ x : ℕ, cornerExcess side ν c = 2 * x)
    (hpos : ∀ c ∈ cuspCorners hs b, 0 < cornerExcess side ν c)
    (hbd : ∑ b' : BoundarySide side, ν (side b'.1.1 b'.1.2) = 2)
    (hsum : ∑ l, ν l ≤ (n : ℤ) + 1) (c : F × Fin 3) :
    cornerExcess side ν c = if c ∈ cuspCorners hs b then 2 else 0 := by
  have := Fintype.ofFinite F
  have hkey := sum_cornerExcess_add hs hsurj ν
  have hinj : InjOn (fun i => (a i, k i)) (Finset.range n : Set ℕ) := by
    intro i hi j hj e
    rw [Finset.coe_range, mem_Iio] at hi hj
    have h1 := h.pos_eq i hi
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    rw [e1, e2, h.pos_eq j hj] at h1
    exact h1.symm
  have hcard : (Finset.univ.filter fun c => c ∈ cuspCorners hs b).card = n := by
    have : (Finset.univ.filter fun c => c ∈ cuspCorners hs b) =
        (Finset.range n).image fun i => (a i, k i) := by
      ext c
      simp [h.mem_cuspCorners_iff hb]
    rw [this, Finset.card_image_of_injOn hinj, Finset.card_range]
  have hle : ∀ c, (if c ∈ cuspCorners hs b then (2 : ℤ) else 0) ≤ cornerExcess side ν c := by
    intro c
    obtain ⟨x, hx⟩ := heven c
    split_ifs with hc
    · have := hpos c hc
      omega
    · omega
  refine ((Finset.sum_eq_sum_iff_of_le fun c _ => hle c).1 ?_ c (Finset.mem_univ c)).symm
  refine le_antisymm (Finset.sum_le_sum fun c _ => hle c) ?_
  rw [← Finset.sum_filter, Finset.sum_const, hcard, nsmul_eq_mul]
  linarith

end IdealRealization

end Surface

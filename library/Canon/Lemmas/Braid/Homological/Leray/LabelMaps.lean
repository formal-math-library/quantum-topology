import Canon.Lemmas.Braid.Homological.Leray.Pieces

/-!
# The names of the sheets under the covering transformations and under coarsening

A point of the Lawrence–Krammer cover over a pair of chambers has a name
`Braid.Leray.label p (true, true) (true, true)`.  This file computes the name of its images under
the two covering transformations, and its names over `chamber × half plane` and over
`chamber × strip`, as the functions `Braid.Leray.Sheet.shift`, `Braid.Leray.Sheet.swap`,
`Braid.Leray.Sheet.toHalf` and `Braid.Leray.Sheet.toStrip` of its name.

## Main results

* `Braid.Leray.label_shiftQ`: the covering transformation `q` shifts the name.
* `Braid.Leray.label_shiftT`: the covering transformation `t` swaps the name.
* `Braid.Leray.label_half`, `Braid.Leray.label_strip`: the name over `chamber × half plane` and
  over `chamber × strip`.
-/

namespace Braid

namespace Leray

open Complex

variable {n : ℕ} {p : Fin n → ℝ}

/-- Adding `2 π i` adds one turn. -/
theorem turns_add_two_pi (ζ : ℂ) : turns (ζ + 2 * Real.pi * I) = turns ζ + 1 := by
  have h := turns_add_int_mul ζ 1
  rwa [Int.cast_one, one_mul] at h

/-- Subtracting `2 π i` removes one turn. -/
theorem turns_sub_two_pi (ζ : ℂ) : turns (ζ - 2 * Real.pi * I) = turns ζ - 1 := by
  have h := turns_add_int_mul ζ (-1)
  rw [Int.cast_neg, Int.cast_one, neg_one_mul, ← sub_eq_add_neg] at h
  rw [h]
  ring

/-- Subtracting `m * 2 π i`, for a natural number `m`, removes `m` turns. -/
theorem turns_sub_nat_mul (ζ : ℂ) (m : ℕ) :
    turns (ζ - (m : ℂ) * (2 * Real.pi * I)) = turns ζ - m := by
  have h := turns_add_int_mul ζ (-(m : ℤ))
  rw [Int.cast_neg, Int.cast_natCast, neg_mul, ← sub_eq_add_neg] at h
  rw [h]
  ring

/-- A point of the upper half plane has positive imaginary part. -/
theorem im_pos_of_mem_halfPlane_true {z : ℂ} (h : z ∈ halfPlane true) : 0 < z.im :=
  h

/-- A point of the lower half plane has negative imaginary part. -/
theorem im_neg_of_mem_halfPlane_false {z : ℂ} (h : z ∈ halfPlane false) : z.im < 0 :=
  h

/-- The covering transformation `q` shifts the name of the sheet of a point. -/
theorem label_shiftQ (κ κ' : Kind) (z : OrdCover p) :
    label p κ κ' z.shiftQ = (label p κ κ' z).shift := by
  have h : z.logProd + 2 * Real.pi * I - (branch p κ z.fst + branch p κ' z.snd) =
      z.logProd - (branch p κ z.fst + branch p κ' z.snd) + 2 * Real.pi * I := by
    ring
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
  show turns (z.logProd + 2 * Real.pi * I - (branch p κ z.fst + branch p κ' z.snd)) =
    turns (z.logProd - (branch p κ z.fst + branch p κ' z.snd)) + 1
  rw [h, turns_add_two_pi]

/-- Exchanging two points of different strips changes the number of turns of the logarithm of
their difference, counted from the branch `logR`, by one if the first is on the left. -/
theorem turns_logR_swap {x y w : ℂ} {k l : Fin (n + 1)} (hx : x ∈ strip p k)
    (hy : y ∈ strip p l) (hkl : k ≠ l) :
    turns (w + Real.pi * I - logR y x) = if k < l then turns (w - logR x y) + 1
      else turns (w - logR x y) := by
  rcases lt_or_gt_of_ne hkl with h | h
  · have h1 : (x - y).re < 0 := by
      rw [sub_re]
      exact sub_neg.2 (re_lt_re_of_mem_strip hx hy h)
    rw [if_pos h, logR_swap_of_neg h1, ← turns_add_two_pi]
    congr 1
    ring
  · have h1 : 0 < (x - y).re := by
      rw [sub_re]
      exact sub_pos.2 (re_lt_re_of_mem_strip hy hx h)
    rw [if_neg (not_lt.2 h.le), logR_swap_of_pos h1]
    congr 1
    ring

/-- Exchanging two points of different half planes changes the number of turns of the logarithm
of their difference, counted from the branch `logV`, by one if the first is below. -/
theorem turns_logV_swap {x y w : ℂ} {ε ε' : Bool} (hx : x ∈ halfPlane ε)
    (hy : y ∈ halfPlane ε') (hε : ε ≠ ε') :
    turns (w + Real.pi * I - logV y x) = if ε = false ∧ ε' = true then turns (w - logV x y) + 1
      else turns (w - logV x y) := by
  cases ε <;> cases ε'
  · exact absurd rfl hε
  · have h1 : (x - y).im < 0 := by
      rw [sub_im]
      have := im_neg_of_mem_halfPlane_false hx
      have := im_pos_of_mem_halfPlane_true hy
      linarith
    rw [if_pos ⟨rfl, rfl⟩, logV_swap_of_neg h1, ← turns_add_two_pi]
    congr 1
    ring
  · have h1 : 0 < (x - y).im := by
      rw [sub_im]
      have := im_pos_of_mem_halfPlane_true hx
      have := im_neg_of_mem_halfPlane_false hy
      linarith
    rw [if_neg (by simp), logV_swap_of_pos h1]
    congr 1
    ring
  · exact absurd rfl hε

/-- For two points of different strips and of different half planes, the number of turns counted
from the branch `logV` is one less than the number counted from `logR` if the first point is on
the right of the second and below it, and equal to it otherwise. -/
theorem turns_logV_eq {x y w : ℂ} {k l : Fin (n + 1)} {ε ε' : Bool} (hx : x ∈ strip p k)
    (hy : y ∈ strip p l) (hkl : k ≠ l) (hxH : x ∈ halfPlane ε) (hyH : y ∈ halfPlane ε')
    (hε : ε ≠ ε') :
    turns (w - logV x y) = if l < k ∧ ε = false then turns (w - logR x y) - 1
      else turns (w - logR x y) := by
  have hre : (x - y).re ≠ 0 := re_sub_ne_zero_of_mem_strip hx hy hkl
  have him : (x - y).im ≠ 0 := im_sub_ne_zero_of_mem_halfPlane hxH hyH hε
  by_cases h : l < k ∧ ε = false
  · obtain ⟨h1, h2⟩ := h
    subst h2
    have h3 : ε' = true := by
      cases ε'
      · exact absurd rfl hε
      · rfl
    subst h3
    have hre' : 0 < (x - y).re := by
      rw [sub_re]
      exact sub_pos.2 (re_lt_re_of_mem_strip hy hx h1)
    have him' : (x - y).im < 0 := by
      rw [sub_im]
      have := im_neg_of_mem_halfPlane_false hxH
      have := im_pos_of_mem_halfPlane_true hyH
      linarith
    rw [if_pos ⟨h1, rfl⟩, logV_eq_logR_add hre' him', ← turns_sub_two_pi]
    congr 1
    ring
  · rw [if_neg h]
    have h' : ¬ (0 < (x - y).re ∧ (x - y).im < 0) := by
      rintro ⟨h1, h2⟩
      refine h ⟨?_, ?_⟩
      · by_contra hlk
        have hkl' : k < l := lt_of_le_of_ne (not_lt.1 hlk) hkl
        have := re_lt_re_of_mem_strip hx hy hkl'
        rw [sub_re] at h1
        linarith
      · cases ε
        · rfl
        · exfalso
          have h3 : ε' = false := by
            cases ε'
            · rfl
            · exact absurd rfl hε
          subst h3
          have := im_pos_of_mem_halfPlane_true hxH
          have := im_neg_of_mem_halfPlane_false hyH
          rw [sub_im] at h2
          linarith
    rw [logV_eq_logR hre him h']

/-- Two chambers meet exactly when they are equal. -/
theorem meets_chamber_iff {α β : Chamber n} :
    Meets (true, true) (true, true) α β ↔ α.1 = β.1 ∧ α.2 = β.2 := by
  simp [Meets]

/-- Two chambers lie in different strips exactly when their strips differ. -/
theorem horiz_chamber_iff {α β : Chamber n} :
    Horiz (true, true) (true, true) α β ↔ α.2 ≠ β.2 := by
  simp [Horiz]

/-- A chamber meets a half plane exactly when it lies in it. -/
theorem meets_chamber_half_iff {α β : Chamber n} :
    Meets (true, true) (true, false) α β ↔ α.1 = β.1 := by
  simp [Meets]

/-- A chamber and a half plane never count as lying in different strips. -/
theorem not_horiz_chamber_half {α β : Chamber n} : ¬ Horiz (true, true) (true, false) α β := by
  simp [Horiz]

/-- A chamber meets a strip exactly when it lies in it. -/
theorem meets_chamber_strip_iff {α β : Chamber n} :
    Meets (true, true) (false, true) α β ↔ α.2 = β.2 := by
  simp [Meets]

/-- A chamber and a strip lie in different strips exactly when the strips differ. -/
theorem horiz_chamber_strip_iff {α β : Chamber n} :
    Horiz (true, true) (false, true) α β ↔ α.2 ≠ β.2 := by
  simp [Horiz]

/-- The covering transformation `t` swaps the name of the sheet of a point over a pair of
chambers. -/
theorem label_shiftT (hp : StrictMono p) {z : OrdCover p}
    (hz : z ∈ piece p (true, true) (true, true)) :
    label p (true, true) (true, true) z.shiftT =
      (label p (true, true) (true, true) z).swap := by
  have hx := mem_region_regionIdx hp hz.1
  have hy := mem_region_regionIdx hp hz.2
  have hxH : z.fst ∈ halfPlane (regionIdx p (true, true) z.fst).1 := hx.1 rfl
  have hxS : z.fst ∈ strip p (regionIdx p (true, true) z.fst).2 := hx.2 rfl
  have hyH : z.snd ∈ halfPlane (regionIdx p (true, true) z.snd).1 := hy.1 rfl
  have hyS : z.snd ∈ strip p (regionIdx p (true, true) z.snd).2 := hy.2 rfl
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))
  · show turns (z.logProd - (branch p (true, true) z.snd + branch p (true, true) z.fst)) =
      turns (z.logProd - (branch p (true, true) z.fst + branch p (true, true) z.snd))
    rw [add_comm]
  · show (if Meets (true, true) (true, true) (regionIdx p (true, true) z.snd)
          (regionIdx p (true, true) z.fst) then (0 : ℤ)
        else turns (z.logDiff + Real.pi * I - sep (true, true) (true, true)
          (regionIdx p (true, true) z.snd) (regionIdx p (true, true) z.fst) (z.snd, z.fst))) =
      if (regionIdx p (true, true) z.fst).2 < (regionIdx p (true, true) z.snd).2 ∨
          ((regionIdx p (true, true) z.fst).2 = (regionIdx p (true, true) z.snd).2 ∧
            (regionIdx p (true, true) z.fst).1 = false ∧
            (regionIdx p (true, true) z.snd).1 = true) then
        (if Meets (true, true) (true, true) (regionIdx p (true, true) z.fst)
            (regionIdx p (true, true) z.snd) then (0 : ℤ)
          else turns (z.logDiff - sep (true, true) (true, true)
            (regionIdx p (true, true) z.fst) (regionIdx p (true, true) z.snd)
            (z.fst, z.snd))) + 1
      else
        (if Meets (true, true) (true, true) (regionIdx p (true, true) z.fst)
            (regionIdx p (true, true) z.snd) then (0 : ℤ)
          else turns (z.logDiff - sep (true, true) (true, true)
            (regionIdx p (true, true) z.fst) (regionIdx p (true, true) z.snd)
            (z.fst, z.snd)))
    generalize regionIdx p (true, true) z.fst = α at hxH hxS ⊢
    generalize regionIdx p (true, true) z.snd = β at hyH hyS ⊢
    by_cases hkl : α.2 = β.2
    · by_cases hε : α.1 = β.1
      · have hM : Meets (true, true) (true, true) α β := meets_chamber_iff.2 ⟨hε, hkl⟩
        have hM' : Meets (true, true) (true, true) β α :=
          meets_chamber_iff.2 ⟨hε.symm, hkl.symm⟩
        rw [if_pos hM, if_pos hM', if_neg]
        rintro (h | ⟨-, h1, h2⟩)
        · exact absurd h (by rw [hkl]; exact lt_irrefl _)
        · rw [hε, h2] at h1
          exact absurd h1 (by decide)
      · have hM : ¬ Meets (true, true) (true, true) α β := fun h =>
          hε (meets_chamber_iff.1 h).1
        have hM' : ¬ Meets (true, true) (true, true) β α := fun h =>
          hε (meets_chamber_iff.1 h).1.symm
        have hH : ¬ Horiz (true, true) (true, true) α β := fun h => horiz_chamber_iff.1 h hkl
        have hH' : ¬ Horiz (true, true) (true, true) β α := fun h =>
          horiz_chamber_iff.1 h hkl.symm
        rw [if_neg hM, if_neg hM']
        simp only [sep, if_neg hH, if_neg hH']
        rw [turns_logV_swap hxH hyH hε]
        by_cases h : α.1 = false ∧ β.1 = true
        · rw [if_pos h, if_pos (Or.inr ⟨hkl, h⟩)]
        · rw [if_neg h, if_neg]
          rintro (h' | ⟨-, h'⟩)
          · exact absurd h' (by rw [hkl]; exact lt_irrefl _)
          · exact h h'
    · have hM : ¬ Meets (true, true) (true, true) α β := fun h => hkl (meets_chamber_iff.1 h).2
      have hM' : ¬ Meets (true, true) (true, true) β α := fun h =>
        hkl (meets_chamber_iff.1 h).2.symm
      have hH : Horiz (true, true) (true, true) α β := horiz_chamber_iff.2 hkl
      have hH' : Horiz (true, true) (true, true) β α := horiz_chamber_iff.2 (Ne.symm hkl)
      rw [if_neg hM, if_neg hM']
      simp only [sep, if_pos hH, if_pos hH']
      rw [turns_logR_swap hxS hyS hkl]
      by_cases h : α.2 < β.2
      · rw [if_pos h, if_pos (Or.inl h)]
      · rw [if_neg h, if_neg]
        rintro (h' | ⟨h', -⟩)
        · exact h h'
        · exact hkl h'

/-- The name of the sheet of a point over a pair of chambers determines its name over
`chamber × half plane`: the function `Sheet.toHalf`. -/
theorem label_half (hp : StrictMono p) {z : OrdCover p}
    (hz : z ∈ piece p (true, true) (true, true)) :
    label p (true, true) (true, false) z =
      ((label p (true, true) (true, true) z).toHalf.1,
        ((label p (true, true) (true, true) z).toHalf.2.1, 0),
        (label p (true, true) (true, true) z).toHalf.2.2.1,
        (label p (true, true) (true, true) z).toHalf.2.2.2) := by
  have hx := mem_region_regionIdx hp hz.1
  have hy := mem_region_regionIdx hp hz.2
  have hxH : z.fst ∈ halfPlane (regionIdx p (true, true) z.fst).1 := hx.1 rfl
  have hxS : z.fst ∈ strip p (regionIdx p (true, true) z.fst).2 := hx.2 rfl
  have hyH : z.snd ∈ halfPlane (regionIdx p (true, true) z.snd).1 := hy.1 rfl
  have hyS : z.snd ∈ strip p (regionIdx p (true, true) z.snd).2 := hy.2 rfl
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
  show (if Meets (true, true) (true, false) (regionIdx p (true, true) z.fst)
        (regionIdx p (true, false) z.snd) then (0 : ℤ)
      else turns (z.logDiff - sep (true, true) (true, false)
        (regionIdx p (true, true) z.fst) (regionIdx p (true, false) z.snd) (z.fst, z.snd))) =
    if (regionIdx p (true, true) z.fst).1 = (regionIdx p (true, true) z.snd).1 then (0 : ℤ)
    else if (regionIdx p (true, true) z.snd).2 < (regionIdx p (true, true) z.fst).2 ∧
        (regionIdx p (true, true) z.fst).1 = false then
      (if Meets (true, true) (true, true) (regionIdx p (true, true) z.fst)
          (regionIdx p (true, true) z.snd) then (0 : ℤ)
        else turns (z.logDiff - sep (true, true) (true, true)
          (regionIdx p (true, true) z.fst) (regionIdx p (true, true) z.snd)
          (z.fst, z.snd))) - 1
    else
      (if Meets (true, true) (true, true) (regionIdx p (true, true) z.fst)
          (regionIdx p (true, true) z.snd) then (0 : ℤ)
        else turns (z.logDiff - sep (true, true) (true, true)
          (regionIdx p (true, true) z.fst) (regionIdx p (true, true) z.snd)
          (z.fst, z.snd)))
  have hβ : (regionIdx p (true, false) z.snd).1 = (regionIdx p (true, true) z.snd).1 := rfl
  generalize regionIdx p (true, false) z.snd = β' at hβ ⊢
  generalize regionIdx p (true, true) z.fst = α at hxH hxS ⊢
  generalize regionIdx p (true, true) z.snd = β at hyH hyS hβ ⊢
  have hH' : ¬ Horiz (true, true) (true, false) α β' := not_horiz_chamber_half
  by_cases hε : α.1 = β.1
  · rw [if_pos (meets_chamber_half_iff.2 (hε.trans hβ.symm)), if_pos hε]
  · have hM' : ¬ Meets (true, true) (true, false) α β' := fun h =>
      hε ((meets_chamber_half_iff.1 h).trans hβ)
    have hM : ¬ Meets (true, true) (true, true) α β := fun h => hε (meets_chamber_iff.1 h).1
    rw [if_neg hM', if_neg hε, if_neg hM]
    simp only [sep, if_neg hH']
    by_cases hkl : α.2 = β.2
    · have hH : ¬ Horiz (true, true) (true, true) α β := fun h => horiz_chamber_iff.1 h hkl
      simp only [if_neg hH]
      rw [if_neg]
      rintro ⟨h, -⟩
      exact absurd h (by rw [hkl]; exact lt_irrefl _)
    · have hH : Horiz (true, true) (true, true) α β := horiz_chamber_iff.2 hkl
      simp only [if_pos hH]
      exact turns_logV_eq hxS hyS hkl hxH hyH hε

/-- In the lower half of the strip `l` the branch of the strips exceeds the sum of the principal
logarithms by `2 π i (n - l)`; in the upper half they agree.  So the number of turns counted from
the branch of the strips is `n - l` less in the lower half. -/
theorem turns_logS_eq {y u A : ℂ} {l : Fin (n + 1)} {ε' : Bool} (hy : y ∈ strip p l)
    (hyH : y ∈ halfPlane ε') :
    turns (u - (A + logS p y)) =
      if ε' = false then turns (u - (A + logH p y)) - ((n : ℤ) - (l : ℕ))
      else turns (u - (A + logH p y)) := by
  cases ε'
  · have h1 : y.im < 0 := im_neg_of_mem_halfPlane_false hyH
    have hl : (l : ℕ) ≤ n := Nat.lt_succ_iff.1 l.2
    rw [if_pos rfl, logS_of_im_neg p h1, card_filter_not_lt hy]
    have h2 : u - (A + (logH p y + ((n - (l : ℕ) : ℕ) : ℂ) * (2 * Real.pi * I))) =
        u - (A + logH p y) - ((n - (l : ℕ) : ℕ) : ℂ) * (2 * Real.pi * I) := by
      ring
    rw [h2, turns_sub_nat_mul, Nat.cast_sub hl]
  · have h1 : 0 < y.im := im_pos_of_mem_halfPlane_true hyH
    rw [if_neg (by simp), logS_of_im_pos p h1]

/-- The name of the sheet of a point over a pair of chambers determines its name over
`chamber × strip`: the function `Sheet.toStrip`. -/
theorem label_strip (hp : StrictMono p) {z : OrdCover p}
    (hz : z ∈ piece p (true, true) (true, true)) :
    label p (true, true) (false, true) z =
      ((label p (true, true) (true, true) z).toStrip.1,
        (true, (label p (true, true) (true, true) z).toStrip.2.1),
        (label p (true, true) (true, true) z).toStrip.2.2.1,
        (label p (true, true) (true, true) z).toStrip.2.2.2) := by
  have hy := mem_region_regionIdx hp hz.2
  have hyH : z.snd ∈ halfPlane (regionIdx p (true, true) z.snd).1 := hy.1 rfl
  have hyS : z.snd ∈ strip p (regionIdx p (true, true) z.snd).2 := hy.2 rfl
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))
  · show turns (z.logProd - (logH p z.fst + logS p z.snd)) =
      if (regionIdx p (true, true) z.snd).1 = false then
        turns (z.logProd - (logH p z.fst + logH p z.snd)) -
          ((n : ℤ) - ((regionIdx p (true, true) z.snd).2 : ℕ))
      else turns (z.logProd - (logH p z.fst + logH p z.snd))
    exact turns_logS_eq hyS hyH
  · show (if Meets (true, true) (false, true) (regionIdx p (true, true) z.fst)
          (regionIdx p (false, true) z.snd) then (0 : ℤ)
        else turns (z.logDiff - sep (true, true) (false, true)
          (regionIdx p (true, true) z.fst) (regionIdx p (false, true) z.snd) (z.fst, z.snd))) =
      if (regionIdx p (true, true) z.fst).2 = (regionIdx p (true, true) z.snd).2 then (0 : ℤ)
      else
        (if Meets (true, true) (true, true) (regionIdx p (true, true) z.fst)
            (regionIdx p (true, true) z.snd) then (0 : ℤ)
          else turns (z.logDiff - sep (true, true) (true, true)
            (regionIdx p (true, true) z.fst) (regionIdx p (true, true) z.snd)
            (z.fst, z.snd)))
    have hβ : (regionIdx p (false, true) z.snd).2 = (regionIdx p (true, true) z.snd).2 := rfl
    generalize regionIdx p (false, true) z.snd = β' at hβ ⊢
    generalize regionIdx p (true, true) z.fst = α
    generalize regionIdx p (true, true) z.snd = β at hβ ⊢
    by_cases hkl : α.2 = β.2
    · rw [if_pos (meets_chamber_strip_iff.2 (hkl.trans hβ.symm)), if_pos hkl]
    · have hM' : ¬ Meets (true, true) (false, true) α β' := fun h =>
        hkl ((meets_chamber_strip_iff.1 h).trans hβ)
      have hM : ¬ Meets (true, true) (true, true) α β := fun h => hkl (meets_chamber_iff.1 h).2
      have hH' : Horiz (true, true) (false, true) α β' :=
        horiz_chamber_strip_iff.2 fun h => hkl (h.trans hβ)
      have hH : Horiz (true, true) (true, true) α β := horiz_chamber_iff.2 hkl
      rw [if_neg hM', if_neg hkl, if_neg hM]
      simp only [sep, if_pos hH', if_pos hH]

end Leray

end Braid

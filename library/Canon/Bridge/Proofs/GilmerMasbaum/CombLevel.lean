/-
Levels, exponents and concatenation of coloured lollipop combs.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.LollipopCount

/-!
# Levels and exponents of coloured combs

The sticks of a comb with loops below `m` at level `2 m - 1` are even, `2 c j` with `c j ≤ a j`.
The level of the comb is `∑ c j` and its exponent `∑ (a j - c j) + ⌊∑ c j / 2⌋`.  Turning each
`a j` into `m - 1 + c j - a j` shows that on each level twice the exponents and the parities add up
to `g (m - 1)` times the number of combs.  Two combs concatenate, with levels added.

## Main definitions

* `Canon.BHMVPlanar.LollipopPath.stickLevel`, `loopSum`, `exponent`, `append`.

## Main results

* `Canon.BHMVPlanar.LollipopPath.sum_exponents_level`;
* `Canon.BHMVPlanar.LollipopPath.append_inj`.
-/

noncomputable section

open Finset
open Canon.TL (truncatedCG colourPaths)

namespace Canon.BHMVPlanar.LollipopPath

variable {k m g g' : ℕ}

/-- Half the sum of the sticks. -/
def stickLevel (x : LollipopPath k m g) : ℕ :=
  ∑ j, (x.1.2.1 j : ℕ) / 2

/-- The sum of the loops. -/
def loopSum (x : LollipopPath k m g) : ℕ :=
  ∑ j, (x.1.1 j : ℕ)

/-- The exponent of `h` that rescales a comb. -/
def exponent (x : LollipopPath k m g) : ℕ :=
  ∑ j, ((x.1.1 j : ℕ) - (x.1.2.1 j : ℕ) / 2) + x.stickLevel / 2

/-- A stick is even and at most twice its loop. -/
theorem stick_spec (x : LollipopPath k m g) (j : Fin g) :
    (x.1.2.1 j : ℕ) % 2 = 0 ∧ (x.1.2.1 j : ℕ) / 2 ≤ x.1.1 j := by
  have h := x.2.1 j
  rw [truncatedCG] at h
  split_ifs at h with hc
  omega

/-- Twice the exponent with the parity of the level. -/
theorem two_mul_exponent_add (x : LollipopPath k m g) :
    2 * x.exponent + x.stickLevel % 2 =
      ∑ j, (2 * (x.1.1 j : ℕ) - (x.1.2.1 j : ℕ) / 2) := by
  rw [exponent, mul_add, mul_sum, show 2 * (x.stickLevel / 2) = x.stickLevel - x.stickLevel % 2 by
    omega, add_assoc, Nat.sub_add_cancel (Nat.mod_le _ _), stickLevel, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by have := (x.stick_spec j).2; omega

/-- The loops turned to their duals, sticks and path kept. -/
def flip (x : LollipopPath (2 * m - 1) m g) : LollipopPath (2 * m - 1) m g :=
  ⟨(fun j => ⟨m - 1 + (x.1.2.1 j : ℕ) / 2 - x.1.1 j, by
      have := (x.stick_spec j).2; have := (x.1.1 j).isLt; omega⟩, x.1.2.1, x.1.2.2), by
    refine ⟨fun j => ?_, x.2.2⟩
    have := (x.stick_spec j).1
    have := (x.stick_spec j).2
    have := (x.1.1 j).isLt
    simp only [truncatedCG]
    rw [if_pos (by omega)]⟩

theorem flip_flip (x : LollipopPath (2 * m - 1) m g) : x.flip.flip = x :=
  Subtype.ext (Prod.ext (funext fun j => Fin.ext (by
    have := (x.stick_spec j).2
    have := (x.1.1 j).isLt
    simp only [flip]
    omega)) rfl)

/-- **The exponents of a level.** -/
theorem sum_exponents_level (C : ℕ) :
    ∑ x ∈ univ.filter (fun x : LollipopPath (2 * m - 1) m g => x.stickLevel = C),
        (2 * x.exponent + x.stickLevel % 2) =
      g * (m - 1) *
        (univ.filter fun x : LollipopPath (2 * m - 1) m g => x.stickLevel = C).card := by
  set s := univ.filter fun x : LollipopPath (2 * m - 1) m g => x.stickLevel = C with hs
  set f := fun x : LollipopPath (2 * m - 1) m g => 2 * x.exponent + x.stickLevel % 2
  have hflip : ∑ x ∈ s, f x.flip = ∑ x ∈ s, f x :=
    sum_nbij' flip flip (fun x hx => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2⟩)
      (fun x hx => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2⟩) (fun x _ => flip_flip x)
      (fun x _ => flip_flip x) fun _ _ => rfl
  have hpair : ∀ x ∈ s, f x + f x.flip = 2 * (g * (m - 1)) := fun x _ => by
    simp only [f, two_mul_exponent_add, flip, ← sum_add_distrib]
    rw [show 2 * (g * (m - 1)) = ∑ _j : Fin g, 2 * (m - 1) by simp; ring]
    refine sum_congr rfl fun j _ => ?_
    have := (x.stick_spec j).2
    have := (x.1.1 j).isLt
    omega
  have h := (sum_add_distrib (s := s) (f := f) (g := fun x => f x.flip)).symm.trans
    (sum_congr rfl hpair)
  rw [hflip, sum_const, smul_eq_mul, ← two_mul] at h
  have h' : ∑ x ∈ s, f x = g * (m - 1) * s.card :=
    Nat.eq_of_mul_eq_mul_left two_pos (h.trans (by ring))
  exact h'

/-- Two combs one after the other. -/
def append (x : LollipopPath k m g) (y : LollipopPath k m g') : LollipopPath k m (g + g') :=
  ⟨(Fin.append x.1.1 y.1.1, Fin.append x.1.2.1 y.1.2.1, fun t =>
      if h : (t : ℕ) ≤ g then x.1.2.2 ⟨t, Nat.lt_succ_of_le h⟩
      else y.1.2.2 ⟨t - g, by omega⟩), by
    refine ⟨Fin.addCases (fun j => by simpa using x.2.1 j) fun j => by simpa using y.2.1 j,
      mem_filter.2 ⟨mem_univ _, ?_, ?_, Fin.addCases (fun j => ?_) fun j => ?_⟩⟩
    · dsimp only
      rw [dif_pos (by simp)]
      exact (mem_filter.1 x.2.2).2.1
    · dsimp only
      rcases Nat.eq_zero_or_pos g' with rfl | hg'
      · rw [dif_pos (by simp)]
        exact (mem_filter.1 x.2.2).2.2.1
      · rw [dif_neg (by simp only [Fin.val_last]; omega)]
        have := (mem_filter.1 y.2.2).2.2.1
        simpa [Fin.last] using this
    · have := (mem_filter.1 x.2.2).2.2.2 j
      have hj : (j : ℕ) < g := j.isLt
      simp only [Fin.append_left, Fin.val_castSucc, Fin.val_succ, Fin.val_castAdd,
        dif_pos (hj.le), dif_pos (Nat.succ_le_of_lt hj)]
      simpa [Fin.castSucc, Fin.succ, Fin.castAdd, Fin.castLE] using this
    · have := (mem_filter.1 y.2.2).2.2.2 j
      simp only [Fin.append_right, Fin.val_castSucc, Fin.val_succ, Fin.val_natAdd,
        dif_neg (show ¬ g + (j : ℕ) + 1 ≤ g by omega)]
      rcases Nat.eq_zero_or_pos (j : ℕ) with h0 | hpos
      · rw [dif_pos (by omega)]
        have hx := (mem_filter.1 x.2.2).2.2.1
        have hy := (mem_filter.1 y.2.2).2.1
        convert this using 4
        · rw [show (⟨g + (j : ℕ), _⟩ : Fin (g + 1)) = Fin.last g from Fin.ext (by simp [h0]),
            show j.castSucc = 0 from Fin.ext (by simp [h0])]
          exact Fin.ext (hx.trans hy.symm)
        · exact Fin.ext (by simp; omega)
      · rw [dif_neg (by omega)]
        convert this using 4
        · exact Fin.ext (by simp)
        · exact Fin.ext (by simp; omega)⟩

variable (x : LollipopPath k m g) (y : LollipopPath k m g')

theorem stickLevel_append : (x.append y).stickLevel = x.stickLevel + y.stickLevel := by
  simp [stickLevel, append, Fin.sum_univ_add]

theorem exponent_append_self (hx : x.stickLevel % 2 = 1) :
    (x.append x).exponent = 2 * x.exponent + 1 := by
  rw [exponent, exponent, stickLevel_append, Fin.sum_univ_add]
  simp only [append, Fin.append_left, Fin.append_right]
  omega

theorem loops_append_of_lt {t : ℕ} (ht : t < g) : (x.append y).loops t = x.loops t := by
  rw [loops, dif_pos (show t < g + g' by omega), loops, dif_pos ht]
  exact congrArg Fin.val (Fin.append_left x.1.1 y.1.1 ⟨t, ht⟩)

theorem loops_append_add {t : ℕ} (ht : t < g') : (x.append y).loops (g + t) = y.loops t := by
  rw [loops, dif_pos (show g + t < g + g' by omega), loops, dif_pos ht]
  exact congrArg Fin.val (Fin.append_right x.1.1 y.1.1 ⟨t, ht⟩)

theorem sticks_append_of_lt {t : ℕ} (ht : t < g) : (x.append y).sticks t = x.sticks t := by
  rw [sticks, dif_pos (show t < g + g' by omega), sticks, dif_pos ht]
  exact congrArg Fin.val (Fin.append_left x.1.2.1 y.1.2.1 ⟨t, ht⟩)

theorem sticks_append_add {t : ℕ} (ht : t < g') : (x.append y).sticks (g + t) = y.sticks t := by
  rw [sticks, dif_pos (show g + t < g + g' by omega), sticks, dif_pos ht]
  exact congrArg Fin.val (Fin.append_right x.1.2.1 y.1.2.1 ⟨t, ht⟩)

theorem colours_append_of_le {t : ℕ} (ht : t ≤ g) : (x.append y).colours t = x.colours t := by
  rw [colours, dif_pos (show t < g + g' + 1 by omega), colours, dif_pos (show t < g + 1 by omega)]
  simp only [append]
  rw [dif_pos ht]

theorem colours_append_add {t : ℕ} (ht : t ≤ g') : (x.append y).colours (g + t) = y.colours t := by
  rcases Nat.eq_zero_or_pos t with rfl | hpos
  · rw [add_zero, colours_append_of_le x y le_rfl, colours_self, colours_zero]
  rw [colours, dif_pos (show g + t < g + g' + 1 by omega), colours,
    dif_pos (show t < g' + 1 by omega)]
  simp only [append]
  rw [dif_neg (by omega)]
  exact congrArg (fun i => (y.1.2.2 i : ℕ)) (Fin.ext (by simp))

/-- A concatenation determines both combs. -/
theorem append_inj {x' : LollipopPath k m g} {y' : LollipopPath k m g'}
    (h : x.append y = x'.append y') : x = x' ∧ y = y' := by
  have ha := congrArg (fun z : LollipopPath k m (g + g') => z.1.1) h
  refine ⟨ext_of_eq (fun j => by simpa [append] using congrFun ha (Fin.castAdd g' j))
    (fun t ht => by rw [← sticks_append_of_lt x y ht, h, sticks_append_of_lt x' y' ht])
    fun t ht => by rw [← colours_append_of_le x y ht, h, colours_append_of_le x' y' ht],
    ext_of_eq (fun j => by simpa [append] using congrFun ha (Fin.natAdd g j))
    (fun t ht => by rw [← sticks_append_add x y ht, h, sticks_append_add x' y' ht])
    fun t ht => by rw [← colours_append_add x y ht, h, colours_append_add x' y' ht]⟩

end Canon.BHMVPlanar.LollipopPath

end

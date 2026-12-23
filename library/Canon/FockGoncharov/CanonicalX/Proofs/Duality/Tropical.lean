import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Core
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Twice

/-!
# Tropical identities

The shear vector of a point of the `A`-space commutes with the tropical flips and does not see
the loops around the holes; the pairing of a point of the `A`-space and a point of the `X`-space
changes under a flip by an explicit amount, so it grows along positive words.

## Main results

* `shear_tropAFlip`, `shear_tropAChart`: the shear commutes with the tropical flips.
* `pairing_flip`: the change of the pairing under one flip.
* `PosWord.pairing_le`: the pairing grows along positive words.
* `shear_holeLoops`: the shear and the loops around the holes.
* `pairing_shear_comm`: the pairing with the shear is antisymmetric.
-/

namespace ConjectureProofs.FGDuality

open FockGoncharov FockGoncharov.TrivalentRibbonGraph

variable {E : Type*} (Γ : TrivalentRibbonGraph E)

section Linear

/-- The shear is additive. -/
theorem shear_add (a b : E → ℤ) : shear Γ (a + b) = shear Γ a + shear Γ b := by
  funext e
  simp only [shear, Pi.add_apply]
  ring

/-- The shear commutes with multiplication by an integer. -/
theorem shear_smul (n : ℤ) (a : E → ℤ) : shear Γ (n • a) = n • shear Γ a := by
  funext e
  simp only [shear, Pi.smul_apply, smul_eq_mul]
  ring

/-- The shear commutes with negation. -/
theorem shear_neg (a : E → ℤ) : shear Γ (-a) = -shear Γ a := by
  funext e
  simp only [shear, Pi.neg_apply]
  ring

/-- The shear commutes with subtraction. -/
theorem shear_sub (a b : E → ℤ) : shear Γ (a - b) = shear Γ a - shear Γ b := by
  rw [sub_eq_add_neg, shear_add, shear_neg, sub_eq_add_neg]

/-- The shear of zero is zero. -/
theorem shear_zero : shear Γ (0 : E → ℤ) = 0 := by
  funext e
  simp [shear]

/-- The shear of an edge read from either end of the edge. -/
theorem shear_fst (a : E → ℤ) (d : E × Bool) :
    shear Γ a d.1 = a (Γ.rot d).1 + a (Γ.rot (otherEnd d)).1 -
      (a (Γ.rot (Γ.rot d)).1 + a (Γ.rot (Γ.rot (otherEnd d))).1) := by
  obtain ⟨e, b⟩ := d
  cases b
  · rfl
  · simp only [shear, otherEnd, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id_eq,
      Equiv.boolNot_apply, Bool.not_true]
    ring

/-- The part of the shear that comes from one end of an edge. -/
def endShear (a : E → ℤ) (d : E × Bool) : ℤ :=
  a (Γ.rot d).1 - a (Γ.rot (Γ.rot d)).1

/-- The shear is the sum of the parts of the two ends. -/
theorem shear_eq_endShear (a : E → ℤ) (e : E) :
    shear Γ a e = endShear Γ a (e, false) + endShear Γ a (e, true) := by
  unfold shear endShear
  ring

end Linear

section Flip

variable [DecidableEq E] (k : E)

/-- A vertex that has no end of `k` contains none of the six ends at the vertices of `k`. -/
theorem flip_rot_rot_of_ne (d : E × Bool) (hda : d ≠ (k, false)) (hdb : d ≠ (k, true))
    (hdp : d ≠ Γ.rot (k, false)) (hdq : d ≠ Γ.rot (Γ.rot (k, false)))
    (hdr : d ≠ Γ.rot (k, true)) (hds : d ≠ Γ.rot (Γ.rot (k, true))) :
    (Γ.flip k).rot d = Γ.rot d ∧ (Γ.flip k).rot ((Γ.flip k).rot d) = Γ.rot (Γ.rot d) ∧
      (Γ.rot d).1 ≠ k ∧ (Γ.rot (Γ.rot d)).1 ≠ k := by
  have h1 := flip_rot_of_ne Γ k d hda hdb hdp hdq hdr hds
  have e1 : Γ.rot d ≠ (k, false) := fun e => hdq (by rw [← e, Γ.rot_rot_rot])
  have e2 : Γ.rot d ≠ (k, true) := fun e => hds (by rw [← e, Γ.rot_rot_rot])
  have e3 : Γ.rot d ≠ Γ.rot (k, false) := fun e => hda (Γ.rot.injective e)
  have e4 : Γ.rot d ≠ Γ.rot (Γ.rot (k, false)) := fun e => hdp (Γ.rot.injective e)
  have e5 : Γ.rot d ≠ Γ.rot (k, true) := fun e => hdb (Γ.rot.injective e)
  have e6 : Γ.rot d ≠ Γ.rot (Γ.rot (k, true)) := fun e => hdr (Γ.rot.injective e)
  have e7 : Γ.rot (Γ.rot d) ≠ (k, false) := fun e => hdp (by rw [← e, Γ.rot_rot_rot])
  have e8 : Γ.rot (Γ.rot d) ≠ (k, true) := fun e => hdr (by rw [← e, Γ.rot_rot_rot])
  refine ⟨h1, ?_, fst_ne_of_ne k _ e1 e2, fst_ne_of_ne k _ e7 e8⟩
  rw [h1]
  exact flip_rot_of_ne Γ k _ e1 e2 e3 e4 e5 e6

/-- The shear of the flipped edge decides which of the two sums the tropical flip keeps. -/
theorem tropAFlip_self_eq (h : ¬ Γ.IsLoop k) (a : E → ℤ) :
    tropAFlip Γ k a k = a (Γ.rot (k, false)).1 + a (Γ.rot (k, true)).1 +
        max 0 (-shear Γ a k) - a k ∧
      tropAFlip Γ k a k = a (Γ.rot (Γ.rot (k, false))).1 + a (Γ.rot (Γ.rot (k, true))).1 +
        max 0 (shear Γ a k) - a k := by
  rw [tropAFlip_self Γ k h]
  unfold shear
  constructor <;> omega

/-- **The shear commutes with the tropical flips.** -/
theorem shear_tropAFlip (a : E → ℤ) :
    shear (Γ.flip k) (tropAFlip Γ k a) = tropXFlip Γ k (shear Γ a) := by
  by_cases h : Γ.IsLoop k
  · rw [flip_of_isLoop Γ k h, tropAFlip_of_isLoop Γ k h, tropXFlip_of_isLoop Γ k h]
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := flip_rot Γ k h
  obtain ⟨⟨hpq, hpr, hps, hqr, hqs, hrs⟩, -, -⟩ := ends_ne Γ k h
  obtain ⟨hp, hq, hr, hs⟩ := fst_ne_of_not_isLoop Γ k h
  obtain ⟨hA, hB⟩ := tropAFlip_self_eq Γ k h a
  have hne : ∀ e, e ≠ k → tropAFlip Γ k a e = a e := tropAFlip_of_ne Γ k a
  funext e
  by_cases he : e = k
  · subst he
    rw [tropXFlip_self Γ e h]
    simp only [shear, f1, f2, f4, f5, hne _ hp, hne _ hq, hne _ hr, hne _ hs]
    ring
  -- the change of the part of an end at another edge
  have key : ∀ d : E × Bool, d.1 ≠ k →
      endShear (Γ.flip k) (tropAFlip Γ k a) d = endShear Γ a d +
        ((if Γ.rot (k, false) = d then max 0 (shear Γ a k) else 0) +
          (if Γ.rot (k, true) = d then max 0 (shear Γ a k) else 0) -
          (if Γ.rot (Γ.rot (k, false)) = d then max 0 (-shear Γ a k) else 0) -
          (if Γ.rot (Γ.rot (k, true)) = d then max 0 (-shear Γ a k) else 0)) := by
    intro d hd
    have hda : d ≠ (k, false) := fun e => hd (congrArg Prod.fst e)
    have hdb : d ≠ (k, true) := fun e => hd (congrArg Prod.fst e)
    unfold endShear
    by_cases hdp : d = Γ.rot (k, false)
    · subst hdp
      rw [if_pos rfl, if_neg hpr.symm, if_neg hpq.symm, if_neg hps.symm, f6, f4, hne _ hs,
        Γ.rot_rot_rot, hB]
      ring
    by_cases hdq : d = Γ.rot (Γ.rot (k, false))
    · subst hdq
      rw [if_neg hpq, if_neg hqr.symm, if_pos rfl, if_neg hqs.symm, f2, f3, hne _ hr,
        Γ.rot_rot_rot, hA]
      ring
    by_cases hdr : d = Γ.rot (k, true)
    · subst hdr
      rw [if_neg hpr, if_pos rfl, if_neg hqr, if_neg hrs.symm, f3, f1, hne _ hq,
        Γ.rot_rot_rot, hB]
      ring
    by_cases hds : d = Γ.rot (Γ.rot (k, true))
    · subst hds
      rw [if_neg hps, if_neg hrs, if_neg hqs, if_pos rfl, f5, f6, hne _ hp,
        Γ.rot_rot_rot, hA]
      ring
    obtain ⟨g1, g2, n1, n2⟩ := flip_rot_rot_of_ne Γ k d hda hdb hdp hdq hdr hds
    rw [if_neg (Ne.symm hdp), if_neg (Ne.symm hdr), if_neg (Ne.symm hdq), if_neg (Ne.symm hds),
      g2, g1, hne _ n1, hne _ n2]
    ring
  -- the two ends of an edge
  have hind : ∀ (d : E × Bool) (c : ℤ),
      (if d = (e, false) then c else 0) + (if d = (e, true) then c else 0) =
        if d.1 = e then c else 0 := by
    rintro ⟨e', b⟩ c
    by_cases he' : e' = e
    · subst he'
      cases b <;> simp
    · simp [he']
  rw [shear_eq_endShear, key (e, false) he, key (e, true) he, tropXFlip_apply Γ k h _ e he,
    shear_eq_endShear Γ a e,
    ← hind (Γ.rot (k, false)) (max 0 (shear Γ a k)),
    ← hind (Γ.rot (k, true)) (max 0 (shear Γ a k)),
    ← hind (Γ.rot (Γ.rot (k, false))) (max 0 (-shear Γ a k)),
    ← hind (Γ.rot (Γ.rot (k, true))) (max 0 (-shear Γ a k))]
  simp only [shear_eq_endShear Γ a]
  ring

/-- The shear commutes with the tropical flips along a word. -/
theorem shear_tropAChart (a : E → ℤ) (w : List E) :
    shear (flips Γ w) (tropAChart Γ a w) = tropXChart Γ (shear Γ a) w := by
  induction w generalizing Γ a with
  | nil => rfl
  | cons k w ih =>
    simp only [flips_cons, tropAChart, tropXChart]
    rw [ih, shear_tropAFlip]

/-- The `A`-coordinates along a concatenation of words. -/
theorem tropAChart_append (a : E → ℤ) (v w : List E) :
    tropAChart Γ a (v ++ w) = tropAChart (flips Γ v) (tropAChart Γ a v) w := by
  induction v generalizing Γ a with
  | nil => rfl
  | cons k v ih => exact ih (Γ.flip k) (tropAFlip Γ k a)

/-- The `X`-coordinates along a concatenation of words. -/
theorem tropXChart_append (x : E → ℤ) (v w : List E) :
    tropXChart Γ x (v ++ w) = tropXChart (flips Γ v) (tropXChart Γ x v) w := by
  induction v generalizing Γ x with
  | nil => rfl
  | cons k v ih => exact ih (Γ.flip k) (tropXFlip Γ k x)

/-- A word is positive exactly when its two parts are positive one after the other. -/
theorem posWord_append (a : E → ℤ) (v w : List E) :
    PosWord Γ a (v ++ w) ↔ PosWord Γ a v ∧ PosWord (flips Γ v) (tropAChart Γ a v) w := by
  induction v generalizing Γ a with
  | nil => simp [PosWord, tropAChart]
  | cons k v ih =>
    simp only [List.cons_append, PosWord, flips_cons, tropAChart, ih, and_assoc]

/-- A word with one flip at the end is positive exactly when the word is positive and the shear
at the last edge is positive in the chart reached. -/
theorem posWord_concat (a : E → ℤ) (w : List E) (j : E) :
    PosWord Γ a (w ++ [j]) ↔ PosWord Γ a w ∧ ¬ (flips Γ w).IsLoop j ∧
      0 < shear (flips Γ w) (tropAChart Γ a w) j := by
  simp [posWord_append, PosWord]

end Flip

section Pairing

variable [Fintype E]

/-- The pairing is additive in the exponent. -/
theorem pairing_add_right (v m m' : E → ℤ) :
    pairing v (m + m') = pairing v m + pairing v m' := by
  simp only [pairing, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- The pairing is additive in the tropical point. -/
theorem pairing_add_left (v v' m : E → ℤ) :
    pairing (v + v') m = pairing v m + pairing v' m := by
  simp only [pairing, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- The pairing is symmetric. -/
theorem pairing_comm (v m : E → ℤ) : pairing v m = pairing m v := by
  simp only [pairing, mul_comm]

/-- The pairing commutes with multiplication of the exponent by an integer. -/
theorem pairing_smul_right (n : ℤ) (v m : E → ℤ) : pairing v (n • m) = n * pairing v m := by
  simp only [pairing, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ => by ring

/-- The pairing commutes with multiplication of the tropical point by an integer. -/
theorem pairing_smul_left (n : ℤ) (v m : E → ℤ) : pairing (n • v) m = n * pairing v m := by
  rw [pairing_comm, pairing_smul_right, pairing_comm]

/-- The pairing is linear in the tropical point. -/
theorem pairing_sum_smul {ι : Type*} [Fintype ι] (c : ι → ℤ) (v : ι → E → ℤ) (m : E → ℤ) :
    pairing (∑ i, c i • v i) m = ∑ i, c i * pairing (v i) m := by
  simp only [pairing, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- The pairing with the zero exponent. -/
theorem pairing_zero_right (v : E → ℤ) : pairing v (0 : E → ℤ) = 0 := by
  simp [pairing]

/-- The pairing of the negated exponent. -/
theorem pairing_neg_right (v m : E → ℤ) : pairing v (-m) = -pairing v m := by
  simp [pairing]

/-- The pairing of a difference of exponents. -/
theorem pairing_sub_right (v m m' : E → ℤ) :
    pairing v (m - m') = pairing v m - pairing v m' := by
  rw [sub_eq_add_neg, pairing_add_right, pairing_neg_right, sub_eq_add_neg]

/-- The pairing with a unit vector is the coordinate. -/
theorem pairing_single [DecidableEq E] (v : E → ℤ) (e : E) (c : ℤ) :
    pairing v (Pi.single e c) = v e * c := by
  simp [pairing, Pi.single_apply]

/-- The sum of a function at the ends against the values at their edges, written with one
term for each end. -/
theorem pairing_shear (a b : E → ℤ) :
    pairing a (shear Γ b) =
      ∑ d : E × Bool, a d.1 * (b (Γ.rot d).1 - b (Γ.rot (Γ.rot d)).1) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_bool]
  unfold shear
  ring

/-- **The pairing with the shear is antisymmetric.** -/
theorem pairing_shear_comm (a b : E → ℤ) :
    pairing a (shear Γ b) = -pairing b (shear Γ a) := by
  rw [pairing_shear, pairing_shear]
  have h : ∀ f g : E → ℤ, ∑ d : E × Bool, f d.1 * g (Γ.rot (Γ.rot d)).1 =
      ∑ d : E × Bool, f (Γ.rot d).1 * g d.1 := by
    intro f g
    rw [← Equiv.sum_comp Γ.rot]
    simp only [Γ.rot_rot_rot]
  simp only [mul_sub, Finset.sum_sub_distrib, h, neg_sub]
  simp only [mul_comm (b (Γ.rot _).1), mul_comm (b (_ : E × Bool).1)]

/-- A point pairs to zero with its own shear. -/
theorem pairing_shear_self (a : E → ℤ) : pairing a (shear Γ a) = 0 := by
  have h := pairing_shear_comm Γ a a
  omega

variable [DecidableEq E]

/-- **The pairing under a flip.** It changes by the product of the negative part of the
`X`-coordinate and the positive part of the shear, minus the product of the other two parts. -/
theorem pairing_flip (k : E) (h : ¬ Γ.IsLoop k) (a x : E → ℤ) :
    pairing (tropAFlip Γ k a) (tropXFlip Γ k x) = pairing a x +
      max 0 (-x k) * max 0 (shear Γ a k) - max 0 (x k) * max 0 (-shear Γ a k) := by
  obtain ⟨hp, hq, hr, hs⟩ := fst_ne_of_not_isLoop Γ k h
  obtain ⟨hA, hB⟩ := tropAFlip_self_eq Γ k h a
  unfold pairing
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k),
    ← Finset.add_sum_erase Finset.univ (fun e => a e * x e) (Finset.mem_univ k),
    tropXFlip_self Γ k h]
  rw [Finset.sum_congr rfl fun e he => by
    rw [tropAFlip_of_ne Γ k a e (Finset.ne_of_mem_erase he),
      tropXFlip_apply Γ k h x e (Finset.ne_of_mem_erase he)]]
  simp only [mul_sub, mul_add, mul_ite, mul_zero, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq, Finset.mem_erase, Finset.mem_univ, and_true, if_pos hp, if_pos hq,
    if_pos hr, if_pos hs]
  rcases le_total 0 (x k) with h0 | h0
  · rw [max_eq_right h0, max_eq_left (by omega : -x k ≤ 0), hA]
    ring
  · rw [max_eq_left h0, max_eq_right (by omega : 0 ≤ -x k), hB]
    ring

/-- The pairing does not decrease at a flip where the shear is not negative. -/
theorem pairing_le_flip_of_shear_nonneg (k : E) (h : ¬ Γ.IsLoop k) (a x : E → ℤ)
    (hs : 0 ≤ shear Γ a k) :
    pairing a x ≤ pairing (tropAFlip Γ k a) (tropXFlip Γ k x) := by
  rw [pairing_flip Γ k h, max_eq_left (by omega : -shear Γ a k ≤ 0), mul_zero, sub_zero]
  exact le_add_of_nonneg_right (mul_nonneg (le_max_left _ _) (le_max_left _ _))

/-- The pairing increases at a flip where the shear is positive and the coordinate negative. -/
theorem pairing_lt_flip (k : E) (h : ¬ Γ.IsLoop k) (a x : E → ℤ) (hs : 0 < shear Γ a k)
    (hx : x k < 0) : pairing a x < pairing (tropAFlip Γ k a) (tropXFlip Γ k x) := by
  rw [pairing_flip Γ k h, max_eq_left (by omega : -shear Γ a k ≤ 0), mul_zero, sub_zero]
  exact lt_add_of_pos_right _ (mul_pos (lt_max_of_lt_right (by omega)) (lt_max_of_lt_right hs))

/-- The pairing is unchanged at a flip where the coordinate and the shear have the same sign. -/
theorem pairing_flip_of_mul_nonneg (k : E) (h : ¬ Γ.IsLoop k) (a x : E → ℤ)
    (hs : 0 ≤ x k ∧ 0 ≤ shear Γ a k ∨ x k ≤ 0 ∧ shear Γ a k ≤ 0) :
    pairing (tropAFlip Γ k a) (tropXFlip Γ k x) = pairing a x := by
  rw [pairing_flip Γ k h]
  rcases hs with ⟨hx, hsa⟩ | ⟨hx, hsa⟩
  · rw [max_eq_left (by omega : -x k ≤ 0), max_eq_left (by omega : -shear Γ a k ≤ 0)]
    ring
  · rw [max_eq_left hx, max_eq_left hsa]
    ring

/-- **The pairing grows along positive words**, for every `X`-point at once. -/
theorem PosWord.pairing_le {a : E → ℤ} {w : List E} (hw : PosWord Γ a w) (x : E → ℤ) :
    pairing a x ≤ pairing (tropAChart Γ a w) (tropXChart Γ x w) := by
  induction w generalizing Γ a x with
  | nil => exact le_rfl
  | cons k w ih =>
    obtain ⟨h, hs, hw⟩ := hw
    exact (pairing_le_flip_of_shear_nonneg Γ k h a x hs.le).trans (ih (Γ.flip k) hw _)

end Pairing

section Holes

/-- The two sides of an edge, read from the end before it at a vertex. -/
theorem hole_rot_rot_eq (d : E × Bool) :
    Γ.hole (Γ.rot (Γ.rot d)) = Γ.hole (otherEnd d) := by
  have h : Γ.left (otherEnd d) = Γ.rot (Γ.rot d) := by
    rw [left_eq_iff, otherEnd_otherEnd_eq, Γ.rot_rot_rot]
  rw [← h, hole_left_eq]

/-- The loops around the holes, with the weights `t`, have the shear zero. -/
theorem shear_holeLoops (t : Γ.Hole → ℤ) :
    shear Γ (fun e => t (Γ.hole (e, false)) + t (Γ.hole (e, true))) = 0 := by
  have hsides : ∀ d : E × Bool, t (Γ.hole (d.1, false)) + t (Γ.hole (d.1, true)) =
      t (Γ.hole d) + t (Γ.hole (otherEnd d)) := by
    rintro ⟨e, b⟩
    cases b
    · rfl
    · exact add_comm _ _
  have hend : ∀ d : E × Bool,
      endShear Γ (fun e => t (Γ.hole (e, false)) + t (Γ.hole (e, true))) d =
        t (Γ.hole d) - t (Γ.hole (otherEnd d)) := by
    intro d
    unfold endShear
    simp only [hsides]
    rw [← hole_rot_rot_eq Γ (Γ.rot d), Γ.rot_rot_rot, ← hole_rot_rot_eq Γ (Γ.rot (Γ.rot d)),
      Γ.rot_rot_rot, hole_rot_rot_eq Γ d]
    ring
  funext e
  rw [shear_eq_endShear, hend, hend, Pi.zero_apply]
  simp only [otherEnd, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id_eq,
    Equiv.boolNot_apply, Bool.not_false, Bool.not_true]
  ring

variable [Fintype E] [DecidableEq E]

end Holes

end ConjectureProofs.FGDuality

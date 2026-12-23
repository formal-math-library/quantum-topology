import Canon.FockGoncharov.CanonicalX.Proofs.Duality.IXFlip.CurveValue
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Flips

/-!
# The petal move

An oriented edge `d` with `Γ.left d = d` is a petal: a loop around a hole that is attached by
the stem. The petal move changes the sign of the coordinate of the loop and adds it to that of
the stem. The sum around the hole of the petal changes its sign and the other sums stay. The
leaves that pass the petal keep their paths, those that end there wind in the other direction.

## Main definitions

* `ConjectureProofs.FGDuality.Reversal.stem`, `petalMove`, `slide`, `Unstable`.

## Main statements

* `holeSum_petalMove`.
* `iterate_slide`: leaves correspond up to the piece from which they wind around the petal.
-/

namespace ConjectureProofs.FGDuality.Reversal

open FockGoncharov FockGoncharov.TrivalentRibbonGraph FockGoncharov.XTropicalPoint Function

variable {E : Type*} (Γ : TrivalentRibbonGraph E)

/-- The third end at the vertex of the petal `d`. -/
def stem (d : E × Bool) : E × Bool :=
  Γ.rot (otherEnd d)

variable {Γ} {d : E × Bool} (hd : Γ.left d = d)
include hd

/-- The turns at the vertex of a petal. -/
theorem petal_turns :
    (stem Γ d).1 ≠ d.1 ∧ Γ.left (otherEnd d) = stem Γ d ∧ Γ.right d = stem Γ d ∧
      Γ.right (otherEnd d) = otherEnd d ∧ Γ.left (otherEnd (stem Γ d)) = otherEnd d ∧
      Γ.right (otherEnd (stem Γ d)) = d := by
  have h0 : Γ.rot d = otherEnd d := (left_eq_iff Γ d d).1 hd
  have hu : Γ.rot (stem Γ d) = d := by
    rw [stem, ← h0, Γ.rot_rot_rot]
  refine ⟨fun e => ?_, ?_, rfl, ?_, ?_, ?_⟩
  · obtain ⟨b, c⟩ := d
    rcases hs : stem Γ (b, c) with ⟨b', c'⟩
    rw [hs] at e hu
    simp only at e
    subst e
    cases c <;> cases c'
    · exact absurd hu (Γ.rot_ne _)
    · exact Γ.rot_ne (b', true) hs
    · exact Γ.rot_ne (b', false) hs
    · exact absurd hu (Γ.rot_ne _)
  · rw [left_eq_iff, otherEnd_otherEnd_eq, hu]
  · rw [right_apply, otherEnd_otherEnd_eq, h0]
  · rw [left_eq_iff, otherEnd_otherEnd_eq]; rfl
  · rw [right_apply, otherEnd_otherEnd_eq, hu]

omit hd in
/-- An oriented edge along an edge is one of its two directions. -/
theorem eq_or_eq_otherEnd {b c : E × Bool} (h : b.1 = c.1) : b = c ∨ b = otherEnd c := by
  obtain ⟨e, i⟩ := b
  obtain ⟨e', i'⟩ := c
  obtain rfl : e = e' := h
  cases i <;> cases i' <;> simp [otherEnd]

variable [DecidableEq E]

omit hd in
variable (Γ d) in
/-- The petal move of coordinates. -/
def petalMove (x : E → ℤ) : E → ℤ := fun e =>
  if e = d.1 then -x e else if e = (stem Γ d).1 then x e + x d.1 else x e

omit hd in
/-- The value of the petal move on the loop. -/
theorem petalMove_loop (x : E → ℤ) : petalMove Γ d x d.1 = -x d.1 := if_pos rfl

/-- The value of the petal move on the stem. -/
theorem petalMove_stem (x : E → ℤ) :
    petalMove Γ d x (stem Γ d).1 = x (stem Γ d).1 + x d.1 := by
  rw [petalMove, if_neg (petal_turns hd).1, if_pos rfl]

omit hd in
/-- The value of the petal move elsewhere. -/
theorem petalMove_of_ne (x : E → ℤ) {e : E} (h : e ≠ d.1) (h' : e ≠ (stem Γ d).1) :
    petalMove Γ d x e = x e := by
  rw [petalMove, if_neg h, if_neg h']

/-- The petal move is an involution. -/
theorem petalMove_petalMove (x : E → ℤ) : petalMove Γ d (petalMove Γ d x) = x := by
  funext e
  by_cases h : e = d.1
  · subst h
    rw [petalMove_loop, petalMove_loop, neg_neg]
  by_cases h' : e = (stem Γ d).1
  · subst h'
    rw [petalMove_stem hd, petalMove_stem hd, petalMove_loop]
    omega
  · rw [petalMove_of_ne _ h h', petalMove_of_ne _ h h']

omit [DecidableEq E] in
/-- The hole of the petal has only the petal on its boundary, and the other oriented edges at
the petal have one hole on their left. -/
theorem petal_holes :
    (∀ b, Γ.hole b = Γ.hole d ↔ b = d) ∧ Γ.hole (stem Γ d) = Γ.hole (otherEnd d) ∧
      Γ.hole (otherEnd (stem Γ d)) = Γ.hole (otherEnd d) := by
  obtain ⟨-, h1, -, -, h2, -⟩ := petal_turns hd
  refine ⟨fun b => ⟨fun h => ?_, fun h => h ▸ rfl⟩, ?_, ?_⟩
  · obtain ⟨n, hn⟩ := (Quotient.exact h : Γ.left.SameCycle b d).symm
    rw [← hn]
    exact Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hd n
  · rw [← h1, hole_left_eq]
  · rw [← hole_left_eq Γ (otherEnd (stem Γ d)), h2]

variable [Fintype E]

/-- The sums around the holes after the petal move. -/
theorem holeSum_petalMove (x : E → ℤ) (p : Γ.Hole) :
    (ofCoord (petalMove Γ d x) : XTropicalPoint Γ).holeSum p =
      if p = Γ.hole d then -(ofCoord x : XTropicalPoint Γ).holeSum p
      else (ofCoord x : XTropicalPoint Γ).holeSum p := by
  obtain ⟨hone, hu, hu'⟩ := petal_holes hd
  obtain ⟨hne, -⟩ := petal_turns hd
  show (∑ b : E × Bool, if Γ.hole b = p then petalMove Γ d x b.1 else 0) =
    if p = Γ.hole d then -(∑ b : E × Bool, if Γ.hole b = p then x b.1 else 0)
    else ∑ b : E × Bool, if Γ.hole b = p then x b.1 else 0
  split_ifs with hp
  · subst hp
    rw [Finset.sum_eq_single d, Finset.sum_eq_single d, if_pos rfl, if_pos rfl, petalMove_loop]
    all_goals first
      | exact fun b _ hb => if_neg fun e => hb ((hone b).1 e)
      | exact fun h => absurd (Finset.mem_univ _) h
  · rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    have e : ∀ b : E × Bool, ((if Γ.hole b = p then petalMove Γ d x b.1 else 0) -
        if Γ.hole b = p then x b.1 else 0) =
        (if b = otherEnd d then (if Γ.hole (otherEnd d) = p then -2 * x d.1 else 0) else 0) +
          ((if b = stem Γ d then (if Γ.hole (otherEnd d) = p then x d.1 else 0) else 0) +
           if b = otherEnd (stem Γ d) then (if Γ.hole (otherEnd d) = p then x d.1 else 0)
           else 0) := by
      intro b
      have ho : ∀ c : E × Bool, (otherEnd c).1 = c.1 := fun _ => rfl
      by_cases h1 : b.1 = d.1
      · have n1 : b ≠ stem Γ d := fun e => hne (e ▸ h1)
        have n2 : b ≠ otherEnd (stem Γ d) := fun e => hne (by rw [e, ho] at h1; exact h1)
        rcases eq_or_eq_otherEnd h1 with rfl | rfl
        · rw [if_neg (Ne.symm hp), if_neg (Ne.symm hp), if_neg (otherEnd_ne b).symm, if_neg n1,
            if_neg n2]
          rfl
        · rw [if_neg n1, if_neg n2, if_pos rfl, ho, petalMove_loop]
          split_ifs <;> omega
      have n0 : b ≠ otherEnd d := fun e => h1 (by rw [e, ho])
      by_cases h2 : b.1 = (stem Γ d).1
      · rcases eq_or_eq_otherEnd h2 with rfl | rfl
        · rw [petalMove_stem hd, if_neg n0, if_pos rfl, if_neg (otherEnd_ne _).symm, hu]
          split_ifs <;> omega
        · rw [ho, petalMove_stem hd, if_neg n0, if_pos rfl, if_neg (otherEnd_ne _), hu']
          split_ifs <;> omega
      · rw [petalMove_of_ne x h1 h2, if_neg n0, if_neg (show b ≠ stem Γ d from fun e =>
          h2 (by rw [e])),
          if_neg (show b ≠ otherEnd (stem Γ d) from fun e => h2 (by rw [e, ho]))]
        omega
    simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    split_ifs <;> omega

omit hd [Fintype E]

variable (Γ d) in
/-- The change of the positions on an oriented edge, `L` being the coordinate of the loop. -/
def slideAmount (L : ℤ) (b : E × Bool) : ℤ :=
  if b = otherEnd (stem Γ d) then L else if b.1 = d.1 then -L else 0

variable (Γ d) in
/-- The correspondence of pieces before and after the petal move. -/
def slide (L : ℤ) : (E × Bool) × ℤ ≃ (E × Bool) × ℤ where
  toFun v := (v.1, v.2 + slideAmount Γ d L v.1)
  invFun v := (v.1, v.2 - slideAmount Γ d L v.1)
  left_inv v := by simp
  right_inv v := by simp

variable (Γ d) in
/-- A piece from which the leaf winds around the petal. -/
def Unstable (L : ℤ) (v : (E × Bool) × ℤ) : Prop :=
  v.1 = otherEnd (stem Γ d) ∧ ¬ (v.2 < 0 ↔ v.2 + L < 0)

/-- The correspondence keeps oriented edges. -/
theorem fst_slide (L : ℤ) (v : (E × Bool) × ℤ) : (slide Γ d L v).1 = v.1 := rfl

/-- The position of the corresponding piece. -/
theorem snd_slide (L : ℤ) (v : (E × Bool) × ℤ) :
    (slide Γ d L v).2 = v.2 + slideAmount Γ d L v.1 := rfl

/-- Moving back. -/
theorem slide_neg_slide (L : ℤ) (v : (E × Bool) × ℤ) : slide Γ d (-L) (slide Γ d L v) = v := by
  refine Prod.ext rfl ?_
  simp only [snd_slide, fst_slide, slideAmount]
  by_cases h1 : v.1 = otherEnd (stem Γ d) <;> by_cases h2 : v.1.1 = d.1 <;> simp [h1, h2]

/-- The positions on the reversed stem move by the coordinate of the loop. -/
theorem slideAmount_stem (L : ℤ) : slideAmount Γ d L (otherEnd (stem Γ d)) = L := if_pos rfl

variable {l l' : XTropicalPoint Γ}

include hd in
/-- The correspondence commutes with running backwards. -/
theorem rev_slide (h : l'.coord = petalMove Γ d l.coord) (v : (E × Bool) × ℤ) :
    l'.rev (slide Γ d (l.coord d.1) v) = slide Γ d (l.coord d.1) (l.rev v) := by
  obtain ⟨hne, -⟩ := petal_turns hd
  have ho : ∀ c : E × Bool, (otherEnd c).1 = c.1 := fun _ => rfl
  refine Prod.ext rfl ?_
  simp only [XTropicalPoint.rev, snd_slide, fst_slide, h]
  by_cases h1 : v.1.1 = d.1
  · have n : v.1 ≠ otherEnd (stem Γ d) := fun e => hne (by rw [e, ho] at h1; exact h1)
    have n' : otherEnd v.1 ≠ otherEnd (stem Γ d) := fun e =>
      hne (by rw [otherEnd.injective e] at h1; exact h1)
    simp only [slideAmount, if_neg n, if_neg n', ho, if_pos h1]
    rw [h1, petalMove_loop]
    omega
  by_cases h2 : v.1.1 = (stem Γ d).1
  · rw [h2, petalMove_stem hd]
    rcases eq_or_eq_otherEnd h2 with e | e
    · rw [e, slideAmount_stem, slideAmount, if_neg (otherEnd_ne _).symm, if_neg hne]
      omega
    · rw [e, slideAmount_stem, otherEnd_otherEnd_eq, slideAmount, if_neg (otherEnd_ne _).symm,
        if_neg hne]
      omega
  · have n : v.1 ≠ otherEnd (stem Γ d) := fun e => h2 (by rw [e, ho])
    have n' : otherEnd v.1 ≠ otherEnd (stem Γ d) := fun e => h2 (by rw [otherEnd.injective e])
    simp only [slideAmount, if_neg n, if_neg n', ho, if_neg h1]
    rw [petalMove_of_ne _ h1 h2]
    omega

include hd in
/-- A piece of a stem that does not wind passes the loop once. -/
theorem next_next_stem {v : (E × Bool) × ℤ} (hv : v.1 = otherEnd (stem Γ d))
    (hs : v.2 < 0 ↔ v.2 + l.coord d.1 < 0) :
    l.next v = (if v.2 < 0 then otherEnd d else d, v.2 + l.coord d.1) ∧
      l.next (l.next v) =
        (stem Γ d, v.2 + l.coord d.1 + l.coord (stem Γ d).1) := by
  obtain ⟨-, h1, h2, -, h3, h4⟩ := petal_turns hd
  have ho : (otherEnd d).1 = d.1 := rfl
  have e : l.next v = (if v.2 < 0 then otherEnd d else d, v.2 + l.coord d.1) := by
    unfold XTropicalPoint.next
    split_ifs <;> simp only [hv, h3, h4, ho]
  refine ⟨e, ?_⟩
  rw [e]
  unfold XTropicalPoint.next
  by_cases hj : v.2 < 0
  · simp only [if_pos hj, if_pos (hs.1 hj), h1]
  · simp only [if_neg hj, if_neg (hs.not.1 hj), h2]

include hd in
/-- From a winding piece on the stem the leaf winds around the petal for ever: the next piece is
diagonal, the later ones are not, and all run along the loop. -/
theorem unstable_spec {v : (E × Bool) × ℤ} (hv : Unstable Γ d (l.coord d.1) v) :
    l.IsSwitch (l.next v) ∧ IXFlip.Quiet l (l.next v) ∧
      ∀ n, (l.next^[n + 1] v).1.1 = d.1 := by
  obtain ⟨hv, hs⟩ := hv
  obtain ⟨-, -, -, h0, h3, h4⟩ := petal_turns hd
  have ho : (otherEnd d).1 = d.1 := rfl
  have key : ∀ n : ℕ, l.next^[n + 1] v =
      (if v.2 < 0 then otherEnd d else d, v.2 + (n + 1) * l.coord d.1) := by
    intro n
    induction n with
    | zero =>
      rw [iterate_one]
      unfold XTropicalPoint.next
      split_ifs <;> simp [hv, h3, h4, ho]
    | succ n ih =>
      rw [iterate_succ_apply', ih]
      have hn : (0 : ℤ) ≤ n := Int.natCast_nonneg n
      unfold XTropicalPoint.next
      by_cases hj : v.2 < 0
      · have h : ¬ v.2 + ((n : ℤ) + 1) * l.coord d.1 < 0 := by
          have : ¬ v.2 + l.coord d.1 < 0 := by tauto
          nlinarith
        simp only [if_pos hj, if_neg h, h0, ho, Prod.mk.injEq, true_and]
        push_cast
        ring
      · have h : v.2 + ((n : ℤ) + 1) * l.coord d.1 < 0 := by
          have : v.2 + l.coord d.1 < 0 := by tauto
          nlinarith
        simp only [if_neg hj, if_pos h, hd, Prod.mk.injEq, true_and]
        push_cast
        ring
  have sign : ∀ n, (l.next^[n + 1] v).2 < 0 ↔ ¬ v.2 < 0 := by
    intro n
    rw [key]
    have hn : (0 : ℤ) ≤ n := Int.natCast_nonneg n
    simp only
    by_cases hj : v.2 < 0
    · have h1 : ¬ v.2 + l.coord d.1 < 0 := by tauto
      refine iff_of_false ?_ (not_not.2 hj)
      nlinarith
    · have h1 : v.2 + l.coord d.1 < 0 := by tauto
      refine iff_of_true ?_ hj
      nlinarith
  refine ⟨?_, fun n => ?_, fun n => ?_⟩
  · rw [IXFlip.isSwitch_next_iff]
    have := sign 0
    rw [zero_add, iterate_one] at this
    tauto
  · rw [← iterate_succ_apply, iterate_succ_apply', IXFlip.isSwitch_next_iff,
      ← iterate_succ_apply' l.next]
    have := sign n
    have := sign (n + 1)
    tauto
  · rw [key]
    split_ifs <;> rfl

/-- Winding pieces correspond to winding pieces. -/
theorem unstable_slide {v : (E × Bool) × ℤ} (L : ℤ) (hv : Unstable Γ d L v) :
    Unstable Γ d (-L) (slide Γ d L v) := by
  refine ⟨hv.1, ?_⟩
  rw [snd_slide, hv.1, slideAmount_stem]
  have := hv.2
  omega

include hd in
/-- One step off the loop commutes with the correspondence. -/
theorem next_slide (h : l'.coord = petalMove Γ d l.coord) {v : (E × Bool) × ℤ}
    (hv : v.1.1 ≠ d.1) (hu : ¬ Unstable Γ d (l.coord d.1) v) :
    l'.next (slide Γ d (l.coord d.1) v) = slide Γ d (l.coord d.1) (l.next v) ∧
      ((l.next v).1.1 = d.1 →
        v.1 = otherEnd (stem Γ d) ∧
        l'.next (l'.next (slide Γ d (l.coord d.1) v)) =
          slide Γ d (l.coord d.1) (l.next (l.next v)) ∧
        (l.next (l.next v)).1.1 ≠ d.1) := by
  obtain ⟨hne, t1, t2, t3, t4, t5⟩ := petal_turns hd
  have ho : ∀ c : E × Bool, (otherEnd c).1 = c.1 := fun _ => rfl
  have hL : l'.coord d.1 = -l.coord d.1 := by rw [h, petalMove_loop]
  have hS : l'.coord (stem Γ d).1 = l.coord (stem Γ d).1 + l.coord d.1 := by
    rw [h, petalMove_stem hd]
  by_cases hst : v.1 = otherEnd (stem Γ d)
  · have hs : v.2 < 0 ↔ v.2 + l.coord d.1 < 0 := by
      by_contra hs
      exact hu ⟨hst, hs⟩
    obtain ⟨e1, e2⟩ := next_next_stem (l := l) hd hst hs
    have hA : (slide Γ d (l.coord d.1) v).2 = v.2 + l.coord d.1 := by
      rw [snd_slide, hst, slideAmount_stem]
    obtain ⟨f1, f2⟩ := next_next_stem (l := l') hd (v := slide Γ d (l.coord d.1) v) hst
      (by rw [hA, hL]; omega)
    have hd0 : ∀ b : E × Bool, b.1 = d.1 → slideAmount Γ d (l.coord d.1) b = -l.coord d.1 :=
      fun b hb => by
        rw [slideAmount, if_neg (fun e => hne ?_), if_pos hb]
        rw [e, ho] at hb
        exact hb
    refine ⟨?_, fun _ => ⟨hst, ?_, by rw [e2]; exact hne⟩⟩
    · rw [f1, e1, hA]
      refine Prod.ext (if_congr (by omega) rfl rfl) ?_
      simp only [snd_slide, hL]
      rw [hd0 _ (by split_ifs <;> rfl)]
    · rw [f2, e2, hA]
      refine Prod.ext rfl ?_
      simp only [snd_slide, hL, hS]
      rw [slideAmount, if_neg (otherEnd_ne _).symm, if_neg hne]
      omega
  have hv0 : slide Γ d (l.coord d.1) v = v := by
    refine Prod.ext rfl ?_
    rw [snd_slide, slideAmount, if_neg hst, if_neg hv, add_zero]
  have hoe : v.1 ≠ otherEnd d := fun e => hv (by rw [e, ho])
  have off : ∀ b, (b = Γ.left v.1 ∨ b = Γ.right v.1) →
      b.1 ≠ d.1 ∧ (b.1 = (stem Γ d).1 → b = otherEnd (stem Γ d)) := by
    intro b hb
    refine ⟨fun e => ?_, fun e => (eq_or_eq_otherEnd e).resolve_left fun eb => ?_⟩
    · rcases eq_or_eq_otherEnd e with e | e <;> rcases hb with rfl | rfl
      · exact hv (congrArg Prod.fst (Γ.left.injective (e.trans hd.symm)))
      · exact hst (Γ.right.injective (e.trans t5.symm))
      · exact hst (Γ.left.injective (e.trans t4.symm))
      · exact hoe (Γ.right.injective (e.trans t3.symm))
    · rcases hb with rfl | rfl
      · exact hoe (Γ.left.injective (eb.trans t1.symm))
      · exact hv (congrArg Prod.fst (Γ.right.injective (eb.trans t2.symm)))
  have shift : ∀ b, (b = Γ.left v.1 ∨ b = Γ.right v.1) →
      l'.coord b.1 = l.coord b.1 + slideAmount Γ d (l.coord d.1) b := by
    intro b hb
    obtain ⟨h1, h2⟩ := off b hb
    by_cases h3 : b.1 = (stem Γ d).1
    · rw [h3, hS, h2 h3, slideAmount_stem]
    · rw [h, petalMove_of_ne _ h1 h3, slideAmount,
        if_neg (fun e => h3 (by rw [e, ho])), if_neg h1, add_zero]
  refine ⟨?_, fun e => ?_⟩
  · rw [hv0]
    unfold XTropicalPoint.next
    split_ifs <;>
    · refine Prod.ext rfl ?_
      simp only [snd_slide]
      first
        | (rw [shift _ (Or.inl rfl)]; ring)
        | (rw [shift _ (Or.inr rfl)]; ring)
  · exfalso
    unfold XTropicalPoint.next at e
    split_ifs at e
    · exact (off _ (Or.inl rfl)).1 e
    · exact (off _ (Or.inr rfl)).1 e

include hd in
/-- **Leaves correspond up to the winding piece.** -/
theorem iterate_slide (h : l'.coord = petalMove Γ d l.coord) (n : ℕ) :
    ∀ {v : (E × Bool) × ℤ}, v.1.1 ≠ d.1 →
      (∀ i < n, ¬ Unstable Γ d (l.coord d.1) (l.next^[i] v)) →
      l'.next^[n] (slide Γ d (l.coord d.1) v) = slide Γ d (l.coord d.1) (l.next^[n] v) := by
  induction n using Nat.twoStepInduction with
  | zero => exact fun _ _ => rfl
  | one => exact fun hv hu => (next_slide hd h hv (hu 0 Nat.one_pos)).1
  | more n ih ih1 =>
    intro v hv hu
    obtain ⟨e1, e2⟩ := next_slide hd h hv (hu 0 (by omega))
    by_cases hk : (l.next v).1.1 = d.1
    · obtain ⟨-, e3, hoff⟩ := e2 hk
      rw [iterate_succ_apply, iterate_succ_apply, e3, ih hoff fun i hi => ?_]
      · rfl
      · exact hu (i + 2) (by omega)
    · rw [iterate_succ_apply, e1, ih1 hk fun i hi => hu (i + 1) (by omega)]
      rfl

end ConjectureProofs.FGDuality.Reversal

import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Flips
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A chart in which a hole is surrounded by a petal

On a ribbon graph some sequence of flips shortens the face path of a given hole to a single loop,
provided that one of the edges of the hole has another hole on its other side.

## Main statements

* `ConjectureProofs.FGDuality.Reversal.faceLength_flip`: the length of a face path across a
  flip.
* `exists_monogon`: the chart with a petal.
-/

namespace ConjectureProofs.FGDuality.Reversal

open FockGoncharov FockGoncharov.TrivalentRibbonGraph

variable {E : Type*}

/-- An edge is a loop exactly when at one of its ends the next end at the vertex is the other
one. -/
theorem isLoop_iff_rot (Γ : TrivalentRibbonGraph E) (x : E × Bool) :
    Γ.IsLoop x.1 ↔ Γ.rot x = otherEnd x ∨ Γ.rot (otherEnd x) = x := by
  obtain ⟨e, b⟩ := x
  cases b
  · exact Iff.rfl
  · exact or_comm

/-- The hole on the right of an end is the hole on the left of the end before it. -/
theorem hole_otherEnd_eq (Γ : TrivalentRibbonGraph E) (x : E × Bool) :
    Γ.hole (otherEnd x) = Γ.hole (Γ.rot (Γ.rot x)) := by
  rw [← hole_left_eq Γ (otherEnd x)]
  congr 1
  rw [left_eq_iff, otherEnd_otherEnd_eq, Γ.rot_rot_rot]

/-- A hole that has no other hole on the other side of its edges is the only one at the vertices
that it meets. -/
theorem hole_rot_eq (Γ : TrivalentRibbonGraph E) {P : Γ.Hole}
    (hP : ∀ d, Γ.hole d = P → Γ.hole (otherEnd d) = P) {d : E × Bool} (hd : Γ.hole d = P) :
    Γ.hole (Γ.rot d) = P := by
  have h := hP _ ((hole_otherEnd_eq Γ d).symm.trans (hP d hd))
  rwa [hole_otherEnd_eq, Γ.rot_rot_rot] at h

variable [Fintype E] [DecidableEq E] (Γ : TrivalentRibbonGraph E)

/-- The number of oriented edges of the face path of a hole. -/
def faceLength (P : Γ.Hole) : ℤ :=
  ∑ d : E × Bool, if Γ.hole d = P then 1 else 0

/-- The indicator of a hole at an oriented edge. -/
def atHole (P : Γ.Hole) (d : E × Bool) : ℤ :=
  if Γ.hole d = P then 1 else 0

/-- **The length of a face path across a flip**: it loses the two sides of the flipped edge and
gains those of the new one. -/
theorem faceLength_flip {x : E × Bool} (h : ¬ Γ.IsLoop x.1) (P : Γ.Hole) :
    faceLength (Γ.flip x.1) (flipHole Γ x.1 P) + atHole Γ P x + atHole Γ P (otherEnd x) =
      faceLength Γ P + atHole Γ P (Γ.rot x) + atHole Γ P (Γ.rot (otherEnd x)) := by
  suffices H : ∀ k, ¬ Γ.IsLoop k →
      faceLength (Γ.flip k) (flipHole Γ k P) + atHole Γ P (k, false) + atHole Γ P (k, true) =
        faceLength Γ P + atHole Γ P (Γ.rot (k, false)) + atHole Γ P (Γ.rot (k, true)) by
    obtain ⟨k, b⟩ := x
    have := H k h
    cases b
    · exact this
    · have e : otherEnd (k, true) = (k, false) := rfl
      rw [e]
      linarith
  intro k h
  set p := Γ.rot (k, false) with hp
  set r := Γ.rot (k, true) with hr
  set q := Γ.rot p with hq
  set s := Γ.rot r with hs
  obtain ⟨kp, kq, kr, ks⟩ := fst_ne_of_not_isLoop Γ k h
  obtain ⟨⟨npq, npr, nps, nqr, nqs, nrs⟩, -, -⟩ := ends_ne Γ k h
  rw [← hp] at npq npr nps kp kq
  rw [← hq] at npq nqr nqs kq
  rw [← hr] at npr nqr nrs kr ks
  rw [← hs] at nps nqs nrs ks
  set c : E × Bool → ℤ := fun d => 1 + ((if d = otherEnd q then 1 else 0) +
    (if d = otherEnd s then 1 else 0)) - ((if d = otherEnd p then 1 else 0) +
    (if d = otherEnd r then 1 else 0)) with hc
  have hoff : ∀ d : E × Bool, d.1 = k → c d = 1 := by
    intro d hd
    have n : ∀ y : E × Bool, y.1 ≠ k → d ≠ otherEnd y := fun y hy e => hy (e ▸ hd :)
    simp only [hc, if_neg (n _ kq), if_neg (n _ ks), if_neg (n _ kp), if_neg (n _ kr)]
    norm_num
  have key := sum_hole_flip Γ k h c (fun _ => 1) (fun d hd => ?_) P
  · have e : ∀ d : E × Bool, (if Γ.hole d = P then c d else 0) = atHole Γ P d +
        ((if d = otherEnd q then atHole Γ P p else 0) +
          (if d = otherEnd s then atHole Γ P r else 0))
        - ((if d = otherEnd p then atHole Γ P (k, false) else 0) +
          (if d = otherEnd r then atHole Γ P (k, true) else 0)) := by
      intro d
      have lft : ∀ y z, d = otherEnd z → Γ.rot y = z → Γ.hole d = Γ.hole y := by
        intro y z hdz hyz
        rw [← hole_left_eq Γ d, (left_eq_iff Γ d y).2 (by rw [hdz, otherEnd_otherEnd_eq, hyz])]
      have f1 : d = otherEnd q → Γ.hole d = Γ.hole p := fun e => lft p q e hq.symm
      have f2 : d = otherEnd s → Γ.hole d = Γ.hole r := fun e => lft r s e hs.symm
      have f3 : d = otherEnd p → Γ.hole d = Γ.hole (k, false) := fun e => lft _ p e hp.symm
      have f4 : d = otherEnd r → Γ.hole d = Γ.hole (k, true) := fun e => lft _ r e hr.symm
      have pull : ∀ (D : Prop) [Decidable D] (y : E × Bool), (D → Γ.hole d = Γ.hole y) →
          (if D then atHole Γ P y else 0) = atHole Γ P d * (if D then 1 else 0) := by
        intro D _ y hy
        split_ifs with hD
        · rw [mul_one, atHole, atHole, hy hD]
        · rw [mul_zero]
      have lhs : (if Γ.hole d = P then c d else 0) = atHole Γ P d * c d := by
        rw [atHole]
        split_ifs
        · rw [one_mul]
        · rw [zero_mul]
      rw [lhs, pull _ p f1, pull _ r f2, pull _ _ f3, pull _ _ f4]
      simp only [hc]
      ring
    simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, if_true] at key
    show faceLength (Γ.flip k) (flipHole Γ k P) + _ + _ = faceLength Γ P + _ + _
    unfold faceLength
    unfold atHole at key ⊢
    linarith
  · have hne : ∀ y z : E × Bool, y ≠ z → otherEnd d = y → d ≠ otherEnd z := fun y z hyz e e' =>
      hyz (by rw [← e, e', otherEnd_otherEnd_eq])
    have heq : ∀ y : E × Bool, otherEnd d = y → d = otherEnd y := fun y e => by
      rw [← e, otherEnd_otherEnd_eq]
    rcases flip_left_cases Γ k h hp.symm hq.symm hr.symm hs.symm d with
      ⟨e, l1, l2⟩ | ⟨e, l1, l2⟩ | ⟨e, l1, l2⟩ | ⟨e, l1, l2⟩ | ⟨n1, n2, n3, n4⟩
    · rw [l1, l2, if_pos rfl, if_neg ks, hoff (k, false) rfl]
      simp only [hc, if_neg (hne _ _ npq e), if_neg (hne _ _ nps e), if_pos (heq _ e),
        if_neg (hne _ _ npr e)]
      norm_num
    · rw [l1, l2, if_pos rfl, if_neg kp]
      simp only [hc, if_pos (heq _ e), if_neg (hne _ _ nqs e), if_neg (hne _ _ npq.symm e),
        if_neg (hne _ _ nqr e)]
      norm_num
    · rw [l1, l2, if_pos rfl, if_neg kq, hoff (k, true) rfl]
      simp only [hc, if_neg (hne _ _ nqr.symm e), if_neg (hne _ _ nrs e),
        if_neg (hne _ _ npr.symm e), if_pos (heq _ e)]
      norm_num
    · rw [l1, l2, if_pos rfl, if_neg kr]
      simp only [hc, if_neg (hne _ _ nqs.symm e), if_pos (heq _ e),
        if_neg (hne _ _ nps.symm e), if_neg (hne _ _ nrs.symm e)]
      norm_num
    · obtain ⟨l1, l2, -, -⟩ := flip_left_of_ne Γ k d hd n1 n2 n3 n4
      have n : ∀ y, otherEnd d ≠ y → d ≠ otherEnd y := fun y hy e' =>
        hy (by rw [e', otherEnd_otherEnd_eq])
      rw [l1, if_neg l2, if_neg l2]
      simp only [hc, if_neg (n _ n1), if_neg (n _ n2), if_neg (n _ n3), if_neg (n _ n4)]
      norm_num

/-- A hole with a fixed oriented edge has a face path of length one. -/
theorem faceLength_eq_one {x : E × Bool} (hx : Γ.left x = x) :
    faceLength Γ (Γ.hole x) = 1 := by
  unfold faceLength
  rw [Finset.sum_eq_single x (fun b _ hb => if_neg fun e => hb ?_)
    (fun h => absurd (Finset.mem_univ x) h), if_pos rfl]
  obtain ⟨n, hn⟩ := (Quotient.exact e : Γ.left.SameCycle b x).symm
  rw [← hn]
  exact Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hx n

/-- A hole of length one has a fixed oriented edge. -/
theorem exists_fixed_of_faceLength_le_one {P : Γ.Hole} (h : faceLength Γ P ≤ 1) :
    ∃ x, Γ.left x = x ∧ Γ.hole x = P := by
  obtain ⟨x, rfl⟩ := hole_surjective Γ P
  refine ⟨x, ?_, rfl⟩
  by_contra hne
  have h2 : atHole Γ (Γ.hole x) x + atHole Γ (Γ.hole x) (Γ.left x) ≤ faceLength Γ (Γ.hole x) := by
    rw [← Finset.sum_pair (Ne.symm hne)]
    exact Finset.sum_le_univ_sum_of_nonneg fun d => by unfold atHole; split_ifs <;> omega
  simp only [atHole, hole_left_eq, if_true] at h2
  omega

/-- A flip that shortens the face path, at a vertex with two corners at the hole. -/
theorem exists_shorter_of_two {P : Γ.Hole} (h2 : 1 < faceLength Γ P) {x : E × Bool}
    (hx : Γ.hole x = P) (hz : Γ.hole (Γ.rot (Γ.rot x)) = P) (hy : Γ.hole (Γ.rot x) ≠ P) :
    ∃ k, faceLength (Γ.flip k) (flipHole Γ k P) < faceLength Γ P := by
  have hox : Γ.hole (otherEnd x) = P := (hole_otherEnd_eq Γ x).trans hz
  refine ⟨x.1, ?_⟩
  have hl : ¬ Γ.IsLoop x.1 := by
    rw [isLoop_iff_rot]
    rintro (e | e)
    · have := faceLength_eq_one Γ ((left_eq_iff Γ x x).2 e)
      rw [hx] at this
      omega
    · have := faceLength_eq_one Γ ((left_eq_iff Γ (otherEnd x) (otherEnd x)).2
        (e.trans (otherEnd_otherEnd_eq x).symm))
      rw [hox] at this
      omega
  have := faceLength_flip Γ hl P
  simp only [atHole, hx, hox, if_pos, if_neg hy] at this
  split_ifs at this <;> omega

omit [Fintype E] in
/-- A flip does not change whether a hole has another hole on the other side of an edge. -/
theorem exists_otherSide_flip (k : E) {P : Γ.Hole}
    (hP : ∃ d, Γ.hole d = P ∧ Γ.hole (otherEnd d) ≠ P) :
    ∃ d, (Γ.flip k).hole d = flipHole Γ k P ∧
      (Γ.flip k).hole (otherEnd d) ≠ flipHole Γ k P := by
  obtain ⟨d, rfl, hd⟩ := hP
  by_cases hl : Γ.IsLoop k
  · refine ⟨d, (flipHole_hole_of_isLoop Γ k hl d).symm, ?_⟩
    rwa [← flipHole_hole_of_isLoop Γ k hl, (flipHole Γ k).apply_eq_iff_eq.ne]
  have key : ∀ x : E × Bool, x.1 ≠ k → Γ.hole x = Γ.hole d → Γ.hole (otherEnd x) ≠ Γ.hole d →
      ∃ d', (Γ.flip k).hole d' = flipHole Γ k (Γ.hole d) ∧
        (Γ.flip k).hole (otherEnd d') ≠ flipHole Γ k (Γ.hole d) := fun x hx h h' =>
    ⟨x, by rw [← flipHole_hole Γ k x hx, h], by
      rwa [← flipHole_hole Γ k (otherEnd x) hx, (flipHole Γ k).apply_eq_iff_eq.ne]⟩
  by_cases hdk : d.1 = k
  · have hp : (Γ.rot d).1 ≠ k ∧ (Γ.rot (Γ.rot d)).1 ≠ k := by
      obtain ⟨h1, h2, h3, h4⟩ := fst_ne_of_not_isLoop Γ k hl
      obtain ⟨e, b⟩ := d
      obtain rfl : e = k := hdk
      cases b <;> exact ⟨‹_›, ‹_›⟩
    rw [hole_otherEnd_eq] at hd
    by_cases hr : Γ.hole (Γ.rot d) = Γ.hole d
    · refine key (otherEnd (Γ.rot (Γ.rot d))) hp.2 ?_ ?_
      · rw [hole_otherEnd_eq, Γ.rot_rot_rot, hr]
      · rwa [otherEnd_otherEnd_eq]
    · refine key (otherEnd (Γ.rot d)) hp.1 ?_ ?_
      · rw [hole_otherEnd_eq, Γ.rot_rot_rot]
      · rwa [otherEnd_otherEnd_eq]
  · exact key d hdk rfl hd

/-- A face path that is not a single loop can be shortened by a flip. -/
theorem exists_shorter {P : Γ.Hole} (hP : ∃ d, Γ.hole d = P ∧ Γ.hole (otherEnd d) ≠ P)
    (h2 : 1 < faceLength Γ P) :
    ∃ k, faceLength (Γ.flip k) (flipHole Γ k P) < faceLength Γ P := by
  obtain ⟨x, hx, hy⟩ : ∃ x, Γ.hole x = P ∧ Γ.hole (Γ.rot x) ≠ P := by
    obtain ⟨d, hd, hd'⟩ := hP
    by_cases h : Γ.hole (Γ.rot d) = P
    · exact ⟨_, h, by rwa [← hole_otherEnd_eq]⟩
    · exact ⟨d, hd, h⟩
  by_cases hz : Γ.hole (Γ.rot (Γ.rot x)) = P
  · exact exists_shorter_of_two Γ h2 hx hz hy
  have hox : Γ.hole (otherEnd x) ≠ P := by rw [hole_otherEnd_eq]; exact hz
  by_cases hr : Γ.hole (Γ.rot (otherEnd x)) = P
  · refine exists_shorter_of_two Γ h2 (x := Γ.rot (Γ.rot (otherEnd x))) ?_ ?_ ?_
    · rwa [← hole_otherEnd_eq, otherEnd_otherEnd_eq]
    · rwa [Γ.rot_rot_rot]
    · rwa [Γ.rot_rot_rot]
  refine ⟨x.1, ?_⟩
  have hl : ¬ Γ.IsLoop x.1 := by
    rw [isLoop_iff_rot]
    rintro (e | e)
    · have := faceLength_eq_one Γ ((left_eq_iff Γ x x).2 e)
      rw [hx] at this
      omega
    · exact hr (by rw [e]; exact hx)
  have := faceLength_flip Γ hl P
  simp only [atHole, hx, if_pos, if_neg hy, if_neg hox, if_neg hr] at this
  omega

/-- **A chart with a petal.** Some sequence of flips makes the face path of a hole a single loop,
provided that there is another hole on the other side of one of its edges. -/
theorem exists_monogon {P : Γ.Hole} (hP : ∃ d, Γ.hole d = P ∧ Γ.hole (otherEnd d) ≠ P) :
    ∃ (w : List E) (d : E × Bool),
      (flips Γ w).left d = d ∧ (flips Γ w).hole d = flipsHole Γ w P := by
  induction hn : (faceLength Γ P).toNat using Nat.strong_induction_on generalizing Γ with
  | _ n ih =>
    rcases le_or_gt (faceLength Γ P) 1 with h | h
    · obtain ⟨x, hx, hx'⟩ := exists_fixed_of_faceLength_le_one Γ h
      exact ⟨[], x, hx, hx'⟩
    obtain ⟨k, hk⟩ := exists_shorter Γ hP h
    obtain ⟨w, d, hd, hd'⟩ := ih _ (by omega) (Γ.flip k) (exists_otherSide_flip Γ k hP) rfl
    exact ⟨k :: w, d, hd, hd'⟩

end ConjectureProofs.FGDuality.Reversal

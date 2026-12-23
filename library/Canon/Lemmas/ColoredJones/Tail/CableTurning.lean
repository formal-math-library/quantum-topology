/-
The turning of a blackboard cable.
-/
import Canon.Diagram.Cable
import Canon.Lemmas.ColoredJones.Tail.Straightening

/-!
# Turnings of cables

A turning `τ` of a code gives one of each of its blackboard cables, for any numbers of copies
(`Diagram.PD.cableTurn`): it is zero on the arcs inside the grids and on an arc that leaves a
grid the sum of `τ` along the strand up to the next kept crossing.  The faces of the cable are
squares inside the grids, strips between parallel strands, and the faces through the corners of
the grids, which follow those of the straightened code.

## Main results

* `Diagram.PD.isTurning_cableTurn`: this is a turning of the cable.
* `Diagram.PD.isStateTurning_cableTurn`: so every circle of every state of the cable turns
  once.
-/

open Equiv Finset CombinatorialMapB

namespace CombinatorialMapB

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The sum over a cycle of four points. -/
theorem cycleSum_four {f : Perm X} {x : X} (h4 : f (f (f (f x))) = x) (h2 : f (f x) ≠ x)
    (w : X → ℤ) :
    cycleSum f w x = w x + w (f x) + w (f (f x)) + w (f (f (f x))) := by
  let ι : ZMod 4 → X := fun k => (f ^ k.val) x
  have e2 : ∀ y, (f ^ 2) y = f (f y) := fun y => by simp [pow_succ]
  have e3 : ∀ y, (f ^ 3) y = f (f (f y)) := fun y => by simp [pow_succ]
  have e4 : (f ^ 4) x = x := by simpa [pow_succ] using h4
  have h1 : f x ≠ x := fun h => h2 (by rw [h, h])
  have hι : Function.Injective ι := by
    have key : ∀ k : ℕ, 0 < k → k < 4 → (f ^ k) x ≠ x := by
      intro k hk hk4
      interval_cases k
      · simpa using h1
      · rw [e2]
        exact h2
      · rw [e3]
        intro h
        rw [h] at h4
        exact h1 h4
    intro i j hij
    apply ZMod.val_injective
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · refine key (j.val - i.val) (by omega) (by have := j.val_lt; omega) ((f ^ i.val).injective ?_)
      rw [← Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' h.le]
      exact hij.symm
    · refine key (i.val - j.val) (by omega) (by have := i.val_lt; omega) ((f ^ j.val).injective ?_)
      rw [← Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' h.le]
      exact hij
  have hstep : ∀ k : ZMod 4, f (ι k) = ι (Equiv.addRight 1 k) := by
    have hval : ∀ k : ZMod 4, (k + 1).val = (k.val + 1) % 4 := by decide
    intro k
    change f ((f ^ k.val) x) = (f ^ (k + 1).val) x
    rw [hval, ← Perm.mul_apply, ← pow_succ']
    rcases Nat.lt_or_ge (k.val + 1) 4 with h | h
    · rw [Nat.mod_eq_of_lt h]
    · rw [show k.val + 1 = 4 by have := k.val_lt; omega, e4]
      rfl
  have hall : ∀ k : ZMod 4, (Equiv.addRight (1 : ZMod 4)).SameCycle 0 k := by decide
  have h := cycleSum_of_semiconj hι hstep w 0
  rw [show ι 0 = x from rfl] at h
  rw [h, cycleSum, filter_true_of_mem fun k _ => hall k]
  rw [show (univ : Finset (ZMod 4)) = {0, 1, 2, 3} by decide, sum_insert (by decide),
    sum_insert (by decide), sum_pair (by decide)]
  change w x + (w ((f ^ 1) x) + (w ((f ^ 2) x) + w ((f ^ 3) x))) = _
  rw [pow_one, e2, e3]
  ring

end CombinatorialMapB

namespace Diagram

namespace PD

variable (D : PD) (m : D.Component → ℕ)

/-- The dart of the cable read on the triples. -/
def cableDartTriple (x : (D.cable m).Dart) : (D.Crossing × ℕ × ℕ) × ZMod 4 :=
  (D.cableTriple m x.1, x.2)

/-- The next dart of a face of the cable, on the triples. -/
def cableFaceStep (y : (D.Crossing × ℕ × ℕ) × ZMod 4) : (D.Crossing × ℕ × ℕ) × ZMod 4 :=
  ((D.cableEdge m y).1, (D.cableEdge m y).2 + 1)

/-- Reading on the triples is injective. -/
theorem cableDartTriple_injective : Function.Injective (D.cableDartTriple m) := fun _ _ h =>
  Prod.ext (D.cableTriple_injective m (congrArg Prod.fst h))
    (congrArg (fun z : (D.Crossing × ℕ × ℕ) × ZMod 4 => z.2) h)

/-- An arc of the cable, on the triples. -/
theorem cableDartTriple_edge (x : (D.cable m).Dart) :
    D.cableDartTriple m ((D.cable m).edge x) = D.cableEdge m (D.cableDartTriple m x) := by
  refine Prod.ext ?_ rfl
  exact D.cableTriple_cableLabel m x.1 _
    (D.cableEdge_valid m (D.cableTriple m x.1, x.2) (D.cableTriple_valid m x.1))

/-- A step along a face of the cable, on the triples. -/
theorem cableDartTriple_face (x : (D.cable m).Dart) :
    D.cableDartTriple m (((D.cable m).rotPerm * (D.cable m).edgePerm) x) =
      D.cableFaceStep m (D.cableDartTriple m x) := by
  rw [cableFaceStep, ← cableDartTriple_edge]
  rfl

/-- After an arrival at a place of a side that is not the last, a face turns into the grid and
comes out at the next place. -/
theorem cableFaceStep_side (d : D.Dart) (p : ℕ) (hd : D.InCable m d.1)
    (hp : p + 1 < D.strandMult m d) :
    D.cableDepth m ((D.cableEntry m d p).1, (D.cableEntry m d p).2 + 1) ≠ 0 ∧
      D.cableFaceStep m ((D.cableEntry m d p).1, (D.cableEntry m d p).2 + 1) =
        D.cableEntry m d (p + 1) := by
  obtain ⟨c, i⟩ := d
  obtain ⟨h0, h1⟩ := hd
  dsimp only at h0 h1
  have e2 := D.strandMult_two m c
  have e3 := D.strandMult_three m c
  have hi : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  rcases hi i with rfl | rfl | rfl | rfl
  · simp +decide only [cableDepth, cableFaceStep, cableEdge, cableEntry, if_false, if_true]
    rw [if_pos hp]
    exact ⟨by omega, rfl⟩
  · simp +decide only [cableDepth, cableFaceStep, cableEdge, cableEntry, if_false, if_true]
    rw [if_pos hp]
    exact ⟨by omega, rfl⟩
  · simp +decide only [cableDepth, cableFaceStep, cableEdge, cableEntry, if_false, if_true]
    rw [if_pos (by omega)]
    refine ⟨by omega, Prod.ext (Prod.ext rfl (Prod.ext rfl ?_)) rfl⟩
    dsimp only
    omega
  · simp +decide only [cableDepth, cableFaceStep, cableEdge, cableEntry, if_false, if_true]
    rw [if_pos (by omega)]
    refine ⟨by omega, Prod.ext (Prod.ext rfl (Prod.ext ?_ rfl)) rfl⟩
    dsimp only
    omega

/-- A step along a face out of a side of a grid. -/
theorem cableFaceStep_cableEntry (d : D.Dart) (p : ℕ) (hd : D.InCable m d.1)
    (hp : p < D.strandMult m d) :
    D.cableFaceStep m (D.cableEntry m d p) =
      ((D.cableEntry m (D.nextInCable m d) (D.strandMult m d - 1 - p)).1,
        (D.cableEntry m (D.nextInCable m d) (D.strandMult m d - 1 - p)).2 + 1) := by
  rw [cableFaceStep, D.cableEdge_cableEntry m d p hd hp, cableExit]

/-- The accumulated turning is odd on the arcs of the cable. -/
theorem cableTurn_edge {τ : D.Dart → ℤ} (hτ : ∀ d, τ (D.edge d) = -τ d) (x : (D.cable m).Dart) :
    D.cableTurn m τ ((D.cable m).edge x) = -D.cableTurn m τ x := by
  have hv := D.cableTriple_valid m x.1
  by_cases hs : (D.cableCoord m x).2.2 = 0
  · rw [cableTurn, cableTurn, if_pos hs, D.cableCoord_edge_of_eq_zero m x hs, if_pos rfl]
    exact D.pathTurn_nextInCable m hτ _ hv.inCable
  · have hlt : (D.cableCoord m x).2.2 < D.strandMult m (D.rot (D.cableCoord m x).1) :=
      (D.cableCoordRaw_lt m (D.cableTriple m x.1, x.2) hv).2
    rw [cableTurn, cableTurn, if_neg hs, D.cableCoord_edge_of_ne_zero m x hs,
      if_neg (by dsimp only; rw [D.strandMult_smooth]; omega), neg_zero]

variable {D} {m}

/-- The turning of the face of the cable through a dart. -/
theorem cable_face_turning {τ : D.Dart → ℤ}
    (h : IsTurning D.rotPerm D.edgePerm (fun _ => -1) τ) (x : (D.cable m).Dart) :
    cycleSum ((D.cable m).rotPerm * (D.cable m).edgePerm)
        (stepTurn (D.cable m).edgePerm (fun _ => -1) (D.cableTurn m τ)) x = 4 ∨
      cycleSum ((D.cable m).rotPerm * (D.cable m).edgePerm)
        (stepTurn (D.cable m).edgePerm (fun _ => -1) (D.cableTurn m τ)) x = -4 := by
  set f := (D.cable m).rotPerm * (D.cable m).edgePerm
  set T := cycleSum f (stepTurn (D.cable m).edgePerm (fun _ => -1) (D.cableTurn m τ))
  have hlift : ∀ {y}, D.CableValid m y.1 → ∃ x, D.cableDartTriple m x = y := fun {y} hy =>
    let ⟨z, hz⟩ := D.exists_cableTriple_eq m hy
    ⟨(z, y.2), Prod.ext hz rfl⟩
  have hnext : ∀ {x y}, D.cableDartTriple m x = y →
      D.cableDartTriple m (f x) = D.cableFaceStep m y := fun {x y} hx => by
    rw [← hx]
    exact D.cableDartTriple_face m x
  have hw : ∀ {x y}, D.cableDartTriple m x = y →
      stepTurn (D.cable m).edgePerm (fun _ => -1) (D.cableTurn m τ) x =
        (if D.cableDepth m y = 0 then D.pathTurn m τ (y.1.1, y.2) else 0) + -1 :=
    fun {x y} hx => by
      subst hx
      rfl
  have hentry : ∀ d p, D.InCable m d.1 → p < D.strandMult m d →
      (if D.cableDepth m (D.cableEntry m d p) = 0 then
        D.pathTurn m τ ((D.cableEntry m d p).1.1, (D.cableEntry m d p).2) else 0) =
        D.pathTurn m τ d := fun d p hd hp => by
    have h0 : D.cableDepth m (D.cableEntry m d p) = 0 :=
      congrArg (fun z : D.Dart × ℕ × ℕ => z.2.2) (D.cableCoordRaw_cableEntry m d p hd hp)
    rw [if_pos h0, cableEntry_fst, cableEntry_snd]
  -- The strips and the faces at the corners.
  have hside : ∀ (d : D.Dart) (p : ℕ) (x : (D.cable m).Dart), D.InCable m d.1 →
      p < D.strandMult m d → D.cableDartTriple m x = D.cableEntry m d p →
      T x = 4 ∨ T x = -4 := by
    intro d p x hd hp hx
    rcases Nat.eq_zero_or_pos p with rfl | hp0
    · choose ι hι using fun z : D.KeptDart m =>
        hlift (y := D.cableEntry m z.1 0)
          (D.cableEntry_valid m z.1 0 z.2 (InCable.strandMult_pos z.2 z.1.2))
      have hinj : Function.Injective ι := fun z z' hzz => by
        have h1 := (hι z).symm.trans ((congrArg _ hzz).trans (hι z'))
        have h2 := congrArg (fun y : (D.Crossing × ℕ × ℕ) × ZMod 4 => (y.1.1, y.2)) h1
        simp only [cableEntry_fst, cableEntry_snd] at h2
        exact Subtype.ext h2
      have hf : ∀ z, f (ι z) = ι (D.keptFacePerm m z) := fun z => by
        have hn := D.inCable_nextInCable m z.1 z.2
        refine D.cableDartTriple_injective m ?_
        rw [hnext (hι z), hι, D.cableFaceStep_cableEntry m z.1 0 z.2
          (InCable.strandMult_pos z.2 z.1.2)]
        change _ = D.cableEntry m (D.rot (D.nextInCable m z.1)) 0
        rw [D.cableEntry_rot_zero _ hn, D.strandMult_nextInCable, Nat.sub_zero]
      obtain rfl : x = ι ⟨d, hd⟩ := D.cableDartTriple_injective m (hx.trans (hι ⟨d, hd⟩).symm)
      have hsum : ∀ z, stepTurn (D.cable m).edgePerm (fun _ => -1) (D.cableTurn m τ) (ι z) =
          D.pathTurn m τ z.1 - 1 := fun z => by
        rw [hw (hι z), hentry _ _ z.2 (InCable.strandMult_pos z.2 z.1.2)]
        ring
      simp only [T, cycleSum_of_semiconj hinj hf, hsum]
      exact D.cycleSum_keptFacePerm m h ⟨d, hd⟩
    · set e := D.nextInCable m d
      have he : D.InCable m e.1 := D.inCable_nextInCable m d hd
      have hme : D.strandMult m e = D.strandMult m d := D.strandMult_nextInCable m d
      have hq : D.strandMult m d - 1 - p + 1 < D.strandMult m e := by omega
      obtain ⟨hv1, hs1⟩ := D.cableFaceStep_side m e _ he hq
      have hx1 : D.cableDartTriple m (f x) = _ :=
        (hnext hx).trans (D.cableFaceStep_cableEntry m d p hd hp)
      have hx2 : D.cableDartTriple m (f (f x)) = _ := (hnext hx1).trans hs1
      have hx3 : D.cableDartTriple m (f (f (f x))) = _ :=
        (hnext hx2).trans (D.cableFaceStep_cableEntry m e _ he hq)
      have hback : D.nextInCable m e = d := D.nextInCable_nextInCable m d hd
      rw [hback, show D.strandMult m e - 1 - (D.strandMult m d - 1 - p + 1) = p - 1 by omega] at hx3
      obtain ⟨hv3, hs3⟩ := D.cableFaceStep_side m d (p - 1) hd (by omega)
      have hx4 : D.cableDartTriple m (f (f (f (f x)))) = _ := (hnext hx3).trans hs3
      rw [show p - 1 + 1 = p by omega] at hx4
      have h4 : f (f (f (f x))) = x := D.cableDartTriple_injective m (hx4.trans hx.symm)
      have h2 : f (f x) ≠ x := fun hh => by
        have h1 := hx2.symm.trans ((congrArg _ hh).trans hx)
        have h1' := congrArg (fun y : (D.Crossing × ℕ × ℕ) × ZMod 4 => (y.1.1, y.2)) h1
        simp only [cableEntry_fst, cableEntry_snd] at h1'
        exact D.nextInCable_ne m d hd h1'
      right
      simp only [T]
      rw [cycleSum_four h4 h2, hw hx, hw hx1, hw hx2, hw hx3, if_neg hv1, if_neg hv3,
        hentry _ _ hd hp, hentry _ _ he hq,
        D.pathTurn_nextInCable m h.odd d hd]
      ring
  -- The four kinds of darts.
  have hstep : ∀ x, T x = T (f x) := fun x =>
    cycleSum_eq_of_sameCycle _ (Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _))
  have hv : ∀ {x} {c : D.Crossing} {a b : ℕ} {i : ZMod 4},
      D.cableDartTriple m x = ((c, a, b), i) →
        D.InCable m c ∧ a < D.strandMult m (c, 1) ∧ b < D.strandMult m (c, 0) :=
    fun {x c a b i} hx => by
      have := D.cableTriple_valid m x.1
      rw [show D.cableTriple m x.1 = (c, a, b) from congrArg Prod.fst hx] at this
      exact ⟨this.inCable, this⟩
  have h0 : ∀ x c a b, D.cableDartTriple m x = ((c, a, b), 0) → T x = 4 ∨ T x = -4 := by
    intro x c a b hx
    obtain ⟨hc, ha, hb⟩ := hv hx
    rcases Nat.eq_zero_or_pos a with rfl | ha0
    · exact hside (c, 0) b x hc hb hx
    have hx1 : D.cableDartTriple m (f x) = ((c, a - 1, b), 3) := by
      rw [hnext hx]
      simp +decide only [cableFaceStep, cableEdge, if_pos ha0, if_true]
      rfl
    rcases Nat.eq_zero_or_pos b with rfl | hb0
    · rw [hstep]
      refine hside (c, 3) (D.strandMult m (c, 1) - 1 - (a - 1)) (f x) hc
        (by rw [D.strandMult_three]; omega) ?_
      rw [hx1]
      simp +decide only [cableEntry, if_false]
      refine Prod.ext (Prod.ext rfl (Prod.ext ?_ rfl)) rfl
      dsimp only
      omega
    have hx2 : D.cableDartTriple m (f (f x)) = ((c, a - 1, b - 1), 2) := by
      rw [hnext hx1]
      simp +decide only [cableFaceStep, cableEdge, if_pos hb0, if_false]
      rfl
    have hx3 : D.cableDartTriple m (f (f (f x))) = ((c, a, b - 1), 1) := by
      rw [hnext hx2]
      simp +decide only [cableFaceStep, cableEdge, if_false, if_true]
      rw [if_pos (by omega)]
      refine Prod.ext (Prod.ext rfl (Prod.ext ?_ rfl)) rfl
      dsimp only
      omega
    have hx4 : D.cableDartTriple m (f (f (f (f x)))) = ((c, a, b), 0) := by
      rw [hnext hx3]
      simp +decide only [cableFaceStep, cableEdge, if_false, if_true]
      rw [if_pos (by omega)]
      refine Prod.ext (Prod.ext rfl (Prod.ext rfl ?_)) rfl
      dsimp only
      omega
    have h4 : f (f (f (f x))) = x := D.cableDartTriple_injective m (hx4.trans hx.symm)
    have h2 : f (f x) ≠ x := fun hh => by
      have h1 := congrArg (fun y : (D.Crossing × ℕ × ℕ) × ZMod 4 => y.2)
        (hx2.symm.trans ((congrArg _ hh).trans hx))
      exact absurd h1 (by decide : (2 : ZMod 4) ≠ 0)
    right
    simp only [T]
    rw [cycleSum_four h4 h2, hw hx, hw hx1, hw hx2, hw hx3]
    simp +decide only [cableDepth, if_false, if_true]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    ring
  have h1 : ∀ x c a b, D.cableDartTriple m x = ((c, a, b), 1) → T x = 4 ∨ T x = -4 := by
    intro x c a b hx
    obtain ⟨hc, ha, hb⟩ := hv hx
    by_cases hlt : b + 1 < D.strandMult m (c, 0)
    · rw [hstep]
      refine h0 (f x) c a (b + 1) ?_
      rw [hnext hx]
      simp +decide only [cableFaceStep, cableEdge, if_pos hlt, if_false, if_true]
      rfl
    · refine hside (c, 1) a x hc ha ?_
      rw [hx]
      simp +decide only [cableEntry, if_false, if_true]
      refine Prod.ext (Prod.ext rfl (Prod.ext rfl ?_)) rfl
      dsimp only
      omega
  have h2 : ∀ x c a b, D.cableDartTriple m x = ((c, a, b), 2) → T x = 4 ∨ T x = -4 := by
    intro x c a b hx
    obtain ⟨hc, ha, hb⟩ := hv hx
    by_cases hlt : a + 1 < D.strandMult m (c, 1)
    · rw [hstep]
      refine h1 (f x) c (a + 1) b ?_
      rw [hnext hx]
      simp +decide only [cableFaceStep, cableEdge, if_pos hlt, if_false, if_true]
      rfl
    · refine hside (c, 2) (D.strandMult m (c, 0) - 1 - b) x hc
        (by rw [D.strandMult_two]; omega) ?_
      rw [hx]
      simp +decide only [cableEntry, if_false, if_true]
      refine Prod.ext (Prod.ext rfl (Prod.ext ?_ ?_)) rfl <;> (dsimp only; omega)
  obtain ⟨⟨c, a, b⟩, i, hy⟩ : ∃ t i, D.cableDartTriple m x = (t, i) := ⟨_, _, rfl⟩
  have hi : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  rcases hi i with rfl | rfl | rfl | rfl
  · exact h0 x c a b hy
  · exact h1 x c a b hy
  · exact h2 x c a b hy
  · obtain ⟨hc, ha, hb⟩ := hv hy
    rcases Nat.eq_zero_or_pos b with rfl | hb0
    · refine hside (c, 3) (D.strandMult m (c, 1) - 1 - a) x hc
        (by rw [D.strandMult_three]; omega) ?_
      rw [hy]
      simp +decide only [cableEntry, if_false]
      refine Prod.ext (Prod.ext rfl (Prod.ext ?_ rfl)) rfl
      dsimp only
      omega
    · rw [hstep]
      refine h2 (f x) c a (b - 1) ?_
      rw [hnext hy]
      simp +decide only [cableFaceStep, cableEdge, if_pos hb0, if_false]
      rfl

variable (D) (m)

/-- **The accumulated turning is a turning of the cable.** -/
theorem isTurning_cableTurn {τ : D.Dart → ℤ}
    (h : IsTurning D.rotPerm D.edgePerm (fun _ => -1) τ) :
    IsTurning (D.cable m).rotPerm (D.cable m).edgePerm (fun _ => -1) (D.cableTurn m τ) where
  involutive := (D.cable m).edge_edge
  ne := (D.cable m).edge_ne
  genusZero := (D.cable m).isGenusZero
  vertex z := by
    obtain ⟨c, i⟩ := z
    rw [(D.cable m).cycleSum_crossing (σ := (D.cable m).rotPerm) fun _ => rfl]
    rfl
  odd := D.cableTurn_edge m h.odd
  face := cable_face_turning h

/-- **Every circle of every state of a cable turns once**, for the accumulated turning. -/
theorem isStateTurning_cableTurn {τ : D.Dart → ℤ}
    (h : IsTurning D.rotPerm D.edgePerm (fun _ => -1) τ) :
    (D.cable m).IsStateTurning (D.cableTurn m τ) :=
  IsStateTurning.of_isTurning _ (D.isTurning_cableTurn m h)

end PD

end Diagram

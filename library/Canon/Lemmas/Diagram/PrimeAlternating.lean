/-
Prime alternating diagram codes: adequacy and long cycles in the two Tait graphs.
-/
import Canon.Diagram.Prime
import Canon.Diagram.Adequate
import Canon.Diagram.Reduced
import Canon.Lemmas.Diagram.Adequate
import Canon.Lemmas.Diagram.AlternatingFaces
import Canon.Lemmas.Diagram.Pieces
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Data.ZMod.Basic

/-!
# Prime alternating codes

For an alternating code the boundary walks of the regions keep to one kind of darts, over or
under, and those of the two kinds are the circles of the all-`A` and of the all-`B` state.  Hence
primality says that an arc is determined by the pair of circles that it lies on, and three facts
follow without any use of planarity.

* `Diagram.PD.IsPrime.isReduced`: a prime alternating code with at least two crossings is
  reduced, and so adequate (`Diagram.PD.IsReduced.isAdequate_of_isAlternating`).
* `Diagram.PD.IsPrime.exists_cycle_stateGraph`: with at least three crossings, one of the state
  graphs of the two constant states has a cycle of length at least three.  It is the boundary of a
  region with at least three corners, seen in the other graph; if all regions were bigons, all the
  arcs at a crossing would end at one other crossing.
* `Diagram.PD.IsPrime.edge_rot_of_numCrossings_eq_two`: with two crossings, each crossing has all
  its arcs going to the other, in reversed cyclic order, so that each component has two arcs.
-/

namespace Diagram

namespace PD

variable {D : PD}

/-- Turning to the next end at a crossing changes from the over strand to the under strand. -/
theorem isOver_rot_eq_not (D : PD) (d : D.Dart) : D.isOver (D.rot d) = !D.isOver d := by
  have h : ∀ (b : Bool) (i : ZMod 4),
      ((decide (i + 1 = 1 ∨ i + 1 = 3)) == b) = !((decide (i = 1 ∨ i = 3)) == b) := by decide
  obtain ⟨c, i⟩ := d
  show D.isOver (c, i + 1) = _
  rw [D.isOver_eq, D.isOver_eq]
  exact h _ _

/-- The next corner of a region after a dart: along the arc, then to the following dart. -/
theorem nextCorner_apply (D : PD) (d : D.Dart) : D.nextCorner d = D.rot (D.edge d) := rfl

/-- The corner that follows the far end of an arc is the next corner at its near end. -/
theorem nextCorner_edge (D : PD) (d : D.Dart) : D.nextCorner (D.edge d) = D.rot d := by
  rw [nextCorner_apply, D.edge_edge]

/-- In an alternating code the boundary walk of a region keeps to one kind of darts. -/
theorem IsAlternating.isOver_nextCorner_pow (h : D.IsAlternating) (d : D.Dart) (k : ℕ) :
    D.isOver ((D.nextCorner ^ k) d) = D.isOver d := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, nextCorner_apply, isOver_rot_eq_not, h, ih, Bool.not_not]

/-- Two darts on the boundary walk of one region of an alternating code are of one kind. -/
theorem IsAlternating.isOver_eq_of_sameCycle (h : D.IsAlternating) {d d' : D.Dart}
    (hs : D.nextCorner.SameCycle d d') : D.isOver d' = D.isOver d := by
  obtain ⟨k, -, rfl⟩ := hs.exists_pow_eq'
  exact h.isOver_nextCorner_pow d k

/-- In the constant state of the kind of a dart, the dart is smoothed to the next one
counterclockwise. -/
theorem smooth_isOver (D : PD) (d : D.Dart) {b : Bool} (hb : D.isOver d = b) :
    D.smooth (fun _ => b) d = D.rot d := by
  simp [smooth, rot, hb]

/-- In the constant state of the opposite kind of a dart, the dart is smoothed to the next one
clockwise. -/
theorem smooth_not_isOver (D : PD) (d : D.Dart) {b : Bool} (hb : D.isOver d = !b) :
    D.smooth (fun _ => b) d = (d.1, d.2 - 1) := by
  simp [smooth, hb]

/-- A dart and its smoothing partner lie on one circle. -/
theorem dartCircle_smooth_self (D : PD) (s : D.State) (d : D.Dart) :
    D.dartCircle s (D.smooth s d) = D.dartCircle s d :=
  ((D.dartCircle_eq_iff_circleSetoid s _ _).2 (Relation.EqvGen.rel _ _ (Or.inr rfl))).symm

/-- The two ends of an arc lie on one circle. -/
theorem dartCircle_edge_self (D : PD) (s : D.State) (d : D.Dart) :
    D.dartCircle s (D.edge d) = D.dartCircle s d :=
  ((D.dartCircle_eq_iff_circleSetoid s _ _).2 (Relation.EqvGen.rel _ _ (Or.inl rfl))).symm

/-- At a crossing the circles through a dart and through the opposite dart are the circles
through the darts `0` and `2`. -/
theorem sym2_dartCircle_opp (D : PD) (s : D.State) (c : D.Crossing) (i : ZMod 4) :
    s(D.dartCircle s (c, i), D.dartCircle s (c, i + 2)) =
      s(D.dartCircle s (c, 0), D.dartCircle s (c, 2)) := by
  have h1 : D.dartCircle s (c, i + 1) = D.dartCircle s (c, i) ∧
        D.dartCircle s (c, i + 3) = D.dartCircle s (c, i + 2) ∨
      D.dartCircle s (c, i + 3) = D.dartCircle s (c, i) ∧
        D.dartCircle s (c, i + 1) = D.dartCircle s (c, i + 2) := by
    have hsym : D.isOver (c, i + 2) = D.isOver (c, i) := by
      rw [show ((c, i + 2) : D.Dart) = D.rot (D.rot (c, i)) by simp [rot, add_assoc]; rfl,
        isOver_rot_eq_not, isOver_rot_eq_not, Bool.not_not]
    by_cases hi : D.isOver (c, i) = s c
    · refine Or.inl ⟨?_, ?_⟩
      · rw [← dartCircle_smooth_self D s (c, i)]
        simp [smooth, hi]
      · rw [← dartCircle_smooth_self D s (c, i + 2)]
        simp [smooth, hsym.trans hi, add_assoc]
        rfl
    · refine Or.inr ⟨?_, ?_⟩
      · rw [← dartCircle_smooth_self D s (c, i)]
        simp [smooth, hi, sub_eq_add_neg]
        rfl
      · rw [← dartCircle_smooth_self D s (c, i + 2)]
        simp [smooth, hsym, hi, add_sub_assoc]
        rfl
  rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
  all_goals
    obtain rfl | rfl | rfl | rfl :=
      (by decide : ∀ a : ZMod 4, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3) i
  all_goals
    simp only [show (0 : ZMod 4) + 1 = 1 by decide, show (0 : ZMod 4) + 2 = 2 by decide,
      show (0 : ZMod 4) + 3 = 3 by decide, show (1 : ZMod 4) + 1 = 2 by decide,
      show (1 : ZMod 4) + 2 = 3 by decide, show (1 : ZMod 4) + 3 = 0 by decide,
      show (2 : ZMod 4) + 1 = 3 by decide, show (2 : ZMod 4) + 2 = 0 by decide,
      show (2 : ZMod 4) + 3 = 1 by decide, show (3 : ZMod 4) + 1 = 0 by decide,
      show (3 : ZMod 4) + 2 = 1 by decide, show (3 : ZMod 4) + 3 = 2 by decide] at ha hb ⊢
  all_goals
    simp [ha, hb, Sym2.eq_swap]

/-- In an alternating code, two darts of kind `k` on one circle of the constant state `!k` lie on
the boundary of one region. -/
theorem IsAlternating.sameCycle_of_dartCircle_eq (h : D.IsAlternating) {k : Bool} {d d' : D.Dart}
    (hd : D.isOver d = k) (hd' : D.isOver d' = k)
    (hc : D.dartCircle (fun _ => !k) d = D.dartCircle (fun _ => !k) d') :
    D.nextCorner.SameCycle d d' := by
  have hov : ∀ x, D.isOver (D.smooth (fun _ => !k) x) = !D.isOver x := by
    intro x
    by_cases hx : D.isOver x = !k
    · rw [smooth_isOver D x hx, isOver_rot_eq_not]
    · rw [smooth_not_isOver D x (Bool.eq_not_iff.2 hx)]
      have h2 := isOver_rot_eq_not D (x.1, x.2 - 1)
      simp only [rot, sub_add_cancel] at h2
      rw [h2, Bool.not_not]
  have hφ : ∀ x, D.isOver x = k → D.nextCorner x = D.smooth (fun _ => !k) (D.edge x) := by
    intro x hx
    rw [smooth_isOver D _ (by rw [h, hx]), nextCorner_apply]
  have hs := StateCircles.sameCycle_kindEnd_of_circle (φ := D.nextCorner) (k := k) D.edge_edge
    (D.smooth_involutive _) h hov hφ ((D.dartCircle_eq_iff_circleSetoid _ _ _).1 hc)
  simpa [StateCircles.kindEnd, hd, hd'] using hs

/-- In a code with at most one piece, a set of crossings closed along the arcs and containing a
crossing contains every crossing. -/
theorem mem_of_closed_of_numPieces_le_one (hp : D.numPieces ≤ 1) {S : Set D.Crossing}
    (hS : ∀ c ∈ S, ∀ i, (D.edge (c, i)).1 ∈ S) {c : D.Crossing} (hc : c ∈ S) (x : D.Crossing) :
    x ∈ S := by
  have hball : ∀ k, ∀ y ∈ D.ball c k, y ∈ S := by
    intro k
    induction k with
    | zero => simpa [ball] using hc
    | succ k ih =>
      intro y hy
      simp only [ball, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image,
        Finset.mem_univ, true_and] at hy
      rcases hy with hy | ⟨z, hz, i, rfl⟩
      · exact ih y hy
      · exact hS z (ih z hz) i
  have he : D.ball c D.numCrossings = D.ball x D.numCrossings :=
    (Finset.card_le_one.1 hp) _ (Finset.mem_image_of_mem _ (Finset.mem_univ c)) _
      (Finset.mem_image_of_mem _ (Finset.mem_univ x))
  exact hball D.numCrossings x (he ▸ D.self_mem_ball x D.numCrossings)

/-- If all arcs at a crossing return to it, a code with at most one piece has one crossing. -/
theorem numCrossings_le_one_of_forall_edge (hp : D.numPieces ≤ 1) {c : D.Crossing}
    (h : ∀ i, (D.edge (c, i)).1 = c) : D.numCrossings ≤ 1 := by
  have hm : ∀ x, x = c := fun x => mem_of_closed_of_numPieces_le_one hp (S := {c})
    (by rintro y rfl i; exact h i) rfl x
  rw [← Fintype.card_fin D.numCrossings, Fintype.card_le_one_iff]
  exact fun a b => (hm a).trans (hm b).symm

/-- A prime alternating code with at least two crossings is reduced: no region has two corners at
one crossing. -/
theorem IsPrime.isReduced (hP : D.IsPrime) (h : D.IsAlternating) (h2 : 2 ≤ D.numCrossings) :
    D.IsReduced := by
  rintro c ⟨i, j, hij, hs⟩
  have hs' : D.nextCorner.SameCycle (c, i) (c, j) := hs
  have hopp : j = i + 2 := by
    have he := h.isOver_eq_of_sameCycle hs'
    rw [D.isOver_eq, D.isOver_eq] at he
    exact (by decide : ∀ (b : Bool) (a a' : ZMod 4), a ≠ a' →
      (decide (a' = 1 ∨ a' = 3) == b) = (decide (a = 1 ∨ a = 3) == b) → a' = a + 2)
      _ i j hij he
  subst hopp
  -- the corners `i` and `i + 2` share a region, so the arcs `i`, `i + 1` and the arcs `i + 2`,
  -- `i + 3` run between the same two regions
  have he : ∀ k : ZMod 4, D.nextCorner.SameCycle (c, k) (c, k + 2) →
      D.edge (c, k + 1) = (c, k) := by
    intro k hk
    refine hP.2 (c, k) (D.edge (c, k + 1)) ?_ ?_
    · have h1 : D.nextCorner (D.edge (c, k + 1)) = (c, k + 2) := by
        rw [nextCorner_edge]
        simp [rot, add_assoc]
        rfl
      exact Equiv.Perm.sameCycle_apply_right.1 (h1.symm ▸ hk)
    · rw [D.edge_edge]
      have h1 : D.nextCorner (D.edge (c, k)) = (c, k + 1) := nextCorner_edge D (c, k)
      exact h1 ▸ Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl _ _)
  have e1 := he i hs'
  have e2 := he (i + 2) (by
    rw [show i + 2 + 2 = i from (by decide : ∀ a : ZMod 4, a + 2 + 2 = a) i]
    exact hs'.symm)
  have e1' : D.edge (c, i) = (c, i + 1) := by rw [← e1, D.edge_edge]
  have e2' : D.edge (c, i + 2) = (c, i + 2 + 1) := by rw [← e2, D.edge_edge]
  have := numCrossings_le_one_of_forall_edge hP.1 (c := c) fun l => by
    obtain rfl | rfl | rfl | rfl :=
      (by decide : ∀ a b : ZMod 4, b = a ∨ b = a + 1 ∨ b = a + 2 ∨ b = a + 2 + 1) i l
    all_goals simp [e1, e1', e2, e2']
  omega

/-- A reduced alternating code is adequate. -/
theorem IsReduced.isAdequate_of_isAlternating (hR : D.IsReduced) (h : D.IsAlternating) :
    D.IsAdequate := by
  have key : ∀ (b : Bool) (c : D.Crossing),
      D.dartCircle (fun _ => b) (c, 0) ≠ D.dartCircle (fun _ => b) (c, 2) := by
    intro b c hc
    obtain ⟨i, hi⟩ : ∃ i, D.isOver (c, i) = !b := by
      by_cases h0 : D.isOver (c, 0) = !b
      · exact ⟨0, h0⟩
      · refine ⟨1, ?_⟩
        rw [show ((c, 1) : D.Dart) = D.rot (c, 0) from rfl, isOver_rot_eq_not,
          Bool.eq_not_iff.2 h0, Bool.not_not]
    have hp := D.sym2_dartCircle_opp (fun _ => b) c i
    rw [hc] at hp
    have heq : D.dartCircle (fun _ => b) (c, i) = D.dartCircle (fun _ => b) (c, i + 2) := by
      rcases Sym2.eq_iff.1 hp with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [ha, hb]
    have hi2 : D.isOver (c, i + 2) = !b := by
      rw [show ((c, i + 2) : D.Dart) = D.rot (D.rot (c, i)) by simp [rot, add_assoc]; rfl,
        isOver_rot_eq_not, isOver_rot_eq_not, hi, Bool.not_not]
    have hs := h.sameCycle_of_dartCircle_eq (k := !b) hi hi2 (by rw [Bool.not_not]; exact heq)
    exact hR c ⟨i, i + 2, (by decide : ∀ a : ZMod 4, a ≠ a + 2) i, hs⟩
  exact ⟨(D.isAAdequate_iff_dartCircle_ne).2 (key false),
    (D.isBAdequate_iff_dartCircle_ne).2 (key true)⟩

/-- In a reduced code the boundary walk of a region has at least two corners: no arc joins
neighbouring ends at a crossing. -/
theorem IsReduced.nextCorner_ne (hR : D.IsReduced) (d : D.Dart) : D.nextCorner d ≠ d := by
  intro hd
  obtain ⟨c, i⟩ := d
  have he : D.edge (c, i) = (c, i - 1) := by
    have h1 : D.rot (D.edge (c, i)) = D.rot (c, i - 1) := by
      rw [← nextCorner_apply, hd]
      simp [rot]
    exact D.rotPerm.injective h1
  have h2 : D.nextCorner (c, i - 1) = (c, i + 1) := by
    rw [← he, nextCorner_edge]
    rfl
  exact hR c ⟨i - 1, i + 1, (by decide : ∀ a : ZMod 4, a - 1 ≠ a + 1) i,
    h2 ▸ Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl D.nextCorner _)⟩

/-- The boundary of a region with `m` corners of a prime reduced alternating code is a cycle of
length `m` in the state graph of the constant state of the kind of its darts. -/
theorem IsPrime.exists_cycle_of_region (hP : D.IsPrime) (h : D.IsAlternating) (hR : D.IsReduced)
    (d : D.Dart) :
    ∃ (v : ZMod (Function.minimalPeriod D.nextCorner d) →
        D.Circle fun _ => D.isOver d)
      (e : ZMod (Function.minimalPeriod D.nextCorner d) → Fin D.numCrossings),
      v.Injective ∧ e.Injective ∧
        ∀ i, (D.stateGraph fun _ => D.isOver d).IsLink (e i) (v i) (v (i + 1)) := by
  set k := D.isOver d with hk
  set m := Function.minimalPeriod D.nextCorner d with hm
  have hpos : 0 < m :=
    Function.minimalPeriod_pos_of_mem_periodicPts
      (D.nextCorner.injective.mem_periodicPts d)
  have : NeZero m := ⟨hpos.ne'⟩
  let x : ZMod m → D.Dart := fun i => D.nextCorner^[i.val] d
  have hxk : ∀ i, D.isOver (x i) = k := fun i => by
    show D.isOver (D.nextCorner^[i.val] d) = k
    rw [← Equiv.Perm.coe_pow]
    exact h.isOver_nextCorner_pow d _
  have hxcyc : ∀ i j, D.nextCorner.SameCycle (x i) (x j) := fun i j => by
    simp only [x, ← Equiv.Perm.coe_pow]
    exact Equiv.Perm.sameCycle_pow_left.2
      (Equiv.Perm.sameCycle_pow_right.2 (Equiv.Perm.SameCycle.refl _ _))
  have hsucc : ∀ i : ZMod m, x (i + 1) = D.nextCorner (x i) := by
    intro i
    show D.nextCorner^[(i + 1).val] d = D.nextCorner (D.nextCorner^[i.val] d)
    rw [← Function.iterate_succ_apply' (f := D.nextCorner), ZMod.val_add,
      ZMod.val_one_eq_one_mod, Nat.add_mod_mod, Function.iterate_mod_minimalPeriod_eq]
  have hxinj : x.Injective := fun i j hij =>
    ZMod.val_injective m (Function.iterate_injOn_Iio_minimalPeriod (ZMod.val_lt i)
      (ZMod.val_lt j) hij)
  refine ⟨fun i => D.dartCircle (fun _ => k) (x i), fun i => (x (i + 1)).1, ?_, ?_, ?_⟩
  · -- two darts of the region on one circle of the other kind: primality
    intro i j hij
    refine hxinj (hP.2 (x i) (x j) (hxcyc i j) ?_).symm
    refine h.sameCycle_of_dartCircle_eq (k := !k) (by rw [h, hxk]) (by rw [h, hxk]) ?_
    rw [Bool.not_not, dartCircle_edge_self, dartCircle_edge_self]
    exact hij
  · -- two corners of the region at one crossing: reducedness
    intro i j hij
    obtain hij' | hij' := eq_or_ne (x (i + 1)) (x (j + 1))
    · exact add_right_cancel (hxinj hij')
    · exfalso
      refine hR (x (i + 1)).1 ⟨(x (i + 1)).2, (x (j + 1)).2, fun h2 => hij' (Prod.ext hij h2), ?_⟩
      have hs := hxcyc (i + 1) (j + 1)
      show D.nextCorner.SameCycle (x (i + 1)) ((x (i + 1)).1, (x (j + 1)).2)
      have hij2 : ((x (i + 1)).1, (x (j + 1)).2) = x (j + 1) := Prod.ext hij rfl
      rwa [hij2]
  · intro i
    obtain ⟨c, l, hcl⟩ : ∃ c l, x (i + 1) = (c, l) := ⟨_, _, rfl⟩
    have hedge : D.edge (x i) = (c, l - 1) := by
      have h1 : D.rot (D.edge (x i)) = D.rot (c, l - 1) := by
        rw [← nextCorner_apply, ← hsucc, hcl]
        simp [rot]
      exact D.rotPerm.injective h1
    show s(D.dartCircle (fun _ => k) (x i), D.dartCircle (fun _ => k) (x (i + 1))) =
      s(D.dartCircle (fun _ => k) ((x (i + 1)).1, 0), D.dartCircle (fun _ => k) ((x (i + 1)).1, 2))
    rw [hcl, ← sym2_dartCircle_opp D (fun _ => k) c l, ← dartCircle_edge_self D _ (x i), hedge]
    have h3 : D.dartCircle (fun _ => k) (c, l - 1) = D.dartCircle (fun _ => k) (c, l + 2) := by
      rw [← dartCircle_smooth_self D (fun _ => k) (c, l + 2), smooth_isOver D _ ?_]
      · congr 1
        simp [rot, add_assoc, sub_eq_add_neg]
        rfl
      · rw [show ((c, l + 2) : D.Dart) = D.rot (D.rot (c, l)) by simp [rot, add_assoc]; rfl,
          isOver_rot_eq_not, isOver_rot_eq_not, Bool.not_not, ← hcl, hxk]
    rw [h3, Sym2.eq_swap]

/-- If all regions of a code are bigons, the arcs at a crossing go to one crossing in reversed
cyclic order. -/
theorem edge_rot_of_forall_bigon (hb : ∀ d, D.nextCorner (D.nextCorner d) = d) (d : D.Dart) :
    D.edge (D.rot d) = ((D.edge d).1, (D.edge d).2 - 1) := by
  have h1 : D.rot (D.edge (D.rot d)) = D.rot ((D.edge d).1, (D.edge d).2 - 1) := by
    have h2 := hb (D.edge d)
    rw [nextCorner_apply D (D.nextCorner _), nextCorner_edge] at h2
    rw [h2]
    simp [rot]
  exact D.rotPerm.injective h1

/-- If all regions of a code are bigons, the arcs at a crossing all end at the crossing at which
the arc of one of them ends. -/
theorem edge_fst_eq_of_forall_bigon (hb : ∀ d, D.nextCorner (D.nextCorner d) = d) (c : D.Crossing)
    (i : ZMod 4) : (D.edge (c, i)).1 = (D.edge (c, 0)).1 := by
  have hstep : ∀ i : ZMod 4, (D.edge (c, i + 1)).1 = (D.edge (c, i)).1 := fun i =>
    (congrArg Prod.fst (edge_rot_of_forall_bigon hb (c, i)) :)
  obtain rfl | rfl | rfl | rfl :=
    (by decide : ∀ a : ZMod 4, a = 0 ∨ a = 0 + 1 ∨ a = 0 + 1 + 1 ∨ a = 0 + 1 + 1 + 1) i
  all_goals simp only [hstep]

/-- If all regions of a code with at most one piece are bigons, it has at most two crossings. -/
theorem numCrossings_le_two_of_forall_bigon (hp : D.numPieces ≤ 1)
    (hb : ∀ d, D.nextCorner (D.nextCorner d) = d) : D.numCrossings ≤ 2 := by
  by_cases h0 : D.numCrossings = 0
  · omega
  let c : D.Crossing := ⟨0, Nat.pos_of_ne_zero h0⟩
  have hall := edge_fst_eq_of_forall_bigon hb
  let c' := (D.edge (c, 0)).1
  have hm : ∀ y, y = c ∨ y = c' := fun y => mem_of_closed_of_numPieces_le_one hp
    (S := {c, c'}) (by
      rintro z (rfl | rfl) i
      · exact Or.inr (hall _ i)
      · refine Or.inl ?_
        have hback : (D.edge (c', (D.edge (c, 0)).2)).1 = c :=
          congrArg Prod.fst (D.edge_edge (c, 0))
        rw [hall c' i, ← hall c' (D.edge (c, 0)).2]
        exact hback) (Or.inl rfl) y
  rw [← Fintype.card_fin D.numCrossings, ← Finset.card_univ]
  exact (Finset.card_le_card (t := {c, c'}) fun y _ => by simpa using hm y).trans
    Finset.card_le_two

/-- **Long cycles.** A prime alternating code with at least three crossings has a cycle of length
at least three, of distinct circles and distinct crossings, in the state graph of one of its two
constant states. -/
theorem IsPrime.exists_cycle_stateGraph (hP : D.IsPrime) (h : D.IsAlternating)
    (h3 : 3 ≤ D.numCrossings) :
    ∃ (b : Bool) (m : ℕ) (v : ZMod m → D.Circle fun _ => b) (e : ZMod m → Fin D.numCrossings),
      3 ≤ m ∧ v.Injective ∧ e.Injective ∧
        ∀ i, (D.stateGraph fun _ => b).IsLink (e i) (v i) (v (i + 1)) := by
  have hR := hP.isReduced h (by omega)
  obtain ⟨d, hd⟩ : ∃ d, 3 ≤ Function.minimalPeriod D.nextCorner d := by
    by_contra hcon
    simp only [not_exists, not_le] at hcon
    have hb : ∀ d, D.nextCorner (D.nextCorner d) = d := by
      intro d
      have hper := Function.isPeriodicPt_minimalPeriod D.nextCorner d
      have hpos := Function.minimalPeriod_pos_of_mem_periodicPts
        (D.nextCorner.injective.mem_periodicPts d)
      have hne : Function.minimalPeriod D.nextCorner d ≠ 1 := fun h1 =>
        hR.nextCorner_ne d (Function.minimalPeriod_eq_one_iff_isFixedPt.1 h1)
      have h2 : Function.minimalPeriod D.nextCorner d = 2 := by
        have := hcon d
        omega
      rw [h2] at hper
      exact hper
    have := numCrossings_le_two_of_forall_bigon hP.1 hb
    omega
  obtain ⟨v, e, hv, he, hl⟩ := hP.exists_cycle_of_region h hR d
  exact ⟨_, _, v, e, hd, hv, he, hl⟩

/-- All regions of a prime alternating code with two crossings are bigons. -/
theorem IsPrime.nextCorner_nextCorner_of_numCrossings_eq_two (hP : D.IsPrime)
    (h : D.IsAlternating) (h2 : D.numCrossings = 2) (d : D.Dart) :
    D.nextCorner (D.nextCorner d) = d := by
  have hR := hP.isReduced h h2.ge
  obtain ⟨v, e, -, he, -⟩ := hP.exists_cycle_of_region h hR d
  have hpos := Function.minimalPeriod_pos_of_mem_periodicPts
    (D.nextCorner.injective.mem_periodicPts d)
  have : NeZero (Function.minimalPeriod D.nextCorner d) := ⟨hpos.ne'⟩
  have hle : Function.minimalPeriod D.nextCorner d ≤ 2 := by
    have := Fintype.card_le_of_injective e he
    rw [ZMod.card, Fintype.card_fin, h2] at this
    exact this
  have hne : Function.minimalPeriod D.nextCorner d ≠ 1 := fun h1 =>
    hR.nextCorner_ne d (Function.minimalPeriod_eq_one_iff_isFixedPt.1 h1)
  have hper := Function.isPeriodicPt_minimalPeriod D.nextCorner d
  rw [show Function.minimalPeriod D.nextCorner d = 2 by omega] at hper
  exact hper

/-- In a prime alternating code with two crossings the arcs at neighbouring ends of one crossing
end at neighbouring ends of the other, in reversed order. -/
theorem IsPrime.edge_rot_of_numCrossings_eq_two (hP : D.IsPrime) (h : D.IsAlternating)
    (h2 : D.numCrossings = 2) (d : D.Dart) :
    (D.edge d).1 ≠ d.1 ∧ D.edge (D.rot d) = ((D.edge d).1, (D.edge d).2 - 1) := by
  have hb := hP.nextCorner_nextCorner_of_numCrossings_eq_two h h2
  refine ⟨fun hd => ?_, edge_rot_of_forall_bigon hb d⟩
  have := numCrossings_le_one_of_forall_edge hP.1 (c := d.1) fun i =>
    ((edge_fst_eq_of_forall_bigon hb d.1 i).trans
      (edge_fst_eq_of_forall_bigon hb d.1 d.2).symm).trans hd
  omega

/-- An alternating code with one crossing has an arc between neighbouring ends. -/
theorem IsAlternating.exists_edge_eq_rot_of_numCrossings_eq_one (h : D.IsAlternating)
    (h1 : D.numCrossings = 1) : ∃ d, D.edge d = D.rot d := by
  let c : D.Crossing := ⟨0, by omega⟩
  have hc : ∀ x : D.Crossing, x = c := fun x => Fin.ext (show x.val = 0 by omega)
  obtain ⟨j, hj⟩ : ∃ j, D.edge (c, 0) = (c, j) :=
    ⟨(D.edge (c, 0)).2, Prod.ext (hc _) rfl⟩
  have hov := h (c, 0)
  rw [hj, D.isOver_eq, D.isOver_eq] at hov
  rcases (by decide : ∀ (b : Bool) (a : ZMod 4),
      (decide (a = 1 ∨ a = 3) == b) = !((decide ((0 : ZMod 4) = 1 ∨ (0 : ZMod 4) = 3)) == b) →
        a = 1 ∨ a = 3) _ j hov with rfl | rfl
  · exact ⟨(c, 0), hj⟩
  · refine ⟨(c, 3), ?_⟩
    conv_lhs => rw [← hj, D.edge_edge]
    exact Prod.ext rfl (by decide : (0 : ZMod 4) = 3 + 1)

end PD

end Diagram

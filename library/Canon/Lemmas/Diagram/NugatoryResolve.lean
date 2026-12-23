/-
Smoothing a crossing at which an alternating code is not A-adequate.
-/
import Canon.Diagram.Isthmus
import Canon.Lemmas.Diagram.AlternatingResolve
import Canon.Lemmas.Diagram.CutCrossing
import Canon.Lemmas.Diagram.PrimeAlternating
import Canon.Lemmas.Diagram.Reduced
import Canon.Lemmas.Diagram.SwitchCount
import Canon.Lemmas.CombinatorialMap.PieceEuler

/-!
# Nugatory crossings of alternating codes

Let `v` be a crossing of an alternating code at which the two arcs of the all-`A` state lie on one
circle.  Then one face has two opposite corners at `v`, and splitting `v` along these corners
disconnects the code.  The two pairs of darts that the `B`-smoothing joins at `v` lead to two
sets of crossings with no arc between them, and the `A`-smoothing joins these sets again: it is
alternating, has one crossing fewer and has as many pieces, components without crossings
included.

## Main definitions and results

* `Diagram.PD.not_sup_sameCycle_of_sameCycle`: splitting a crossing along two corners of one face
  separates the two new vertices;
* `Diagram.PD.sideCrossings`: the crossings on one side of a face that meets a crossing twice;
* `Diagram.PD.IsAlternating.numPieces_add_loops_resolve_false`: the `A`-smoothing has as many
  pieces.
-/

namespace Diagram

namespace PD

open Equiv Equiv.Perm

variable {D : PD}

/-- **Splitting a crossing along a face separates it.**  If two different darts at a crossing lie
on one cycle of the face permutation and the crossing is split along these two corners, then
these darts lie in different pieces of the split map. -/
theorem not_sup_sameCycle_of_sameCycle {c : D.Crossing} {i j : ZMod 4} (hij : i ≠ j)
    (h : (D.rotPerm * D.edgePerm).SameCycle (c, i) (c, j)) :
    ¬ (SameCycle.setoid (swap ((c, i) : D.Dart) (c, j) * D.rotPerm) ⊔
        SameCycle.setoid D.edgePerm) (c, i) (c, j) := by
  intro hr
  have hpq : ((c, i) : D.Dart) ≠ (c, j) := fun e => hij (congrArg Prod.snd e)
  set σ : Perm D.Dart := swap ((c, i) : D.Dart) (c, j) * D.rotPerm with hσ
  set r : Setoid D.Dart := SameCycle.setoid σ ⊔ SameCycle.setoid D.edgePerm
  have hswap : ∀ z, r z (swap ((c, i) : D.Dart) (c, j) z) := by
    intro z
    rw [swap_apply_def]
    split_ifs with h1 h2
    · rw [h1]; exact hr
    · rw [h2]; exact r.symm hr
    · exact r.refl z
  have hrot : ∀ z, r z (D.rotPerm z) := by
    intro z
    have h1 : r z (σ z) := (le_sup_left : SameCycle.setoid σ ≤ r) ⟨1, by simp⟩
    refine r.trans h1 ?_
    simpa [hσ] using hswap (σ z)
  have hle : SameCycle.setoid D.rotPerm ⊔ SameCycle.setoid D.edgePerm ≤ r := by
    refine sup_le (fun x y hxy => ?_) le_sup_right
    obtain ⟨n, rfl⟩ := SameCycle.exists_nat_pow_eq hxy
    induction n with
    | zero => exact r.refl x
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply]
      exact r.trans (ih ⟨n, by simp⟩) (hrot _)
  have hcard : Nat.card (Quotient r) ≤ D.numPieces := by
    rw [← D.numOrbits_rotPerm_edgePerm, CombinatorialMapB.numOrbits_pair]
    exact Nat.card_le_card_of_surjective (Quotient.map' id fun x y hxy => hle hxy) fun q => by
      induction q using Quotient.inductionOn' with
      | h x => exact ⟨Quotient.mk'' x, rfl⟩
  have c1 : Nat.card (Quotient (SameCycle.setoid σ)) = D.numCrossings + 1 := by
    rw [hσ, card_cycles_swap_mul_of_sameCycle _ (D.sameCycle_rotPerm_of_fst_eq c i j) hpq,
      card_cycles_rotPerm]
  have c2 : Nat.card (Quotient (SameCycle.setoid (σ * D.edgePerm))) = D.numFaces + 1 := by
    rw [hσ, mul_assoc, card_cycles_swap_mul_of_sameCycle _ h hpq, numFaces, numCycles_eq_natCard]
  have c3 : _ ≤ _ + 2 * Nat.card (Quotient r) := card_cycles_add_le σ D.edgePerm
  rw [c1, c2, card_cycles_edgePerm, card_dart, D.numFaces_eq] at c3
  omega

/-! ### The two sides of a face that meets a crossing twice -/

section Side

variable (D) (v : D.Crossing) (i : ZMod 4)

/-- The rotation with the crossing `v` split along its corners at the darts `i` and `i + 2`. -/
def splitRot : Perm D.Dart := swap ((v, i) : D.Dart) (v, i + 2) * D.rotPerm

/-- Lying in one piece after the crossing `v` has been split along its corners at the darts `i`
and `i + 2`. -/
def splitRel : Setoid D.Dart :=
  SameCycle.setoid (D.splitRot v i) ⊔ SameCycle.setoid D.edgePerm

open Classical in
/-- The crossings other than `v` in the piece of the dart `(v, i)` after `v` has been split along
its corners at the darts `i` and `i + 2`. -/
noncomputable def sideCrossings : Finset D.Crossing :=
  Finset.univ.filter fun x => x ≠ v ∧ D.splitRel v i (v, i) (x, 0)

variable {D v i}

/-- Away from the split crossing the rotation is that of the code. -/
theorem splitRot_of_ne {d : D.Dart} (hd : d.1 ≠ v) : D.splitRot v i d = D.rot d :=
  swap_apply_of_ne_of_ne (fun e => hd (congrArg Prod.fst e)) fun e => hd (congrArg Prod.fst e)

/-- The split rotation keeps the crossing of a dart. -/
theorem splitRot_fst (d : D.Dart) : (D.splitRot v i d).1 = d.1 := by
  by_cases hd : d.1 = v
  · show (swap ((v, i) : D.Dart) (v, i + 2) (D.rot d)).1 = d.1
    rw [swap_apply_def]
    split_ifs <;> simp [rot, hd]
  · rw [splitRot_of_ne hd]
    rfl

/-- The split rotation joins the first corner `i` to `i + 1`. -/
theorem splitRot_self : D.splitRot v i (v, i) = (v, i + 1) :=
  swap_apply_of_ne_of_ne
    (fun e => (by decide : ∀ a : ZMod 4, a + 1 ≠ a) i (congrArg Prod.snd e))
    fun e => (by decide : ∀ a : ZMod 4, a + 1 ≠ a + 2) i (congrArg Prod.snd e)

/-- The split rotation joins `i + 1` back to `i`. -/
theorem splitRot_add_one : D.splitRot v i (v, i + 1) = (v, i) := by
  show swap ((v, i) : D.Dart) (v, i + 2) (v, i + 1 + 1) = (v, i)
  rw [show i + 1 + 1 = i + 2 by rw [add_assoc]; rfl, swap_apply_right]

/-- The split rotation joins `i + 2` to `i + 3`. -/
theorem splitRot_add_two : D.splitRot v i (v, i + 2) = (v, i + 3) := by
  show swap ((v, i) : D.Dart) (v, i + 2) (v, i + 2 + 1) = (v, i + 3)
  rw [show i + 2 + 1 = i + 3 by rw [add_assoc]; rfl]
  exact swap_apply_of_ne_of_ne
    (fun e => (by decide : ∀ a : ZMod 4, a + 3 ≠ a) i (congrArg Prod.snd e))
    fun e => (by decide : ∀ a : ZMod 4, a + 3 ≠ a + 2) i (congrArg Prod.snd e)

/-- A dart and its split rotation lie in one piece after the split. -/
theorem splitRel_splitRot (d : D.Dart) : D.splitRel v i d (D.splitRot v i d) :=
  (le_sup_left : SameCycle.setoid (D.splitRot v i) ≤ _) ⟨1, by rw [zpow_one]⟩

/-- The two ends of an arc lie in one piece after the split. -/
theorem splitRel_edge (d : D.Dart) : D.splitRel v i d (D.edge d) :=
  (le_sup_right : SameCycle.setoid D.edgePerm ≤ _) ⟨1, by simp [edgePerm_apply]⟩

/-- All darts of another crossing are in one cycle of the split rotation. -/
theorem sameCycle_splitRot_of_ne {x : D.Crossing} (hx : x ≠ v) (k : ZMod 4) :
    (D.splitRot v i).SameCycle (x, 0) (x, k) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, ((m : ℕ) : ZMod 4) = k := ⟨k.val, ZMod.natCast_zmod_val k⟩
  induction m with
  | zero => rw [Nat.cast_zero]
  | succ m ih =>
    have := sameCycle_apply_right.2 ih
    rwa [splitRot_of_ne (show ((x, (m : ZMod 4)) : D.Dart).1 ≠ v from hx), rot,
      ← Nat.cast_succ] at this

/-- All darts of another crossing lie in one piece after the split. -/
theorem splitRel_of_fst_eq {x : D.Crossing} (hx : x ≠ v) (k : ZMod 4) :
    D.splitRel v i (x, 0) (x, k) :=
  (le_sup_left : SameCycle.setoid (D.splitRot v i) ≤ _) (sameCycle_splitRot_of_ne hx k)

/-- A condition kept by the split rotation and by the arcs is kept in a piece of the split map. -/
theorem iff_of_splitRel {p : D.Dart → Prop} (hσ : ∀ d, p (D.splitRot v i d) ↔ p d)
    (he : ∀ d, p (D.edge d) ↔ p d) {a b : D.Dart} (h : D.splitRel v i a b) : p a ↔ p b := by
  let s : Setoid D.Dart := Setoid.ker p
  have hle : D.splitRel v i ≤ s :=
    sup_le (fun _ _ hab => propext (CombinatorialMapB.iff_of_sameCycle hσ hab))
      fun _ _ hab => propext (CombinatorialMapB.iff_of_sameCycle (f := D.edgePerm) he hab)
  exact iff_of_eq (hle h)

/-- Pieces of the split map lie in pieces of the code. -/
theorem splitRel_le : D.splitRel v i ≤
    SameCycle.setoid D.rotPerm ⊔ SameCycle.setoid D.edgePerm := by
  refine sup_le (fun a b hab => (le_sup_left : SameCycle.setoid D.rotPerm ≤ _) ?_) le_sup_right
  have hfst : a.1 = b.1 := by
    obtain ⟨n, rfl⟩ := hab.exists_nat_pow_eq
    clear hab
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Perm.mul_apply, splitRot_fst, ← ih]
  obtain ⟨x, k⟩ := a
  obtain ⟨y, l⟩ := b
  obtain rfl : x = y := hfst
  exact D.sameCycle_rotPerm_of_fst_eq x k l

variable (hF : (D.rotPerm * D.edgePerm).SameCycle (v, i) (v, i + 2))
include hF

/-- Of the darts at `v`, only `(v, i)` and `(v, i + 1)` lie on the side of `(v, i)`. -/
theorem eq_or_eq_of_splitRel {d : D.Dart} (hd : d.1 = v) (h : D.splitRel v i (v, i) d) :
    d = (v, i) ∨ d = (v, i + 1) := by
  have hsep := not_sup_sameCycle_of_sameCycle ((by decide : ∀ a : ZMod 4, a ≠ a + 2) i) hF
  obtain ⟨x, k⟩ := d
  obtain rfl : x = v := hd
  obtain rfl | rfl | rfl | rfl :=
    (by decide : ∀ a b : ZMod 4, b = a ∨ b = a + 1 ∨ b = a + 2 ∨ b = a + 3) i k
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact absurd h hsep
  · exact absurd (Setoid.trans' _ h (Setoid.symm' _ (splitRot_add_two ▸ splitRel_splitRot _))) hsep

/-- The darts on the side of `(v, i)`. -/
theorem splitRel_iff {d : D.Dart} :
    D.splitRel v i (v, i) d ↔ d.1 ∈ D.sideCrossings v i ∨ d = (v, i) ∨ d = (v, i + 1) := by
  simp only [sideCrossings, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    by_cases hd : d.1 = v
    · exact Or.inr (eq_or_eq_of_splitRel hF hd h)
    · exact Or.inl ⟨hd, Setoid.trans' _ h (Setoid.symm' _ (splitRel_of_fst_eq hd d.2))⟩
  · rintro (⟨hd, h⟩ | rfl | rfl)
    · exact Setoid.trans' _ h (splitRel_of_fst_eq hd d.2)
    · exact Setoid.refl' _ _
    · exact splitRot_self ▸ splitRel_splitRot _

omit hF in
/-- The crossing that is split is on neither side. -/
theorem notMem_sideCrossings : v ∉ D.sideCrossings v i := by simp [sideCrossings]

/-- The arcs at the side of `(v, i)` end on that side. -/
theorem edge_mem_sideCrossings {d : D.Dart} (h : D.splitRel v i (v, i) d) :
    (D.edge d).1 ∈ D.sideCrossings v i ∨ D.edge d = (v, i) ∨ D.edge d = (v, i + 1) :=
  (splitRel_iff hF).1 (Setoid.trans' _ h (splitRel_edge d))

/-- Unless the two darts of a side are the ends of one arc, both arcs lead to the side. -/
theorem edge_mem_sideCrossings_of_ne (hk : D.edge (v, i) ≠ (v, i + 1)) :
    (D.edge (v, i)).1 ∈ D.sideCrossings v i ∧ (D.edge (v, i + 1)).1 ∈ D.sideCrossings v i := by
  refine ⟨(edge_mem_sideCrossings hF (Setoid.refl' _ _)).resolve_right ?_,
    (edge_mem_sideCrossings hF ((splitRel_iff hF).2 (Or.inr (Or.inr rfl)))).resolve_right ?_⟩
  · rintro (e | e)
    · exact D.edge_ne _ e
    · exact hk e
  · rintro (e | e)
    · exact hk (by rw [← e, D.edge_edge])
    · exact D.edge_ne _ e

end Side

namespace IsAlternating

/-- At a crossing of an alternating code whose two arcs of the all-`A` state lie on one circle,
the two over corners lie in one face. -/
theorem exists_isOver_sameCycle_of_dartCircle_eq (halt : D.IsAlternating) {v : D.Crossing}
    (h : D.dartCircle (fun _ => false) (v, 0) = D.dartCircle (fun _ => false) (v, 2)) :
    ∃ i, D.isOver (v, i) = true ∧ (D.rotPerm * D.edgePerm).SameCycle (v, i) (v, i + 2) := by
  obtain ⟨i, hi⟩ : ∃ i, D.isOver (v, i) = true := by
    by_cases h0 : D.isOver (v, 0) = true
    · exact ⟨0, h0⟩
    · exact ⟨0 + 1, by rw [D.isOver_rot, Bool.eq_false_of_not_eq_true h0]; rfl⟩
  refine ⟨i, hi, halt.sameCycle_of_dartCircle_eq (k := true) hi ?_ ?_⟩
  · rw [show i + 2 = i + 1 + 1 by rw [add_assoc]; rfl, D.isOver_rot, D.isOver_rot, hi]
    rfl
  · have hp := D.sym2_dartCircle_opp (fun _ => false) v i
    rw [h] at hp
    rcases Sym2.eq_iff.1 hp with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> exact ha.trans hb.symm

/-- The corners at a dart and at the next dart of its crossing lie in different faces. -/
theorem not_sameCycle_add_one (halt : D.IsAlternating) (d : D.Dart) :
    ¬ (D.rotPerm * D.edgePerm).SameCycle d (d.1, d.2 + 1) := fun h => by
  have h' := halt.isOver_eq_of_sameCycle (show D.nextCorner.SameCycle d (D.rot d) from h)
  rw [isOver_rot_eq_not] at h'
  revert h'
  cases D.isOver d <;> decide

/-- The `A`-smoothing of a crossing of an alternating code at which the two arcs of the all-`A`
state lie on one circle has as many pieces as the code, components without crossings included. -/
theorem numPieces_add_loops_resolve_false (halt : D.IsAlternating) {v : D.Crossing}
    (h : D.dartCircle (fun _ => false) (v, 0) = D.dartCircle (fun _ => false) (v, 2)) :
    (D.resolve v false).numPieces + (D.resolve v false).loops = D.numPieces + D.loops := by
  set s := Function.update (fun _ => true : D.State) v false
  have hs : s v = false := Function.update_self ..
  have hup : Function.update s v true = fun _ => true :=
    (Function.update_idem _ _ _).trans (Function.update_eq_self_iff.2 rfl)
  have hA : (D.resolve v false).numCircles (fun _ => false) = D.numCircles (fun _ => false) := by
    rw [numCircles_resolve_const]
    congr 1
    exact Function.update_eq_self_iff.2 rfl
  have hB : (D.resolve v false).numCircles (fun _ => true) = D.numCircles s :=
    numCircles_resolve_const v false true
  have hlt : D.numCircles s < D.numCircles (fun _ => true) := by
    rw [← hup]
    exact (D.numCircles_update_lt_iff s v hs).2.2 (halt.dartCircle_eq_of_allFalse h hs)
  have hsplit := D.numCircles_update_not s v
  rw [hs, Bool.not_false, hup] at hsplit
  have hsum := halt.numCircles_add_numCircles D.isPlanar
  have hsum' := (halt.resolve v false).numCircles_add_numCircles (D.resolve v false).isPlanar
  have hn := numCrossings_resolve_add_one D v false
  rcases hsplit with ⟨-, e⟩ | ⟨-, e | e⟩ <;> omega

end IsAlternating

end PD

end Diagram

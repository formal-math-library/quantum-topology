/-
A code with one crossing more of which two saddle-related codes are the resolutions.
-/
import Canon.Lemmas.Diagram.InsertCrossing
import Canon.Lemmas.Diagram.SaddleBraid.Curl
import Canon.Lemmas.Diagram.SaddleBraid.Marking
import Canon.Lemmas.Diagram.SaddleBraid.Parity

/-!
# The crossing of a saddle, oriented

Let the directions of a code `Q` alternate around the crossing `c` and pass straight on at the
others.  With a further crossing between the arcs at two neighbouring darts `(c, k)` and
`(c, k + 1)` the code gets directions that pass straight on everywhere.  It is then the smoothing
of `c` that joins `(c, k + 1)` to `(c, k + 2)` subdivided at its two arcs, and the oriented
smoothing of the old crossing in it is the other smoothing of `c` with a curl.

## Main definitions

* `Diagram.PD.sideCrossing`: the code with the further crossing.

## Main results

* `Diagram.PD.exists_joinedSide`: the side at which the two arcs of the subdivided smoothing do not
  separate it.
* `Diagram.PD.exists_crossing_marking`: the diagrams of the two smoothings of the old crossing.
-/

open scoped Manifold

namespace Diagram

namespace PD

variable (Q : PD) (c : Q.Crossing) (k : ZMod 4)

/-- The code with a further crossing between the arcs at the darts `(c, k + 1)` and `(c, k)`, the
strand through `(c, k)` being over at it exactly if it is over at `c`. -/
abbrev sideCrossing : PD :=
  Q.insertCrossing (c, k + 1) (c, k) (Q.isOver (c, k))
    (fun e => (by decide : ∀ i : ZMod 4, i + 1 ≠ i) k (congrArg Prod.snd e))
    fun g hg => by
      have h := hg (Q.edge (c, k))
      rwa [Q.edge_edge] at h

variable {Q c k}

/-- The over strands at a crossing seen from the dart `k`. -/
theorem isOver_side (Q : PD) (c : Q.Crossing) (k : ZMod 4) :
    Q.isOver (c, k + 1) = !Q.isOver (c, k) ∧ Q.isOver (c, k + 2) = Q.isOver (c, k) ∧
      Q.isOver (c, k + 3) = !Q.isOver (c, k) := by
  have h1 := Q.isOver_rot c k
  have h2 := Q.isOver_rot c (k + 1)
  have h3 := Q.isOver_rot c (k + 2)
  rw [show k + 1 + 1 = k + 2 by ring, h1, Bool.not_not] at h2
  rw [show k + 2 + 1 = k + 3 by ring, h2] at h3
  exact ⟨h1, h2, h3⟩

/-- The two smoothings of a crossing seen from the dart `k`. -/
theorem smooth_side (Q : PD) (c : Q.Crossing) (k : ZMod 4) :
    (Q.smooth (fun _ => !Q.isOver (c, k)) (c, k) = (c, k + 3) ∧
      Q.smooth (fun _ => !Q.isOver (c, k)) (c, k + 1) = (c, k + 2) ∧
      Q.smooth (fun _ => !Q.isOver (c, k)) (c, k + 2) = (c, k + 1) ∧
      Q.smooth (fun _ => !Q.isOver (c, k)) (c, k + 3) = (c, k)) ∧
    Q.smooth (fun _ => Q.isOver (c, k)) (c, k) = (c, k + 1) ∧
      Q.smooth (fun _ => Q.isOver (c, k)) (c, k + 1) = (c, k) ∧
      Q.smooth (fun _ => Q.isOver (c, k)) (c, k + 2) = (c, k + 3) ∧
      Q.smooth (fun _ => Q.isOver (c, k)) (c, k + 3) = (c, k + 2) := by
  obtain ⟨h1, h2, h3⟩ := isOver_side Q c k
  have key : ∀ j : ZMod 4, j - 1 = j + 3 ∧ j + 1 + 1 = j + 2 ∧ j + 2 - 1 = j + 1 ∧
      j + 3 + 1 = j ∧ j + 1 - 1 = j ∧ j + 2 + 1 = j + 3 ∧ j + 3 - 1 = j + 2 := by decide
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := key k
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> unfold smooth <;>
    simp [h1, h2, h3, e1, e2, e3, e4, e5, e6, e7]

/-- The four darts at a crossing seen from the dart `k`. -/
theorem dart_cases_side (k j : ZMod 4) : j = k ∨ j = k + 1 ∨ j = k + 2 ∨ j = k + 3 :=
  (by decide : ∀ k j : ZMod 4, j = k ∨ j = k + 1 ∨ j = k + 2 ∨ j = k + 3) k j

variable {out : Q.Dart → Bool}

/-- **The side of the further crossing.** -/
theorem exists_joinedSide (hedge : ∀ d, out (Q.edge d) = !out d)
    (hopp : ∀ d, d.1 ≠ c → out (Q.opp d) = !out d) (hnd : ∀ j, (Q.edge (c, j)).1 ≠ c)
    (halt : ∀ j, out (c, j + 1) = !out (c, j)) :
    ∃ k : ZMod 4,
      Relation.EqvGen (Q.AdjacentOff c) (Q.edge (c, k)).1 (Q.edge (c, k + 3)).1 ∧
        Relation.EqvGen (Q.AdjacentOff c) (Q.edge (c, k + 2)).1 (Q.edge (c, k + 1)).1 := by
  rcases joined_off_crossing hedge hopp hnd halt with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨1, ?_, ?_⟩
    · rw [show (1 : ZMod 4) + 3 = 0 from rfl]
      exact Relation.EqvGen.symm _ _ h1
    · rw [show (1 : ZMod 4) + 2 = 3 from rfl, show (1 : ZMod 4) + 1 = 2 from rfl]
      exact Relation.EqvGen.symm _ _ h2
  · refine ⟨0, ?_, ?_⟩
    · rw [zero_add]
      exact h1
    · rw [zero_add, zero_add]
      exact h2

/-- Crossings joined off `c` are joined in a smoothing of `c` by arcs that are kept. -/
theorem eqvGen_resolve (b : Bool) {u v : Q.Crossing} (h : Relation.EqvGen (Q.AdjacentOff c) u v) :
    u = v ∨ ∃ (hu : u ≠ c) (hv : v ≠ c),
      Relation.EqvGen (fun p p' : (Q.resolve c b).Crossing => ∃ a : (Q.resolve c b).Dart,
        a.1 = p ∧ ((Q.resolve c b).edge a).1 = p' ∧ (Q.edge (Q.resolveDart c b a)).1 ≠ c)
        (unskip c u hu) (unskip c v hv) := by
  induction h with
  | refl u => exact Or.inl rfl
  | symm u v _ ih =>
    rcases ih with e | ⟨hu, hv, e⟩
    exacts [Or.inl e.symm, Or.inr ⟨hv, hu, Relation.EqvGen.symm _ _ e⟩]
  | trans u v w _ _ ih ih' =>
    rcases ih with rfl | ⟨hu, hv, e⟩
    · exact ih'
    rcases ih' with rfl | ⟨_, hw, e'⟩
    exacts [Or.inr ⟨hu, hv, e⟩, Or.inr ⟨hu, hw, Relation.EqvGen.trans _ _ _ e e'⟩]
  | rel u v h =>
    obtain ⟨a, rfl, rfl, h1, h2⟩ := h
    refine Or.inr ⟨h1, h2, Relation.EqvGen.rel _ _ ⟨(unskip c a.1 h1, a.2), rfl, ?_, ?_⟩⟩
    · apply skip_injective c
      rw [skip_unskip]
      have e := Q.resolveDart_edge c b (unskip c a.1 h1, a.2)
      have hd : Q.resolveDart c b (unskip c a.1 h1, a.2) = a := Prod.ext (skip_unskip c _ h1) rfl
      rw [hd, Q.resolveEdge_of_ne c b a h1 h2] at e
      exact congrArg Prod.fst e
    · rw [show Q.resolveDart c b (unskip c a.1 h1, a.2) = a from
        Prod.ext (skip_unskip c _ h1) rfl]
      exact h2

/-- A crossing whose arcs all leave it closes no circle when it is smoothed. -/
theorem resolveLoops_eq_zero (hnd : ∀ j, (Q.edge (c, j)).1 ≠ c) (b : Bool) :
    Q.resolveLoops c b = 0 := by
  have h : ∀ j w, w.1 = c → Q.edge (c, j) ≠ w := fun j w hw e => hnd j (e ▸ hw)
  unfold resolveLoops
  rw [if_neg (h 0 _ (Q.smooth_fst _ _)), if_neg (h 2 _ (Q.smooth_fst _ _)),
    if_neg fun e => hnd 0 e.1]

/-- **The orientation of the code with the further crossing.** -/
theorem exists_sideOrientation (hedge : ∀ d, out (Q.edge d) = !out d)
    (hopp : ∀ d, d.1 ≠ c → out (Q.opp d) = !out d) (hnd : ∀ j, (Q.edge (c, j)).1 ≠ c)
    (halt : ∀ j, out (c, j + 1) = !out (c, j)) :
    ∃ o : (Q.sideCrossing c k).Orientation,
      (∀ d : Q.Dart, d.1 ≠ c → o.out (liftDart d) = out d) ∧
      o.out (liftDart (c, k)) = !out (c, k) ∧ o.out (liftDart (c, k + 2)) = out (c, k) ∧
      o.out (liftDart (c, k + 1)) = out (c, k) ∧
      o.out (liftDart (c, k + 3)) = !out (c, k) := by
  have key : ∀ j : ZMod 4, j + 2 = j + 1 + 1 ∧ j + 3 = j + 2 + 1 := by decide
  have a1 := halt k
  have a2 : out (c, k + 2) = out (c, k) := by rw [(key k).1, halt, a1, Bool.not_not]
  have a3 : out (c, k + 3) = !out (c, k) := by rw [(key k).2, halt, a2]
  let F : (Q.sideCrossing c k).Dart → Bool := fun d =>
    Fin.lastCases (motive := fun _ => Bool)
      (out (c, if d.2 = 0 ∨ d.2 = 3 then k + 1 else k))
      (fun c' => if c' = c ∧ (d.2 = k ∨ d.2 = k + 1) then !out (c', d.2) else out (c', d.2)) d.1
  have FL : ∀ d : Q.Dart, F (liftDart d) =
      if d.1 = c ∧ (d.2 = k ∨ d.2 = k + 1) then !out d else out d := fun d => by
    simp [F, liftDart]
  have FO : ∀ d : Q.Dart, d.1 ≠ c → F (liftDart d) = out d := fun d hd => by
    rw [FL, if_neg fun e => hd e.1]
  have FN : ∀ i : ZMod 4, F (Fin.last _, i) = out (c, if i = 0 ∨ i = 3 then k + 1 else k) :=
    fun i => by simp [F]
  have ne1 : ∀ j : ZMod 4, j + 1 ≠ j ∧ j + 2 ≠ j ∧ j + 2 ≠ j + 1 ∧ j + 3 ≠ j ∧ j + 3 ≠ j + 1 := by
    decide
  obtain ⟨n1, n2, n3, n4, n5⟩ := ne1 k
  have Fk : F (liftDart (c, k)) = !out (c, k) := by rw [FL, if_pos ⟨rfl, Or.inl rfl⟩]
  have Fk1 : F (liftDart (c, k + 1)) = out (c, k) := by
    rw [FL, if_pos ⟨rfl, Or.inr rfl⟩, a1, Bool.not_not]
  have Fk2 : F (liftDart (c, k + 2)) = out (c, k) := by rw [FL, if_neg (by simp [n2, n3]), a2]
  have Fk3 : F (liftDart (c, k + 3)) = !out (c, k) := by rw [FL, if_neg (by simp [n4, n5]), a3]
  refine ⟨⟨F, fun d => ?_, fun d => ?_, fun _ => false⟩, FO, Fk, Fk2, Fk1, Fk3⟩
  · rcases exists_liftDart_or_last d with ⟨d, rfl⟩ | ⟨i, rfl⟩
    · by_cases h1 : d = (c, k + 1)
      · rw [h1, insertCrossing_edge_left, FN, if_pos (Or.inl rfl), Fk1, a1]
      by_cases h2 : d = (c, k)
      · rw [h2, insertCrossing_edge_right, FN, if_neg (by decide), Fk, Bool.not_not]
      have hd : F (liftDart d) = out d := by
        rw [FL, if_neg]
        rintro ⟨e, e' | e'⟩
        exacts [h2 (Prod.ext e e'), h1 (Prod.ext e e')]
      rw [hd, insertCrossing_edge_liftDart _ _ _ _ _ _ h1 h2]
      split_ifs with h3 h4
      · rw [FN, if_pos (Or.inr rfl), ← hedge, h3]
      · rw [FN, if_neg (by decide), ← hedge, h4]
      · rw [FL, if_neg, hedge]
        rintro ⟨e, e' | e'⟩
        exacts [h4 (Prod.ext e e'), h3 (Prod.ext e e')]
    · have hx : Q.edge (c, k + 1) ≠ (c, k) := fun e => hnd _ (congrArg Prod.fst e)
      have hy : Q.edge (c, k) ≠ (c, k + 1) := fun e => hnd _ (congrArg Prod.fst e)
      rcases (by decide : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) i with
        rfl | rfl | rfl | rfl
      · rw [insertCrossing_edge_last_zero, FN, if_pos (Or.inl rfl), Fk1, a1, Bool.not_not]
      · rw [insertCrossing_edge_last_one, FN, if_neg (by decide), Fk]
      · rw [insertCrossing_edge_last_two, if_neg hy, FN, if_neg (by decide), FO _ (hnd _), hedge]
      · rw [insertCrossing_edge_last_three, if_neg hx, FN, if_pos (Or.inr rfl), FO _ (hnd _),
          hedge]
  · rcases exists_liftDart_or_last d with ⟨⟨c', j⟩, rfl⟩ | ⟨i, rfl⟩
    · show F (liftDart (c', j + 2)) = !F (liftDart (c', j))
      by_cases hc : c' = c
      · subst hc
        rcases dart_cases_side k j with eJ | eJ | eJ | eJ <;> subst j
        · rw [Fk2, Fk, Bool.not_not]
        · rw [show k + 1 + 2 = k + 3 by ring, Fk3, Fk1]
        · rw [show k + 2 + 2 = k from (by decide : ∀ j : ZMod 4, j + 2 + 2 = j) k, Fk, Fk2]
        · rw [show k + 3 + 2 = k + 1 from (by decide : ∀ j : ZMod 4, j + 3 + 2 = j + 1) k, Fk1,
            Fk3, Bool.not_not]
      · rw [FO _ hc, FO _ hc]
        exact hopp (c', j) hc
    · show F (Fin.last _, i + 2) = !F (Fin.last _, i)
      rw [FN, FN]
      rcases (by decide : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) i with
        rfl | rfl | rfl | rfl <;> simp +decide [a1]

/-- **The smoothing subdivided.**  The code with the further crossing is the smoothing of `c`
that joins `(c, k + 1)` to `(c, k + 2)`, subdivided at its two arcs. -/
theorem exists_sideSubdivision (hedge : ∀ d, out (Q.edge d) = !out d)
    (hnd : ∀ j, (Q.edge (c, j)).1 ≠ c) (halt : ∀ j, out (c, j + 1) = !out (c, j))
    (hk : Relation.EqvGen (Q.AdjacentOff c) (Q.edge (c, k)).1 (Q.edge (c, k + 3)).1 ∧
      Relation.EqvGen (Q.AdjacentOff c) (Q.edge (c, k + 2)).1 (Q.edge (c, k + 1)).1)
    (o : (Q.resolve c (!Q.isOver (c, k))).Orientation)
    (ho : ∀ u, o.out u = out (Q.resolveDart c _ u)) (oX : (Q.sideCrossing c k).Orientation)
    (hoX : ∀ d : Q.Dart, d.1 ≠ c → oX.out (liftDart d) = out d) :
    ∃ (d : Bool → (Q.resolve c (!Q.isOver (c, k))).Dart)
      (z : Bool → Bool → (Q.sideCrossing c k).Dart),
      IsSubdivision o oX (fun u => (skip c u).castSucc) d z (!Q.isOver (c, k)) ∧
      ∀ b, Relation.EqvGen (fun p p' => ∃ a, a.1 = p ∧
          ((Q.resolve c (!Q.isOver (c, k))).edge a).1 = p' ∧
            ∀ b, a ≠ d b ∧ a ≠ (Q.resolve c (!Q.isOver (c, k))).edge (d b))
        (d b).1 ((Q.resolve c (!Q.isOver (c, k))).edge (d b)).1 := by
  obtain ⟨⟨s0, s1, s2, s3⟩, -⟩ := smooth_side Q c k
  obtain ⟨v1, v2, v3⟩ := isOver_side Q c k
  have key : ∀ j : ZMod 4, j + 2 = j + 1 + 1 ∧ j + 3 = j + 2 + 1 ∧ j + 2 + 2 = j ∧
      j + 1 + 2 = j + 3 ∧ j + 3 + 2 = j + 1 := by decide
  obtain ⟨q2, q3, q22, q12, q32⟩ := key k
  have a1 := halt k
  have a2 : out (c, k + 2) = out (c, k) := by rw [q2, halt, a1, Bool.not_not]
  have a3 : out (c, k + 3) = !out (c, k) := by rw [q3, halt, a2]
  -- the darts of the smoothing at the far ends of the arcs at `c`
  let e : ZMod 4 → (Q.resolve c (!Q.isOver (c, k))).Dart := fun j =>
    (unskip c (Q.edge (c, j)).1 (hnd j), (Q.edge (c, j)).2)
  have he : ∀ j, Q.resolveDart c (!Q.isOver (c, k)) (e j) = Q.edge (c, j) := fun j =>
    Prod.ext (skip_unskip c _ (hnd j)) rfl
  have hee : ∀ j j', Q.smooth (fun _ => !Q.isOver (c, k)) (c, j) = (c, j') →
      (Q.resolve c (!Q.isOver (c, k))).edge (e j) = e j' := by
    intro j j' hs
    have h := Q.resolveDart_edge c (!Q.isOver (c, k)) (e j)
    rw [he, Q.resolveEdge_of_edge c _ _ (hnd j) (by rw [Q.edge_edge])
      (by rw [Q.edge_edge, hs]; exact hnd j'), Q.edge_edge, hs, ← he j'] at h
    exact Prod.ext (skip_injective c (congrArg Prod.fst h)) (congrArg Prod.snd h :)
  have hein : ∀ j, o.out (e j) = !out (c, j) := fun j => by rw [ho, he, hedge]
  have heinj : ∀ j j', e j = e j' → j = j' := fun j j' h => by
    have h' := congrArg (Q.resolveDart c (!Q.isOver (c, k))) h
    rw [he, he] at h'
    exact congrArg Prod.snd (Q.edgePerm.injective h')
  have ne1 : ∀ j : ZMod 4, j + 2 ≠ j ∧ j + 3 ≠ j + 1 := by decide
  have hlast : ∀ a : (Q.resolve c (!Q.isOver (c, k))).Crossing,
      (Fin.last Q.numCrossings) ≠ (skip c a).castSucc := fun a => (Fin.castSucc_ne_last _).symm
  have hc : ∀ a : (Q.resolve c (!Q.isOver (c, k))).Crossing,
      c.castSucc ≠ (skip c a).castSucc := fun a h => skip_ne c a (Fin.castSucc_inj.1 h).symm
  -- the arcs at `c` and at the further crossing
  have hx : Q.edge (c, k + 1) ≠ (c, k) := fun h => hnd _ (congrArg Prod.fst h)
  have hy : Q.edge (c, k) ≠ (c, k + 1) := fun h => hnd _ (congrArg Prod.fst h)
  have hXe : ∀ j, (Q.sideCrossing c k).edge (liftDart (Q.edge (c, j))) =
      if j = k + 1 then (Fin.last _, 3) else if j = k then (Fin.last _, 2)
        else liftDart (c, j) := fun j => by
    rw [insertCrossing_edge_liftDart _ _ _ _ _ _ (fun h => hnd j (congrArg Prod.fst h))
      (fun h => hnd j (congrArg Prod.fst h)), Q.edge_edge]
    simp
  have hXc : ∀ j, j ≠ k → j ≠ k + 1 →
      (Q.sideCrossing c k).edge (liftDart (c, j)) = liftDart (Q.edge (c, j)) := fun j h0 h1 => by
    rw [insertCrossing_edge_liftDart _ _ _ _ _ _ (fun h => h1 (congrArg Prod.snd h))
      (fun h => h0 (congrArg Prod.snd h)), if_neg fun h => hnd j (congrArg Prod.fst h),
      if_neg fun h => hnd j (congrArg Prod.fst h)]
  have hX0 : (Q.sideCrossing c k).edge (Fin.last _, 0) = liftDart (c, k + 1) :=
    insertCrossing_edge_last_zero _ _ _ _ _ _
  have hX1 : (Q.sideCrossing c k).edge (Fin.last _, 1) = liftDart (c, k) :=
    insertCrossing_edge_last_one _ _ _ _ _ _
  have hX2 : (Q.sideCrossing c k).edge (Fin.last _, 2) = liftDart (Q.edge (c, k)) := by
    rw [insertCrossing_edge_last_two, if_neg hy]
  have hX3 : (Q.sideCrossing c k).edge (Fin.last _, 3) = liftDart (Q.edge (c, k + 1)) := by
    rw [insertCrossing_edge_last_three, if_neg hx]
  have hXx : (Q.sideCrossing c k).edge (liftDart (c, k + 1)) = (Fin.last _, 0) :=
    insertCrossing_edge_left _ _ _ _ _ _
  have hXy : (Q.sideCrossing c k).edge (liftDart (c, k)) = (Fin.last _, 1) :=
    insertCrossing_edge_right _ _ _ _ _ _
  have hlift : ∀ j, (((fun u => (skip c u).castSucc) (e j).1, (e j).2) :
      (Q.sideCrossing c k).Dart) = liftDart (Q.edge (c, j)) := fun j => congrArg liftDart (he j)
  have oL : ∀ j, (Q.sideCrossing c k).opp (liftDart (c, j)) = liftDart (c, j + 2) := fun j => rfl
  have oN : ∀ i, (Q.sideCrossing c k).opp (Fin.last _, i) = (Fin.last _, i + 2) := fun i => rfl
  have hVN : ∀ i, (Q.sideCrossing c k).isOver (Fin.last _, i) =
      (decide (i = 1 ∨ i = 3) == Q.isOver (c, k)) := insertCrossing_isOver_last _ _ _ _ _ _
  have hVL : ∀ w, (Q.sideCrossing c k).isOver (liftDart w) = Q.isOver w :=
    insertCrossing_isOver_liftDart _ _ _ _ _ _
  -- the entering darts of the two arcs
  obtain ⟨jA, jB, hj⟩ : ∃ jA jB, (out (c, k) = false ∧ jA = k + 2 ∧ jB = k) ∨
      (out (c, k) = true ∧ jA = k + 1 ∧ jB = k + 3) := by
    cases h : out (c, k)
    · exact ⟨_, _, Or.inl ⟨rfl, rfl, rfl⟩⟩
    · exact ⟨_, _, Or.inr ⟨rfl, rfl, rfl⟩⟩
  obtain ⟨jA', jB', hA, hB, hA'⟩ : ∃ jA' jB', (Q.resolve c (!Q.isOver (c, k))).edge (e jA) = e jA' ∧
      (Q.resolve c (!Q.isOver (c, k))).edge (e jB) = e jB' ∧
        ((jA = k + 2 ∧ jA' = k + 1) ∨ (jA = k + 1 ∧ jA' = k + 2)) ∧
        ((jB = k ∧ jB' = k + 3) ∨ (jB = k + 3 ∧ jB' = k)) := by
    rcases hj with ⟨-, eA, eB⟩ | ⟨-, eA, eB⟩ <;> subst jA jB
    · exact ⟨_, _, hee _ _ s2, hee _ _ s0, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨_, _, hee _ _ s1, hee _ _ s3, Or.inr ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩
  let d : Bool → (Q.resolve c (!Q.isOver (c, k))).Dart := fun b => bif b then e jA else e jB
  let z : Bool → Bool → (Q.sideCrossing c k).Dart := fun b i =>
    bif b then
      bif out (c, k) then bif i then liftDart (c, k) else (Fin.last _, 3)
      else bif i then (Fin.last _, 1) else liftDart (c, k + 2)
    else
      bif out (c, k) then bif i then (Fin.last _, 0) else liftDart (c, k + 3)
      else bif i then liftDart (c, k + 1) else (Fin.last _, 2)
  refine ⟨d, z, ⟨fun a b h => skip_injective c (Fin.castSucc_inj.1 h), fun a => ?_, fun a => ?_,
    fun a ha hne => ?_, ?_, ?_, fun b i a => ?_, fun b i => ?_, fun w hw => ?_⟩, ?_⟩
  · rw [ho]
    exact hoX (skip c a.1, a.2) (skip_ne c a.1)
  · exact insertCrossing_isOver_liftDart _ _ _ _ _ _ (skip c a.1, a.2)
  · rw [ho] at ha
    show (Q.sideCrossing c k).edge (liftDart (Q.resolveDart c _ a)) =
      liftDart (Q.resolveDart c _ ((Q.resolve c (!Q.isOver (c, k))).edge a))
    have hac : (Q.resolveDart c (!Q.isOver (c, k)) a).1 ≠ c := skip_ne c a.1
    by_cases hec : (Q.edge (Q.resolveDart c (!Q.isOver (c, k)) a)).1 = c
    · exfalso
      obtain ⟨j, hj'⟩ : ∃ j, Q.edge (Q.resolveDart c (!Q.isOver (c, k)) a) = (c, j) :=
        ⟨_, Prod.ext hec rfl⟩
      have hej : a = e j := by
        have h1 : Q.resolveDart c (!Q.isOver (c, k)) a =
            Q.resolveDart c (!Q.isOver (c, k)) (e j) := by
          rw [he, ← hj', Q.edge_edge]
        exact Prod.ext (skip_injective c (congrArg Prod.fst h1)) (congrArg Prod.snd h1 :)
      have hout : out (c, j) = false := by rw [← hj', hedge, ha]; rfl
      have hmem : j = jA ∨ j = jB := by
        rcases hj with ⟨hk0, eA, eB⟩ | ⟨hk0, eA, eB⟩ <;> subst jA jB <;>
          rcases dart_cases_side k j with eJ | eJ | eJ | eJ <;> subst j <;>
          first
            | exact Or.inl rfl
            | exact Or.inr rfl
            | (simp [a1, a2, a3, hk0] at hout)
      rcases hmem with rfl | rfl
      exacts [hne true hej.symm, hne false hej.symm]
    · rw [Q.resolveDart_edge, Q.resolveEdge_of_ne c _ _ hac hec,
        insertCrossing_edge_liftDart _ _ _ _ _ _ (fun h => hac (congrArg Prod.fst h))
          (fun h => hac (congrArg Prod.fst h)), if_neg fun h => hec (congrArg Prod.fst h),
        if_neg fun h => hec (congrArg Prod.fst h)]
  · intro b
    have hn : k + 2 ≠ k + 1 ∧ k + 2 ≠ k ∧ k + 3 ≠ k + 1 ∧ k + 3 ≠ k ∧ k + 1 ≠ k ∧ k ≠ k + 1 :=
      (by decide : ∀ j : ZMod 4,
        j + 2 ≠ j + 1 ∧ j + 2 ≠ j ∧ j + 3 ≠ j + 1 ∧ j + 3 ≠ j ∧ j + 1 ≠ j ∧ j ≠ j + 1) k
    obtain ⟨n1, n2, n3, n4, n5, n6⟩ := hn
    rcases hj with ⟨hk0, eA, eB⟩ | ⟨hk0, eA, eB⟩ <;> subst jA jB <;>
      (first | rw [hee _ _ s2] at hA | rw [hee _ _ s1] at hA) <;>
      cases b <;> refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp -proj only [d, z, hk0, cond_true, cond_false]
    · rw [hein, hk0]; rfl
    · rw [hlift, hXe, if_neg n6, if_pos rfl]
    · rw [oN, show (2 : ZMod 4) + 2 = 0 from rfl, hX0]
    · rw [hee _ _ s0, hlift, oL, q12, hXc _ n4 n3]
    · rw [hein, a2, hk0]; rfl
    · rw [hlift, hXe, if_neg n1, if_neg n2]
    · rw [oL, q22, hXy]
    · rw [hee _ _ s2, hlift, oN, show (1 : ZMod 4) + 2 = 3 from rfl, hX3]
    · rw [hein, a3, hk0]; rfl
    · rw [hlift, hXe, if_neg n3, if_neg n4]
    · rw [oL, q32, hXx]
    · rw [hee _ _ s3, hlift, oN, show (0 : ZMod 4) + 2 = 2 from rfl, hX2]
    · rw [hein, a1, hk0]; rfl
    · rw [hlift, hXe, if_pos rfl]
    · rw [oN, show (3 : ZMod 4) + 2 = 1 from rfl, hX1]
    · rw [hee _ _ s1, hlift, oL, hXc _ n2 n1]
  · intro h
    have h' : jB = jA := heinj _ _ h
    rcases hj with ⟨-, eA, eB⟩ | ⟨-, eA, eB⟩ <;> rw [eA, eB] at h'
    exacts [(ne1 k).1 h'.symm, (ne1 k).2 h']
  · intro h
    cases b <;> cases i <;> cases hk0 : out (c, k) <;>
      simp only [z, hk0, cond_true, cond_false] at h <;>
      first | exact hlast a h | exact hc a h
  · cases b <;> cases i <;> cases hk0 : out (c, k) <;>
      simp -proj only [z, hk0, cond_true, cond_false] <;>
      first
        | (rw [hVN]; cases hov : Q.isOver (c, k) <;>
            simp +decide)
        | (rw [hVL]; simp [v1, v2, v3])
  · obtain ⟨w1, j⟩ := w
    rcases exists_liftDart_or_last (w1, j) with ⟨⟨c', j'⟩, h⟩ | ⟨i, h⟩
    · have hcc : c' = c := by
        by_contra hc'
        refine hw (unskip c c' hc') ?_
        show w1 = _
        rw [skip_unskip]
        exact congrArg Prod.fst h
      subst c'
      rw [h]
      cases hk0 : out (c, k) <;> rcases dart_cases_side k j' with eJ | eJ | eJ | eJ <;> subst j'
      exacts [⟨true, false, Or.inr (by simp [z, hk0, oL, q22])⟩,
        ⟨false, true, Or.inl (by simp [z, hk0])⟩,
        ⟨true, false, Or.inl (by simp [z, hk0])⟩,
        ⟨false, true, Or.inr (by simp [z, hk0, oL, q12])⟩,
        ⟨true, true, Or.inl (by simp [z, hk0])⟩,
        ⟨false, false, Or.inr (by simp [z, hk0, oL, q32])⟩,
        ⟨true, true, Or.inr (by simp [z, hk0, oL])⟩,
        ⟨false, false, Or.inl (by simp [z, hk0])⟩]
    · rw [h]
      have t : (1 : ZMod 4) + 2 = 3 ∧ (3 : ZMod 4) + 2 = 1 ∧ (0 : ZMod 4) + 2 = 2 ∧
          (2 : ZMod 4) + 2 = 0 := by decide
      cases hk0 : out (c, k) <;>
        rcases (by decide : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) i with
          rfl | rfl | rfl | rfl
      exacts [⟨false, false, Or.inr (by simp [z, hk0, oN, t])⟩,
        ⟨true, true, Or.inl (by simp [z, hk0])⟩,
        ⟨false, false, Or.inl (by simp [z, hk0])⟩,
        ⟨true, true, Or.inr (by simp [z, hk0, oN, t])⟩,
        ⟨false, true, Or.inl (by simp [z, hk0])⟩,
        ⟨true, false, Or.inr (by simp [z, hk0, oN, t])⟩,
        ⟨false, true, Or.inr (by simp [z, hk0, oN, t])⟩,
        ⟨true, false, Or.inl (by simp [z, hk0])⟩]
  · intro b
    have conv : ∀ j j' : ZMod 4, Relation.EqvGen (Q.AdjacentOff c) (Q.edge (c, j)).1
        (Q.edge (c, j')).1 → Relation.EqvGen (fun p p' => ∃ a, a.1 = p ∧
          ((Q.resolve c (!Q.isOver (c, k))).edge a).1 = p' ∧
            ∀ b, a ≠ d b ∧ a ≠ (Q.resolve c (!Q.isOver (c, k))).edge (d b))
        (e j).1 (e j').1 := by
      intro j j' h
      rcases eqvGen_resolve (!Q.isOver (c, k)) h with hu | ⟨_, _, hu⟩
      · have : (e j).1 = (e j').1 := skip_injective c (by simp only [e, skip_unskip, hu])
        rw [this]
        exact Relation.EqvGen.refl _
      · refine Relation.EqvGen.mono ?_ _ _ hu
        rintro p p' ⟨a, h1, h2, h3⟩
        have hne : ∀ j, a ≠ e j := fun j h => h3 (by rw [h, he, Q.edge_edge])
        refine ⟨a, h1, h2, fun b => ?_⟩
        cases b <;> simp only [d, cond_true, cond_false, hA, hB] <;> exact ⟨hne _, hne _⟩
    obtain ⟨hA2, hB2⟩ := hA'
    cases b <;> simp only [show d true = e jA from rfl, show d false = e jB from rfl, hA, hB]
    · rcases hB2 with ⟨eB, eB'⟩ | ⟨eB, eB'⟩ <;> rw [eB, eB']
      exacts [conv _ _ hk.1, conv _ _ (Relation.EqvGen.symm _ _ hk.1)]
    · rcases hA2 with ⟨eA, eA'⟩ | ⟨eA, eA'⟩ <;> rw [eA, eA']
      exacts [conv _ _ hk.2, conv _ _ (Relation.EqvGen.symm _ _ hk.2)]

/-- A crossing with the two darts `k` and `k + 1` in different directions is smoothed with the
directions by the smoothing that joins these two. -/
theorem orientedState_side (D : PD) (o : D.Orientation) (c : D.Crossing) (k : ZMod 4)
    (h : o.out (c, k + 1) = !o.out (c, k)) : D.orientedState o c = D.isOver (c, k) := by
  have key : ∀ (f : ZMod 4 → Bool) (v : Bool), (∀ j, f (j + 2) = !f j) → ∀ k, f (k + 1) = !f k →
      ((f 0 == f 1) == v) = (decide (k = 1 ∨ k = 3) == v) := by decide
  rw [orientedState_apply, D.isOver_eq c k]
  exact key (fun j => o.out (c, j)) (D.oddOver c) (fun j => o.out_opp (c, j)) k h

/-- **The other smoothing with a curl.** -/
theorem exists_sideCurl (hnd : ∀ j, (Q.edge (c, j)).1 ≠ c) :
    ∃ (f : (Q.resolve c (Q.isOver (c, k))).Crossing →
        ((Q.sideCrossing c k).resolve c.castSucc (Q.isOver (c, k))).Crossing)
      (w : ((Q.sideCrossing c k).resolve c.castSucc (Q.isOver (c, k))).Crossing),
      ((Q.sideCrossing c k).resolve c.castSucc (Q.isOver (c, k))).ErasesVia [w]
        (Q.resolve c (Q.isOver (c, k))) f (fun _ => 0) ∧
      ((Q.sideCrossing c k).resolve c.castSucc (Q.isOver (c, k))).edge (w, 0) = (w, 1) ∧
      (∀ i, skip c.castSucc w = Fin.last _ ∧
        (Q.sideCrossing c k).resolveDart c.castSucc (Q.isOver (c, k)) (w, i) = (Fin.last _, i)) ∧
      (∀ a, (Q.sideCrossing c k).resolveDart c.castSucc (Q.isOver (c, k)) (f a.1, a.2) =
        liftDart (Q.resolveDart c (Q.isOver (c, k)) a)) ∧
      ∃ y, Q.resolveDart c (Q.isOver (c, k)) y = Q.edge (c, k) ∧
        Q.resolveDart c (Q.isOver (c, k)) ((Q.resolve c (Q.isOver (c, k))).edge y) =
          Q.edge (c, k + 1) ∧
        ((Q.sideCrossing c k).resolve c.castSucc (Q.isOver (c, k))).edge (w, 2) = (f y.1, y.2) ∧
        ((Q.sideCrossing c k).resolve c.castSucc (Q.isOver (c, k))).edge (w, 3) =
          (f ((Q.resolve c (Q.isOver (c, k))).edge y).1,
            ((Q.resolve c (Q.isOver (c, k))).edge y).2) ∧
        ∀ a, a ≠ y → a ≠ (Q.resolve c (Q.isOver (c, k))).edge y →
          ((Q.sideCrossing c k).resolve c.castSucc (Q.isOver (c, k))).edge (f a.1, a.2) =
            (f ((Q.resolve c (Q.isOver (c, k))).edge a).1,
              ((Q.resolve c (Q.isOver (c, k))).edge a).2) := by
  obtain ⟨-, s0, s1, s2, s3⟩ := smooth_side Q c k
  have hx : Q.edge (c, k + 1) ≠ (c, k) := fun h => hnd _ (congrArg Prod.fst h)
  have hy : Q.edge (c, k) ≠ (c, k + 1) := fun h => hnd _ (congrArg Prod.fst h)
  have hp : ∀ u : (Q.resolve c (Q.isOver (c, k))).Crossing,
      (skip c u).castSucc ≠ c.castSucc := fun u h => skip_ne c u (Fin.castSucc_inj.1 h)
  have hlast : Fin.last Q.numCrossings ≠ c.castSucc := (Fin.castSucc_ne_last c).symm
  let f : (Q.resolve c (Q.isOver (c, k))).Crossing →
      ((Q.sideCrossing c k).resolve c.castSucc (Q.isOver (c, k))).Crossing :=
    fun u => unskip c.castSucc (skip c u).castSucc (hp u)
  let w : ((Q.sideCrossing c k).resolve c.castSucc (Q.isOver (c, k))).Crossing :=
    unskip c.castSucc _ hlast
  have hw : ∀ i, skip c.castSucc w = Fin.last _ ∧
      (Q.sideCrossing c k).resolveDart c.castSucc (Q.isOver (c, k)) (w, i) = (Fin.last _, i) :=
    fun i => ⟨skip_unskip _ _ hlast, Prod.ext (skip_unskip _ _ hlast) rfl⟩
  have hf : ∀ a, (Q.sideCrossing c k).resolveDart c.castSucc (Q.isOver (c, k)) (f a.1, a.2) =
      liftDart (Q.resolveDart c (Q.isOver (c, k)) a) := fun a =>
    Prod.ext (skip_unskip _ _ (hp a.1)) rfl
  -- smoothing at the old crossing
  have hs : ∀ j j', Q.smooth (fun _ => Q.isOver (c, k)) (c, j) = (c, j') →
      (Q.sideCrossing c k).smooth (fun _ => Q.isOver (c, k)) (liftDart (c, j)) =
        liftDart (c, j') := by
    intro j j' h
    rw [← h]
    unfold smooth
    rw [show (Q.sideCrossing c k).isOver (liftDart (c, j)) = Q.isOver (c, j) from
      insertCrossing_isOver_liftDart _ _ _ _ _ _ _]
    split_ifs <;> rfl
  have hXy : (Q.sideCrossing c k).edge (liftDart (c, k)) = (Fin.last _, 1) :=
    insertCrossing_edge_right _ _ _ _ _ _
  have hX0 : (Q.sideCrossing c k).edge (Fin.last _, 0) = liftDart (c, k + 1) :=
    insertCrossing_edge_last_zero _ _ _ _ _ _
  have hX2 : (Q.sideCrossing c k).edge (Fin.last _, 2) = liftDart (Q.edge (c, k)) := by
    rw [insertCrossing_edge_last_two, if_neg hy]
  have hX3 : (Q.sideCrossing c k).edge (Fin.last _, 3) = liftDart (Q.edge (c, k + 1)) := by
    rw [insertCrossing_edge_last_three, if_neg hx]
  have hinjX := (Q.sideCrossing c k).resolveDart_injective c.castSucc (Q.isOver (c, k))
  let y : (Q.resolve c (Q.isOver (c, k))).Dart :=
    (unskip c (Q.edge (c, k)).1 (hnd k), (Q.edge (c, k)).2)
  have hy' : Q.resolveDart c (Q.isOver (c, k)) y = Q.edge (c, k) :=
    Prod.ext (skip_unskip c _ (hnd k)) rfl
  have hye : Q.resolveDart c (Q.isOver (c, k)) ((Q.resolve c (Q.isOver (c, k))).edge y) =
      Q.edge (c, k + 1) := by
    rw [Q.resolveDart_edge, hy', Q.resolveEdge_of_edge c _ _ (hnd k) (by rw [Q.edge_edge])
      (by rw [Q.edge_edge, s0]; exact hnd _), Q.edge_edge, s0]
  suffices main : ((Q.sideCrossing c k).resolve c.castSucc (Q.isOver (c, k))).edge (w, 0) =
      (w, 1) ∧
      ((Q.sideCrossing c k).resolve c.castSucc (Q.isOver (c, k))).edge (w, 2) = (f y.1, y.2) ∧
      ((Q.sideCrossing c k).resolve c.castSucc (Q.isOver (c, k))).edge (w, 3) =
        (f ((Q.resolve c (Q.isOver (c, k))).edge y).1,
          ((Q.resolve c (Q.isOver (c, k))).edge y).2) ∧
      ∀ a, a ≠ y → a ≠ (Q.resolve c (Q.isOver (c, k))).edge y →
        ((Q.sideCrossing c k).resolve c.castSucc (Q.isOver (c, k))).edge (f a.1, a.2) =
          (f ((Q.resolve c (Q.isOver (c, k))).edge a).1,
            ((Q.resolve c (Q.isOver (c, k))).edge a).2) by
    obtain ⟨g0, g2, g3, g⟩ := main
    refine ⟨f, w, erasesVia_of_curl_edges (fun u v h => ?_) (fun u h => ?_) (fun u hu => ?_) ?_
      (fun a => ?_) g0 g2 g3 g, g0, hw, hf, y, hy', hye, g2, g3, g⟩
    · have h' := congrArg (skip c.castSucc) h
      simp only [f, skip_unskip] at h'
      exact skip_injective c (Fin.castSucc_inj.1 h')
    · have h' := congrArg (skip c.castSucc) h
      simp only [f, w, skip_unskip] at h'
      exact Fin.castSucc_ne_last _ h'
    · obtain ⟨v, hv⟩ := Fin.exists_castSucc_eq.2 (fun h => hu (skip_injective c.castSucc
        (h.trans (skip_unskip _ _ hlast).symm)) : skip c.castSucc u ≠ Fin.last _)
      have hvc : v ≠ c := fun h => skip_ne c.castSucc u (by rw [← hv, h])
      refine ⟨unskip c v hvc, skip_injective c.castSucc ?_⟩
      simp only [f, skip_unskip]
      exact hv
    · show (Q.sideCrossing c k).loops + (Q.sideCrossing c k).resolveLoops c.castSucc _ =
        Q.loops + Q.resolveLoops c _
      rw [resolveLoops_eq_zero hnd, resolveLoops_eq_zero fun j h => ?_]
      revert h
      show ¬ ((Q.sideCrossing c k).edge (liftDart (c, j))).1 = c.castSucc
      by_cases h1 : j = k + 1
      · rw [h1, insertCrossing_edge_left]
        exact hlast
      by_cases h2 : j = k
      · rw [h2, hXy]
        exact hlast
      rw [insertCrossing_edge_liftDart _ _ _ _ _ _ (fun h => h1 (congrArg Prod.snd h))
        (fun h => h2 (congrArg Prod.snd h))]
      split_ifs with h3 h4
      exacts [hlast, hlast, fun h => hnd j (Fin.castSucc_inj.1 h)]
    · show (Q.sideCrossing c k).isOver
        ((Q.sideCrossing c k).resolveDart c.castSucc _ (f a.1, a.2)) = _
      rw [hf]
      exact insertCrossing_isOver_liftDart _ _ _ _ _ _ _
  refine ⟨?_, ?_, ?_, fun a ha ha' => ?_⟩
  · apply hinjX
    have hne : ((Q.sideCrossing c k).resolveDart c.castSucc (Q.isOver (c, k)) (w, 0)).1 ≠
        c.castSucc := skip_ne _ _
    rw [(Q.sideCrossing c k).resolveDart_edge, (hw 0).2, (hw 1).2]
    rw [(hw 0).2] at hne
    rw [(Q.sideCrossing c k).resolveEdge_of_edge _ _ _ hne (by rw [hX0]; rfl)
      (by rw [hX0, hs _ _ s1, hXy]; exact hlast), hX0, hs _ _ s1, hXy]
  · apply hinjX
    rw [(Q.sideCrossing c k).resolveDart_edge, (hw 2).2, hf, hy',
      (Q.sideCrossing c k).resolveEdge_of_ne _ _ _ hlast
      (by rw [hX2]; exact fun h => hnd k (Fin.castSucc_inj.1 h)), hX2]
  · apply hinjX
    rw [(Q.sideCrossing c k).resolveDart_edge, (hw 3).2, hf, hye,
      (Q.sideCrossing c k).resolveEdge_of_ne _ _ _ hlast
      (by rw [hX3]; exact fun h => hnd _ (Fin.castSucc_inj.1 h)), hX3]
  · apply hinjX
    rw [(Q.sideCrossing c k).resolveDart_edge, hf, hf, Q.resolveDart_edge]
    set d := Q.resolveDart c (Q.isOver (c, k)) a with hd
    have hdc : d.1 ≠ c := skip_ne c a.1
    have hdX : (liftDart d).1 ≠ c.castSucc := fun h => hdc (Fin.castSucc_inj.1 h)
    have hne : ∀ j, j = k ∨ j = k + 1 → Q.edge d ≠ (c, j) := by
      intro j hj he
      have hd' : d = Q.edge (c, j) := by rw [← he, Q.edge_edge]
      rcases hj with rfl | rfl
      · exact ha (Q.resolveDart_injective c _ (hd'.trans hy'.symm))
      · exact ha' (Q.resolveDart_injective c _ (hd'.trans hye.symm))
    have hXd : (Q.sideCrossing c k).edge (liftDart d) = liftDart (Q.edge d) := by
      rw [insertCrossing_edge_liftDart _ _ _ _ _ _ (fun h => hdc (congrArg Prod.fst h))
        (fun h => hdc (congrArg Prod.fst h)), if_neg (hne _ (Or.inr rfl)),
        if_neg (hne _ (Or.inl rfl))]
    by_cases hc : (Q.edge d).1 = c
    · obtain ⟨j, hj⟩ : ∃ j, Q.edge d = (c, j) := ⟨_, Prod.ext hc rfl⟩
      obtain ⟨j', hj', hjk⟩ : ∃ j', Q.smooth (fun _ => Q.isOver (c, k)) (c, j) = (c, j') ∧
          j' ≠ k ∧ j' ≠ k + 1 := by
        have n : k + 2 ≠ k ∧ k + 2 ≠ k + 1 ∧ k + 3 ≠ k ∧ k + 3 ≠ k + 1 :=
          (by decide : ∀ k : ZMod 4, k + 2 ≠ k ∧ k + 2 ≠ k + 1 ∧ k + 3 ≠ k ∧ k + 3 ≠ k + 1) k
        rcases dart_cases_side k j with e | e | e | e <;> subst j
        exacts [absurd hj (hne _ (Or.inl rfl)), absurd hj (hne _ (Or.inr rfl)),
          ⟨_, s2, n.2.2.1, n.2.2.2⟩, ⟨_, s3, n.1, n.2.1⟩]
      have hXj : (Q.sideCrossing c k).edge (liftDart (c, j')) = liftDart (Q.edge (c, j')) := by
        rw [insertCrossing_edge_liftDart _ _ _ _ _ _ (fun h => hjk.2 (congrArg Prod.snd h))
          (fun h => hjk.1 (congrArg Prod.snd h)), if_neg fun h => hnd _ (congrArg Prod.fst h),
          if_neg fun h => hnd _ (congrArg Prod.fst h)]
      rw [Q.resolveEdge_of_edge c _ _ hdc hc (by rw [hj, hj']; exact hnd _),
        (Q.sideCrossing c k).resolveEdge_of_edge _ _ _ hdX (by rw [hXd, hj]; rfl)
          (by rw [hXd, hj, hs _ _ hj', hXj]; exact fun h => hnd _ (Fin.castSucc_inj.1 h)),
        hXd, hj, hs _ _ hj', hXj, hj']
    · rw [Q.resolveEdge_of_ne c _ _ hdc hc, (Q.sideCrossing c k).resolveEdge_of_ne _ _ _ hdX
        (by rw [hXd]; exact fun h => hc (Fin.castSucc_inj.1 h)), hXd]


/-- **Two saddle-related codes as one crossing and its smoothing.**  Let both smoothings of `c`
be marked on diagrams, every dart of `Q` with a number on each of them, compatibly with the arcs
and with the smoothing.  Then the code with the further crossing is marked on a diagram of the
link of one smoothing and its oriented smoothing at `c` on a diagram of that of the other, and
the two numbers of a dart of the latter are those of one dart of `Q`. -/
theorem exists_crossing_marking {n₁ n₀ : ℕ} (hedge : ∀ d, out (Q.edge d) = !out d)
    (hopp : ∀ d, d.1 ≠ c → out (Q.opp d) = !out d) (hnd : ∀ j, (Q.edge (c, j)).1 ≠ c)
    (halt : ∀ j, out (c, j + 1) = !out (c, j))
    (hk : Relation.EqvGen (Q.AdjacentOff c) (Q.edge (c, k)).1 (Q.edge (c, k + 3)).1 ∧
      Relation.EqvGen (Q.AdjacentOff c) (Q.edge (c, k + 2)).1 (Q.edge (c, k + 1)).1)
    {comp₁ : Q.Dart → Fin n₁} {comp₀ : Q.Dart → Fin n₀}
    (h₁e : ∀ d, comp₁ (Q.edge d) = comp₁ d) (h₀e : ∀ d, comp₀ (Q.edge d) = comp₀ d)
    (h₁s : ∀ j, comp₁ (Q.smooth (fun _ => !Q.isOver (c, k)) (c, j)) = comp₁ (c, j))
    (h₀s : ∀ j, comp₀ (Q.smooth (fun _ => Q.isOver (c, k)) (c, j)) = comp₀ (c, j))
    {o₁ : (Q.resolve c (!Q.isOver (c, k))).Orientation}
    (ho₁ : ∀ u, o₁.out u = out (Q.resolveDart c _ u))
    {o₀ : (Q.resolve c (Q.isOver (c, k))).Orientation}
    (ho₀ : ∀ u, o₀.out u = out (Q.resolveDart c _ u))
    {D₁ : PlaneDiagram n₁} {par₁ : (Q.resolve c (!Q.isOver (c, k))).Dart → ℝ}
    (hm₁ : (Q.resolve c (!Q.isOver (c, k))).IsMarking o₁ D₁
      (fun u => comp₁ (Q.resolveDart c _ u)) par₁)
    {L₁ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
    (hL₁ : D₁.IsDiagramOf L₁)
    {D₀ : PlaneDiagram n₀} {par₀ : (Q.resolve c (Q.isOver (c, k))).Dart → ℝ}
    (hm₀ : (Q.resolve c (Q.isOver (c, k))).IsMarking o₀ D₀
      (fun u => comp₀ (Q.resolveDart c _ u)) par₀)
    {L₀ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
    (hL₀ : D₀.IsDiagramOf L₀) :
    ∃ (oX : (Q.sideCrossing c k).Orientation)
      (o' : ((Q.sideCrossing c k).resolve c.castSucc (Q.isOver (c, k))).Orientation)
      (D₁' : PlaneDiagram n₁) (C₁ : (Q.sideCrossing c k).Dart → Fin n₁)
      (q₁ : (Q.sideCrossing c k).Dart → ℝ) (D₀' : PlaneDiagram n₀)
      (C₀ : ((Q.sideCrossing c k).resolve c.castSucc (Q.isOver (c, k))).Dart → Fin n₀)
      (q₀ : ((Q.sideCrossing c k).resolve c.castSucc (Q.isOver (c, k))).Dart → ℝ),
      (Q.sideCrossing c k).orientedState oX c.castSucc = Q.isOver (c, k) ∧
      (∀ j, ((Q.sideCrossing c k).edge (c.castSucc, j)).1 ≠ c.castSucc) ∧
      (∀ u, o'.out u = oX.out ((Q.sideCrossing c k).resolveDart c.castSucc _ u)) ∧
      D₁'.IsDiagramOf L₁ ∧ (Q.sideCrossing c k).IsMarking oX D₁' C₁ q₁ ∧
      D₀'.IsDiagramOf L₀ ∧
        ((Q.sideCrossing c k).resolve c.castSucc (Q.isOver (c, k))).IsMarking o' D₀' C₀ q₀ ∧
      (∀ u, ∃ d : Q.Dart, C₁ ((Q.sideCrossing c k).resolveDart c.castSucc _ u) = comp₁ d ∧
        C₀ u = comp₀ d) ∧
      ∀ d : Q.Dart, d.1 ≠ c → ∃ u, C₁ ((Q.sideCrossing c k).resolveDart c.castSucc _ u) =
        comp₁ d ∧ C₀ u = comp₀ d := by
  classical
  obtain ⟨oX, hoX, ok, ok2, ok1, ok3⟩ := exists_sideOrientation (k := k) hedge hopp hnd halt
  obtain ⟨d, z, hsub, hjoin⟩ := exists_sideSubdivision hedge hnd halt hk o₁ ho₁ oX hoX
  obtain ⟨D₁', C₁, q₁, hL₁', hM₁, hC₁⟩ := hsub.exists_marking hm₁ hL₁ hjoin (by
    show Q.loops = Q.loops + Q.resolveLoops c _
    rw [resolveLoops_eq_zero hnd, add_zero])
  obtain ⟨f, w, hE, hcurl, hw, hf, y, hy, hye, h2, h3, hold⟩ := exists_sideCurl (k := k) hnd
  obtain ⟨⟨t0, t1, t2, t3⟩, s0, -⟩ := smooth_side Q c k
  have hlift : ∀ a : Q.Dart, a.1 ≠ c → C₁ (liftDart a) = comp₁ a := fun a ha => by
    have h := hC₁ (unskip c a.1 ha, a.2)
    have e : Q.resolveDart c (!Q.isOver (c, k)) (unskip c a.1 ha, a.2) = a :=
      Prod.ext (skip_unskip c _ ha) rfl
    rw [e] at h
    rw [← e]
    exact h.trans (congrArg comp₁ e.symm)
  -- the arcs at the further crossing
  have hXj : ∀ j, j ≠ k → j ≠ k + 1 →
      (Q.sideCrossing c k).edge (liftDart (c, j)) = liftDart (Q.edge (c, j)) := fun j h0 h1 => by
    rw [insertCrossing_edge_liftDart _ _ _ _ _ _ (fun h => h1 (congrArg Prod.snd h))
      (fun h => h0 (congrArg Prod.snd h)), if_neg fun h => hnd j (congrArg Prod.fst h),
      if_neg fun h => hnd j (congrArg Prod.fst h)]
  have hn : k + 2 ≠ k ∧ k + 2 ≠ k + 1 ∧ k + 3 ≠ k ∧ k + 3 ≠ k + 1 ∧ k + 2 + 2 = k ∧
      k + 3 + 2 = k + 1 :=
    (by decide : ∀ k : ZMod 4, k + 2 ≠ k ∧ k + 2 ≠ k + 1 ∧ k + 3 ≠ k ∧ k + 3 ≠ k + 1 ∧
      k + 2 + 2 = k ∧ k + 3 + 2 = k + 1) k
  obtain ⟨n2, n2', n3, n3', n22, n32⟩ := hn
  have hX2 : (Q.sideCrossing c k).edge (Fin.last _, 2) = liftDart (Q.edge (c, k)) := by
    rw [insertCrossing_edge_last_two, if_neg fun h => hnd _ (congrArg Prod.fst h)]
  have hX3 : (Q.sideCrossing c k).edge (Fin.last _, 3) = liftDart (Q.edge (c, k + 1)) := by
    rw [insertCrossing_edge_last_three, if_neg fun h => hnd _ (congrArg Prod.fst h)]
  have hX0 : (Q.sideCrossing c k).edge (Fin.last _, 0) = liftDart (c, k + 1) :=
    insertCrossing_edge_last_zero _ _ _ _ _ _
  have hX1 : (Q.sideCrossing c k).edge (Fin.last _, 1) = liftDart (c, k) :=
    insertCrossing_edge_last_one _ _ _ _ _ _
  have out1 : oX.out (Fin.last _, 1) = out (c, k) := by
    have h := oX.out_edge (Fin.last _, 1)
    rw [hX1, ok] at h
    revert h
    cases oX.out (Fin.last _, 1) <;> cases out (c, k) <;> simp
  have out0 : oX.out (Fin.last _, 0) = !out (c, k) := by
    have h := oX.out_edge (Fin.last _, 0)
    rw [hX0, ok1] at h
    rw [h, Bool.not_not]
  -- the numbers at the further crossing
  have hC1 : C₁ (Fin.last _, 1) = comp₁ (c, k + 1) := by
    rw [← hM₁.comp_edge (Fin.last _, 1), hX1, ← t2, h₁s, ← h₁e (c, k + 2), ← hlift _ (hnd _),
      ← hXj _ n2 n2', hM₁.comp_edge, ← hM₁.comp_opp (liftDart (c, k + 2))]
    exact congrArg (fun j => C₁ (liftDart (c, j))) n22.symm
  have hC0 : C₁ (Fin.last _, 0) = comp₁ (c, k) := by
    rw [← hM₁.comp_edge (Fin.last _, 0), hX0, ← t3, h₁s, ← h₁e (c, k + 3), ← hlift _ (hnd _),
      ← hXj _ n3 n3', hM₁.comp_edge, ← hM₁.comp_opp (liftDart (c, k + 3))]
    exact congrArg (fun j => C₁ (liftDart (c, j))) n32.symm
  have hs01 : comp₀ (c, k + 1) = comp₀ (c, k) := by rw [← s0, h₀s]
  -- the labels of the smoothed code
  let U := (Q.sideCrossing c k).resolveDart c.castSucc (Q.isOver (c, k))
  let old : (Q.resolve c (Q.isOver (c, k))).Dart → _ :=
    fun a => ((f a.1, a.2) : ((Q.sideCrossing c k).resolve c.castSucc (Q.isOver (c, k))).Dart)
  have hcases : ∀ u, (∃ a, u = old a) ∨ ∃ i, u = (w, i) := fun u => by
    by_cases hu : u.1 = w
    · exact Or.inr ⟨u.2, Prod.ext hu rfl⟩
    · obtain ⟨x, hx⟩ : ∃ x, f x = u.1 := by
        by_contra h
        push Not at h
        exact hu (List.mem_singleton.1 ((hE.2.2.1 u.1).2 h))
      exact Or.inl ⟨(x, u.2), Prod.ext hx.symm rfl⟩
  have holdinj : Function.Injective old := fun a b e =>
    Prod.ext (hE.2.1 (congrArg Prod.fst e :)) (congrArg Prod.snd e :)
  have hnew : ∀ a i, old a ≠ (w, i) := fun a i e =>
    (hE.2.2.1 w).1 (List.mem_singleton_self w) a.1 (congrArg Prod.fst e)
  let lab : ((Q.sideCrossing c k).resolve c.castSucc (Q.isOver (c, k))).Dart → Fin n₀ := fun u =>
    if hu : ∃ a, u = old a then comp₀ (Q.resolveDart c _ hu.choose) else comp₀ (c, k)
  have labold : ∀ a, lab (old a) = comp₀ (Q.resolveDart c _ a) := fun a => by
    have hu : ∃ b, old a = old b := ⟨a, rfl⟩
    simp only [lab, dif_pos hu, ← holdinj hu.choose_spec]
  have labnew : ∀ i, lab (w, i) = comp₀ (c, k) := fun i =>
    dif_neg fun ⟨a, e⟩ => hnew a i e.symm
  have hedge0 : ∀ a, (a = y → ((Q.sideCrossing c k).resolve c.castSucc
      (Q.isOver (c, k))).edge (old a) = (w, 2)) ∧
      (a = (Q.resolve c (Q.isOver (c, k))).edge y → ((Q.sideCrossing c k).resolve c.castSucc
        (Q.isOver (c, k))).edge (old a) = (w, 3)) := fun a =>
    ⟨fun e => by subst e; show PD.edge _ (f a.1, a.2) = _; rw [← h2, PD.edge_edge],
      fun e => by subst e; show PD.edge _ (f _, _) = _; rw [← h3, PD.edge_edge]⟩
  have hcurl1 : ((Q.sideCrossing c k).resolve c.castSucc (Q.isOver (c, k))).edge (w, 1) =
      (w, 0) := by rw [← hcurl, PD.edge_edge]
  obtain ⟨o', ho'⟩ : ∃ o' : ((Q.sideCrossing c k).resolve c.castSucc
      (Q.isOver (c, k))).Orientation, ∀ u, o'.out u = oX.out (U u) := by
    refine ⟨⟨fun u => oX.out (U u), fun u => ?_, fun u => oX.out_opp (U u), fun _ => false⟩,
      fun _ => rfl⟩
    have hUo : ∀ a, oX.out (U (old a)) = o₀.out a := fun a => by
      show oX.out ((Q.sideCrossing c k).resolveDart c.castSucc _ (f a.1, a.2)) = _
      rw [hf, hoX _ (Q.resolveDart_fst_ne c _ a), ho₀]
    have hUw : ∀ i, oX.out (U (w, i)) = oX.out (Fin.last _, i) := fun i =>
      congrArg oX.out (hw i).2
    have o2 : oX.out (Fin.last _, 2) = !o₀.out y := by
      have h := oX.out_edge (Fin.last _, 2)
      rw [hX2, hoX _ (hnd k), ← hy, ← ho₀] at h
      rw [h, Bool.not_not]
    have o3 : oX.out (Fin.last _, 3) = !o₀.out ((Q.resolve c (Q.isOver (c, k))).edge y) := by
      have h := oX.out_edge (Fin.last _, 3)
      rw [hX3, hoX _ (hnd _), ← hye, ← ho₀] at h
      rw [h, Bool.not_not]
    rcases hcases u with ⟨a, rfl⟩ | ⟨i, rfl⟩
    · rw [hUo]
      by_cases ha : a = y
      · rw [(hedge0 a).1 ha, hUw, o2, ha]
      by_cases ha' : a = (Q.resolve c (Q.isOver (c, k))).edge y
      · rw [(hedge0 a).2 ha', hUw, o3, ha']
      · rw [hold a ha ha']
        exact (hUo _).trans (o₀.out_edge a)
    · rcases (by decide : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) i with
        rfl | rfl | rfl | rfl
      · rw [hcurl, hUw, hUw, out1, out0, Bool.not_not]
      · rw [hcurl1, hUw, hUw, out1, out0]
      · rw [h2, hUw, o2, Bool.not_not]
        exact hUo y
      · rw [h3, hUw, o3, Bool.not_not]
        exact hUo _
  obtain ⟨D₀', C₀, q₀, hL₀', hM₀, hC₀⟩ := hm₀.exists_curl_of_labels (o' := o') hL₀
    (d := ((w, 0) : ((Q.sideCrossing c k).resolve c.castSucc (Q.isOver (c, k))).Dart))
    hcurl hE (fun a => by
      rw [ho', add_zero]
      show oX.out ((Q.sideCrossing c k).resolveDart c.castSucc _ (f a.1, a.2)) = _
      rw [hf, hoX _ (Q.resolveDart_fst_ne c _ a), ho₀])
    (lab := lab) (fun u => by
      rcases hcases u with ⟨a, rfl⟩ | ⟨i, rfl⟩
      · by_cases ha : a = y
        · rw [(hedge0 a).1 ha, labnew, labold, ha, hy, h₀e]
        by_cases ha' : a = (Q.resolve c (Q.isOver (c, k))).edge y
        · rw [(hedge0 a).2 ha', labnew, labold, ha', hye, h₀e, hs01]
        · rw [hold a ha ha']
          exact (labold _).trans ((hm₀.comp_edge a).trans (labold a).symm)
      · rcases (by decide : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) i with
          rfl | rfl | rfl | rfl
        · rw [hcurl, labnew, labnew]
        · rw [hcurl1, labnew, labnew]
        · rw [h2, labnew]
          exact (labold y).trans (by rw [hy, h₀e])
        · rw [h3, labnew]
          exact (labold _).trans (by rw [hye, h₀e, hs01]))
    (fun u => by
      rcases hcases u with ⟨a, rfl⟩ | ⟨i, rfl⟩
      · exact (labold ((Q.resolve c (Q.isOver (c, k))).opp a)).trans
          ((hm₀.comp_opp a).trans (labold a).symm)
      · exact (labnew (i + 2)).trans (labnew i).symm)
    (fun a => by rw [add_zero]; exact labold a)
    (fun h => by
      exfalso
      have h' : ((Q.sideCrossing c k).resolve c.castSucc (Q.isOver (c, k))).edge (w, 2) =
          (w, 3) := by
        have e : ((Q.sideCrossing c k).resolve c.castSucc (Q.isOver (c, k))).opp (PD.rot _ (w, 0)) =
            (w, 3) := Prod.ext rfl (by decide : (0 : ZMod 4) + 1 + 2 = 3)
        rw [e] at h
        have e' : ((Q.sideCrossing c k).resolve c.castSucc (Q.isOver (c, k))).opp (w, 0) =
            (w, 2) := Prod.ext rfl (by decide : (0 : ZMod 4) + 2 = 2)
        rwa [e'] at h
      exact hnew y 3 (h2.symm.trans h'))
  refine ⟨oX, o', D₁', C₁, q₁, D₀', C₀, q₀, ?_, fun j => ?_, ho', hL₁', hM₁, hL₀', hM₀,
    fun u => ?_, fun d hd => ?_⟩
  · rw [orientedState_side _ oX c.castSucc k]
    · exact insertCrossing_isOver_liftDart _ _ _ _ _ _ (c, k)
    · show oX.out (liftDart (c, k + 1)) = !oX.out (liftDart (c, k))
      rw [ok1, ok, Bool.not_not]
  · show ((Q.sideCrossing c k).edge (liftDart (c, j))).1 ≠ c.castSucc
    by_cases h1 : j = k + 1
    · rw [h1, insertCrossing_edge_left]
      exact (Fin.castSucc_ne_last c).symm
    by_cases h0 : j = k
    · rw [h0, insertCrossing_edge_right]
      exact (Fin.castSucc_ne_last c).symm
    · rw [hXj j h0 h1]
      exact fun h => hnd j (Fin.castSucc_inj.1 h)
  · rcases hcases u with ⟨a, rfl⟩ | ⟨i, rfl⟩
    · refine ⟨Q.resolveDart c _ a, ?_, (hC₀ _).trans (labold a)⟩
      show C₁ ((Q.sideCrossing c k).resolveDart c.castSucc _ (f a.1, a.2)) = _
      rw [hf]
      exact hlift _ (Q.resolveDart_fst_ne c _ a)
    · rw [(hw i).2, hC₀, labnew]
      rcases (by decide : ∀ i : ZMod 4, i = 0 ∨ i = 0 + 2 ∨ i = 1 ∨ i = 1 + 2) i with
        rfl | rfl | rfl | rfl
      · exact ⟨_, hC0, rfl⟩
      · exact ⟨_, (hM₁.comp_opp (Fin.last _, 0)).trans hC0, rfl⟩
      · exact ⟨_, hC1, hs01.symm⟩
      · exact ⟨_, (hM₁.comp_opp (Fin.last _, 1)).trans hC1, hs01.symm⟩
  · obtain ⟨a, rfl⟩ : ∃ a, Q.resolveDart c (Q.isOver (c, k)) a = d :=
      ⟨(unskip c d.1 hd, d.2), Prod.ext (skip_unskip c _ hd) rfl⟩
    refine ⟨old a, ?_, (hC₀ _).trans (labold a)⟩
    show C₁ ((Q.sideCrossing c k).resolveDart c.castSucc _ (f a.1, a.2)) = _
    rw [hf]
    exact hlift _ hd

end PD

end Diagram

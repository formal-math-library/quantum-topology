/-
A q-tangle diagram of circles between empty words is the diagram of a link.
-/
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Successor

/-!
# Q-tangle diagrams of circles as parenthesised diagrams of links

A q-tangle diagram between two empty words, all of whose components are circles, has the levels
and the components of a decomposed parenthesised diagram: the strand followed from the entrance
at the first point of a circle through the pieces runs once around the circle.

## Main results

* `FiniteTypeFoundations.QTangleDecomposition.exists_parenthesizedDiagram`.
-/

namespace FiniteTypeFoundations

open Kontsevich Diagram

namespace QTangle

variable {ls : List Level}

/-- Between empty words the directions along the cuts are those of a diagram of a link. -/
theorem dirs_one (h : ls.map Level.top ++ [1] = 1 :: ls.map Level.bottom) :
    dirs 1 ls = Level.dirsOf ls := by
  unfold dirs Level.dirsOf
  rw [← h, List.map_append, List.map_map]
  rfl

/-- Between empty words all points lie above the last cut. -/
theorem points_one (h : ls.map Level.top ++ [1] = 1 :: ls.map Level.bottom) :
    points 1 ls = Level.cutPoints (Level.dirsOf ls) (Level.shapes ls).length := by
  have hlast : (Level.dirsOf ls).getD ls.length [] = [] := by
    simp [Level.dirsOf, List.getD_eq_getElem?_getD]
  unfold points Level.cutPoints
  rw [dirs_one h, List.range_succ, List.flatMap_append, Level.shapes, List.length_map]
  simp [List.getD_eq_getElem?_getD] at hlast ⊢
  simp [hlast]

/-- The end of a piece at which a strand through a point of a cut enters, in its direction. -/
def entrance (t : NonAssocWord Bool) (ls : List Level) (s : ℕ × ℕ) : ℕ × Bool × ℕ :=
  if isUp t ls s then (s.1 - 1, false, s.2) else (s.1, true, s.2)

/-- **Following the entrances.** A point with a successor gives an end of a piece, entered in
the direction of its strand, which lies at the point; the next entrance lies at the successor,
and the strand does not leave the picture between them. -/
theorem entrance_spec (h : ls.map Level.top ++ [1] = 1 :: ls.map Level.bottom) {s u : ℕ × ℕ}
    (hs : s ∈ points 1 ls) (e : next? 1 ls s = some u) :
    Sliced.IsEnd ((Level.shapes ls).map Level.Shape.row) (entrance 1 ls s) ∧
      Level.cutPoint (entrance 1 ls s) = s ∧
      Sliced.along (Level.dirsOf ls) (entrance 1 ls s) = true ∧
      Sliced.isOuter ((Level.shapes ls).map Level.Shape.row)
        (Sliced.exit ((Level.shapes ls).map Level.Shape.row) (entrance 1 ls s)) = false ∧
      Sliced.next ((Level.shapes ls).map Level.Shape.row) (entrance 1 ls s) =
        entrance 1 ls u := by
  obtain ⟨j, hj, x, hx, hin, rfl, rfl⟩ := exists_end_of_next? h hs e
  obtain ⟨hy, hout⟩ := out_of_in h hj hx
  have hlayer : Sliced.layer ((Level.shapes ls).map Level.Shape.row) j = ls[j].shape.row := by
    simp [Sliced.layer, Level.shapes, List.getD_eq_getElem?_getD, hj]
  have hdirs : (dirs 1 ls).getD 0 [] = [] := rfl
  have hx' : entrance 1 ls (exitPoint j x) = (j, x) := by
    obtain ⟨b, a⟩ := x
    cases b <;> simp [entrance, exitPoint] at hin ⊢ <;> simp [hin]
  have hu' : isUp 1 ls (exitPoint j (simpleThrough ls[j].shape.row x)) =
      (simpleThrough ls[j].shape.row x).1 := by
    rw [hout, hin]
    cases x.1 <;> cases (simpleThrough ls[j].shape.row x).1 <;> rfl
  have hy' : (simpleThrough ls[j].shape.row x).2 <
      simpleEnds ls[j].shape.row (simpleThrough ls[j].shape.row x).1 := hy
  have hmem := (exitPoint_step h hj hy).1
  rw [hx']
  unfold Sliced.next Sliced.exit
  dsimp only
  rw [hlayer]
  generalize simpleThrough ls[j].shape.row x = y at hu' hy' hmem
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Sliced.IsEnd, hlayer]
    exact hx
  · obtain ⟨b, a⟩ := x
    cases b <;> rfl
  · obtain ⟨b, a⟩ := x
    rw [← dirs_one h]
    cases b <;> simpa [Sliced.along, isUp, exitPoint] using hin
  · obtain ⟨b, a⟩ := y
    cases b
    · simp only [Sliced.isOuter, Level.shapes, List.length_map, Bool.false_eq_true, if_false,
        decide_eq_false_iff_not]
      intro hl
      have := (mem_points.1 hmem).2
      simp only [exitPoint, Bool.false_eq_true, if_false, hl, dirs_one h] at this
      simp [Level.dirsOf, List.getD_eq_getElem?_getD] at this
    · simp only [Sliced.isOuter, if_true, decide_eq_false_iff_not]
      rintro rfl
      have := (mem_points.1 hmem).2
      simp only [exitPoint, if_true, hdirs] at this
      exact absurd this (Nat.not_lt_zero _)
  · obtain ⟨b, a⟩ := y
    cases b <;> simp [entrance, exitPoint, Sliced.cross] at hu' ⊢ <;> simp [hu']

end QTangle

namespace QTangleDecomposition

open QTangle

variable {X : Type} (D : QTangleDecomposition X)

/-- The orbit of the entrance at the first point of a circle runs once around it. -/
private theorem orbit_entrance (ht : D.top = 1) (hb : D.bottom = 1) {x : X}
    (hx : D.closed x = true) :
    ∃ g : ℕ × Bool × ℕ, Sliced.along (Level.dirsOf D.levels) g = true ∧
      (Sliced.orbit ((Level.shapes D.levels).map Level.Shape.row) g).map Level.cutPoint =
        D.walk x := by
  set rows := (Level.shapes D.levels).map Level.Shape.row
  have hj : D.levels.map Level.top ++ [1] = 1 :: D.levels.map Level.bottom := by
    have := D.joins
    rwa [ht, hb] at this
  obtain ⟨m, hm⟩ : ∃ m, (D.walk x).length = m + 1 :=
    Nat.exists_eq_add_one_of_ne_zero fun h => D.walk_ne_nil x (List.length_eq_zero_iff.1 h)
  set p : ℕ → ℕ × ℕ := fun i => (D.walk x).getD (i % (m + 1)) (0, 0) with hp
  have hget : ∀ i (hi : i < (D.walk x).length), p i = (D.walk x)[i] := fun i hi => by
    simp [hp, Nat.mod_eq_of_lt (hm ▸ hi), List.getD_eq_getElem?_getD, hi]
  have hspec : ∀ i, Sliced.IsEnd rows (entrance 1 D.levels (p i)) ∧
      Level.cutPoint (entrance 1 D.levels (p i)) = p i ∧
      Sliced.along (Level.dirsOf D.levels) (entrance 1 D.levels (p i)) = true ∧
      Sliced.isOuter rows (Sliced.exit rows (entrance 1 D.levels (p i))) = false ∧
      Sliced.next rows (entrance 1 D.levels (p i)) = entrance 1 D.levels (p (i + 1)) := by
    intro i
    have hi : i % (m + 1) < (D.walk x).length := by rw [hm]; exact Nat.mod_lt _ (Nat.succ_pos m)
    have hpi : p i = (D.walk x)[i % (m + 1)] := by
      simp [hp, List.getD_eq_getElem?_getD, hi]
    have hmem : p i ∈ QTangle.points 1 D.levels :=
      hpi ▸ ht ▸ (D.walk_nodup x).2 _ (List.getElem_mem hi)
    refine QTangle.entrance_spec hj hmem ?_
    have he := congrArg (fun l => l[i % (m + 1)]?) (D.walk_circle x hx)
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some,
      List.getElem?_rotate hi, ht] at he
    have hi' : (i % (m + 1) + 1) % (D.walk x).length < (D.walk x).length :=
      Nat.mod_lt _ (by omega)
    rw [List.getElem?_eq_getElem hi', Option.map_some, Option.some.injEq] at he
    rw [hpi, he]
    have hi2 : (i + 1) % (m + 1) < (D.walk x).length := by
      rw [hm]; exact Nat.mod_lt _ (Nat.succ_pos m)
    simp [hp, hm, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2]
  have hit : ∀ i, (Sliced.next rows)^[i] (entrance 1 D.levels (p 0)) =
      entrance 1 D.levels (p i) := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', ih, (hspec i).2.2.2.2]
  have hinj : ∀ a b, a < m + 1 → b < m + 1 →
      entrance 1 D.levels (p a) = entrance 1 D.levels (p b) → a = b := by
    intro a b ha hb' e
    have h := congrArg Level.cutPoint e
    rw [(hspec a).2.1, (hspec b).2.1, hget a (hm ▸ ha), hget b (hm ▸ hb')] at h
    exact (D.walk_nodup x).1.getElem_inj_iff.1 h
  have hclose : (Sliced.next rows)^[m + 1] (entrance 1 D.levels (p 0)) =
      entrance 1 D.levels (p 0) := by
    rw [hit]
    simp [hp]
  refine ⟨entrance 1 D.levels (p 0), (hspec 0).2.2.1, ?_⟩
  obtain ⟨m', hm', hpos, heq, hmid, hlast⟩ := Sliced.exists_orbitAux_eq_iterate rows
    (entrance 1 D.levels (p 0)) (Sliced.numEnds rows) (entrance 1 D.levels (p 0))
  obtain ⟨L, hL, hmemL⟩ := Sliced.exists_list_isEnd rows
  have hle : m + 1 ≤ Sliced.numEnds rows := by
    have hsub : ((Finset.range (m + 1)).image fun a => entrance 1 D.levels (p a)) ⊆ L.toFinset :=
      fun z hz => by
        obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hz
        exact List.mem_toFinset.2 (hmemL _ (hspec a).1)
    have h := (Finset.card_le_card hsub).trans L.toFinset_card_le
    rw [Finset.card_image_of_injOn fun a ha b hb' => hinj a b (Finset.mem_range.1 ha)
      (Finset.mem_range.1 hb'), Finset.card_range, hL] at h
    exact h
  obtain rfl : m' = m + 1 := by
    rcases lt_trichotomy m' (m + 1) with h | h | h
    · have h0 : 0 < m' := hpos (by omega)
      rcases hlast (by omega) with ho | ho
      · rw [hit, (hspec _).2.2.2.1] at ho
        exact absurd ho (by simp)
      · rw [hit] at ho
        exact absurd (hinj _ _ h (Nat.succ_pos m) ho) (by omega)
    · exact h
    · exact absurd hclose (hmid m h).2
  change (Sliced.orbitAux rows _ (Sliced.numEnds rows) _).map _ = _
  rw [heq]
  refine List.ext_getElem (by simp [hm]) fun i h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_iterate]
  rw [hit, (hspec i).2.1, hget i h2]

/-- **A diagram of circles between empty words is the diagram of a link**, with the same levels
and the same components. -/
theorem exists_parenthesizedDiagram {k : ℕ} (c : Fin k ≃ X) (ht : D.top = 1)
    (hb : D.bottom = 1) (hc : ∀ x, D.closed x = true) :
    ∃ P : ParenthesizedDiagram k, P.slices = D.levels ∧ ∀ i, P.walk i = D.walk (c i) := by
  have hj : D.levels.map Level.top ++ [1] = 1 :: D.levels.map Level.bottom := by
    have := D.joins
    rwa [ht, hb] at this
  have hstart : ∀ i, Level.StartsFirst (Level.dirsOf D.levels) (D.walk (c i)) := fun i => by
    have := D.walk_start _ (hc (c i))
    rwa [ht, QTangle.dirs_one hj] at this
  refine ⟨⟨D.levels, fun i => D.walk (c i), hj, fun i => D.orbit_entrance ht hb (hc (c i)), ?_,
    fun i => D.walk_ne_nil _, hstart⟩, rfl, fun _ => rfl⟩
  rw [← QTangle.points_one hj]
  have hnd : (List.ofFn fun i => D.walk (c i)).flatten.Nodup := by
    refine List.nodup_flatten.2 ⟨fun l hl => ?_, List.pairwise_ofFn.2 fun a b hab z hza hzb => ?_⟩
    · obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hl
      exact (D.walk_nodup _).1
    · exact hab.ne (c.injective
        ((D.covers z ((D.walk_nodup _).2 z hza)).unique hza hzb))
  have hpts : (QTangle.points 1 D.levels).Nodup :=
    List.nodup_flatMap.2 ⟨fun j _ => List.nodup_range.map fun a b h => (Prod.mk.inj h).2,
      List.nodup_range.imp fun h z hz hz' => by
        obtain ⟨a, -, rfl⟩ := List.mem_map.1 hz
        obtain ⟨b, -, hb'⟩ := List.mem_map.1 hz'
        exact h (Prod.mk.inj hb').1.symm⟩
  refine (List.perm_ext_iff_of_nodup hnd hpts).2 fun z => ?_
  simp only [List.mem_flatten, List.mem_ofFn]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, hz⟩
    exact ht ▸ (D.walk_nodup _).2 z hz
  · intro hz
    obtain ⟨x, hx, -⟩ := D.covers z (ht.symm ▸ hz)
    exact ⟨_, ⟨c.symm x, rfl⟩, by simpa using hx⟩

end QTangleDecomposition

end FiniteTypeFoundations

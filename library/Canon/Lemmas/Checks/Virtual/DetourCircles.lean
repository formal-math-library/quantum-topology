/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Virtual.DiagramMoves
import Canon.Lemmas.Diagram.CircleCard
import Canon.Lemmas.Diagram.ErasePlanar
import Canon.Lemmas.Diagram.MoveComponents
import Canon.Lemmas.Diagram.MoveSigns
import Canon.Lemmas.Diagram.ShadowInduction
import Canon.Lemmas.Diagram.TriangleOriented
import Canon.Lemmas.LinkPoly.KauffmanUnique
import Canon.Lemmas.Virtual.DiagramExamples

/-!
# Virtual diagrams without classical crossings

By the detour move of Dye and Kauffman (p. 1) a strand that meets no classical crossing may be
taken away and put back anywhere, every new double point being virtual.  When a diagram has no
classical crossing at all, each of its curves can be moved in this way until it meets nothing, and
circles without crossings remain.  Here this follows from isotopies and the three virtual moves,
by induction over the pictures with a given number of double points
(`Diagram.PD.IsPlanar.shadow_induction`).

The number of components is an invariant of virtual links, so that two diagrams without classical
crossings represent the same virtual link exactly when they have equally many components.

## Main results

* `Checks.VirtualDetour.eqvGen_circles`: isotopies and virtual moves take a diagram whose double
  points are all virtual to disjoint circles.
* `Checks.VirtualDetour.numComponents_eq`: equivalent diagrams have equally many components.
* `Checks.VirtualDetour.equivalent_iff`: the classification of the diagrams without classical
  crossings.
-/

open Diagram Virtual Virtual.OrientedDiagram

namespace Checks.VirtualDetour

/-- The picture of the code `D` with the directions `o`, every double point being virtual. -/
abbrev allVirtual (D : PD) (o : D.Orientation) : OrientedDiagram where
  code :=
    { D with
      isOver := PD.overOfOdd fun _ => false
      isOver_rot := PD.overOfOdd_rot _ }
  isVirtual _ := true
  oddOver_of_isVirtual _ _ := rfl
  orientation := ⟨o.out, o.out_edge, o.out_opp, o.loopDir⟩

/-- A diagram without classical crossings is determined by its picture and its directions. -/
theorem isPlanarIsotopic_allVirtual {X : OrientedDiagram} (hX : ∀ c, X.isVirtual c = true) :
    X.IsPlanarIsotopic (allVirtual X.code X.orientation) := by
  refine ⟨rfl, Equiv.refl _, fun _ => 0, fun x i => ?_, fun x => (hX x).symm,
    fun x i h => absurd ((hX x).symm.trans h) (by decide), fun x i => ?_⟩
  · change X.code.edge (x, i + 0) = ((X.code.edge (x, i)).1, (X.code.edge (x, i)).2 + 0)
    rw [add_zero, add_zero]
  · change X.orientation.out (x, i + 0) = X.orientation.out (x, i)
    rw [add_zero]

variable {D D' : PD}

/-- Pulling strands straight depends on the arcs alone. -/
theorem straightened_allVirtual (o : D.Orientation) (cs : List D.Crossing) :
    (allVirtual D o).code.straightened cs = D.straightened cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    exact congrArg (fun e => detach (detach e (c, 0) (c, 2)) (c, 1) (c, 3)) ih

/-- So does the number of strands that close up. -/
theorem closedStrands_allVirtual (o : D.Orientation) (cs : List D.Crossing) :
    (allVirtual D o).code.closedStrands cs = D.closedStrands cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    exact congrArg₂ (fun n (e : D.Dart → D.Dart) => n + (if e (c, 0) = (c, 2) then 1 else 0) +
      (if detach e (c, 0) (c, 2) (c, 1) = (c, 3) then 1 else 0)) ih (straightened_allVirtual o cs)

/-- Erasing double points of a picture, with directions, is an erasing of virtual crossings. -/
theorem exists_erases_allVirtual {cs : List D'.Crossing} (h : D'.Erases cs D)
    (o' : D'.Orientation) :
    ∃ o : D.Orientation, (allVirtual D' o').Erases cs (allVirtual D o) := by
  obtain ⟨o, f, r, ⟨hl, hf, hcs, he, -⟩, ho⟩ := PD.Erases.exists_erasesCarrying h o'
  refine ⟨o, ?_, f, r, hf, hcs, fun x i => ?_, fun _ => rfl, fun _ _ h => Bool.noConfusion h, ho⟩
  · rw [closedStrands_allVirtual]
    exact hl
  · rw [straightened_allVirtual]
    exact he x i

/-- Moving a strand across a triangle depends on the arcs alone. -/
theorem flipEdge_allVirtual (o : D.Orientation) (a b c d : D.Dart) :
    (allVirtual D o).code.flipEdge a b c d = D.flipEdge a b c d :=
  rfl

/-- Moving a strand across a triangle of a picture, with directions, is a virtual move. -/
theorem flipsVirtualTriangle_allVirtual {a b c : D.Dart} (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1)
    (hac : a.1 ≠ c.1) (h1 : D.edge (D.rot a) = b) (h2 : D.edge (D.rot b) = c)
    (h3 : D.edge (D.rot c) = a) (o : D.Orientation) :
    (allVirtual D o).FlipsVirtualTriangle (allVirtual (D.flipTriangle a b c)
      (o.conjEdge (D.trianglePerm a b c) (o.out_trianglePerm h1 h2 h3))) := by
  refine ⟨a, b, c, ⟨hab, hbc, hac, h1, h2, h3⟩, rfl, rfl, rfl, rfl, Equiv.refl D.Crossing,
    fun _ => 0, fun x i => ?_, fun _ => rfl, fun _ _ h => Bool.noConfusion h, fun x i => ?_⟩
  · rw [flipEdge_allVirtual, add_zero, add_zero, Equiv.refl_apply, Equiv.refl_apply,
      PD.flipTriangle_edge hab hbc hac h1 h2 h3, PD.flipEdge]
  · rw [add_zero, Equiv.refl_apply]
    rfl

/-- A picture with directions whose double points are all virtual is taken to disjoint circles by
isotopies and virtual moves. -/
theorem eqvGen_allVirtual (D : PD) (o : D.Orientation) :
    Relation.EqvGen (fun U V => IsPlanarIsotopic U V ∨ IsVirtualMove U V) (allVirtual D o)
      (Witnesses.circles D.numComponentsB) := by
  suffices H : ∀ (n : ℕ) (D : PD), D.numCrossings = n → ∀ o : D.Orientation,
      Relation.EqvGen (fun U V => IsPlanarIsotopic U V ∨ IsVirtualMove U V) (allVirtual D o)
        (Witnesses.circles D.numComponentsB) from H _ D rfl o
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro D hn
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · intro o
    have h : IsEmpty (Fin D.numCrossings) := by rw [hn, h0]; infer_instance
    rw [D.numComponents_of_numCrossings_eq_zero (hn.trans h0)]
    exact .rel _ _ (.inl ⟨rfl, ⟨fun x => h.elim x, fun x => x.elim0, fun x => h.elim x,
      fun x => x.elim0⟩, fun _ => 0, fun x => h.elim x, fun x => h.elim x, fun x => h.elim x,
      fun x => h.elim x⟩)
  · refine PD.IsPlanar.shadow_induction (E := fun D => ∀ o : D.Orientation,
      Relation.EqvGen (fun U V => IsPlanarIsotopic U V ∨ IsVirtualMove U V) (allVirtual D o)
        (Witnesses.circles D.numComponentsB)) (n := n) ?_ ?_ ?_ ?_ D D.isPlanar hn hpos
    · exact fun D c _ _ h o => h ⟨o.out, o.out_edge, o.out_opp, o.loopDir⟩
    · intro D d hD hn hd o
      obtain ⟨D₀, he, -⟩ := hD.exists_erases_curl hd
      obtain ⟨o₀, h⟩ := exists_erases_allVirtual he o
      rw [← PD.Erases.numComponents_eq (List.nodup_singleton _) he]
      refine .trans _ _ _ (.rel _ _ (.inr (.inl (.inr ⟨d, hd, rfl, h⟩))))
        (ih _ (hn ▸ PD.Erases.numCrossings_lt he List.mem_cons_self) D₀ rfl o₀)
    · intro D a b hD hn hab h1 h2 _ o
      obtain ⟨D₀, he, -⟩ := hD.exists_erases_bigon hab h1 h2
      obtain ⟨o₀, h⟩ := exists_erases_allVirtual he o
      rw [← PD.Erases.numComponents_eq (by simpa using hab) he]
      refine .trans _ _ _ (.rel _ _ (.inr (.inr (.inl (.inr
        ⟨a, b, ⟨hab, h1, h2⟩, rfl, rfl, h⟩)))))
        (ih _ (hn ▸ PD.Erases.numCrossings_lt he List.mem_cons_self) D₀ rfl o₀)
    · intro D a b c hD hn hab hbc hac h1 h2 h3 _ h o
      rw [← D.numComponents_flipTriangle hab hbc hac]
      exact .trans _ _ _ (.rel _ _ (.inr (.inr (.inr (.inl (.inl
        (flipsVirtualTriangle_allVirtual hab hbc hac h1 h2 h3 o))))))) (h _)

/-- **Detours of whole curves.**  If every double point of a diagram is virtual, then isotopies and
virtual moves take the diagram to circles without crossings, as many as it has components. -/
theorem eqvGen_circles {X : OrientedDiagram} (hX : ∀ c, X.isVirtual c = true) :
    Relation.EqvGen (fun U V => IsPlanarIsotopic U V ∨ IsVirtualMove U V) X
      (Witnesses.circles X.code.numComponentsB) :=
  .trans _ _ _ (.rel _ _ (.inl (isPlanarIsotopic_allVirtual hX)))
    (eqvGen_allVirtual X.code X.orientation)

/-- A diagram whose double points are all virtual represents a link of disjoint circles. -/
theorem equivalent_circles {X : OrientedDiagram} (hX : ∀ c, X.isVirtual c = true) :
    X.Equivalent (Witnesses.circles X.code.numComponentsB) :=
  (eqvGen_circles hX).mono fun _ _ h => h.imp id fun h => .inr (.inr (.inr h))

variable {X Y : OrientedDiagram}

/-- Erasing crossings, kinds and directions being kept, keeps the number of components. -/
theorem numComponents_eq_of_erases {cs : List Y.code.Crossing} (hcs : cs.Nodup)
    (h : Y.Erases cs X) : X.code.numComponentsB = Y.code.numComponentsB := by
  obtain ⟨hl, f, r, hf, hm, he, -⟩ := h
  exact Y.code.isStraightening.numComponents_eq hcs hl hf hm he

/-- Moving a strand across a triangle, kinds and directions being kept, keeps the number of
components. -/
theorem numComponents_eq_of_flipsAt {a b c : X.code.Dart} (ht : X.IsTriangle a b c)
    (h : X.FlipsAt a b c Y) : X.code.numComponentsB = Y.code.numComponentsB := by
  obtain ⟨hl, e, r, he, -⟩ := h
  exact PD.numComponents_eq_of_relabel_conj (X.code.trianglePerm a b c)
    (X.code.oppPerm_mul_trianglePerm ht.1 ht.2.1 ht.2.2.1) hl e r he

/-- **The number of components is an invariant of virtual links.** -/
theorem numComponents_eq (h : X.Equivalent Y) : X.code.numComponentsB = Y.code.numComponentsB := by
  have hcurl {v : Bool} {U V : OrientedDiagram} (h : AddsCurl v U V) :
      U.code.numComponentsB = V.code.numComponentsB := by
    obtain ⟨d, -, -, h⟩ := h
    exact numComponents_eq_of_erases (List.nodup_singleton _) h
  have hbigon {U V : OrientedDiagram} {a b : V.code.Dart} (hab : V.IsBigon a b)
      (h : V.Erases [a.1, b.1] U) : U.code.numComponentsB = V.code.numComponentsB :=
    numComponents_eq_of_erases (by simpa using hab.1) h
  induction h with
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ i1 i2 => exact i1.trans i2
  | rel U V h =>
    rcases h with ⟨hl, e, r, he, -⟩ | (h | h) | (⟨a, b, hb, -, -, -, h⟩ | ⟨a, b, hb, -, -, -, h⟩) |
      (⟨a, b, c, ht, -, -, -, -, h⟩ | ⟨a, b, c, ht, -, -, -, -, h⟩) |
      ((h | h) | (⟨a, b, hb, -, -, h⟩ | ⟨a, b, hb, -, -, h⟩) |
        (⟨a, b, c, ht, -, -, -, h⟩ | ⟨a, b, c, ht, -, -, -, h⟩) |
        (⟨a, b, c, ht, -, -, -, h⟩ | ⟨a, b, c, ht, -, -, -, h⟩))
    · exact PD.numComponents_eq_of_relabel_conj 1 (by simp) hl e r he
    · exact hcurl h
    · exact (hcurl h).symm
    · exact hbigon hb h
    · exact (hbigon hb h).symm
    · exact numComponents_eq_of_flipsAt ht h
    · exact (numComponents_eq_of_flipsAt ht h).symm
    · exact hcurl h
    · exact (hcurl h).symm
    · exact hbigon hb h
    · exact (hbigon hb h).symm
    · exact numComponents_eq_of_flipsAt ht h
    · exact (numComponents_eq_of_flipsAt ht h).symm
    · exact numComponents_eq_of_flipsAt ht h
    · exact (numComponents_eq_of_flipsAt ht h).symm

/-- **Classification of the diagrams without classical crossings.**  Two of them represent the
same virtual link exactly when they have equally many components. -/
theorem equivalent_iff (hX : ∀ c, X.isVirtual c = true) (hY : ∀ c, Y.isVirtual c = true) :
    X.Equivalent Y ↔ X.code.numComponentsB = Y.code.numComponentsB :=
  ⟨numComponents_eq, fun h => .trans _ _ _ (equivalent_circles hX)
    (h ▸ .symm _ _ (equivalent_circles hY))⟩

end Checks.VirtualDetour

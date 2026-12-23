import Canon.Lemmas.Diagram.CurlUnique
import Canon.Virtual.DiagramMoves

/-!
# The picture of the first Reidemeister move of virtual link diagrams

The figure of the first classical Reidemeister move replaces a piece of a curve by a piece that
crosses itself once, and changes nothing else. `Virtual.OrientedDiagram.IsClassicalMove1` is
defined by erasing the crossing again. This file states the figure in terms of the arcs of the two
diagrams and proves that it is this relation: the loop of the new crossing joins two neighbouring
ends of strands, and the other two ends are joined to the two ends of one arc of the smaller
diagram, or to each other when the curl sits on a circle without crossings; all other arcs, kinds
of crossings, over strands and directions stay as they are.

## Main results

* `Checks.VirtualCurls.addsCurl_iff`: the picture of a curl, classical or virtual.
* `Checks.VirtualCurls.isClassicalMove1_iff`: the first classical move.
-/

namespace Checks.VirtualCurls

open Virtual Virtual.OrientedDiagram Diagram

/-- The dart of the larger diagram that belongs to a dart of the smaller one, when the crossings
are matched by `f` with the rotations `r` of their labels. -/
def place {X Y : PD} (f : X.Crossing → Y.Crossing) (r : X.Crossing → ZMod 4) (z : X.Dart) :
    Y.Dart :=
  (f z.1, z.2 + r z.1)

/-- The curl with the dart `d` sits on the arc of the smaller diagram from `y` to the other end of
`y`: the two ends of the arc are joined to the outer darts of the curl, and the other arcs are
kept. -/
def OnArc {X Y : PD} (f : X.Crossing → Y.Crossing) (r : X.Crossing → ZMod 4) (d : Y.Dart)
    (y : X.Dart) : Prop :=
  X.loops = Y.loops ∧ Y.edge (Y.opp d) = place f r y ∧
    Y.edge (Y.opp (Y.rot d)) = place f r (X.edge y) ∧
    ∀ z, z ≠ y → z ≠ X.edge y → Y.edge (place f r z) = place f r (X.edge z)

/-- The curl with the dart `d` sits on a circle without crossings of the smaller diagram: its
outer darts are joined to each other, and all arcs are kept. -/
def OnCircle {X Y : PD} (f : X.Crossing → Y.Crossing) (r : X.Crossing → ZMod 4) (d : Y.Dart) :
    Prop :=
  X.loops = Y.loops + 1 ∧ Y.edge (Y.opp d) = Y.opp (Y.rot d) ∧
    ∀ z, Y.edge (place f r z) = place f r (X.edge z)

/-- The picture of the first move: `Y` has one crossing more than `X`, virtual if `v` is true and
classical otherwise, at which a loop joins two neighbouring darts, and this curl sits on an arc or
on a circle without crossings of `X`. The kinds of the other crossings, the over strands and the
directions are those of `X`. -/
def IsCurlPicture (v : Bool) (X Y : OrientedDiagram) : Prop :=
  ∃ (d : Y.code.Dart) (f : X.code.Crossing → Y.code.Crossing) (r : X.code.Crossing → ZMod 4),
    Y.code.edge d = Y.code.rot d ∧ Y.isVirtual d.1 = v ∧ Function.Injective f ∧
    (∀ b, b = d.1 ↔ ∀ x, f x ≠ b) ∧ CarriesMarks X Y f r ∧
    ((∃ y, OnArc f r d y) ∨ OnCircle f r d)

/-- A diagram is another with a curl added exactly when the two differ by the picture of the
first move. -/
theorem addsCurl_iff (v : Bool) (X Y : OrientedDiagram) :
    AddsCurl v X Y ↔ IsCurlPicture v X Y := by
  constructor
  · rintro ⟨d, hd, hv, hl, f, r, hf, hcs, hstr, hm⟩
    refine ⟨d, f, r, hd, hv, hf, fun b => by rw [← hcs b, List.mem_singleton], hm, ?_⟩
    let D : PD := { X.code with
      isOver := fun z => Y.code.isOver (place f r z)
      isOver_rot := fun c i => by
        show Y.code.isOver (f c, i + 1 + r c) = !Y.code.isOver (f c, i + r c)
        rw [show i + 1 + r c = i + r c + 1 by ring, Y.code.isOver_rot] }
    have hE : Y.code.ErasesVia [d.1] D f r := ⟨hl, hf, hcs, hstr, fun _ _ => rfl⟩
    rcases hE.curl_cases hd with ⟨h1, h2, h3⟩ | ⟨y, h1, h2, h3, h4⟩
    · exact .inr ⟨h2, h1, h3⟩
    · exact .inl ⟨y, h3, h1, h2, h4⟩
  · rintro ⟨d, f, r, hd, hv, hf, hcs, hm, h⟩
    have hrot : Y.code.edge (Y.code.rot d) = d := by rw [← hd, Y.code.edge_edge]
    have haway : ∀ z, (place f r z).1 ∉ [d.1] := fun z hz =>
      (hcs d.1).1 rfl z.1 (List.mem_singleton.1 hz)
    have hexit : ∀ z w, Y.code.Exits [d.1] (Y.code.edge (place f r z)) (place f r w) →
        Y.code.straightened [d.1] (place f r z) = place f r w := fun z w hzw =>
      PD.straightened_eq_of_exits (List.nodup_singleton _) (haway z) hzw
    refine ⟨d, hd, hv, ?_, f, r, hf, fun b => by rw [← hcs b, List.mem_singleton], fun x i =>
      hexit (x, i) _ ?_, hm⟩
    · rw [Y.code.closedStrands_curl_eq hd]
      rcases h with ⟨y, hl, hy, -⟩ | ⟨hl, hy, -⟩
      · rw [if_neg (by rw [hy]; exact fun h => haway y (List.mem_singleton.2 h)), hl, add_zero]
      · rw [if_pos (by rw [hy]; rfl), hl]
    · rcases h with ⟨y, -, hy, hy', hkeep⟩ | ⟨-, -, hkeep⟩
      · by_cases h1 : (x, i) = y
        · subst h1
          rw [← hy, Y.code.edge_edge]
          refine .step (List.mem_singleton_self _) ?_
          rw [PD.opp_opp, hd]
          refine .step (List.mem_singleton_self _) ?_
          rw [hy']
          exact .done (haway _)
        by_cases h2 : (x, i) = X.code.edge y
        · rw [h2, ← hy', Y.code.edge_edge, X.code.edge_edge]
          refine .step (List.mem_singleton_self _) ?_
          rw [PD.opp_opp, hrot]
          refine .step (List.mem_singleton_self _) ?_
          rw [hy]
          exact .done (haway _)
        rw [hkeep _ h1 h2]
        exact .done (haway _)
      · rw [hkeep]
        exact .done (haway _)

/-- Two diagrams differ by the first classical move exactly when one of them is the other with a
curl at a classical crossing, as in the figure of the move. -/
theorem isClassicalMove1_iff (X Y : OrientedDiagram) :
    IsClassicalMove1 X Y ↔ IsCurlPicture false X Y ∨ IsCurlPicture false Y X :=
  or_congr (addsCurl_iff false X Y) (addsCurl_iff false Y X)

end Checks.VirtualCurls

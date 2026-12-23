/-
Two drawings that differ in a disc by a strand moved across the crossing of two others.
-/
import Canon.Lemmas.Diagram.Raw.Drawing.InnerFace
import Canon.Lemmas.Diagram.Raw.Drawing.RegionAgree

/-!
# A strand moved across a crossing in a drawing

The data of a third Reidemeister move on drawings.  Outside a compact set that does not separate
the plane the curves agree in the same parameters.  In the set the first drawing has three
crossings joined by the sides of a face, and the second has the same three crossings of the same
curves, met along each curve in the opposite order.

The sides are named by the darts `corner i`: the next dart at the crossing of `corner i` and the
dart `corner (i + 1)` are the two ends of one side.  The bijection `move` sends each dart to the
dart of the second drawing at the crossing of the same two curves in the same direction.  An arc
outside the face that leaves a corner in a direction leaves, after the move, the other crossing of
its curve in the same direction; this dart is `slid`.

## Main definitions and results

* `Diagram.RawPD.ComplexDrawing.TriangleChange`: the data.
* `Diagram.RawPD.ComplexDrawing.TriangleChange.edge_slid`: the arcs outside the face.
-/

open Set

noncomputable section

namespace Diagram.RawPD

/-- A dart lies on a side of the face with the given corners. -/
def OnSide {P : RawPD} (corner : Fin 3 → P.Dart) (d : P.Dart) : Prop :=
  ∃ i, d = corner i ∨ d = P.rot (corner i)

open Classical in
/-- The dart at which the arc of `d` starts after a strand is moved across the face. -/
def slideDart {P P' : RawPD} (corner : Fin 3 → P.Dart) (move : P.Dart ≃ P'.Dart) (d : P.Dart) :
    P'.Dart :=
  if ∃ i, d.1 = (corner i).1 then move (P.edge (P.opp d)) else move d

namespace ComplexDrawing

variable {P P' : RawPD} {o : P.Orientation} {o' : P'.Orientation} {k k' : ℕ}

/-- The second drawing is the first with a strand moved across a crossing in a compact set. -/
structure TriangleChange (A : P.ComplexDrawing o k) (B : P'.ComplexDrawing o' k') where
  /-- The set in which the drawings differ. -/
  K : Set ℂ
  /-- It is compact. -/
  isCompact : IsCompact K
  /-- It does not separate the plane. -/
  isPreconnected_compl : IsPreconnected Kᶜ
  /-- The curve of the second drawing that a curve of the first is. -/
  component : Fin k ≃ Fin k'
  /-- Outside the set the curves agree in the same parameters. -/
  agree : ∀ i t, A.curve i t ∉ K ∨ B.curve (component i) t ∉ K →
    B.curve (component i) t = A.curve i t
  /-- A curve of the first drawing without crossings avoids the set. -/
  notMem_of_forall_ne : ∀ i, (∀ d, A.comp d ≠ i) → ∀ t, A.curve i t ∉ K
  /-- The first drawing meets the set in a connected set. -/
  isPreconnected_inter : IsPreconnected (A.support ∩ K)
  /-- The first ends of the three sides. -/
  corner : Fin 3 → P.Dart
  /-- The three corners are different crossings. -/
  crossing_injective : Function.Injective fun i => (corner i).1
  /-- The sides go round a face. -/
  side : ∀ i, P.edge (P.rot (corner i)) = corner (i + 1)
  /-- The sides are in the set. -/
  edgeSet_side : ∀ i, A.edgeSet (P.rot (corner i)) ⊆ K
  /-- The dart at the crossing of the same curves in the same direction. -/
  move : P.Dart ≃ P'.Dart
  /-- It respects the rotation. -/
  move_rot : ∀ d, move (P.rot d) = P'.rot (move d)
  /-- It respects the directions. -/
  out_move : ∀ d, o'.out (move d) = o.out d
  /-- It respects the curves. -/
  comp_move : ∀ d, B.comp (move d) = component (A.comp d)
  /-- The sides after the move. -/
  edge_move : ∀ i, P'.edge (move (P.opp (P.rot (corner i)))) = move (P.opp (corner (i + 1)))
  /-- Every other arc leaves the set. -/
  exists_arcPoint_notMem : ∀ d, ¬ OnSide corner d → ∃ θ ∈ Ioo 0 (A.len d), A.arcPoint d θ ∉ K
  /-- A point of another arc outside the set is on the arc after the move, in the same parameter
  and in the same direction. -/
  sameParam_slid : ∀ d, ¬ OnSide corner d → ∀ θ ∈ Ioo 0 (A.len d), A.arcPoint d θ ∉ K →
    ∃ θ' ∈ Ioo 0 (B.len (slideDart corner move d)),
      SameParam (B.comp (slideDart corner move d)) (component (A.comp d))
        (B.par (slideDart corner move d) + o'.sgn (slideDart corner move d) * θ')
        (A.par d + o.sgn d * θ)

namespace TriangleChange

variable {A : P.ComplexDrawing o k} {B : P'.ComplexDrawing o' k'} (W : TriangleChange A B)

/-- The dart at which the arc of a dart starts after the move. -/
abbrev slid (d : P.Dart) : P'.Dart := slideDart W.corner W.move d

theorem out_slid (d : P.Dart) : o'.out (W.slid d) = o.out d := by
  unfold slid slideDart
  split_ifs
  · rw [W.out_move, o.out_edge, o.out_opp, Bool.not_not]
  · rw [W.out_move]

theorem onSide_edge {d : P.Dart} (h : OnSide W.corner d) : OnSide W.corner (P.edge d) := by
  obtain ⟨i, rfl | rfl⟩ := h
  · refine ⟨i - 1, .inr ?_⟩
    conv_lhs => rw [← sub_add_cancel i 1, ← W.side (i - 1), P.edge_edge]
  · exact ⟨i + 1, .inl (W.side i)⟩

theorem arcPoint_slid {d : P.Dart} (hd : ¬ OnSide W.corner d) {θ : ℝ} (hθ : θ ∈ Ioo 0 (A.len d))
    (hout : A.arcPoint d θ ∉ W.K) :
    ∃ θ' ∈ Ioo 0 (B.len (W.slid d)), B.arcPoint (W.slid d) θ' = A.arcPoint d θ ∧
      B.velocity (B.comp (W.slid d)) (B.par (W.slid d) + o'.sgn (W.slid d) * θ') =
        A.velocity (A.comp d) (A.par d + o.sgn d * θ) := by
  obtain ⟨θ', hθ', hsame⟩ := W.sameParam_slid d hd θ hθ hout
  refine ⟨θ', hθ', (B.curve_eq_of_sameParam hsame).trans (W.agree _ _ (.inl hout)), ?_⟩
  rw [B.velocity_eq_of_sameParam hsame]
  exact velocity_eq_of_agree W.isCompact.isClosed (fun u hu => W.agree _ u (.inl hu)) hout

/-- **The arcs outside the face** join the darts after the move that their ends become. -/
theorem edge_slid {d : P.Dart} (hd : ¬ OnSide W.corner d) :
    P'.edge (W.slid d) = W.slid (P.edge d) := by
  have hd' : ¬ OnSide W.corner (P.edge d) := fun h => hd (P.edge_edge d ▸ W.onSide_edge h)
  obtain ⟨θ, hθ, hout⟩ := W.exists_arcPoint_notMem d hd
  obtain ⟨θ', hθ', h, -⟩ := W.arcPoint_slid hd hθ hout
  obtain ⟨θ'', hθ'', h', -⟩ := W.arcPoint_slid hd' (θ := A.len d - θ)
    (by rw [A.len_edge]; constructor <;> linarith [hθ.1, hθ.2]) (by rwa [A.arcPoint_edge])
  rw [A.arcPoint_edge, ← h] at h'
  rcases eq_or_eq_edge hθ' (Ioo_subset_Icc_self hθ'') h' with ⟨e, -⟩ | ⟨e, -⟩
  · have h1 : o'.out (W.slid (P.edge d)) = o'.out (W.slid d) := congrArg o'.out e
    rw [W.out_slid, W.out_slid, o.out_edge] at h1
    exact absurd h1 (by cases o.out d <;> decide)
  · exact e.symm

end TriangleChange

end ComplexDrawing

end Diagram.RawPD

end

/-
Two drawings that differ in a disc, where the first has a bigon and the second two simple arcs.
-/
import Canon.Lemmas.Diagram.Raw.Drawing.InnerFace

/-!
# A bigon removed from a drawing

The data of a second Reidemeister move on drawings: outside a compact set that does not separate
the plane the curves agree in the same parameters; in the set the first drawing has two crossings,
joined by the two sides of a bigon, and the second drawing has only simple points.

## Main definitions

* `Diagram.RawPD.ComplexDrawing.BigonChange`: the data.
-/

open Set

noncomputable section

namespace Diagram.RawPD.ComplexDrawing

variable {P P' : RawPD} {o : P.Orientation} {o' : P'.Orientation} {k k' : ℕ}

/-- The second drawing is the first with a bigon removed in a compact set: the dart `corner` and
the next one at its crossing are the sides of the bigon. -/
structure BigonChange (A : P.ComplexDrawing o k) (B : P'.ComplexDrawing o' k') where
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
  /-- The second drawing has only simple points in the set. -/
  isSimple : ∀ i t, B.curve i t ∈ K → B.IsSimple i t
  /-- Every curve leaves the set. -/
  exists_notMem : ∀ i, ∃ t, A.curve i t ∉ K
  /-- A curve of the first drawing without crossings avoids the set. -/
  notMem_of_forall_ne : ∀ i, (∀ d, A.comp d ≠ i) → ∀ t, A.curve i t ∉ K
  /-- The first drawing meets the set in a connected set. -/
  isPreconnected_inter : IsPreconnected (A.support ∩ K)
  /-- A side of the bigon, at one of its ends. -/
  corner : P.Dart
  /-- The two corners are different crossings. -/
  crossing_ne : (P.edge corner).1 ≠ corner.1
  /-- The two sides and the two corners bound a face. -/
  face : P.rot (P.edge (P.rot corner)) = P.edge corner
  /-- The first corner is in the set. -/
  point_corner : A.point corner ∈ K
  /-- The second corner is in the set. -/
  point_edge_corner : A.point (P.edge corner) ∈ K
  /-- No other crossing is in the set. -/
  fst_eq_of_point_mem : ∀ d, A.point d ∈ K → d.1 = corner.1 ∨ d.1 = (P.edge corner).1
  /-- The first side is in the set. -/
  edgeSet_corner : A.edgeSet corner ⊆ K
  /-- The second side is in the set. -/
  edgeSet_rot_corner : A.edgeSet (P.rot corner) ⊆ K
  /-- Every other arc leaves the set. -/
  exists_arcPoint_notMem : ∀ d, d ≠ corner → d ≠ P.rot corner → d ≠ P.edge corner →
    d ≠ P.edge (P.rot corner) → ∃ θ ∈ Ioo 0 (A.len d), A.arcPoint d θ ∉ K

namespace BigonChange

variable {A : P.ComplexDrawing o k} {B : P'.ComplexDrawing o' k'} (W : BigonChange A B)

/-- A dart at one of the two corners has its crossing in the set. -/
theorem point_mem_of_fst_eq {d : P.Dart}
    (h : d.1 = W.corner.1 ∨ d.1 = (P.edge W.corner).1) : A.point d ∈ W.K := by
  have key : ∀ e : P.Dart, d.1 = e.1 → A.point d = A.point e := fun e he => by
    rw [show A.point d = A.point (d.1, 0) from A.point_eq d.1 d.2, he]
    exact (A.point_eq e.1 e.2).symm
  rcases h with h | h
  · exact key _ h ▸ W.point_corner
  · exact key _ h ▸ W.point_edge_corner

end BigonChange

end Diagram.RawPD.ComplexDrawing

end

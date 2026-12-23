import Canon.Lemmas.Bordism.Higher.CutPoints.Change
import Canon.Lemmas.Bordism.Higher.CutPoints.SpreadCuts

/-!
# Moving framed bordisms with cut points towards their boxes

Bending every time towards the box of the intervals of length two about its cut points moves the
framed bordisms of width one, closed or with boundary theory, through framed bordisms of width one.
At the end the bordism depends on its part over the open box alone.

## Main definitions

* `HigherBord.CutData.spread w p`: the bordism at the time given by values at the vertices.

## Main results

* `HigherBord.CutData.IsWide.spread`, `HigherBord.CutData.HasWideBoundary.spread`: the width is
  kept.
-/

namespace HigherBord

noncomputable section

variable {n d l l' m : ℕ} {k : Fin d → ℕ}

namespace CutData

/-- The manifolds with every time bent towards its box, at the time given by values at the
vertices. -/
def spread (w : Fin (l + 1) → ℝ) (p : CutData n d m k l) : CutData n d m k l :=
  p.change (spreadMap (fun i => (p.cut i).widen one_pos) w)
    (spreadRate (fun i => (p.cut i).widen one_pos) w) fun i => (p.cut i).spread w

variable {p : CutData n d m k l} {w : Fin (l + 1) → ℝ}

/-- With the value zero at all vertices the manifolds do not move. -/
theorem spread_zero : p.spread (fun _ => 0) = p :=
  CutData.ext (funext fun _ => CutSimplex.spread_zero) (funext fun β => Set.ext fun z =>
    Iff.of_eq (congrArg (· ∈ p.graph β) (timeGraph_spread_zero z)))

/-- The moves are compatible with maps of extended simplices. -/
theorem spatial_spread (f : Fin (l' + 1) → Fin (l + 1)) :
    (p.spread w).spatial f = (p.spatial f).spread (w ∘ f) :=
  CutData.ext (funext fun _ => CutSimplex.spatial_spread f) (funext fun β => Set.ext fun z =>
    Iff.of_eq (congrArg (· ∈ p.graph β)
      (map_timeGraph_spread (I := fun i => (p.cut i).widen one_pos) (w := w) f z).symm))

/-- Closed manifolds stay closed manifolds. -/
theorem IsClosed.spread (h : p.IsClosed) (w : Fin (l + 1) → ℝ) : (p.spread w).IsClosed :=
  h.change (isTimeChange_spreadMap _ w) spreadMap_cuts

/-- The width is kept. -/
theorem IsWide.spread (h : p.IsWide 1) (w : Fin (l + 1) → ℝ) : (p.spread w).IsWide 1 :=
  h.change (isTimeChange_spreadMap _ w) zero_le_one abs_spreadMap_sub_le

/-- Manifolds with boundary stay manifolds with boundary, and the width is kept. -/
theorem HasWideBoundary.spread (h : p.HasWideBoundary 1) (w : Fin (l + 1) → ℝ) :
    (p.spread w).HasWideBoundary 1 :=
  h.change (isTimeChange_spreadMap _ w) zero_le_one spreadMap_cuts abs_spreadMap_sub_le

end CutData

end

end HigherBord

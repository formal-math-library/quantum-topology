import Canon.Lemmas.Bordism.Higher.CutPoints.SpreadSmooth
import Canon.Lemmas.Bordism.Higher.CutPoints.ToPBord

/-!
# Cut points of spread intervals

The lines bent into the box of a family of intervals send smooth families of cut points to the
middles of the intervals.  The intervals in between end at the intervals of length two about these
cut points.  A family of cut points is joined in the same way to the cut points of the intervals of
length two about it.

## Main definitions

* `HigherBord.IntSimplex.midCuts I`: the cut points of a family of intervals.
* `HigherBord.CutSimplex.spread t w`: the cut points in between.

## Main results

* `HigherBord.IntSimplex.spread_one`, `HigherBord.CutSimplex.spread_one`: the values at the end.
-/

open TangleGeneral

namespace HigherBord

noncomputable section

variable {k l m : ℕ}

namespace IntSimplex

variable (I : IntSimplex k l)

/-- The cut points that the lines bent into the box send to the middles of the intervals. -/
def midCuts : CutSimplex k l where
  t j s := midCut (fun j => I.a j s) (fun j => I.b j s) j
  smooth_t j := (I.isSmooth_ends 0).comp_contDiffAt (f := fun p => midCut p.2.1 p.2.2 j) fun s =>
    (contDiffAt_fst.comp _ contDiffAt_snd).midCut (contDiffAt_snd.comp _ contDiffAt_snd)
      (I.isOrderedIntervals s) j
  mono _ _ hij s := (I.isOrderedIntervals s).monotone_midCut hij

/-- With the value one at all vertices the intervals have length two and the cut points as
middles. -/
theorem spread_one : I.spread (fun _ => 1) = I.midCuts.widen one_pos :=
  IntSimplex.ext
    (funext₂ fun j s => by
      simp only [spread, ExtSimplex.stepTime_one]
      exact (I.isOrderedIntervals s).leftEnd_one j)
    (funext₂ fun j s => by
      simp only [spread, ExtSimplex.stepTime_one]
      exact (I.isOrderedIntervals s).rightEnd_one j)

end IntSimplex

namespace CutSimplex

variable (t : CutSimplex k l) (w : Fin (l + 1) → ℝ)

/-- The cut points of a family are ordered at every parameter. -/
theorem monotone (s : ExtSimplex l) : Monotone fun j => t.t j s := fun i j hij => t.mono i j hij s

/-- The time given by values at the vertices and the cut points of a family are smooth. -/
theorem isSmooth_cuts : ExtSimplex.IsSmooth fun s => (ExtSimplex.stepTime w s, fun j => t.t j s) :=
  (isSmooth_stepTime w).prodMk (ExtSimplex.isSmooth_pi t.smooth_t)

/-- The family of cut points on the way from a family of cut points to the cut points of the
intervals of length two about it, at the time given by values at the vertices. -/
def spread : CutSimplex k l where
  t j s := cutAt (fun j => t.t j s) (ExtSimplex.stepTime w s) j
  smooth_t j := (t.isSmooth_cuts w).comp_contDiffAt (f := fun p => cutAt p.2 p.1 j) fun s =>
    contDiffAt_fst.cutAt contDiffAt_snd (t.monotone s) (stepTime_mem w s) j
  mono _ _ hij s := monotone_cutAt (t.monotone s) (stepTime_mem w s) hij

variable {t w}

/-- With the value zero at all vertices the cut points are the given ones. -/
theorem spread_zero : t.spread (fun _ => 0) = t :=
  CutSimplex.ext (funext₂ fun j s => by simp [spread, ExtSimplex.stepTime_zero])

/-- With the value one at all vertices the cut points are those of the intervals of length two. -/
theorem spread_one : t.spread (fun _ => 1) = (t.widen one_pos).midCuts :=
  CutSimplex.ext (funext₂ fun j s => by
    simp only [spread, ExtSimplex.stepTime_one]
    exact cutAt_one _ j)

/-- The cut points in between are compatible with maps of extended simplices. -/
theorem spatial_spread (f : Fin (m + 1) → Fin (l + 1)) :
    (t.spread w).spatial f = (t.spatial f).spread (w ∘ f) :=
  CutSimplex.ext (funext₂ fun j s => by simp [spread, spatial, ExtSimplex.stepTime_map])

end CutSimplex

section Times

variable {d : ℕ} {k : Fin d → ℕ} {I : ∀ i, IntSimplex (k i) l} {t : ∀ i, CutSimplex (k i) l}
  {w : Fin (l + 1) → ℝ}

/-- The bent lines send the cut points in between to the given cut points. -/
theorem spreadMap_cuts (i : Fin d) (j : Fin (k i + 1)) (s : ExtSimplex l) :
    spreadMap (fun i => (t i).widen one_pos) w i (((t i).spread w).t j s) s = (t i).t j s :=
  boxBend_cutAt ((t i).monotone s) (stepTime_mem w s) j

/-- The bent lines send the points at distance at most one from the cut points in between to points
at distance at most one from the given cut points. -/
theorem abs_spreadMap_sub_le (i : Fin d) (j : Fin (k i + 1)) (s : ExtSimplex l) (x : ℝ)
    (hx : |x - ((t i).spread w).t j s| ≤ 1) :
    |spreadMap (fun i => (t i).widen one_pos) w i x s - (t i).t j s| ≤ 1 := by
  have hx' : |x - cutAt (fun j => (t i).t j s) (ExtSimplex.stepTime w s) j| ≤ 1 := hx
  obtain ⟨h1, h2⟩ := abs_le.1 hx'
  have h3 := le_boxBend_of_cutAt_le ((t i).monotone s) (stepTime_mem w s) (j := j) (x := x)
    (by linarith)
  have h4 := boxBend_le_of_le_cutAt ((t i).monotone s) (stepTime_mem w s) (j := j) (x := x)
    (by linarith)
  exact abs_le.2 ⟨neg_le_sub_iff_le_add.2 (sub_le_iff_le_add.1 h3), sub_le_iff_le_add'.2 h4⟩

end Times

end

end HigherBord

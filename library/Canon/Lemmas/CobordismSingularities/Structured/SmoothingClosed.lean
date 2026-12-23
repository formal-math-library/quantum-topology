import Canon.CobordismSingularities.Evaluation
import Canon.CobordismSingularities.Structured.Smoothing

/-!
# Smoothed fibres are closed cells

The moved fibres sit at the times `1/2` of the looped directions, so they have nothing over a
vertex of one of these directions: they represent objects of the looped bordisms of the shorter
datum, with unit on all the boundary.

## Main results

* `CobordismSingularities.StructuredSingularityDatum.notMem_box_of_looped`: the times of the
  moved fibres lie over no looped face.
* `CobordismSingularities.StructuredSingularityDatum.isTrivialOn_smoothedFibre`: the moved fibre
  of a smoothed frame has trivial looped boundary.
-/

open CategoryTheory Simplicial Opposite Bundle HigherBord HigherCat

namespace CobordismSingularities.StructuredSingularityDatum

variable {n k l : ℕ} (X : StructuredSingularityDatum n (k + 1))

/-- Over a looped face no time has the value `1/2` in all looped directions. -/
theorem notMem_box_of_looped {c : Fin n → SimplexCategory} (φ : c ⟶ morphismIndex n k)
    (hφ : (UnitPart.looped k (morphismIndex n k)).Mem φ) {q : (Fin n → ℝ) × ExtSimplex l}
    (hq : ∀ d : Fin n, (d : ℕ) < k → q.1 d = 1 / 2) :
    q ∉ boxFamily fun d => (linkIntervalsOver n k l d).reindex (φ d).toOrderHom := by
  obtain ⟨d, hd, a, ha⟩ := hφ
  intro hb
  refine SingularityDatum.half_notMem_reindex_endIntervals (φ d).toOrderHom
      (fun x => (ha x).trans (ha 0).symm)
    (ExtSimplex.map (fun _ => 0) q.2) ?_
  have h := hb d
  rw [hq d hd] at h
  simp only [linkIntervalsOver, linkIntervals, hd, if_true] at h
  exact h

/-- The moved fibre of a smoothed frame is a closed cell: on every looped face it is the empty
bordism, the unit. -/
theorem isTrivialOn_smoothedFibre (p : X.smoothFrames _⦋0⦌) :
    (UnitPart.looped k (morphismIndex n k)).IsTrivialOn (A := X.below.bord)
      (⟨(linkIntervalsOver n k 0, fun j _ => X.smoothedCylinder p.1.1 p.1.2 j,
        fun i j _ => X.smoothedWalls p.1.1 p.1.2 i j), p.2.2⟩ :
        X.below.toStructuredShape.Tuple 1 (fun d => (morphismIndex n k d).len) 0) := by
  intro c φ hφ
  refine StructuredShape.Tuple.ext rfl (fun j β => ?_) fun i j β => ?_
  · ext z
    refine iff_of_false (fun hz => ?_) fun hz => notMem_box_of_looped φ hφ hz.1.2.1 hz.2
    obtain ⟨β', hβ⟩ := Set.mem_iUnion.1 hz
    obtain ⟨-, hz'⟩ := Set.mem_iUnion.1 hβ
    exact notMem_box_of_looped φ hφ hz'.1.2.1 hz'.2
  · ext w
    refine iff_of_false (fun hw => ?_) fun hw =>
      notMem_box_of_looped φ hφ (fun d hd => (hw.1.2.1 d hd).1) hw.2
    obtain ⟨β', hβ⟩ := Set.mem_iUnion.1 hw
    obtain ⟨-, hw'⟩ := Set.mem_iUnion.1 hβ
    exact notMem_box_of_looped φ hφ (fun d hd => (hw'.1.2.1 d hd).1) hw'.2

end CobordismSingularities.StructuredSingularityDatum

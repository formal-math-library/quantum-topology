import Canon.CobordismSingularities.LinkEvaluation
import Canon.CobordismSingularities.Structured.ProductGraphs
import Canon.Lemmas.CobordismSingularities.Structured.HalfIntervalCone
import Canon.Lemmas.CobordismSingularities.Structured.OfFramedWalls

/-!
# The cone of the half-interval

The stratum of the manifold in the cone of the point at the end of the half-interval is the
segment bent along the curve of cones, at body coordinates `0`; the last component of its framing
is the component of a vector in the direction `0` before bending and the others are those in the
later directions.

## Main results

* `CobordismSingularities.mem_coneGraphs_halfIntervalEnd`: the triples of that stratum.
* `CobordismSingularities.splitLast_halfIntervalFrame_apply`: the components of the framing.
-/

open Bundle HigherBord CobordismProgram

namespace CobordismSingularities

/-- The last component of a vector in the frame of the half-interval is that of the direction `0`
and the others are those of the later directions. -/
theorem splitLast_halfIntervalFrame_apply (d : ℕ) (w : Fin (d + 1) → ℝ) :
    splitLast ((halfIntervalFrame d).repr.symm (WithLp.toLp 2 w)) =
      (w 0, WithLp.toLp 2 fun p : Fin d => w p.succ) := by
  have h : w = linkDirection (d + 1) 0 (w 0) (WithLp.toLp 2 fun p : Fin d => w p.succ) := by
    funext i
    cases i using Fin.cases <;> simp [linkDirection]
  conv_lhs => rw [h]
  exact splitLast_halfIntervalFrame _ _

/-- The triples of the stratum of the manifold in the cone of the end of the half-interval. -/
theorem mem_coneGraphs_halfIntervalEnd (d : ℕ) (β : Fin 1)
    (z : (halfIntervalEnd d).datum.toShape.Graph (0 : Fin 1).castSucc 0) :
    z ∈ (halfIntervalEnd d).datum.coneGraphs (halfIntervalEnd d).singularLabel
        (0 : Fin 1).castSucc β ↔
      ∃ s ∈ Set.Ico (0 : ℝ) (3 / 2), ∃ t ∈ boxFamily (linkIntervals (d + 1) 0),
        ∃ w : Fin (d + 1) → ℝ,
          z = bendPoint 0 s ((((0 : ℕ → ℝ), t), ((0 : ℕ → ℝ), w)),
            ⟨WithTopology.toTopology ⊥ (Link.regularLabel 0),
              (halfIntervalFrame d).repr.symm (WithLp.toLp 2 w)⟩) := by
  have hG : (halfIntervalEnd d).datum.link (Fin.last 0) (halfIntervalEnd d).singularLabel 0 =
      (fun y => (y.1, ⟨WithTopology.toTopology ⊥ (Link.regularLabel 0), y.2.snd⟩)) ''
        (halfIntervalEndSimplex d).graphInf := rfl
  have h0 : linkEmb 0 0 (0 : ℕ → ℝ) = 0 := linkEmb_zero le_rfl
  refine Iff.trans (iff_of_eq (congrArg (z ∈ ·) ((halfIntervalEnd d).datum.coneGraphs_castSucc
    (halfIntervalEnd d).singularLabel (0 : Fin 1) β))) ?_
  show z ∈ bendGraph 0 (linkGraph 0 0 '' (halfIntervalEnd d).datum.link (Fin.last 0)
    (halfIntervalEnd d).singularLabel 0) ↔ _
  rw [hG]
  constructor
  · rintro ⟨s, hs, _, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
    obtain ⟨h1, h2, h3, h4⟩ := (StrSimplex.mem_graphInf_box _ _ _ y).1 hy
    refine ⟨s, hs, y.1.1.2, h2, y.1.2.2, congrArg (bendPoint 0 s) ?_⟩
    refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl)) ?_
    · exact (congrArg (linkEmb 0 0) h1).trans h0
    · exact (congrArg (linkEmb 0 0) h3).trans h0
    · show (⟨WithTopology.toTopology ⊥ (Link.regularLabel 0), y.2.snd⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin (d + 1))) (Bundle.Trivial
          (WithDiscreteTopology (Link.Label 0 0)) (EuclideanSpace ℝ (Fin (d + 1))))) = _
      rw [h4]
      rfl
  · rintro ⟨s, hs, t, ht, w, rfl⟩
    refine ⟨s, hs, _, ⟨_, ⟨(((0, t), (0, w)), ⟨PUnit.unit,
        (halfIntervalFrame d).repr.symm (WithLp.toLp 2 w)⟩),
      (StrSimplex.mem_graphInf_box _ _ _ _).2 ⟨rfl, ht, rfl, rfl⟩, rfl⟩, rfl⟩, ?_⟩
    exact congrArg (bendPoint 0 s) (Prod.ext (Prod.ext (Prod.ext h0.symm rfl)
      (Prod.ext h0.symm rfl)) rfl)

end CobordismSingularities

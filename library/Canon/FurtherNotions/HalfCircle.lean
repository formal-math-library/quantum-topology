/-
The first half of the bounding circle.
-/
import Canon.HigherFusion.GappedBoundary.FramedCircle

/-!
# The first half of the bounding circle

The bounding circle, cut at `t₀ = 1/2`, is the composite of two half circles, one from the empty
manifold to two points and one back. In the framed bordisms the second is the evaluation `e` of a
point and its dual and the first is the left adjoint `e^L` of `e`.

## Main definitions

* `FurtherNotions.halfCircle`: the first half, as a vertex of the level `(1, 0, 0)` of the framed
  bordisms.
-/

open CategoryTheory Simplicial Opposite Bundle
open HigherCat HigherCat.NUpleSimplicialSpace HigherBord HigherFusion

noncomputable section

namespace FurtherNotions

/-- The intervals of the first half of a circle: `[0, 1/4] ≤ [7/16, 9/16]` in the first direction,
the unit interval in the other two. -/
def halfCircleIntervals : ∀ i : Fin 3, IntSimplex (arrowLevel i).len 0
  | ⟨0, _⟩ => IntSimplex.constPair 0 0 (1 / 4) (7 / 16) (9 / 16) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  | ⟨1, _⟩ => IntSimplex.unitFamily 0 0
  | ⟨2, _⟩ => IntSimplex.unitFamily 0 0

/-- The half annulus is a bordism: it misses the first interval, and over the second one it runs
along `t₀`. -/
theorem isGraphBordism_halfCircle : IsGraphBordism halfCircleIntervals circleHeight := by
  have hpos : ∀ x ∈ planarGraph halfCircleIntervals circleHeight, 0 < x.2.1 1 ∧ x.2.1 1 < 1 :=
    fun x hx => hx.2 1
  refine ⟨contDiff_circleHeight, ⟨1 / 4, fun x hx =>
    (abs_lt_of_circleHeight_lt_one (q := (x.1 0, x.2.1 0)) (hx.1 ▸ (hpos x hx).2)).1.le⟩,
    fun j x hx h1 h2 => ?_, fun j x hx _ _ => ?_⟩
  · rw [fderiv_circleHeight]
    have h := hx.1
    unfold circleHeight at h
    have h0 := (hpos x hx).1
    have ha := abs_lt_of_circleHeight_lt_one (q := (x.1 0, x.2.1 0)) (hx.1 ▸ (hpos x hx).2)
    fin_cases j
    · exact absurd (show x.2.1 0 ≤ 1 / 4 from h2) (not_le.2 ha.2.1)
    · have h3 : 7 / 16 ≤ x.2.1 0 := h1
      have h4 : x.2.1 0 ≤ 9 / 16 := h2
      intro h5
      have h6 : x.1 0 = 0 := by linarith
      simp only [h6] at h
      nlinarith
  · exact exists_fderiv_circleHeight_ne_zero (hx.1 ▸ by linarith [(hpos x hx).1])

/-- The half annulus with the bounding framing, as a family over the point. -/
def halfCircleSimplex : StrSimplex (EuclideanSpace ℝ (Fin 3))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 3))) 1 3 3 (fun i => (arrowLevel i).len) 0 :=
  planarStrSimplex halfCircleIntervals circleHeight isGraphBordism_halfCircle
    (fun _ => boundingForm) (fun _ _ hu h => eq_zero_of_boundingForm hu h)
    (continuous_boundingForm.comp continuous_snd)

/-- The first half of the circle with its bounding 3-framing, as a 1-morphism from the empty
manifold to two points of the 3-framed bordisms. It is the part of `HigherFusion.boundingCircle`
before the cut at `t₀ = 1/2`: the same annulus with the same framing, between the intervals
`[0, 1/4]` and `[7/16, 9/16]` of `t₀`.

See more: freed-teleman-gapped-boundary-3d p.23
See more: freed-teleman-gapped-boundary-3d p.22
Convention: it is `e^L` of the source, as `S¹_b ≅ e ∘ e^L`; thickened to a bordism cut in three directions, like the circle. -/
def halfCircle : (((PBordFrGamma 3 3).obj (1 : ℕ)).obj (op arrowLevel)) _⦋0⦌ :=
  ⟨(halfCircleIntervals, fun _ => halfCircleSimplex.graphInf),
    ⟨1, fun _ => ⟨halfCircleSimplex, rfl, rfl⟩⟩, Subsingleton.pairwise⟩

end FurtherNotions

end

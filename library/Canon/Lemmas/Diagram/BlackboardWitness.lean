/-
Framed unknots over the round circle, and the vertical field over a plane diagram.
-/
import Canon.Lemmas.Diagram.BlackboardLift
import Canon.Lemmas.Diagram.Vertical
import Canon.Lemmas.Knot.FlatLink
import Canon.Lemmas.Knot.Curl

/-!
# Framed knots over the round circle

The round circle is a plane diagram of the unknot without crossings.  This file collects framed
unknots over it with four different fields: the horizontal normals pointing to the centre, the
horizontal normals pointing away from it, the constant vertical field, and a horizontal field that
is not perpendicular to the circle.  It also shows that over any plane diagram the constant
vertical field and the field of horizontal normals give isotopic framed links.

## Main definitions and results

* `Diagram.roundCircle`: the round circle as a knot diagram.
* `Diagram.inwardUnknot`, `Diagram.outwardUnknot`, `Diagram.verticalUnknot`,
  `Diagram.skewUnknot`: four framed unknots.
* `Diagram.PlaneDiagram.IsProjectionOf.blackboard_isotopic_horizontalFramed`: the constant vertical
  field and the field of horizontal normals of a link over a plane diagram are isotopic.
-/

open scoped Manifold ContDiff

namespace Diagram

/-- The vertical unit vector is not a multiple of a vector with nonzero horizontal part. -/
theorem vertical_ne_smul {v : EuclideanSpace ℝ (Fin 3)} (hv : v 0 ≠ 0 ∨ v 1 ≠ 0) (c : ℝ) :
    vertical ≠ c • v := by
  have h := leftNormal_combination_ne hv (a := 0) (b := 1) (Or.inr one_ne_zero) c
  simpa [vertical] using h

namespace PlaneDiagram

variable {n : ℕ}

/-- The constant vertical field is nowhere tangent to a link over a plane diagram. -/
theorem IsProjectionOf.vertical_ne_smul_deriv {D : PlaneDiagram n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : D.IsProjectionOf L) (i : Fin n) (t c : ℝ) : vertical ≠ c • deriv (L i) t :=
  vertical_ne_smul (h.deriv_horizontal i t) c

/-- **The vertical field and the horizontal normals are isotopic.**  A link over a plane diagram
framed by the constant vertical field is isotopic, as a framed link, to the same link framed by
the quarter turn of the horizontal part of its velocity: the field is turned in the plane spanned
by the two. -/
theorem IsProjectionOf.blackboard_isotopic_horizontalFramed {D : PlaneDiagram n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : D.IsProjectionOf L) :
    (Knot.FramedLink.blackboard L vertical h.vertical_ne_smul_deriv).IsotopicB
      (horizontalFramed L h.deriv_horizontal) := by
  refine Knot.FramedLink.isotopic_of_framing_family _ _ (fun _ _ => rfl)
    (fun u i t => Real.sin (Real.pi / 2 * u) • leftNormal (deriv (L i) t) +
      Real.cos (Real.pi / 2 * u) • vertical) ?_ ?_ ?_ ?_ ?_
  · intro i
    have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => leftNormal (deriv (L i) p.2) :=
      (contDiff_leftNormal (contDiff_infty_iff_deriv.1 (L.contDiff i)).2).comp contDiff_snd
    have hu : ContDiff ℝ ∞ fun p : ℝ × ℝ => p.1 := contDiff_fst
    have hc : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.cos (Real.pi / 2 * p.1) :=
      Real.contDiff_cos.comp (contDiff_const.mul hu)
    have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.sin (Real.pi / 2 * p.1) :=
      Real.contDiff_sin.comp (contDiff_const.mul hu)
    exact (hs.smul h2).add (hc.smul contDiff_const)
  · intro u _ i t
    simp only [periodic_deriv_link L i t]
  · intro u _ i t c
    refine leftNormal_combination_ne (h.deriv_horizontal i t) ?_ c
    by_cases hcos : Real.cos (Real.pi / 2 * u) = 0
    · left
      intro hsin
      have := Real.sin_sq_add_cos_sq (Real.pi / 2 * u)
      rw [hcos, hsin] at this
      norm_num at this
    · right
      exact hcos
  · intro i t
    simp
  · intro i t
    simp

/-- The diagram of a link with embedded vertical projection is the vertical projection of the
link. -/
theorem isProjectionOf_ofLinkInjective
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (himm : ∀ i t, vertProj (deriv (L i) t) ≠ 0)
    (hinj : ∀ i j s t, vertProj (L i s) = vertProj (L j t) → SameParam i j s t) :
    (ofLinkInjective L himm hinj).IsProjectionOf L :=
  isProjectionOf_ofLink L himm _ _

end PlaneDiagram

/-! ### The round circle and four framed unknots -/

/-- The round circle `t ↦ (cos t, sin t)` as a knot diagram without crossings: the vertical
projection of the unknot. -/
noncomputable def roundCircle : PlaneDiagram 1 :=
  PlaneDiagram.ofLinkInjective Knot.unknot
    (Knot.vertProj_deriv_ne_zero_of_flat Knot.unknot Knot.unknot_apply_two)
    (Knot.sameParam_of_vertProj_eq_of_flat Knot.unknot Knot.unknot_apply_two)

/-- The round circle is the vertical projection of the unknot. -/
theorem roundCircle_isProjectionOf_unknot : roundCircle.IsProjectionOf Knot.unknot :=
  PlaneDiagram.isProjectionOf_ofLinkInjective Knot.unknot _ _

/-- The points of the round circle. -/
theorem roundCircle_apply (i : Fin 1) (t : ℝ) : roundCircle i t = !₂[Real.cos t, Real.sin t] := by
  rw [roundCircle_isProjectionOf_unknot.1 i t]
  simp [vertProj, Knot.unknot, Knot.unknotCurve]

/-- The round circle has no crossing. -/
theorem crossings_roundCircle : roundCircle.crossings = ∅ :=
  PlaneDiagram.crossings_ofLinkInjective Knot.unknot _ _

/-- The velocity of the unknot. -/
theorem deriv_unknot (i : Fin 1) (t : ℝ) :
    deriv (Knot.unknot i) t = !₂[-Real.sin t, Real.cos t, 0] :=
  (Knot.hasDerivAt_unknotCurve t).deriv

/-- The unknot framed by the horizontal unit normals that point to the centre of the circle. -/
noncomputable def inwardUnknot : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1 :=
  horizontalFramed Knot.unknot roundCircle_isProjectionOf_unknot.deriv_horizontal

@[simp] theorem inwardUnknot_toLink : inwardUnknot.toLink = Knot.unknot := rfl

/-- The field of the inward framed unknot at the point `(cos t, sin t, 0)` is
`(-cos t, -sin t, 0)`. -/
theorem inwardUnknot_framing (i : Fin 1) (t : ℝ) :
    inwardUnknot.framing i t = !₂[-Real.cos t, -Real.sin t, 0] := by
  rw [inwardUnknot, horizontalFramed_framing, deriv_unknot]
  simp [leftNormal]

/-- The unknot framed by the horizontal unit normals that point away from the centre of the
circle: the field of position vectors. -/
noncomputable def outwardUnknot : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1 where
  toLink := Knot.unknot
  framing _ t := Knot.unknotCurve t
  contDiff_framing' _ := Knot.contDiff_unknotCurve
  periodic_framing' _ := Knot.periodic_unknotCurve
  not_tangent' i t c := by
    rw [deriv_unknot]
    intro h
    have e0 : Real.cos t = c * -Real.sin t := by
      simpa [Knot.unknotCurve] using congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 0) h
    have e1 : Real.sin t = c * Real.cos t := by
      simpa [Knot.unknotCurve] using congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 1) h
    have hc : Real.cos t * (1 + c ^ 2) = 0 := by linear_combination e0 - c * e1
    have hc0 : Real.cos t = 0 := by
      rcases mul_eq_zero.1 hc with h' | h'
      · exact h'
      · nlinarith [sq_nonneg c]
    have hs0 : Real.sin t = 0 := by rw [e1, hc0, mul_zero]
    have := Real.sin_sq_add_cos_sq t
    rw [hc0, hs0] at this
    norm_num at this

@[simp] theorem outwardUnknot_toLink : outwardUnknot.toLink = Knot.unknot := rfl

/-- The field of the outward framed unknot at the point `(cos t, sin t, 0)` is
`(cos t, sin t, 0)`. -/
theorem outwardUnknot_framing (i : Fin 1) (t : ℝ) :
    outwardUnknot.framing i t = !₂[Real.cos t, Real.sin t, 0] := rfl

/-- The unknot framed by the constant vertical field. -/
noncomputable def verticalUnknot : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1 :=
  Knot.FramedLink.blackboard Knot.unknot vertical
    roundCircle_isProjectionOf_unknot.vertical_ne_smul_deriv

@[simp] theorem verticalUnknot_toLink : verticalUnknot.toLink = Knot.unknot := rfl

/-- The field of the vertically framed unknot is the vertical unit vector. -/
theorem verticalUnknot_framing (i : Fin 1) (t : ℝ) : verticalUnknot.framing i t = vertical := rfl

/-- The unknot framed by the sum of the inward horizontal normal and of the velocity: a horizontal
field that is nowhere tangent and nowhere perpendicular to the circle. -/
noncomputable def skewUnknot : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1 where
  toLink := Knot.unknot
  framing i t := leftNormal (deriv (Knot.unknot i) t) + deriv (Knot.unknot i) t
  contDiff_framing' i :=
    (contDiff_leftNormal (contDiff_infty_iff_deriv.1 (Knot.unknot.contDiff i)).2).add
      (contDiff_infty_iff_deriv.1 (Knot.unknot.contDiff i)).2
  periodic_framing' i t := by
    simp only [periodic_deriv_link Knot.unknot i t]
  not_tangent' i t c := by
    intro h
    apply leftNormal_ne_smul (roundCircle_isProjectionOf_unknot.deriv_horizontal i t) (c - 1)
    rw [sub_smul, one_smul, ← h]
    simp

@[simp] theorem skewUnknot_toLink : skewUnknot.toLink = Knot.unknot := rfl

/-- The field of the skew framed unknot at the point `(cos t, sin t, 0)` is
`(-cos t - sin t, cos t - sin t, 0)`. -/
theorem skewUnknot_framing (i : Fin 1) (t : ℝ) :
    skewUnknot.framing i t = !₂[-Real.cos t - Real.sin t, Real.cos t - Real.sin t, 0] := by
  show leftNormal (deriv (Knot.unknot i) t) + deriv (Knot.unknot i) t = _
  rw [deriv_unknot]
  ext k
  fin_cases k
  · simp [leftNormal]
    exact rfl
  · simp [leftNormal]
    exact neg_add_eq_sub _ _
  · simp [leftNormal]

/-- The figure eight is the vertical projection of the curl. -/
theorem curlDiagram_isProjectionOf_curl : Knot.curlDiagram.IsProjectionOf Knot.curl :=
  PlaneDiagram.isProjectionOf_ofLink Knot.curl _ _ _

/-- The curl framed by the quarter turn of the horizontal part of its velocity. -/
noncomputable def horizontalCurl : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1 :=
  horizontalFramed Knot.curl curlDiagram_isProjectionOf_curl.deriv_horizontal

@[simp] theorem horizontalCurl_toLink : horizontalCurl.toLink = Knot.curl := rfl

end Diagram

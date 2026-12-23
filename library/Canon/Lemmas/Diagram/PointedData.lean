/-
Codes placed on plane diagrams: arcs, curves without crossings, and the left trefoil with a far
round circle.
-/
import Canon.Diagram.Component
import Canon.Diagram.Presents
import Canon.Lemmas.Diagram.Descending
import Canon.Lemmas.Diagram.LoopReversal
import Canon.Lemmas.Diagram.MarkedArc
import Canon.Lemmas.Diagram.PlaneLift
import Canon.Lemmas.Diagram.Presents
import Canon.Lemmas.Diagram.PresentsAddLoop
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.PositiveDiagrams
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Knot.TrefoilKnotted
import Canon.Lemmas.Knot.TrivialLink
import Canon.Lemmas.LinkPoly.JonesInvariance
import Canon.Lemmas.LinkPoly.KauffmanWitness

/-!
# Arcs and curves of a diagram of a link of the 3-sphere

Facts about the placement of a code on a plane diagram that serve the diagrams with a marked
point, and a split link with distinguishable components together with its diagram.

## Main definitions and results

* `Diagram.PD.component_isotopic_unknot_of_notMem_crossings`: a curve of a projection that passes
  through no crossing is the projection of an unknotted component.
* `Diagram.PD.IsDiagramOfSphere.exists_isMarking`: the data of a diagram of a link of the sphere.
* `Knot.trefoilWithCircle`: the left trefoil with a far round circle, and
  `Diagram.PD.exists_isDiagramOfSphere_trefoilWithCircle`: its diagram.
-/

open scoped Manifold ContDiff

namespace Diagram

namespace PD

variable {k : ℕ} {P : PD} {o : P.Orientation}

/-- A curve of the vertical projection of a link of `ℝ³` that passes through no crossing is the
projection of an unknotted component: if the link is isotopic in the 3-sphere to `K`, the
component of `K` with the same label is isotopic to the unknot of the sphere. -/
theorem component_isotopic_unknot_of_notMem_crossings
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
    {D : PlaneDiagram k} (hK : K.IsotopicB L.toSphere) (hproj : D.IsProjectionOf L) {i : Fin k}
    (hi : ∀ t, D i t ∉ D.crossings) : (K.component i).IsotopicB Knot.unknot.toSphere := by
  have hp : (D.loopDiagram i hi).IsProjectionOf (L.component i) :=
    ⟨fun _ t => hproj.1 i t, fun _ _ s t hst hne =>
      absurd (D.mem_crossings hst fun hs => hne ⟨Subsingleton.elim _ _, hs.2⟩) (hi s)⟩
  have hu : (L.component i).IsotopicB Knot.unknot :=
    hp.isDiagramOf.isotopic_unknot_of_crossingNumber_le_two
      (by rw [D.crossingNumber_loopDiagram i hi]; norm_num)
  exact (hK.component i).trans hu.toSphere

/-- A diagram of a link of the 3-sphere comes with a link `L` of `ℝ³` whose image in the sphere
is isotopic to the given link, with the vertical projection `D` of `L`, and with a placement of
the darts of the code on `D`. -/
theorem IsDiagramOfSphere.exists_isMarking
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k}
    (h : P.IsDiagramOfSphere o K) :
    ∃ (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k)
      (D : PlaneDiagram k) (comp : P.Dart → Fin k) (par : P.Dart → ℝ),
      K.IsotopicB L.toSphere ∧ D.IsProjectionOf L ∧ P.IsMarking o D comp par := by
  obtain ⟨L, hK, D, ⟨comp, par, hm⟩, L', hL, hproj⟩ := h
  exact ⟨L', D, comp, par, hK.trans hL.toSphere, hproj, hm⟩

/-- All darts of a diagram of a knot lie on one component of the code, and this stays so when a
component without crossings is added to the code. -/
theorem IsDiagramOf.componentOf_addLoop_eq
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : P.IsDiagramOf o L) (d d' : P.addLoop.Dart) :
    P.addLoop.componentOf d = P.addLoop.componentOf d' := by
  obtain ⟨D, ⟨comp, par, hm⟩, -⟩ := h
  have hrel : StateCircles.circleSetoid P.edge P.opp d d' :=
    hm.rel_of_comp_eq (Subsingleton.elim _ _)
  exact congrArg Sum.inl (Quotient.sound (s := P.addLoop.componentSetoid) hrel)

end PD

end Diagram

namespace Knot

/-- The first coordinate of a point of the trefoil curve is at most `3`. -/
theorem trefoilCurve_apply_zero_le (t : ℝ) : trefoilCurve t 0 ≤ 3 := by
  rw [trefoilCurve_apply_zero]
  nlinarith [Real.cos_le_one (3 * t), Real.neg_one_le_cos (3 * t), Real.cos_le_one (2 * t),
    Real.neg_one_le_cos (2 * t),
    mul_nonneg (by linarith [Real.neg_one_le_cos (3 * t)] : (0 : ℝ) ≤ 2 + Real.cos (3 * t))
      (by linarith [Real.cos_le_one (2 * t)] : (0 : ℝ) ≤ 1 - Real.cos (2 * t))]

/-- The centre `(10, 0, 0)` of a round circle far from the trefoil. -/
def farCentre : EuclideanSpace ℝ (Fin 3) := !₂[10, 0, 0]

/-- The horizontal unit circle about `(10, 0, 0)` misses the left trefoil. -/
theorem leftTrefoil_ne_farCircle (i : Fin 1) (s t : ℝ) :
    leftTrefoil i s ≠ farCentre + (1 : ℝ) • unknotCurve t := by
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have h1 : trefoilCurve s 0 = 10 + Real.cos t := by
    simpa [farCentre, unknotCurve, leftTrefoil] using h0
  linarith [trefoilCurve_apply_zero_le s, Real.neg_one_le_cos t]

/-- The left trefoil together with a round circle far from it: a split link whose component `0`
is the trefoil and whose component `1` is the horizontal unit circle about `(10, 0, 0)`. -/
noncomputable def trefoilWithCircle :
    Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2 :=
  leftTrefoil.snocCircle farCentre 1 one_ne_zero leftTrefoil_ne_farCircle

/-- The component `0` of the trefoil with a far circle is the left trefoil. -/
theorem trefoilWithCircle_component_zero : trefoilWithCircle.component 0 = leftTrefoil := by
  refine Link.ext fun j t => ?_
  have h := congrFun (leftTrefoil.snocCircle_castSucc farCentre 1 one_ne_zero
    leftTrefoil_ne_farCircle (0 : Fin 1)) t
  rw [Subsingleton.elim j 0]
  exact h

/-- The trefoil component of the trefoil with a far circle is knotted in the 3-sphere. -/
theorem not_isotopic_trefoilWithCircle_component_zero :
    ¬ (trefoilWithCircle.toSphere.component 0).IsotopicB unknot.toSphere := by
  intro h
  have h' : leftTrefoil.toSphere.IsotopicB unknot.toSphere := by
    rw [← trefoilWithCircle_component_zero]
    exact h
  exact not_isotopic_leftTrefoil_unknot (Link.isotopic_toSphere_iff.1 h')

end Knot

namespace Diagram

namespace PD

/-- The standard code of the left trefoil is not a diagram of the unknot of the 3-sphere: its
Jones polynomial is not `1`. -/
theorem not_isDiagramOfSphere_trefoilCode_unknot :
    ¬ (Example.trefoilCode true).IsDiagramOfSphere (Example.trefoilCodeOrientation true)
      Knot.unknot.toSphere := by
  intro h
  have h2 : (LinkPoly.KauffmanWitness.unlink 1).IsDiagramOfSphere
      ⟨fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0, fun _ => true⟩
      (Knot.unlink 1).toSphere :=
    isDiagramOfSphere_unlink_of_numCrossings_eq_zero (LinkPoly.KauffmanWitness.unlink 1) _ rfl
  rw [Knot.unlink_one_eq_unknot] at h2
  have h3 := h.jones_eq h2 (Knot.Link.IsotopicB.refl _)
  rw [jones_trefoilCode, LinkPoly.jones_of_crossingless_of_loops_eq_one _ _ rfl rfl,
    ← LaurentPolynomial.T_zero] at h3
  have hc := congrArg (fun f : LaurentPolynomial ℤ => f.coeff (-8)) h3
  simp [LaurentPolynomial.T_apply, -LaurentPolynomial.T_zero] at hc

/-- The standard code of the left trefoil with one more loop is a diagram of the left trefoil
with a far round circle, for some direction of the code. -/
theorem exists_isDiagramOfSphere_trefoilWithCircle :
    ∃ o' : (Example.trefoilCode true).addLoop.Orientation,
      (Example.trefoilCode true).addLoop.IsDiagramOfSphere o' Knot.trefoilWithCircle.toSphere := by
  obtain ⟨o', h⟩ := Skein.KauffmanSphere.isDiagramOf_addLoop (K := Knot.trefoilWithCircle)
    (K₀ := Knot.leftTrefoil) (q := Knot.farCentre) (r := 1)
    (fun i t => (congrFun (Knot.leftTrefoil.snocCircle_castSucc Knot.farCentre 1 one_ne_zero
      Knot.leftTrefoil_ne_farCircle i) t).symm)
    isDiagramOf_trefoilCode_leftTrefoil one_pos
    (fun t => by
      have h := congrFun (Knot.leftTrefoil.snocCircle_last Knot.farCentre 1 one_ne_zero
        Knot.leftTrefoil_ne_farCircle) t
      rw [Knot.trefoilWithCircle, h]
      congr 1
      ext j
      fin_cases j <;> simp [Knot.unknotCurve])
    (fun i t => by
      have h1 : Knot.leftTrefoil i t 0 ≤ 3 := Knot.trefoilCurve_apply_zero_le t
      have h2 : Knot.farCentre 0 = 10 := by simp [Knot.farCentre]
      rw [h2]
      nlinarith [sq_nonneg (Knot.leftTrefoil i t 1 - Knot.farCentre 1)])
  exact ⟨o', h.toSphere⟩

end PD

end Diagram

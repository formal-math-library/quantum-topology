/-
The integral of a diagram on a line as an integral of Jacobian determinants.
-/
import Canon.Lemmas.Checks.Jacobi.LineForm
import Canon.Lemmas.Checks.KnotIntegral.Jacobian
import Canon.Lemmas.Jacobi.Invariance.FaceAnomalous

/-!
# The integral of a diagram on a line

The configurations of a diagram on the lines through the origin, modulo translations along the line
and positive homotheties, are mapped to a product of spheres by the directions of the edges.  The
number `I(Γ)` is the integral of the pulled-back volume form of total mass one: the Jacobian
determinant of the directions in the coordinates of the configurations, divided by `4π` for each
edge.  The two coordinates of the line stand in the places of the first and of the last leg, where
the translation and the homothety stand in the orientation of the configurations on one line.

## Main results

* `Checks.KnotAnomaly.anomalyDensity_eq_det`: the form in the coordinates.
* `Checks.KnotAnomaly.anomalyIntegral_eq`: the integral.
-/

open Jacobi Jacobi.Diagram Module
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace Checks.KnotAnomaly

open KnotIntegral (IsPositiveFrame directionMatrix)

variable {t m : ℕ}

/-- The direction of the edge that starts at the half-edge `h`, in a configuration on a line. -/
def edgeDirection (D : Diagram (Fin t) (Fin (m + 2))) (h : HalfEdge (Fin t) (Fin (m + 2)))
    (c : Coordinates t m) : Space :=
  ‖linePosition c (vertexOf (D.pair h)) - linePosition c (vertexOf h)‖⁻¹ •
    (linePosition c (vertexOf (D.pair h)) - linePosition c (vertexOf h))

/-- The points of the vertices depend smoothly on the coordinates. -/
theorem differentiable_linePosition (v : Fin t ⊕ Fin (m + 2)) :
    Differentiable ℝ fun c : Coordinates t m => linePosition c v := by
  rcases v with v | l
  · exact differentiable_pi.1 differentiable_id.snd.snd v
  · have hd : Differentiable ℝ fun c : Coordinates t m => lineDirection c.1 := by
      refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.differentiable.comp
        (differentiable_pi.2 fun i => ?_)
      fin_cases i
      · exact (differentiable_fst.fst.sin).mul differentiable_fst.snd.cos
      · exact (differentiable_fst.fst.sin).mul differentiable_fst.snd.sin
      · exact differentiable_fst.fst.cos
    have hl : Differentiable ℝ fun c : Coordinates t m => lineParameter c.2.1 l := by
      refine Fin.cases ?_ (fun l => Fin.lastCases ?_ (fun l => ?_) l) l
      · simp [lineParameter]
      · simp [lineParameter]
      · simpa [lineParameter] using differentiable_pi.1 differentiable_id.snd.fst l
    exact hl.smul hd

/-- The derivative of the points of the vertices along the coordinate vectors. -/
theorem fderiv_linePosition (c : Coordinates t m) (v : Fin t ⊕ Fin (m + 2))
    (h : HalfEdge (Fin t) (Fin (m + 2))) :
    fderiv ℝ (fun c => linePosition c v) c (coordinateVector h) = lineFrame c h v := by
  have h1 : HasDerivAt (fun ε : ℝ => c + ε • coordinateVector h) (coordinateVector h) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (coordinateVector h)).const_add c
  have h2 := (differentiable_linePosition v (c + (0 : ℝ) • coordinateVector h)).hasFDerivAt
    |>.comp_hasDerivAt 0 h1
  rw [zero_smul, add_zero] at h2
  exact h2.unique (hasDerivAt_pi.1 (hasDerivAt_linePosition c h) v)

/-- **The form on the configurations on lines** is the Jacobian determinant of the directions of
the edges, divided by `4π` for every edge. -/
theorem anomalyDensity_eq_det {D : Diagram (Fin t) (Fin (m + 2))} (hD : D.IsLoopFree)
    {T : Finset (HalfEdge (Fin t) (Fin (m + 2)))} (hT : D.IsEdgeDirection T) {c : Coordinates t m}
    (hc : Function.Injective (linePosition c))
    {b : HalfEdge (Fin t) (Fin (m + 2)) → OrthonormalBasis (Fin 3) ℝ Space}
    (hb : ∀ h ∈ T, IsPositiveFrame (edgeDirection D h c) (b h)) :
    D.anomalyDensity c = ((4 * Real.pi)⁻¹) ^ T.card *
      (directionMatrix D T b (fun h => fderiv ℝ (edgeDirection D h) c) coordinateVector).det := by
  have hne : ∀ h, linePosition c (vertexOf h) ≠ linePosition c (vertexOf (D.pair h)) :=
    fun h e => hD h (hc e).symm
  rw [anomalyDensity, Invariance.directionFormValue_tails D
    (Invariance.isEdgeDirection_edgeTails D) hT,
    KnotIntegral.directionFormValue_eq_det D hT _ _ (fun h _ => hne h) hb]
  congr 2
  have key : ∀ h ∈ T, ∀ i : Fin 3, i ≠ 0 → ∀ a, ⟪b h i,
      fderiv ℝ (edgeDirection D h) c (coordinateVector a)⟫ =
        ⟪b h i, ‖linePosition c (vertexOf (D.pair h)) - linePosition c (vertexOf h)‖⁻¹ •
          (lineFrame c a (vertexOf (D.pair h)) - lineFrame c a (vertexOf h))⟫ := by
    intro h hh i hi a
    have hP : HasFDerivAt (fun c : Coordinates t m => linePosition c (vertexOf (D.pair h)) -
        linePosition c (vertexOf h)) _ c :=
      (differentiable_linePosition _ c).hasFDerivAt.sub
        (differentiable_linePosition _ c).hasFDerivAt
    refine (KnotIntegral.inner_fderiv_direction hP (sub_ne_zero.2 (hne h).symm) ?_
      (coordinateVector a)).trans ?_
    · have h0 : ⟪b h i, b h 0⟫ = 0 := (b h).inner_eq_zero hi
      rw [(hb h hh).normal, edgeDirection, inner_smul_right] at h0
      exact (mul_eq_zero.1 h0).resolve_left
        (inv_ne_zero (norm_ne_zero_iff.2 (sub_ne_zero.2 (hne h).symm)))
    · simp [fderiv_linePosition]
  ext a a'
  by_cases ha : a ∈ T
  · simp only [directionMatrix, if_pos ha]
    exact (key a ha 1 (by decide) a').symm
  · simp only [directionMatrix, if_neg ha]
    exact (key (D.pair a) ((hT _).2 (by rwa [D.pair_pair])) 2 (by decide) a').symm

/-- **The integral of a diagram on a line** is the integral over the configurations of the Jacobian
determinant of the directions of the edges, divided by `4π` for every edge. -/
theorem anomalyIntegral_eq {D : Diagram (Fin t) (Fin (m + 2))} (hD : D.IsLoopFree)
    {T : Finset (HalfEdge (Fin t) (Fin (m + 2)))} (hT : D.IsEdgeDirection T)
    {b : Coordinates t m → HalfEdge (Fin t) (Fin (m + 2)) → OrthonormalBasis (Fin 3) ℝ Space}
    (hb : ∀ c ∈ D.anomalyDomain, ∀ h ∈ T, IsPositiveFrame (edgeDirection D h c) (b c h)) :
    D.anomalyIntegral = ((4 * Real.pi)⁻¹) ^ T.card *
      ∫ c in D.anomalyDomain, (directionMatrix D T (b c)
        (fun h => fderiv ℝ (edgeDirection D h) c) coordinateVector).det := by
  rw [anomalyIntegral, ← MeasureTheory.integral_const_mul]
  exact MeasureTheory.setIntegral_congr_fun (Invariance.measurableSet_anomalyDomain D)
    fun c hc => anomalyDensity_eq_det hD hT hc.2.2 (hb c hc)

end Checks.KnotAnomaly

end

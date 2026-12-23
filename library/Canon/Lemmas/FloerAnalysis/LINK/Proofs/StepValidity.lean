/-
Balanced diagrams are valid, and diagrams of links in the three-sphere are balanced.
-/
import Canon.Lemmas.FloerAnalysis.LINK.Balanced
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.RelativeGradings

/-!
# Validity along steps

An admissible balanced diagram has classes between any two generators and relative gradings:
periodic domains are differences of potentials, so their index is twice their sum at the points
`w`, and balance is the other half.  Moves keep balance, so along a chain of moves through
admissible diagrams every diagram is valid as soon as the first is balanced, as a diagram of a
link in the three-sphere is.

## Main results

* `FloerAnalysis.Link.LinkPointed.IsBalanced.isValid`: admissible balanced diagrams are valid.
* `FloerAnalysis.Link.LinkPointed.IsDiagramOfLink.isBalanced`: diagrams of links are balanced.
-/

open Set Function Metric HeegaardFloer Manifold3
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link.LinkPointed

variable {k r : ℕ} {P Q : LinkPointed k} {comp : Fin k → Fin r}

/-- A balanced diagram has relative gradings. -/
theorem IsBalanced.exists_isRelativeGrading (h : P.IsBalanced comp) :
    ∃ M A, P.IsRelativeGrading comp M A :=
  P.exists_isRelativeGrading_of (fun i => h.z_notMem i)
    (PointedDiagram.nonempty_whitneyClass_of_isSpanned h.isSpanned)
    (fun _ => index_periodicDomain_of_isSpanned h.isSpanned)
    fun ψ hψ => by
      have : LocallyConnectedSpace P.D.Surface :=
        ChartedSpace.locallyConnectedSpace ℂ P.D.Surface
      exact h.sum_eq_zero ψ (isSplit_of_isPeriodicDomain
        (isClosed_iUnion_of_finite fun i => (P.D.isClosed_circles i).1)
        (isClosed_iUnion_of_finite fun i => (P.D.isClosed_circles i).2)
        (fun _ hp => P.D.exists_isCrossingChart hp) hψ)

/-- **An admissible balanced diagram is valid.** -/
theorem IsBalanced.isValid (h : P.IsBalanced comp) (hadm : P.D.IsAdmissible) : P.IsValid comp :=
  ⟨hadm, fun i => h.z_notMem i, PointedDiagram.nonempty_whitneyClass_of_isSpanned h.isSpanned,
    h.exists_isRelativeGrading⟩

/-- The circles of a pointed diagram of the three-sphere span. -/
theorem isSpanned_of_isDiagramOf {D : PointedDiagram}
    {o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hD : D.IsDiagramOf o) : D.IsSpanned := by
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  intro c
  obtain ⟨n, m, hnm⟩ := PointedDiagram.IsDiagramOf.degree_eq_sum hD c
  let cA : Fin D.d → C(Circle, D.Surface) :=
    fun i => ⟨D.lower i, D.isCurveFamily_lower.continuous i⟩
  let cB : Fin D.d → C(Circle, D.Surface) :=
    fun i => ⟨D.upper i, D.isCurveFamily_upper.continuous i⟩
  have he : Bruschlinsky.degree c =
      ∑ i, n i • Bruschlinsky.degree (cA i) + ∑ i, m i • Bruschlinsky.degree (cB i) := by
    refine LinearMap.ext fun a => ?_
    obtain ⟨u, rfl⟩ := Bruschlinsky.cls_surjective a
    simpa [cA, cB, Bruschlinsky.degree_cls] using hnm u
  rw [he]
  refine add_mem (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_)
    (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_)
  · exact degree_mem_windingSpan (γ := cA i) (D.lower_isSmoothEmbedding i).isEmbedding
      (Or.inl ⟨i, rfl⟩)
  · exact degree_mem_windingSpan (γ := cB i) (D.upper_isSmoothEmbedding i).isEmbedding
      (Or.inr ⟨i, rfl⟩)

/-- **A diagram of a link in the three-sphere is balanced.** -/
theorem IsDiagramOfLink.isBalanced {l : ℕ}
    {o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l} {comp : Fin k → Fin l}
    (hP : P.IsDiagramOfLink o L comp) : P.IsBalanced comp where
  isSpanned := isSpanned_of_isDiagramOf hP.isDiagramOf
  z_notMem := hP.z_mem_offCurves
  sum_eq_zero _ hφ :=
    alexander_rigid hP Diag.isNull_sphere_three
      (isPeriodicDomain_of_isSplit hφ fun y hy => absurd hy (notMem_empty y))

end FloerAnalysis.Link.LinkPointed

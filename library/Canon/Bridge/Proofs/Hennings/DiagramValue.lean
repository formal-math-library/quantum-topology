/-
The bracket of a framed diagram as a value of the Hennings algorithm of the other part of the library.
-/
import Canon.Bridge.Proofs.Hennings.TurnedBracket
import Canon.Bridge.Proofs.Hennings.TurnedFraming
import Canon.Bridge.Proofs.Hopf.Ribbon
import Canon.Bridge.Proofs.Surgery.Framing
import Canon.Hopf.Integral
import Canon.Lemmas.Hopf.Ribbon
import Canon.Other.Proofs.Lemmas.QuantumInvariant.HenningsAlgorithm

/-!
# The bracket of a framed diagram as a value of the algorithm

For a diagram of a link in the sphere whose self-writhes are the framings, the bracket of a
rotational Gauss code is a value of the algorithm with the same right integral on the framed link
of the diagram turned over.

## Main results

* `Hennings.exists_isHenningsAlgorithmValue_bracket`: the bracket as such a value.
-/

noncomputable section

open scoped Manifold ContDiff TensorProduct
open Real

namespace Hennings

variable {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A] {R : A ⊗[k] A} {v : A}
  {ι : Type*} [Fintype ι] {n m : ℕ} {D : Diagram.PlaneDiagram n} {b : Fin n → ℝ}
  {pos : Fin m → Bool} {W : Fin n → ℤ} {code : Fin n → List (Fin m × Bool × ℤ)}

/-- The bracket of a code of a diagram with the framings as self-writhes is a value of the
algorithm on a corresponding framed link of space. -/
theorem exists_isHenningsAlgorithmValue_bracket (hv : Hopf.IsRibbonElement k R v) {G : Aˣ}
    (hG : (G : A) = Hopf.balancingElement k R v) {lam : A →ₗ[k] k}
    (hlam : Hopf.IsRightIntegralOn k lam)
    (hχ : Canon.IsAdInvariant (lam ∘ₗ HopfAlgebra.antipode k)) (s t : ι → A)
    (hR : R = ∑ j, s j ⊗ₜ[k] t j)
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (hK : L.toLink.IsotopicB K.toSphere)
    (hD : D.IsProjectionOf K) (hf : ∀ i, D.selfWrithe i = L.framing i)
    (hc : IsRotationalGaussCode D b pos W code) :
    ∃ (F : Canon.SpatialFramedLink) (e : Fin n ≃ Fin F.numComponents),
      L.IsotopicB (Knot.IntFramedLink.ofPeriodOne F e).toSphere ∧
        Canon.IsHenningsAlgorithmValue hv.toOther lam F (bracket lam G s t pos W code) := by
  obtain ⟨α, d, hd, hval⟩ := exists_diagram_eq_bracket (hG ▸ hv.isPivotalElem_balancingElement)
    hv.toOther (by rw [← Hopf.balancingElement_eq_balancedElement hv, hG]) lam hχ s t hR hD hc
  let F := (K.turned α).blackboard hd.1.immersed
  refine ⟨F, Equiv.refl (Fin n), ?_, (Canon.isHenningsAlgorithmValue_iff hv.toOther hχ F _).2
    ⟨hlam, d, ?_, hval⟩⟩
  · refine ⟨Equiv.refl _, fun _ => true, ?_, fun i =>
      (K.framingNumber_blackboard_turned α hD hd i).trans (hf i)⟩
    have e : (K.mapEquiv (Knot.turnRot α π)).reorient (fun _ => true) =
        (Knot.IntFramedLink.ofPeriodOne F (Equiv.refl (Fin n))).toLink := by
      refine Knot.Link.ext fun i u => ?_
      show Knot.turnRot α π (K i (Knot.Link.flip true u)) = (K.turned α).curve i ((2 * π)⁻¹ * u)
      rw [K.turned_curve, Knot.Link.flip_true, mul_inv_cancel_left₀ two_pi_pos.ne']
    show ((L.toLink.reorient fun _ => true)).IsotopicB _
    rw [Knot.IntFramedLink.toSphere, ← e, Knot.Link.toSphere_reorient]
    exact (hK.trans (K.isotopicB_mapEquiv_turnRot α π).toSphere).reorient _
  · obtain ⟨r, hr⟩ := F.isIsotopicUnoriented_refl
    exact ⟨d.linkDiagram, Canon.UnorientedDiagram.isIso_refl _, r, K.turned α, hd, hr.symm⟩

end Hennings

end

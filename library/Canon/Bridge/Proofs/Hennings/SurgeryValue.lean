/-
The normalised brackets of the surgery links of a manifold.
-/
import Canon.Bridge.Proofs.Braid.ClosureSurgeryExists
import Canon.Bridge.Proofs.Hennings.DiagramValue
import Canon.Bridge.Proofs.Hennings.ManifoldValue
import Canon.Bridge.Proofs.Manifold.OrientedHomeomorph
import Canon.Bridge.Proofs.Manifold.OtherCopy
import Canon.Bridge.Proofs.Surgery.HalfSpaceModel
import Canon.Hennings.Invariant

/-!
# The normalised brackets of a manifold

Every closed connected oriented 3-manifold is surgery on a framed link, and the normalised
brackets of all surgery links of manifolds related by an orientation-preserving homeomorphism
are one scalar.

## Main results

* `Hennings.normalised_bracket_eq`: the normalised brackets agree.
* `Manifold.Orientation.exists_isSurgery`: a surgery link exists.
-/

noncomputable section

open scoped Manifold ContDiff TensorProduct
open Metric

namespace Hennings

section Unique

variable {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]
  {R : A ⊗[k] A} {v : A} {lam : A →ₗ[k] k} {ι : Type*} [Fintype ι] {s t : ι → A} {G : Aˣ}
  {n n' : ℕ} {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [BoundarylessManifold (𝓡∂ 3) M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace 3) M']
  [IsManifold (𝓡∂ 3) ∞ M'] [BoundarylessManifold (𝓡∂ 3) M']
  {o : Manifold.Orientation (𝓡∂ 3) M} {o' : Manifold.Orientation (𝓡∂ 3) M'}

/-- The normalised brackets of diagrams of surgery links of two manifolds related by an
orientation-preserving homeomorphism are equal. -/
theorem normalised_bracket_eq (hv : Hopf.IsRibbonElement k R v)
    (hG : (G : A) = Hopf.balancingElement k R v) (hR : R = ∑ j, s j ⊗ₜ[k] t j)
    (hlam : Hopf.IsRightIntegralOn k lam) (hne : lam v * lam (Ring.inverse v) ≠ 0)
    (hL : Kirby.IsSurgery L M o) (hL' : Kirby.IsSurgery L' M' o')
    (hh : Canon.AreOrientedHomeomorphic (Manifold.OverEuclidean.orientation 3 o).toOther
      (Manifold.OverEuclidean.orientation 3 o').toOther)
    {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {D : Diagram.PlaneDiagram n}
    {b : Fin n → ℝ} {m : ℕ} {pos : Fin m → Bool} {W : Fin n → ℤ}
    {code : Fin n → List (Fin m × Bool × ℤ)} (hK : L.toLink.IsotopicB K.toSphere)
    (hD : D.IsProjectionOf K) (hf : ∀ i, D.selfWrithe i = L.framing i)
    (hc : IsRotationalGaussCode D b pos W code)
    {K' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n'} {D' : Diagram.PlaneDiagram n'}
    {b' : Fin n' → ℝ} {m' : ℕ} {pos' : Fin m' → Bool} {W' : Fin n' → ℤ}
    {code' : Fin n' → List (Fin m' × Bool × ℤ)} (hK' : L'.toLink.IsotopicB K'.toSphere)
    (hD' : D'.IsProjectionOf K') (hf' : ∀ i, D'.selfWrithe i = L'.framing i)
    (hc' : IsRotationalGaussCode D' b' pos' W' code') :
    (lam v ^ ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).posInertia)⁻¹ *
        (lam (Ring.inverse v) ^
          ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).negInertia)⁻¹ *
        bracket lam G s t pos W code =
      (lam v ^ ((L'.toLink.linkingMatrix L'.framing).map (Int.cast : ℤ → ℝ)).posInertia)⁻¹ *
        (lam (Ring.inverse v) ^
          ((L'.toLink.linkingMatrix L'.framing).map (Int.cast : ℤ → ℝ)).negInertia)⁻¹ *
        bracket lam G s t pos' W' code' := by
  have hne' := hne
  rw [hv.ringInverse_eq] at hne'
  have hχ := (Canon.IsRightIntegral.isHenningsIntegral_reverse hlam hv.toOther hne').1
  exact normalised_eq_of_isHenningsAlgorithmValue hv hlam hne hL hL' hh
    (exists_isHenningsAlgorithmValue_bracket hv hG hlam hχ s t hR L hK hD hf hc)
    (exists_isHenningsAlgorithmValue_bracket hv hG hlam hχ s t hR L' hK' hD' hf' hc')

/-- An orientation-preserving homeomorphism of manifolds over the half-space is one of their
copies over space. -/
theorem areOrientedHomeomorphic_of_homeomorphPreserves {h : M ≃ₜ M'}
    (hh : o.HomeomorphPreserves o' h) :
    Canon.AreOrientedHomeomorphic (Manifold.OverEuclidean.orientation 3 o).toOther
      (Manifold.OverEuclidean.orientation 3 o').toOther := by
  let h' : Manifold.OverEuclidean 3 M ≃ₜ Manifold.OverEuclidean 3 M' :=
    ((Manifold.ModelChange.homeomorph _ M _).symm.trans h).trans
      (Manifold.ModelChange.homeomorph _ M' _)
  exact ⟨h', ((Manifold.OverEuclidean.orientation 3 o).homeomorphPreserves_toOther_iff _ h').2
    ((Manifold.OverEuclidean.homeomorphPreserves_iff (h := h) (h' := h') fun _ => rfl).2 hh)⟩

end Unique

end Hennings

/-- Every closed connected oriented 3-manifold is the result of surgery on a framed link of the
sphere. -/
theorem Manifold.Orientation.exists_isSurgery {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H' : Type*} [TopologicalSpace H'] {I : ModelWithCorners ℝ E H'}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I ∞ M]
    [BoundarylessManifold I M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    (hE : Module.finrank ℝ E = 3) (o : Orientation I M) :
    ∃ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
      Kirby.IsSurgery L M o := by
  obtain ⟨T, Φ, hΦ⟩ := o.exists_otherCopy hE
  have : ConnectedSpace T.carrier := Φ.toHomeomorph.surjective.connectedSpace Φ.continuous
  obtain ⟨_, _, m, L, _, -, hL⟩ :=
    Braid.exists_isClosureSurgery (ofOther T.orientation)
  exact ⟨m, L, hL.of_diffeomorphic ⟨Φ.symm, hΦ.diffeomorph_symm⟩⟩

end

import Canon.Bridge.Proofs.Hennings.CodeExists
import Canon.Bridge.Proofs.Hennings.DiagramExists
import Canon.Bridge.Proofs.Hennings.DiagramValue
import Canon.Hennings.Invariant
import Canon.Lemmas.Knot.LinkingInertia

/-!
# Link values and values of the algorithm

A value of `Hennings.IsLinkValue` is a value of the algorithm of the other part of the library on a
corresponding framed link of space, and in the setting of the invariant every framed link of the
sphere has a value.

## Main results

* `Hennings.IsLinkValue.exists_isHenningsAlgorithmValue`.
* `Hennings.exists_isLinkValue`.
-/

noncomputable section

open scoped Manifold ContDiff TensorProduct
open Metric

namespace Hennings

variable {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A] {R : A ⊗[k] A} {v : A}
  {ι : Type*} [Fintype ι] {n : ℕ} {s t : ι → A} {lam : A →ₗ[k] k} {G : Aˣ}
  {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- A link value, multiplied by the normalising factor, is a value of the algorithm on a
corresponding framed link of space. -/
theorem IsLinkValue.exists_isHenningsAlgorithmValue {z : k}
    (h : IsLinkValue lam G s t v L z) (hv : Hopf.IsRibbonElement k R v)
    (hR : R = ∑ j, s j ⊗ₜ[k] t j)
    (hχ : Canon.IsAdInvariant (lam ∘ₗ HopfAlgebra.antipode k)) :
    ∃ (F : Canon.SpatialFramedLink) (e : Fin n ≃ Fin F.numComponents),
      L.IsotopicB (Knot.IntFramedLink.ofPeriodOne F e).toSphere ∧
        Canon.IsHenningsAlgorithmValue hv.toOther lam F
          (lam v ^ F.sigmaPos * lam (Ring.inverse v) ^ F.sigmaNeg * z) := by
  obtain ⟨-, -, hG, ⟨K, D, b, m, pos, W, code, hK, hD, hf, hc, rfl⟩, hlam, hne⟩ := h
  obtain ⟨F, e, hiso, hF⟩ :=
    exists_isHenningsAlgorithmValue_bracket hv (hR ▸ hG) hlam hχ s t hR L hK hD hf hc
  refine ⟨F, e, hiso, ?_⟩
  rw [← hiso.posInertia_linkingMatrix_eq, ← hiso.negInertia_linkingMatrix_eq,
    Knot.IntFramedLink.posInertia_linkingMatrix_ofPeriodOne,
    Knot.IntFramedLink.negInertia_linkingMatrix_ofPeriodOne]
  obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.1 hne
  convert hF using 1
  field_simp

/-- In the setting of the invariant every framed link of the sphere has a value. -/
theorem exists_isLinkValue [FiniteDimensional k A]
    (hv : Hopf.IsRibbonElement k (∑ j, s j ⊗ₜ[k] t j) v)
    (hG : (G : A) = Hopf.balancingElement k (∑ j, s j ⊗ₜ[k] t j) v)
    (hlam : Hopf.IsRightIntegralOn k lam) (hne : lam v * lam (Ring.inverse v) ≠ 0) :
    ∃ z, IsLinkValue lam G s t v L z := by
  obtain ⟨K, D, hK, hD, hf⟩ := exists_selfWrithe_eq_framing L
  obtain ⟨m, pos, W, code, hc⟩ := exists_isRotationalGaussCode D 0
  exact ⟨_, inferInstance, hv, hG, ⟨K, D, 0, m, pos, W, code, hK, hD, hf, hc, rfl⟩, hlam, hne⟩

end Hennings

end

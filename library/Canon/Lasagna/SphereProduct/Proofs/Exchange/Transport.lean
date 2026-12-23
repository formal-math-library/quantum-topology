/-
The maps of diagrams carried by norm preserving diffeomorphisms.
-/
import Canon.Lasagna.SphereProduct.Proofs.Shapes.TubeTransport
import Canon.Lemmas.Lasagna.Twist.ShellTransport

/-!
# Diagrams carried level by level

A norm preserving diffeomorphism of `ℝ⁴` that acts on the sphere of the ball of a diagram and on
the unit sphere by two diffeomorphisms carries the diagram to one whose map is intertwined with
that of the first by the transports of the two.

## Main results

* `Lasagna.Theory.transportSum_refl`: the transport along the identity.
* `Lasagna.Theory.exists_carried_of_norm_eq`: the carried diagram and its map.
* `Lasagna.Theory.exists_carried_outer`, `Lasagna.Theory.exists_carried_inner`: the cases in which
  one sphere is fixed.
-/

open scoped Manifold ContDiff DirectSum
open Metric Set

noncomputable section

namespace Lasagna

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The sphere `S³`. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {R : Type} [CommRing R] {N : ℕ} (A : Theory.{0} R N) {K K₁ K' K₁' : SphereLink}

/-- **The transport along the identity** is the identity. -/
theorem Theory.transportSum_refl (h) (K : SphereLink) (hK) :
    (A.transportSum (Diffeomorph.refl (𝓡 3) S3 ∞) h K K hK).toLinearMap = LinearMap.id := by
  refine DirectSum.linearMap_ext R fun d => LinearMap.ext fun v => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, DirectSum.lof_eq_of,
    Theory.transportSum_of, A.transport_refl', LinearMap.id_apply]

/-- **The carried diagram and its map.** -/
theorem Theory.exists_carried_of_norm_eq {Φ : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4}
    {Ξ Ξ' : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3} {r : ℝ} (hr : 0 < r) (hn : ∀ x, ‖Φ x‖ = ‖x‖)
    (hΦo : (Manifold.Orientation.euclidean 4).Preserves (Manifold.Orientation.euclidean 4) Φ)
    (hΦr : ∀ p : S3, Φ (r • (p : E4)) = r • (Ξ p : E4)) (hΦ1 : ∀ p : S3, Φ p = Ξ' p)
    (hΞ : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Ξ)
    (hΞ' : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Ξ')
    (hK : K.IsMappedTo Ξ K₁) (hK' : K'.IsMappedTo Ξ' K₁') (E : Diagram (fun _ : Unit => K) K')
    (hb : ∀ p ∈ closedBall (0 : E4) 1, (E.ball ()).toFun p = r • p) :
    ∃ E₁ : Diagram (fun _ : Unit => K₁) K₁', E₁.ball = E.ball ∧
      E₁.surface.carrier = Φ '' E.surface.carrier ∧
      A.totalMap E₁ ∘ₗ (A.transportSum Ξ hΞ K K₁ hK).toLinearMap =
        (A.transportSum Ξ' hΞ' K' K₁' hK').toLinearMap ∘ₗ A.totalMap E := by
  obtain ⟨E₁, hball, hcl, hc⟩ := E.exists_carried_of_norm_eq hr hn hΦr hΦ1 hΞ hK hK' hb
  refine ⟨E₁, hball, hc.1.symm, DirectSum.linearMap_ext R fun d => LinearMap.ext fun v => ?_⟩
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, DirectSum.lof_eq_of,
    Theory.transportSum_of, Theory.totalMap_of]
  have key := A.evaluate_natural' E E₁ Φ (Equiv.refl Unit) (fun _ => Ξ) Ξ' hc hΦo hcl hΦ1 hΞ' hK'
    (fun _ => d) (fun _ => d) (fun _ => v) (fun _ => A.transport Ξ hΞ K K₁ hK d v) fun _ => rfl
  rwa [koszulSign_of_subsingleton, Units.val_one, one_smul] at key

/-- The identity of the sphere keeps the orientation. -/
private theorem preserves_refl : (Manifold.sphereOrientation 3).Preserves
    (Manifold.sphereOrientation 3) (Diffeomorph.refl (𝓡 3) S3 ∞) :=
  Manifold.Orientation.Preserves.id _

/-- **A diagram carried by a diffeomorphism that fixes its inner sphere.** -/
theorem Theory.exists_carried_outer {Φ : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4} {Ξ : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3} {r : ℝ}
    (hr : 0 < r) (hn : ∀ x, ‖Φ x‖ = ‖x‖)
    (hΦo : (Manifold.Orientation.euclidean 4).Preserves (Manifold.Orientation.euclidean 4) Φ)
    (hΦr : ∀ p : S3, Φ (r • (p : E4)) = r • (p : E4)) (hΦ1 : ∀ p : S3, Φ p = Ξ p)
    (hΞ : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Ξ)
    (hK' : K'.IsMappedTo Ξ K₁') (E : Diagram (fun _ : Unit => K) K')
    (hb : ∀ p ∈ closedBall (0 : E4) 1, (E.ball ()).toFun p = r • p) :
    ∃ E₁ : Diagram (fun _ : Unit => K) K₁', E₁.ball = E.ball ∧
      E₁.surface.carrier = Φ '' E.surface.carrier ∧
      A.totalMap E₁ = (A.transportSum Ξ hΞ K' K₁' hK').toLinearMap ∘ₗ A.totalMap E := by
  obtain ⟨E₁, hball, hc, h⟩ := A.exists_carried_of_norm_eq hr hn hΦo hΦr hΦ1 preserves_refl hΞ
    K.isMappedTo_refl hK' E hb
  rw [A.transportSum_refl, LinearMap.comp_id] at h
  exact ⟨E₁, hball, hc, h⟩

/-- **A diagram carried by a diffeomorphism that fixes the unit sphere.** -/
theorem Theory.exists_carried_inner {Φ : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4} {Ξ : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3} {r : ℝ}
    (hr : 0 < r) (hn : ∀ x, ‖Φ x‖ = ‖x‖)
    (hΦo : (Manifold.Orientation.euclidean 4).Preserves (Manifold.Orientation.euclidean 4) Φ)
    (hΦr : ∀ p : S3, Φ (r • (p : E4)) = r • (Ξ p : E4)) (hΦ1 : ∀ p : S3, Φ p = p)
    (hΞ : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Ξ)
    (hK : K.IsMappedTo Ξ K₁) (E : Diagram (fun _ : Unit => K) K')
    (hb : ∀ p ∈ closedBall (0 : E4) 1, (E.ball ()).toFun p = r • p) :
    ∃ E₁ : Diagram (fun _ : Unit => K₁) K', E₁.ball = E.ball ∧
      E₁.surface.carrier = Φ '' E.surface.carrier ∧
      A.totalMap E₁ ∘ₗ (A.transportSum Ξ hΞ K K₁ hK).toLinearMap = A.totalMap E := by
  obtain ⟨E₁, hball, hc, h⟩ := A.exists_carried_of_norm_eq hr hn hΦo hΦr hΦ1 hΞ preserves_refl
    hK K'.isMappedTo_refl E hb
  rw [A.transportSum_refl, LinearMap.id_comp] at h
  exact ⟨E₁, hball, hc, h⟩

end Lasagna

end

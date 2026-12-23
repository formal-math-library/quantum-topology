/-
The theorem of Joyce and Matveev: proof.
-/
import Canon.Knot.Quandle.Proofs.Completeness
import Canon.Knot.Quandle.Proofs.SphereOrientation
import Canon.Knot.Quandle.Statements
import Canon.Lemmas.Knot.MirrorReflection

/-!
# The theorem of Joyce and Matveev: proof

`Knot.homeomorphEquivalent_or_reversedMirror_of_fundamentalQuandle_isIsomorphic_proved`: the
independence of the choices and the theorem of Joyce and Matveev.
-/

open Metric Topology Manifold

namespace Knot

/-- Conjugating a map of the circle that is homotopic to the identity by the inversion keeps it
so. -/
private theorem homotopic_id_inv_conj {θ : Circle ≃ₜ Circle}
    (hθ : (θ : C(Circle, Circle)).Homotopic (ContinuousMap.id Circle)) :
    ((((Homeomorph.inv Circle).trans θ).trans (Homeomorph.inv Circle) :) :
      C(Circle, Circle)).Homotopic (ContinuousMap.id Circle) := by
  let i : C(Circle, Circle) := Homeomorph.inv Circle
  have h := (ContinuousMap.Homotopic.refl i).comp (hθ.comp (ContinuousMap.Homotopic.refl i))
  have h1 : i.comp ((ContinuousMap.id Circle).comp i) = ContinuousMap.id Circle :=
    ContinuousMap.ext fun z => inv_inv z
  rw [h1] at h
  exact h

/-- **Theorem of Joyce and Matveev.**
Route: Joyce's proof cites the identification of the enveloping group with the knot group, here
`Quandle.exists_envelGroupEquiv`; the incompressibility of the boundary torus of a knotted tube,
here `Canon.injective_map_companionTorus` through
`Knot.IsOrientedNeighbourhood.longitude_eq_one_of_isOfFinOrder`; and Waldhausen's theorem, here
`Knot.orientedAmbientIsotopic_iff_exists_mulEquiv_peripheral_proved`. Departure: the enveloping
group is identified by splitting a central extension of a group of deficiency one
(`MonoidHom.injective_of_deficiency_one`) instead of by Wirtinger presentations of both; the
independence of the choices is the invariance at the identity homeomorphism. -/
theorem homeomorphEquivalent_or_reversedMirror_of_fundamentalQuandle_isIsomorphic_proved :
    (∀ (k : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (ν ν' : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (h : IsOrientedNeighbourhood k ν) (h' : IsOrientedNeighbourhood k ν')
      (p : neighbourhoodExterior ν) (p' : neighbourhoodExterior ν'),
      Quandle.IsIsomorphic (FundamentalQuandle h p) (FundamentalQuandle h' p')) ∧
    ∀ (k k' : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (ν ν' : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (h : IsOrientedNeighbourhood k ν) (h' : IsOrientedNeighbourhood k' ν')
      (p : neighbourhoodExterior ν) (p' : neighbourhoodExterior ν'),
      (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ interior (neighbourhoodExterior ν) →
      (p' : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ interior (neighbourhoodExterior ν') →
      Quandle.IsIsomorphic (FundamentalQuandle h p) (FundamentalQuandle h' p') →
      (HomeomorphEquivalent k k' ∨ HomeomorphEquivalent (reversedMirror k) k') ∧
        (∀ ρ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
          (sphereOrientation 3).HomeomorphPreserves (-sphereOrientation 3) ρ →
            HomeomorphEquivalent k k' ∨ HomeomorphEquivalent (ρ ∘ reverseCurve k) k') ∧
        ∃ g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
          g '' Set.range k = Set.range k' ∧
            ((sphereOrientation 3).HomeomorphPreserves (sphereOrientation 3) g ∧
                CarriesOrientation g k k' ∨
              (sphereOrientation 3).HomeomorphPreserves (-sphereOrientation 3) g ∧
                CarriesOrientation g k (reverseCurve k')) := by
  refine ⟨fun k ν ν' h h' p p' => ?_, fun k k' ν ν' h h' p p' _ _ hQ => ?_⟩
  · exact h.isIsomorphic_of_carriesOrientation h' (Homeomorph.refl _)
      (h.preservesOrientation.homeomorph_comp
        (Manifold.Orientation.homeomorphPreserves_id _))
      ⟨Homeomorph.refl Circle, ContinuousMap.Homotopic.refl _, fun _ => rfl⟩ p p'
  have key : ∀ ρ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (sphereOrientation 3).HomeomorphPreserves (-sphereOrientation 3) ρ →
        HomeomorphEquivalent k k' ∨ HomeomorphEquivalent (ρ ∘ reverseCurve k) k' := fun ρ hρ =>
    (h.orientedAmbientIsotopic_or_reversedMirror h' hQ ρ
      (h.preservesOrientation.homeomorph_comp_neg hρ)).imp
      OrientedAmbientIsotopic.homeomorphEquivalent OrientedAmbientIsotopic.homeomorphEquivalent
  refine ⟨key _ homeomorphPreserves_neg_mirrorReflection, key, ?_⟩
  have hρ := homeomorphPreserves_neg_sphereFlip
  let ρ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    Canon.sphereFlip
  rcases key ρ hρ with ⟨g, hg, θ, hθ, hgk⟩ | ⟨g, hg, θ, hθ, hgk⟩
  · refine ⟨g, ?_, Or.inl ⟨hg, θ, hθ, hgk⟩⟩
    rw [← Set.range_comp, show g ∘ k = k' ∘ θ from funext hgk, θ.surjective.range_comp]
  · have hk : ∀ z, g (ρ (k z)) = k' (θ z⁻¹) := fun z => by
      have := hgk z⁻¹
      simp only [reverseCurve, Function.comp_apply, inv_inv] at this
      exact this
    refine ⟨ρ.trans g, ?_, Or.inr ⟨homeomorphPreserves_comp hρ
      (homeomorphPreserves_reversed hg), _, homotopic_id_inv_conj hθ, fun z => ?_⟩⟩
    · rw [← Set.range_comp, show (ρ.trans g) ∘ k = k' ∘ (θ ∘ Homeomorph.inv Circle) from funext hk,
        (θ.surjective.comp (Homeomorph.inv Circle).surjective).range_comp]
    · simp only [reverseCurve]
      exact (hk z).trans (congrArg k' (inv_inv _).symm)

end Knot

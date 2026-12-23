/-
Knots equivalent to a knot or to its reversed mirror image: proof.
-/
import Canon.Knot.Quandle.Proofs.Completeness
import Canon.Knot.Quandle.Proofs.SphereOrientation
import Canon.Knot.Quandle.Statements
import Canon.Lemmas.Knot.MirrorReflection

/-!
# Knots equivalent to a knot or to its reversed mirror image: proof

`Knot.homeomorphEquivalent_or_reversedMirror_iff_proved`: the reversed mirror image does not
depend on the orientation-reversing homeomorphism, and being equivalent to a knot or to its
reversed mirror image is being carried onto it by a homeomorphism that preserves both
orientations or reverses both.
-/

open Metric Topology Manifold

namespace Knot

/-- The inverse of a homeomorphism of the circle homotopic to the identity, conjugated by the
inversion of the circle, is homotopic to the identity. -/
private theorem homotopic_id_inv_conj_symm (φ : Circle ≃ₜ Circle)
    (hφ : (φ : C(Circle, Circle)).Homotopic (ContinuousMap.id Circle)) :
    ((((Homeomorph.inv Circle).trans φ.symm).trans (Homeomorph.inv Circle) : Circle ≃ₜ Circle) :
      C(Circle, Circle)).Homotopic (ContinuousMap.id Circle) := by
  have h1 := hφ.comp (ContinuousMap.Homotopic.refl (φ.symm : C(Circle, Circle)))
  rw [show (φ : C(Circle, Circle)).comp (φ.symm : C(Circle, Circle)) = ContinuousMap.id Circle from
    ContinuousMap.ext φ.apply_symm_apply, ContinuousMap.id_comp] at h1
  have h2 := ((ContinuousMap.Homotopic.refl (Homeomorph.inv Circle : C(Circle, Circle))).comp
    h1.symm).comp (ContinuousMap.Homotopic.refl (Homeomorph.inv Circle : C(Circle, Circle)))
  convert h2 using 1
  · rfl
  · ext1 z
    exact (inv_inv z).symm

/-- A map carrying one oriented knot to another maps the image of the one onto that of the
other. -/
private theorem CarriesOrientation.image_range {M : Type*} [TopologicalSpace M] {h : M ≃ₜ M}
    {k k' : Circle → M} (hh : CarriesOrientation h k k') :
    h '' Set.range k = Set.range k' := by
  obtain ⟨φ, -, hφ⟩ := hh
  rw [← Set.range_comp, show h ∘ k = k' ∘ φ from funext hφ, φ.surjective.range_comp]

/-- Proof of `Knot.homeomorphEquivalent_or_reversedMirror_iff`.
Route: elementary, as in the source, which cites no result: a homeomorphism of the one kind is
turned into one of the other by composing with the mirror (`Knot.homeomorphPreserves_comp`,
`Knot.homeomorphPreserves_reversed`). Departure: none. -/
theorem homeomorphEquivalent_or_reversedMirror_iff_proved
    (k k' : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (_hk : IsTameCurve k)
    (_hk' : IsTameCurve k')
    (r : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hr : (sphereOrientation 3).HomeomorphPreserves (-sphereOrientation 3) r) :
    (∀ r' : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        (sphereOrientation 3).HomeomorphPreserves (-sphereOrientation 3) r' →
          HomeomorphEquivalent (r ∘ reverseCurve k) (r' ∘ reverseCurve k)) ∧
      HomeomorphEquivalent (r ∘ reverseCurve k) (reversedMirror k) ∧
      ((HomeomorphEquivalent k k' ∨ HomeomorphEquivalent k' (r ∘ reverseCurve k)) ↔
        ∃ g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
          g '' Set.range k = Set.range k' ∧
            Xor ((sphereOrientation 3).HomeomorphPreserves (sphereOrientation 3) g ∧
                CarriesOrientation g k k')
              ((sphereOrientation 3).HomeomorphPreserves (-sphereOrientation 3) g ∧
                CarriesOrientation g k (reverseCurve k'))) := by
  have : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := ⟨k 1⟩
  have key : ∀ r' : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (sphereOrientation 3).HomeomorphPreserves (-sphereOrientation 3) r' →
        HomeomorphEquivalent (r ∘ reverseCurve k) (r' ∘ reverseCurve k) := fun r' hr' =>
    ⟨r.symm.trans r', by
      simpa [Manifold.Orientation.neg_neg] using
        homeomorphPreserves_reversed (homeomorphPreserves_comp (homeomorphPreserves_inv hr) hr'),
      Homeomorph.refl Circle, ContinuousMap.Homotopic.refl _, fun z => by simp⟩
  refine ⟨key, key _ homeomorphPreserves_neg_mirrorReflection, ?_, ?_⟩
  · rintro (⟨h, hh, hc⟩ | ⟨h, hh, φ, hφ, hc⟩)
    · exact ⟨h, hc.image_range, .inl ⟨⟨hh, hc⟩, fun hn => not_homeomorphPreserves_and_neg hh hn.1⟩⟩
    · have hgo : (sphereOrientation 3).HomeomorphPreserves (-sphereOrientation 3)
          (r.trans h.symm) :=
        homeomorphPreserves_comp hr (homeomorphPreserves_reversed (homeomorphPreserves_inv hh))
      have hgc : CarriesOrientation (r.trans h.symm) k (reverseCurve k') := by
        refine ⟨_, homotopic_id_inv_conj_symm φ hφ, fun z => ?_⟩
        apply h.injective
        simp [reverseCurve, hc]
      refine ⟨_, ?_, .inr ⟨⟨hgo, hgc⟩, fun hp => not_homeomorphPreserves_and_neg hp.1 hgo⟩⟩
      rw [hgc.image_range]
      exact (Homeomorph.inv Circle).surjective.range_comp k'
  · rintro ⟨g, -, (⟨⟨hg, hc⟩, -⟩ | ⟨⟨hg, φ, hφ, hc⟩, -⟩)⟩
    · exact .inl ⟨g, hg, hc⟩
    · refine .inr ⟨g.symm.trans r, ?_, _, homotopic_id_inv_conj_symm φ hφ, fun z => ?_⟩
      · simpa [Manifold.Orientation.neg_neg] using
          homeomorphPreserves_reversed (homeomorphPreserves_comp (homeomorphPreserves_inv hg) hr)
      · have e : g.symm (k' z) = k (φ.symm z⁻¹) := by
          rw [Homeomorph.symm_apply_eq, hc]
          simp [reverseCurve]
        simp [reverseCurve, e]

end Knot

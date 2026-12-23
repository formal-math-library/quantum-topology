import Canon.LMO.Invariant.Statements
import Canon.Bridge.Proofs.Kontsevich.Modified
import Canon.Bridge.Proofs.LMO.Omega

/-!
# Topological invariance of `Ω_n`: proof

The element `Ω_n` of a Morse framed link is carried to the value `Ω_n` of a corresponding framed
link of period one, where invariance is known.
-/

open scoped Manifold ContDiff

namespace LMO

/-- `Ω_n` is computed from a Morse representative of a framed link of the sphere and depends only
on the oriented manifold obtained by surgery.

Route: the proof of Le, Murakami and Ohtsuki as carried out for the framed links of period one
in `Canon.FiniteType.LMO.omega_topological_invariant`. Their Lemma 3.6 (the classes of the
unknots with framing `±1` are invertible) is `Canon.FiniteType.LMO.IsIotaValue.isUnit`;
Proposition 3.5 (1), independence of the orientations, is
`Canon.FiniteType.LMO.IsIotaValue.reverseComponents` with
`Canon.FiniteType.LMO.IsOmega.of_isIsotopicUnoriented`; Proposition 3.5 (2), invariance under the
second Kirby move, is `Canon.FiniteType.LMO.IsIotaValue.of_isBandSlide`, resting on their
Proposition 3.3, `Canon.FiniteType.LMO.iotaSeries_glue_slide`; invariance under the first Kirby
move is `Canon.FiniteType.LMO.isOmega_iff_of_isUnitCircleAdded`; Kirby's theorem is
`Canon.SpatialFramedLink.IsSurgeryPresentation.areOrientedHomeomorphic_iff_isKirbyEquivalent`.
Departures: the slide is read on closed braids rather than on a tangle diagram, the vanishing in
Proposition 3.3 is shown for the pairing with legged graphs, the constant term in Lemma 3.6 comes
from the framing number, and the result is moved here by
`LMO.isIotaValue_iotaClass_modifiedIntegral`, `LMO.isOmega_omega` and
`LMO.exists_isMorse_isotopicB`. -/
theorem omega_eq_of_homeomorphPreserves_proved (n : ℕ) (hn : 0 < n) :
    (∀ (k : ℕ) (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k),
      ∃ L₀ : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k,
        L₀.toLink.IsMorse ∧ L.IsotopicB L₀.toSphere) ∧
    ∀ (k k' : ℕ) (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k)
      (L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k')
      (L₀ : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k)
      (L₀' : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k'),
      L₀.toLink.IsMorse → L₀'.toLink.IsMorse → L.IsotopicB L₀.toSphere →
      L'.IsotopicB L₀'.toSphere →
      ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
        (o : Manifold.Orientation (𝓡 3) M)
        (M' : Type) [TopologicalSpace M'] [T2Space M'] [CompactSpace M']
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M']
        (o' : Manifold.Orientation (𝓡 3) M'),
        Kirby.IsSurgery L M o → Kirby.IsSurgery L' M' o' →
        (∃ f : M ≃ₜ M', o.HomeomorphPreserves o' f) → omega n L₀ = omega n L₀' := by
  have _ := hn
  refine ⟨fun _ L => exists_isMorse_isotopicB L, ?_⟩
  intro k k' L L' L₀ L₀' hL hL' hi hi' M _ _ _ _ _ o M' _ _ _ _ _ o' hM hM' h
  obtain ⟨f, hf⟩ := h
  exact omega_eq_of_isSurgery n (isIotaValue_iotaClass_modifiedIntegral n) hL hL'
    (hM.of_isotopicB hi) (hM'.of_isotopicB hi') hf

end LMO

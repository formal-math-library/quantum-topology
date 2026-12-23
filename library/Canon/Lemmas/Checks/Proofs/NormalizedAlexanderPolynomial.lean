/-
The normalised Alexander polynomial of a knot in an integral homology sphere.
-/
import Canon.Bridge.Proofs.Alexander.ClosedManifold
import Canon.Lemmas.Checks.AlexanderZeroSurgery
import Canon.Lemmas.Knot.MeridianInfiniteOrder
import Canon.Lemmas.Knot.OrientedLongitude
import Canon.Lemmas.Knot.TubeExistenceCompact
import Canon.Lemmas.Manifold3.OrientedSurgeryClosed

/-!
# Knots in integral homology spheres have a normalised Alexander polynomial

For every knot of an oriented integral homology sphere exactly one Alexander polynomial `Δ` has
`Δ(T⁻¹) = Δ(T)` and `Δ(1) = 1`.  The zero surgery on the knot is a closed oriented 3-manifold
with infinite cyclic first homology and with the Alexander polynomials of the knot.

## Main statement

* `Checks.NormalizedAlexanderPolynomial.existsUnique`
-/

open Function LaurentPolynomial
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Checks.NormalizedAlexanderPolynomial

/-- A knot in an oriented integral homology sphere has a zero-framed tube that preserves the
orientation. -/
theorem exists_isZeroFramed (Y : BordismB.ClosedOrientedManifold 3)
    (hY : Manifold3.IsIntegralHomologySphere (𝓡 3) Y.carrier) (K : Knot.Link (𝓡 3) Y.carrier 1) :
    ∃ T : Knot.Tube K, T.IsZeroFramed ∧ T.PreservesOrientation Y.orientation := by
  have := hY.2.2.2.2.1
  have : PathConnectedSpace Y.carrier :=
    ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 3) Y.carrier
  obtain ⟨T, -⟩ := K.exists_tube_of_compactSpace Y.orientation
  obtain ⟨k, hk⟩ := T.exists_twist_abelianization_parallel_eq_one_of_subsingleton_abelianization
    fun x => (Hurewicz.subsingleton_homology_one_iff ULift.moduleEquiv x).1 hY.2.2.2.2.2
  obtain ⟨c, hc⟩ := (T.twist k).exists_conjOn_preserves Y.orientation
  refine ⟨(T.twist k).conjOn c, fun i => hk i _ (((T.twist k).conjOn c).parallelLoop i) fun s => ?_,
    hc⟩
  rw [← Knot.Tube.conjOn_apply_one _ c]
  rfl

/-- **The normalised Alexander polynomial of a knot in an integral homology sphere.**  A knot in
an oriented integral homology sphere has exactly one normalised Alexander polynomial. -/
theorem existsUnique (Y : BordismB.ClosedOrientedManifold 3)
    (hY : Manifold3.IsIntegralHomologySphere (𝓡 3) Y.carrier) (K : Knot.Link (𝓡 3) Y.carrier 1) :
    ∃! Δ : ℤ[T;T⁻¹], Alexander.IsNormalizedAlexanderPolynomial K.complement Δ := by
  obtain ⟨T, hT, hTo⟩ := exists_isZeroFramed Y hY K
  obtain ⟨N, hs⟩ := Manifold3.exists_closed_isOrientedDehnSurgery Y T hTo (p := fun _ => 0)
    (q := fun _ => 1) fun _ => isCoprime_one_right
  obtain ⟨-, hN, -, hμ, -, hl, e, -, hes, hker⟩ := AlexanderZeroSurgery.exists_surgery hY hT hs
  have hinj : Injective fun k : ℤ => Abelianization.of (T.meridianClass 0) ^ k := by
    let Ψ : C(K.complement, ↥(Set.range (K 0))ᶜ) :=
      (Homeomorph.setCongr (Knot.Tube.coe_complement_knot K) : C(K.complement, _))
    intro j k h
    have h2 := congrArg (Abelianization.map (FundamentalGroup.map Ψ (T.basePoint 0))) h
    simp only [map_zpow] at h2
    exact T.zpow_meridian_injective_of_isIntegralHomologySphere hY Y.orientation 0
      ((T.torusLoop 0 1 0).map Ψ.continuous) (T.coe_torusLoop_one_zero 0) h2
  obtain ⟨φ, hφ, hφker, -⟩ :=
    Abelianization.exists_monoidHom_ker_eq_commutator_of_zpow_injective hμ hinj
  obtain ⟨ψ, rfl⟩ := AlexanderZeroSurgery.exists_comp_eq _ hl hes hker φ
  obtain ⟨χ, hχ, hχker, Δ, hΔ, hord⟩ := Alexander.exists_isConwayNormalized_isOrder N _ ψ
    (Surjective.of_comp hφ) (AlexanderZeroSurgery.ker_eq_commutator_of_comp ψ _ hes hφker)
  have hA := (AlexanderZeroSurgery.isAlexanderPolynomial_iff hY hT hs Δ).1
    ⟨hN, _, χ, hχ, hχker, hord⟩
  exact ⟨Δ, ⟨hA, hΔ⟩, fun Δ' h =>
    Alexander.IsConwayNormalized.eq_of_isAlexanderPolynomial h.2 hΔ h.1 hA⟩

end Checks.NormalizedAlexanderPolynomial

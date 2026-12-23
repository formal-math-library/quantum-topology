/-
The quantum PSU(2) invariant is the SO(3) invariant of Kirby and Melvin.
-/
import Canon.Bridge.Proofs.Manifold.EulerCharacteristic
import Canon.Bridge.Proofs.WRT.PSUTwoValue
import Canon.Lemmas.Links2.Proofs.WRT.SO3Value
import Canon.Lemmas.SingularHomology.EulerUniverse

/-!
# The quantum `PSU(2)` invariant and the invariant of Kirby and Melvin

The group `PSU(2)` is `SO(3)`. For odd `r` the quantum `PSU(2)` invariant, made with the quantum
group of `sl_2` and its representations of odd dimension, is the `SO(3)` invariant of Kirby and
Melvin, made with the Kauffman bracket, up to a power of a constant whose exponent is the first
Betti number.

* `Checks.PSUTwo.isPSUValue_two_iff`
-/

noncomputable section

open scoped Manifold ContDiff

namespace Checks.PSUTwo

open AlgebraicTopology WRT

/-- The numbers of components and of non-zero eigenvalues of a surgery presentation and the first
Betti number of the manifold. -/
theorem one_add_sub_sigma {T : Canon.ClosedOrientedManifold 3} {F : Canon.SpatialFramedLink}
    (hF : T.IsPresentedBy F) :
    (1 : ℤ) + F.numComponents - F.sigmaPos - F.sigmaNeg =
      (1 + (bettiNumber 1 T.carrier).toNat : ℕ) := by
  obtain ⟨N, hN, f, -⟩ := hF
  have hb := hN.toNat_bettiNumber_add_sigma
  have h := toNat_bettiNumber_eq_finrank_other N.carrier 1
  rw [← Canon.toNat_bettiNumber_rat] at h
  rw [toNat_bettiNumber_congr f.symm 1, h]
  push_cast
  omega

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {r : ℕ} {a : ℂˣ} {z : ℂ}

/-- A value of the `PSU(2)` invariant, times `η` to the first Betti number, is a value of the
invariant of Kirby and Melvin. -/
theorem isSO3KirbyMelvinValue_of_isPSUValue (h : IsPSUValue 2 r M o z) (hr : Odd r) (h3 : 3 ≤ r)
    (ha : IsPrimitiveRoot (a : ℂ) (2 * r))
    (ha4 : (a : ℂ) ^ 4 = Complex.exp (2 * Real.pi * Complex.I / r)) :
    Export.IsSO3KirbyMelvinValue r a M o (eta r a ^ (bettiNumber 1 M).toNat * z) := by
  let X : BordismB.ClosedOrientedManifold 3 := { carrier := M, orientation := o }
  have hX : Manifold.Orientation.ofOther X.toOther.orientation = o :=
    Manifold.Orientation.ofOther_toOther o
  obtain ⟨F, hF, hv⟩ := h.exists_isSO3RTValue hr ha ha4 (T := X.toOther)
    ⟨Diffeomorph.refl (𝓡 3) M ∞, hX ▸ o.preserves_diffeomorph_refl⟩
  obtain ⟨-, -, w, hw, e⟩ := Published2.Links.SurgeryInvariant.isSO3RTInvariant_iff_kirbyMelvin.1
    (⟨⟨h3, hr, ha⟩, F, hF, hv⟩ : X.toOther.IsSO3RTInvariant r a _)
  have hn := one_add_sub_sigma hF
  change _ = ((1 + (bettiNumber 1 M).toNat : ℕ) : ℤ) at hn
  rw [hn, zpow_natCast, pow_add, pow_one, ← eta_eq_so3Eta, mul_assoc] at e
  rw [mul_left_cancel₀ (eta_eq_so3Eta r a ▸ Canon.LinkDiagram.eta_ne_zero ha h3) e]
  exact hX ▸ hw

/-- **The quantum `PSU(2)` invariant is the `SO(3)` invariant of Kirby and Melvin.** Let `r ≥ 3`
be odd and `a` the primitive `2r`-th root of unity with `a ^ 4 = exp (2πi/r)`. On every closed
connected oriented 3-manifold `M` the value of Kirby and Melvin's invariant at `a` is `η ^ b` times
the value of the `PSU(2)` invariant, where `b` is the first Betti number of `M` and
`η = (a² - a⁻²) / (i √r)`; on a rational homology sphere, where `b` is `0`, they are equal. -/
theorem isPSUValue_two_iff [ConnectedSpace M] (o : Manifold.Orientation (𝓡 3) M) (hr : Odd r)
    (h3 : 3 ≤ r) (ha : IsPrimitiveRoot (a : ℂ) (2 * r))
    (ha4 : (a : ℂ) ^ 4 = Complex.exp (2 * Real.pi * Complex.I / r)) (z : ℂ) :
    IsPSUValue 2 r M o z ↔
      Export.IsSO3KirbyMelvinValue r a M o (eta r a ^ (bettiNumber 1 M).toNat * z) := by
  refine ⟨fun h => isSO3KirbyMelvinValue_of_isPSUValue h hr h3 ha ha4, fun h => ?_⟩
  obtain ⟨s, hs⟩ := exists_isPSUValue_two hr h3 o
  have e := (Export.SO3Colours.existsUnique_kirbyMelvinValue
    { carrier := M, orientation := o } r h3 hr a ha).unique h
    (isSO3KirbyMelvinValue_of_isPSUValue hs hr h3 ha ha4)
  have h0 : eta r a ≠ 0 := eta_eq_so3Eta r a ▸ Canon.LinkDiagram.eta_ne_zero ha h3
  rwa [mul_left_cancel₀ (pow_ne_zero _ h0) e]

end Checks.PSUTwo

end

/-
Two surgeries with one numerator and orientation-preservingly homeomorphic results have one
Dedekind sum.
-/
import Canon.Bridge.Proofs.CassonGordon.ThreeManifoldBounds
import Canon.Bridge.Proofs.DehnSurgery.WalkerDifference
import Canon.Lemmas.CassonGordon.TracePair.NullEnd
import Canon.Lemmas.CassonGordon.TracePair.SurgeryOnBelt
import Canon.Lemmas.CassonGordon.TracePair.SurgeryPair
import Canon.Lemmas.Knot.ExteriorRetraction
import Canon.Lemmas.Manifold3.SlamDunk.Basic
import Canon.Lemmas.Manifold3.SurgeryHomology

/-!
# The second half of the argument of Boyer and Lines

If the surgeries of slopes `p / q` and `p / r` on a knot of the 3-sphere are related by an
orientation-preserving homeomorphism, then `s(q, p) = s(r, p)`: these sums are the parts of the
Casson–Gordon invariants of the two surgeries which depend on the slope.

Route: the zero surgery bounds over the circle
(`BordismB.SingularBordismGroup.mk_const_punit_eq_zero` and `Knot.CassonGordon.exists_nullEnd`);
both surgeries are read on its belt (`Knot.CassonGordon.Belt.exists_coordinates`); the lift of the
diffeomorphism glues the two filled covers to a closed manifold without defect
(`Knot.CassonGordon.Collar.dedekindSum_eq_of_coordinates`).

## Main results

* `Manifold3.IsOrientedDehnSurgery.signedDedekindSum_eq`
* `Manifold3.IsOrientedDehnSurgery.gamma_eq_zero`: with Walker's invariant, `Δ''(1) = 0`.
-/

noncomputable section

open Metric
open scoped Manifold ContDiff LaurentPolynomial

namespace Manifold3

open Casson.IsWalkerInvariant (signedDedekindSum gamma)

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {q r : ℤ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']
  [IsManifold (𝓡 3) ∞ M'] {oM' : Manifold.Orientation (𝓡 3) M'}

/-- The equality for a numerator greater than one. -/
theorem IsOrientedDehnSurgery.dedekindSum_eq_of_one_lt {p : ℕ} (hp : 1 < p)
    (h : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => (p : ℤ)) (fun _ => q) oM)
    (h' : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => (p : ℤ)) (fun _ => r)
      oM')
    (hT : T.IsZeroFramed) {e : M ≃ₜ M'} (he : oM.HomeomorphPreserves oM' e) :
    dedekindSum q p = dedekindSum r p := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have : NeZero p := ⟨by omega⟩
  have : Fact (1 < p) := ⟨hp⟩
  let S : BordismB.ClosedOrientedManifold 3 :=
    { carrier := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      orientation := Manifold.sphereOrientation 3 }
  obtain ⟨A, hA⟩ := exists_closed_isOrientedDehnSurgery S T h.2.1 (p := fun _ => (p : ℤ))
    (q := fun _ => q) fun _ => h.isCoprime_coefficients
  obtain ⟨A', hA'⟩ := exists_closed_isOrientedDehnSurgery S T h'.2.1 (p := fun _ => (p : ℤ))
    (q := fun _ => r) fun _ => h'.isCoprime_coefficients
  obtain ⟨g, hg⟩ := h.diffeomorphic_of_homeomorphPreserves h' A A' hA hA' he
  obtain ⟨N, β, Ψ, hΨ, hΨd, hΨr, hΨb⟩ := Knot.CassonGordon.exists_belt T h.2.1 hT
  obtain ⟨W, _, _, _, oW, F, c, _, hcd, hce, hcF⟩ := Knot.CassonGordon.exists_nullEnd
    BordismB.SingularBordismGroup.mk_const_punit_eq_zero N β.angle
  let col : Knot.CassonGordon.Collar β W := ⟨F, c, hce, hcd, hcF⟩
  obtain ⟨Φ, hΦ, hΦb⟩ := β.exists_exteriorMap hΨ hΨd hΨr hΨb
  have : PathConnectedSpace ↥K.complement := K.pathConnectedSpace_complement_knot
  have : PreconnectedSpace ↥β.exterior :=
    Φ.symm.surjective.denseRange.preconnectedSpace Φ.symm.continuous
  obtain ⟨D, hD⟩ := Knot.CassonGordon.Belt.exists_coordinates hΦ hΦb hA
  obtain ⟨D', hD'⟩ := Knot.CassonGordon.Belt.exists_coordinates hΦ hΦb hA'
  have hfr : T.HasFraming 0 0 := T.isZeroFramed_iff_forall_hasFraming_zero.1 hT 0
  refine col.dedekindSum_eq_of_coordinates oW D D' hD hD' g hg (fun x => ?_) fun x => ?_
  · rw [hA.card_abelianization hfr x, mul_zero, add_zero, Int.natAbs_natCast]
  · rw [hA'.card_abelianization hfr x, mul_zero, add_zero, Int.natAbs_natCast]

/-- **The Casson–Gordon half of the argument of Boyer and Lines.**  If the surgeries of slopes
`p / q` and `p / r` on a knot of the 3-sphere are related by an orientation-preserving
homeomorphism, then `s(q, p) = s(r, p)`. -/
theorem IsOrientedDehnSurgery.signedDedekindSum_eq {p : ℤ}
    (h : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p) (fun _ => q) oM)
    (h' : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p) (fun _ => r) oM')
    (hT : T.IsZeroFramed) {e : M ≃ₜ M'} (he : oM.HomeomorphPreserves oM' e) :
    signedDedekindSum q p = signedDedekindSum r p := by
  obtain ⟨n, rfl | rfl⟩ := p.eq_nat_or_neg
  · rcases Nat.lt_or_ge 1 n with hn | hn
    · simp [signedDedekindSum, h.dedekindSum_eq_of_one_lt hn h' hT he]
    · interval_cases n <;> simp [signedDedekindSum, dedekindSum]
  · rcases Nat.lt_or_ge 1 n with hn | hn
    · have h1 := (h.neg_coefficients (p' := fun _ => (n : ℤ)) (q' := fun _ => -q)
        fun _ => Or.inr ⟨(neg_neg _).symm, rfl⟩).dedekindSum_eq_of_one_lt hn
        (h'.neg_coefficients (p' := fun _ => (n : ℤ)) (q' := fun _ => -r)
          fun _ => Or.inr ⟨(neg_neg _).symm, rfl⟩) hT he
      rw [dedekindSum_neg, dedekindSum_neg, neg_inj] at h1
      simp [signedDedekindSum, h1]
    · interval_cases n <;> simp [signedDedekindSum, dedekindSum]

/-- **The theorem of Boyer and Lines.**  Two different slopes with one numerator whose surgeries
are related by an orientation-preserving homeomorphism force `Δ''(1) = 0`. -/
theorem IsOrientedDehnSurgery.gamma_eq_zero {p : ℤ}
    (h : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p) (fun _ => q) oM)
    (h' : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p) (fun _ => r) oM')
    (hT : T.IsZeroFramed) (hp : p ≠ 0) (hqr : q ≠ r) {e : M ≃ₜ M'}
    (he : oM.HomeomorphPreserves oM' e) {Δ : ℤ[T;T⁻¹]}
    (hΔ : Alexander.IsAlexanderPolynomial ↥K.complement Δ) : gamma Δ = 0 :=
  h.gamma_eq_zero_of_signedDedekindSum_eq h' hT hp hqr he hΔ (h.signedDedekindSum_eq h' hT he)

end Manifold3

end

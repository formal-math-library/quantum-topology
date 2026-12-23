/-
The theorem of Boyer and Lines, from Lescop's surgery formula.
-/
import Canon.Bridge.Proofs.CassonGordon.ThreeManifoldBounds
import Canon.Lemmas.Alexander.KnotComplement
import Canon.Lemmas.Knot.ExteriorRetraction
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold3.OrientedSurgeryDiffeomorph
import Canon.Lemmas.Manifold3.SlamDunk.Basic
import Canon.Lemmas.Manifold3.SurgeryHomology
import Canon.Lemmas.FurtherProofs.RationalSurgery.CassonGordon.TracePair.Proofs.NullEnd
import Canon.Lemmas.FurtherProofs.RationalSurgery.CassonGordon.TracePair.Proofs.SurgeryOnBelt
import Canon.Lemmas.FurtherProofs.RationalSurgery.CassonGordon.TracePair.Proofs.SurgeryPair
import Canon.Lemmas.FurtherProofs.RationalSurgery.IntegralGamma.Proofs.Slopes
import Canon.Lemmas.FurtherProofs.RationalSurgery.Surgery.UnknotCharacterisation.Proofs.Diffeomorph

/-!
# The theorem of Boyer and Lines for one numerator

Two slopes `p / q`, `p / r` on a knot of the 3-sphere whose surgeries are related by an
orientation-preserving homeomorphism have one Dedekind sum `s(q, p)`, by the Casson–Gordon
invariants.  By Lescop's formula on a chain of meridians the number `q / p Δ''(1) - s(q, p)` belongs
to the oriented manifold, so `Δ''(1) = 0`.  The theorem
`Manifold3.IsOrientedDehnSurgery.gamma_eq_zero` says the same; the proof here does not use Walker's
invariant.

## Main results

* `FarFloer.Cosmetic.exists_closed_models`: closed models of two such surgeries.
* `FarFloer.Cosmetic.dedekindSum_eq`: the sums agree.
* `FarFloer.Cosmetic.gamma_eq_zero`: `Δ''(1) = 0`.
-/

noncomputable section

open Metric
open scoped Manifold ContDiff LaurentPolynomial
open FurtherProofs.RationalSurgery

namespace FarFloer.Cosmetic

open Casson.IsWalkerInvariant (gamma)
open Manifold3

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {p q p' q' : ℤ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']
  [IsManifold (𝓡 3) ∞ M'] {oM' : Manifold.Orientation (𝓡 3) M'}

/-- The slope of an oriented surgery is primitive. -/
theorem isCoprime_slope
    (h : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p) (fun _ => q) oM) :
    IsCoprime p q := by
  obtain ⟨-, -, -, -, r, s, -, -, -, -, -, -, hdet, -⟩ := h
  exact ⟨s 0, -r 0, by linear_combination hdet 0⟩

/-- Closed models of two surgeries related by an orientation-preserving homeomorphism are related
by an orientation-preserving diffeomorphism. -/
theorem exists_closed_models
    (h : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p) (fun _ => q) oM)
    (h' : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p') (fun _ => q') oM')
    {e : M ≃ₜ M'} (he : oM.HomeomorphPreserves oM' e) :
    ∃ N N' : BordismB.ClosedOrientedManifold 3,
      IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p) (fun _ => q)
        N.orientation ∧
      IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p') (fun _ => q')
        N'.orientation ∧
      N.orientation.Diffeomorphic N'.orientation := by
  let S : BordismB.ClosedOrientedManifold 3 :=
    { carrier := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      orientation := Manifold.sphereOrientation 3 }
  obtain ⟨N, hN⟩ := exists_closed_isOrientedDehnSurgery S T h.2.1 (p := fun _ => p)
    (q := fun _ => q) fun _ => isCoprime_slope h
  obtain ⟨N', hN'⟩ := exists_closed_isOrientedDehnSurgery S T h'.2.1 (p := fun _ => p')
    (q := fun _ => q') fun _ => isCoprime_slope h'
  obtain ⟨a, ha⟩ := hN.exists_diffeomorph h
  obtain ⟨f, hf⟩ := Knot.diffeomorphic_of_surgery_homeomorphPreserves h h' he
  obtain ⟨b, hb⟩ := h'.exists_diffeomorph hN'
  exact ⟨N, N', hN, hN', (a.trans f).trans b, (ha.diffeomorph_trans hf).diffeomorph_trans hb⟩

/-- **The Casson–Gordon half**: two surgeries of slopes `n / q`, `n / r`, `1 < n`, related by an
orientation-preserving homeomorphism have one Dedekind sum. -/
theorem dedekindSum_eq {n : ℕ} {r : ℤ} (hn : 1 < n)
    (h : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => (n : ℤ)) (fun _ => q) oM)
    (h' : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => (n : ℤ)) (fun _ => r)
      oM')
    (hT : T.IsZeroFramed) {e : M ≃ₜ M'} (he : oM.HomeomorphPreserves oM' e) :
    dedekindSum q n = dedekindSum r n := by
  obtain ⟨A, A', hA, hA', g, hg⟩ := exists_closed_models h h' he
  have : Fact (1 < n) := ⟨hn⟩
  have : NeZero n := ⟨by omega⟩
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  -- the belt of the knot, filled by a null bordism of the zero surgery
  obtain ⟨N, β, Ψ, hΨ, hΨd, hΨr, hΨb⟩ := Knot.CassonGordon.exists_belt T h.2.1 hT
  obtain ⟨Φ, hΦ, hΦb⟩ := β.exists_exteriorMap hΨ hΨd hΨr hΨb
  have : PathConnectedSpace ↥K.complement := K.pathConnectedSpace_complement_knot
  have : PreconnectedSpace ↥β.exterior :=
    Φ.symm.surjective.denseRange.preconnectedSpace Φ.symm.continuous
  obtain ⟨W, _, _, _, oW, F, c, _, hcd, hce, hcF⟩ := Knot.CassonGordon.exists_nullEnd
    BordismB.SingularBordismGroup.mk_const_punit_eq_zero N β.angle
  obtain ⟨D, hD⟩ := Knot.CassonGordon.Belt.exists_coordinates hΦ hΦb hA
  obtain ⟨D', hD'⟩ := Knot.CassonGordon.Belt.exists_coordinates hΦ hΦb hA'
  have hfr : T.HasFraming 0 0 := T.isZeroFramed_iff_forall_hasFraming_zero.1 hT 0
  exact (⟨F, c, hce, hcd, hcF⟩ : Knot.CassonGordon.Collar β W).dedekindSum_eq_of_coordinates oW
    D D' hD hD' g hg
    (fun x => by rw [hA.card_abelianization hfr x, mul_zero, add_zero, Int.natAbs_natCast])
    (fun x => by rw [hA'.card_abelianization hfr x, mul_zero, add_zero, Int.natAbs_natCast])

/-- **The theorem of Boyer and Lines.**  Two different slopes with one numerator whose surgeries
are related by an orientation-preserving homeomorphism force `Δ''(1) = 0`. -/
theorem gamma_eq_zero {r : ℤ}
    (h : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p) (fun _ => q) oM)
    (h' : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p) (fun _ => r) oM')
    (hT : T.IsZeroFramed) (hp : p ≠ 0) (hqr : q ≠ r) {e : M ≃ₜ M'}
    (he : oM.HomeomorphPreserves oM' e) {Δ : ℤ[T;T⁻¹]}
    (hΔ : Alexander.IsAlexanderPolynomial ↥K.complement Δ) : gamma Δ = 0 := by
  wlog hpos : 0 < p generalizing p q r
  · exact this (p := -p) (q := -q) (r := -r)
      (h.neg_coefficients fun _ => Or.inr ⟨rfl, rfl⟩)
      (h'.neg_coefficients fun _ => Or.inr ⟨rfl, rfl⟩) (neg_ne_zero.2 hp)
      (fun hh => hqr (neg_injective hh)) (by omega)
  lift p to ℕ using hpos.le with n
  have hsum : dedekindSum q n = dedekindSum r n := by
    rcases eq_or_ne n 1 with rfl | hn
    · simp [dedekindSum]
    · exact dedekindSum_eq (by omega) h h' hT he
  obtain ⟨N, N', hN, hN', hd⟩ := exists_closed_models h h' he
  have key := IntegralGamma.gamma_sub_dedekindSum_eq hT hT (by omega) hN hN' hd hΔ hΔ
  rw [hsum, sub_left_inj, mul_eq_mul_right_iff] at key
  have hn : (n : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
  exact key.resolve_left fun hk => hqr (by exact_mod_cast (div_left_inj' hn).1 hk)

end FarFloer.Cosmetic

end

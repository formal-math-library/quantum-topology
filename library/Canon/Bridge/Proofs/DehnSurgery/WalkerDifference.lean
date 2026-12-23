/-
Walker's invariant on two surgeries with orientation-preservingly homeomorphic results.
-/
import Canon.Lemmas.Alexander.KnotComplement
import Canon.Lemmas.Casson.WalkerValues
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold3.OrientedSurgeryDiffeomorph
import Canon.Lescop.Invariant.Proofs.Walker
import Canon.Manifold.OrientedHomeomorphic
import Canon.Surgery.UnknotCharacterisation.Proofs.Diffeomorph

/-!
# The first half of the argument of Boyer and Lines

Walker's invariant of the surgery of slope `p / q` on a knot of the 3-sphere is
`-s(q, p) + q / p · Γ`, with `Γ = Δ''(1)` read from the Alexander polynomial.  If two slopes with
one numerator give manifolds related by an orientation-preserving homeomorphism, the two values
agree, so `s(q, p) - s(r, p) = Γ (q - r) / p`.

Route: Walker's invariant exists (`Lescop.lescopInvariant_eq_walker_proved`), its values on
surgeries come from the surgery formula (`Casson.IsWalkerInvariant.eq_surgeryJump_of_isZeroFramed`)
and an orientation-preserving homeomorphism of closed 3-manifolds gives such a diffeomorphism
(`Knot.diffeomorphic_of_surgery_homeomorphPreserves`).

## Main results

* `Manifold3.IsOrientedDehnSurgery.diffeomorphic_of_homeomorphPreserves`
* `Manifold3.IsOrientedDehnSurgery.signedDedekindSum_sub`
* `Manifold3.IsOrientedDehnSurgery.gamma_eq_zero_of_signedDedekindSum_eq`
-/

noncomputable section

open Metric
open scoped Manifold ContDiff LaurentPolynomial

namespace Casson.IsWalkerInvariant

/-- The jump of the surgery formula from the meridian to the slope `p / q`, for the Seifert
longitude of a knot in a homology sphere. -/
theorem surgeryJump_seifert (p q : ℤ) (Γ : ℚ) :
    surgeryJump (1, 0) (0, 1) (p, q) 1 Γ = -signedDedekindSum q p + q / p * Γ := by
  simp [surgeryJump, bracket, signedDedekindSum, dedekindSum, Int.sign_neg]
  ring

end Casson.IsWalkerInvariant

namespace Manifold3

open Casson.IsWalkerInvariant (signedDedekindSum gamma)

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {p q p' q' : ℤ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']
  [IsManifold (𝓡 3) ∞ M'] {oM' : Manifold.Orientation (𝓡 3) M'}

/-- The coefficients of an oriented surgery on a knot are coprime. -/
theorem IsOrientedDehnSurgery.isCoprime_coefficients
    (h : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p) (fun _ => q) oM) :
    IsCoprime p q := by
  obtain ⟨-, -, -, -, r, s, -, -, -, -, -, -, hdet, -⟩ := h
  exact ⟨s 0, -r 0, by linear_combination hdet 0⟩

/-- Two surgeries on a knot of the 3-sphere related by an orientation-preserving homeomorphism
have closed models related by an orientation-preserving diffeomorphism. -/
theorem IsOrientedDehnSurgery.diffeomorphic_of_homeomorphPreserves
    (h : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p) (fun _ => q) oM)
    (h' : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p') (fun _ => q') oM')
    (N N' : BordismB.ClosedOrientedManifold 3)
    (hN : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p) (fun _ => q)
      N.orientation)
    (hN' : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p') (fun _ => q')
      N'.orientation)
    {e : M ≃ₜ M'} (he : oM.HomeomorphPreserves oM' e) :
    N.orientation.Diffeomorphic N'.orientation := by
  obtain ⟨φ, hφ⟩ := hN.exists_diffeomorph h
  obtain ⟨g, hg⟩ := Knot.diffeomorphic_of_surgery_homeomorphPreserves h h' he
  obtain ⟨ψ, hψ⟩ := h'.exists_diffeomorph hN'
  exact ⟨(φ.trans g).trans ψ, (hφ.diffeomorph_trans hg).diffeomorph_trans hψ⟩

/-- **Walker's invariant on a cosmetic pair.**  If the surgeries of slopes `p / q` and `p / r` on
a knot of the 3-sphere are related by an orientation-preserving homeomorphism, then
`s(q, p) - s(r, p) = Γ (q - r) / p`, with `Γ` read from the Alexander polynomial. -/
theorem IsOrientedDehnSurgery.signedDedekindSum_sub {r : ℤ}
    (h : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p) (fun _ => q) oM)
    (h' : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p) (fun _ => r) oM')
    (hT : T.IsZeroFramed) (hp : p ≠ 0) {e : M ≃ₜ M'} (he : oM.HomeomorphPreserves oM' e)
    {Δ : ℤ[T;T⁻¹]} (hΔ : Alexander.IsAlexanderPolynomial ↥K.complement Δ) :
    signedDedekindSum q p - signedDedekindSum r p = gamma Δ * (q - r) / p := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  obtain ⟨⟨lam, hlam, -⟩, -⟩ := Lescop.lescopInvariant_eq_walker_proved
  let S : BordismB.ClosedOrientedManifold 3 :=
    { carrier := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      orientation := Manifold.sphereOrientation 3 }
  obtain ⟨N, hN⟩ := exists_closed_isOrientedDehnSurgery S T h.2.1 (p := fun _ => p)
    (q := fun _ => q) fun _ => h.isCoprime_coefficients
  obtain ⟨N', hN'⟩ := exists_closed_isOrientedDehnSurgery S T h'.2.1 (p := fun _ => p)
    (q := fun _ => r) fun _ => h'.isCoprime_coefficients
  have hd := h.diffeomorphic_of_homeomorphPreserves h' N N' hN hN' he
  have hM := hN.isRationalHomologySphere hT hp
  have hM' := hN'.isRationalHomologySphere hT hp
  obtain ⟨φ, hφ, -, hord⟩ := hΔ.forall_basepoint (T.basePoint 0)
  have e₁ := hlam.eq_surgeryJump_of_isZeroFramed hT φ hφ hord (p, q) N hM hN
  have e₂ := hlam.eq_surgeryJump_of_isZeroFramed hT φ hφ hord (p, r) N' hM' hN'
  have := hlam.1 N N' hM hM' hd
  rw [e₁, e₂, Casson.IsWalkerInvariant.surgeryJump_seifert,
    Casson.IsWalkerInvariant.surgeryJump_seifert] at this
  linear_combination -this

/-- A cosmetic pair with equal Dedekind sums forces `Γ = Δ''(1) = 0`. -/
theorem IsOrientedDehnSurgery.gamma_eq_zero_of_signedDedekindSum_eq {r : ℤ}
    (h : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p) (fun _ => q) oM)
    (h' : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => p) (fun _ => r) oM')
    (hT : T.IsZeroFramed) (hp : p ≠ 0) (hqr : q ≠ r) {e : M ≃ₜ M'}
    (he : oM.HomeomorphPreserves oM' e) {Δ : ℤ[T;T⁻¹]}
    (hΔ : Alexander.IsAlexanderPolynomial ↥K.complement Δ)
    (hs : signedDedekindSum q p = signedDedekindSum r p) : gamma Δ = 0 := by
  have hsub := h.signedDedekindSum_sub h' hT hp he hΔ
  rw [hs, sub_self, eq_comm, div_eq_zero_iff, mul_eq_zero, sub_eq_zero] at hsub
  simpa [hqr, hp] using hsub

end Manifold3

end

/-
The torsion identity of a lens space surgery.
-/
import Canon.Lemmas.FloerApplications.LensSpace.Separation.Proofs.LensSpace
import Canon.Lemmas.FloerApplications.LensSpace.Torsion.Separated

/-!
# The torsion identity of a lens space surgery

A surgery of slope `p` on a knot that gives `L(p, q)` leaves two separated links with homeomorphic
complements, to which the torsion identity applies.

## Main results

* `FarFloer.LensSpace.exists_torsion_identity`: there is `k` with `p ∣ q k² + 1` and
  `Δ (t ^ k - 1) (t ^ (q k) - 1) = ± t ^ j (t - 1)²` modulo `t ^ p - 1`.
-/

open scoped Manifold ContDiff LaurentPolynomial
open Metric AddMonoidAlgebra

noncomputable section

namespace FarFloer.LensSpace

open Knot

/-- **The torsion identity of a lens space surgery.** -/
theorem exists_torsion_identity
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Tube K}
    (hT : T.IsZeroFramed) {p : ℕ} (hp : p ≠ 0) {q : ℤ}
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![(p : ℤ)] ![1] oM)
    {L : Type} [TopologicalSpace L] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L]
    [IsManifold (𝓡 3) ∞ L] {oL : Manifold.Orientation (𝓡 3) L}
    (hL : Manifold3.IsOrientedLensSpace p q oL) {h : M ≃ₜ L} (hh : oM.HomeomorphPreserves oL h)
    {Δ : ℤ[T;T⁻¹]} (hΔ : Alexander.IsNormalizedAlexanderPolynomial K.complement Δ) :
    ∃ (k : ℤ) (η : ℤˣ) (j : ZMod p), (p : ℤ) ∣ q * k ^ 2 + 1 ∧
      mapDomain (Int.cast : ℤ → ZMod p) Δ * (single (k : ZMod p) 1 - 1) *
          (single ((q * k : ℤ) : ZMod p) 1 - 1) =
        (η : ℤ) • (single j 1 * (single 1 1 - 1) ^ 2) := by
  obtain ⟨Lk, Lk', U, U', c, r, s, r', s', ρ, ρ', hdet, -, hρ, hρ', hK, hA, ho, ho', hUT, hUA,
    h₁, h₂⟩ := exists_separated_links_of_lensSpace_surgery hM hL hh
  exact exists_torsion_identity_of_separated hp hdet T hT Lk Lk' U U' hK hA ho ho' hρ hρ' hUT hUA
    c h₁ h₂ hΔ

end FarFloer.LensSpace

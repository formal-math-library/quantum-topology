/-
The integral mirror pairing with the probe polynomial.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.MirrorPairing
import Canon.Bridge.Proofs.GilmerMasbaum.ProbePolynomial
import Canon.Bridge.Proofs.GilmerMasbaum.VBracket
import Canon.Lemmas.WRT.IntegralRing
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PetalDimension

/-!
# The integral mirror pairing at an odd prime

At a primitive `2 p`-th root of unity, `p = 2 m + 1` prime, the mirror pairing with the probe
polynomial is the closure trace round the band on petal vectors with at most `2 m - 2` legs over
each hole and is integral on the lattice of links coloured by powers of `v`.

## Main results

* `Canon.BHMVPlanar.exists_probePairing`.
-/

noncomputable section

open Polynomial CategoryTheory
open Canon.PlanarMatching (petalSize)
open WRT (integralRing)
open scoped Manifold

namespace Canon.BHMVPlanar

variable {m : ℕ} [Fact (2 * m + 1).Prime] {A : ℂˣ} {δ : ℂ}

/-- **The probe pairing**: an integral bilinear form of the state space with the closure trace
round the band on petal vectors. -/
theorem exists_probePairing (hm : 1 ≤ m) (hord : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1)))
    (hδ : δ = -((A : ℂ) ^ 2 + (↑A⁻¹ : ℂ) ^ 2)) (g : ℕ) :
    ∃ Φ : bhmvStateSpace ℂ A [g] →ₗ[ℂ] bhmvStateSpace ℂ A [g] →ₗ[ℂ] ℂ,
      (∀ a b : Fin g → ℕ, (∀ j, a j + b j ≤ 2 * m - 2) →
        ∀ (f : TLCat.of δ 0 ⟶ TLCat.of δ (petalSize a))
          (f' : TLCat.of δ 0 ⟶ TLCat.of δ (petalSize b)),
        Φ (Submodule.mkQ _ (petalVector A δ a f)) (Submodule.mkQ _ (petalVector A δ b f')) =
          (probePoly A m).eval δ ^ g *
            TL.closureTrace (f ≫ TL.petalBand δ a b ≫ TL.reflectHom δ (petalSize b) f')) ∧
      ∀ x ∈ vLattice (integralRing (2 * m + 1) A) A g,
        ∀ y ∈ vLattice (integralRing (2 * m + 1) A) A g, Φ x y ∈ integralRing (2 * m + 1) A := by
  have hp2 : 2 * m + 1 ≠ 2 := by omega
  have hAO := WRT.coe_mem_integralRing hp2 hord
  have hA4 : IsPrimitiveRoot ((A : ℂ) ^ 4) (2 * m + 1) := by
    have := (hord.pow (by omega) rfl : IsPrimitiveRoot ((A : ℂ) ^ 2) (2 * m + 1)).pow_of_coprime 2
      (Nat.coprime_two_left.2 ⟨m, rfl⟩)
    rwa [← pow_mul] at this
  obtain ⟨Φ, hform, hint⟩ := exists_mirrorPairing hδ (probePoly A m) (N := 2 * m - 2)
    (fun n hn => rootPoly_dvd_probePoly hord hn)
    (fun n hn => hδ ▸ isUnit_det_gramMatrix_of_pow_four (by omega) hA4 (by omega)) g
  exact ⟨Φ, hform, hint _
    (fun L j => Skein.SpaceBracket.spaceBracket_threadEach_pow_vColour_mem hp2 hord hAO L j)
    (probePoly_mem_span hord hAO)⟩

end Canon.BHMVPlanar

end

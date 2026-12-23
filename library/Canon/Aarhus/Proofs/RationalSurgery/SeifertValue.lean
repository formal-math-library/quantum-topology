/-
The value of the Århus integral of a Seifert fibred space over the sphere.
-/
import Canon.Aarhus.Proofs.RationalSurgery.KeyChainStar
import Canon.Aarhus.Proofs.RationalSurgery.StarValue
import Canon.Aarhus.Proofs.ValueExistence.Surgery
import Canon.Aarhus.SurgeryPairing
import Canon.Lemmas.Aarhus.StarPairing
import Canon.Lemmas.Manifold3.KeyChainSurgery

/-!
# The value of a Seifert fibred space over the sphere

A surgery on the key chain is a surgery on a star of meridians, and the pairing of that star is
the pairing of a product of scaled wheels with the exponential of one strut.

## Main results

* `Aarhus.seifertSurgery_spec`: existence, homology and value.
-/

open scoped Manifold

noncomputable section

namespace Aarhus

open Jacobi Kontsevich

variable {H₀ : ChordDiagram.Space.Completed ℂ 2}
  (hH : ∀ d, (wheeledSymmetrization ℂ 2 (doubledColours ℂ (halfStrutPower ℂ d)),
    (ChordDiagram.Space.Completed.connectedSum 0 (framedIntegral.expTheta (1 / 2))
      (ChordDiagram.Space.Completed.connectedSum 1 (framedIntegral.expTheta (1 / 2)) H₀) d :
        ChordDiagram.Space ℂ 2)) ∈ closurePairs 2)
  (hI : ∀ {n : ℕ} (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n)
      (b : ℤ), ∃ L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n, L.toLink.IsotopicB L' ∧
        ∃ L₂ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1), L'.HasMeridian i L₂ ∧
          framedLinkIntegral ⟨L₂, Fin.snoc L.framing b⟩ =
            ChordDiagram.Space.Completed.connectedSum (Fin.last n)
              (framedIntegral.expTheta ((b : ℂ) / 2))
              (ChordDiagram.Space.Completed.graft i (ChordDiagram.Space.Completed.connectedSum 0
                (Ring.inverse (finalFramedIntegral hump 0)) H₀) (framedLinkIntegral L)))

include hH hI in
/-- **Seifert fibred spaces over the sphere**: they exist, are rational homology spheres when the
Euler number is not zero, and their values are pairings of scaled wheels with the exponential of a
strut. -/
theorem seifertSurgery_spec (n : ℕ) (b : ℤ) (p : Fin n → ℕ) (q : Fin n → ℤ) (hp : ∀ i, 1 ≤ p i)
    (hpq : ∀ i, IsCoprime (p i : ℤ) (q i)) {e : ℚ} (hb : e = -((b : ℚ) + ∑ i, (q i : ℚ) / p i))
    (he : e ≠ 0) :
    (∃ M, IsSeifertSurgery b p q M) ∧
    ∀ M, IsSeifertSurgery b p q M →
      Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier ∧ (∃ z, IsValue M z) ∧
        ∀ z, IsValue M z →
          z = seifertPairing p e *
            thetaExp ((-(e : ℂ) + 3 * (SignType.sign e : ℂ) -
              12 * ∑ i, (dedekindSum (q i) (p i) : ℂ)) / 48) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨T, M, hT, hM⟩ := Manifold3.KeyChainSurgery.exists_closed_surgery_keyChain n
      (P := Fin.cons (-b) fun i => (p i : ℤ)) (Q := Fin.cons 1 q)
      (Fin.cases (by simpa using isCoprime_one_right) fun i => by simpa using hpq i)
    exact ⟨M, fun i => ⟨hp i, hpq i⟩, T, hT, hM⟩
  rintro M ⟨-, T, hT, hM⟩
  have hp0 : ∀ i, ((p i : ℕ) : ℤ) ≠ 0 := fun i => by have := hp i; omega
  have hEe : ((-b : ℤ) : ℚ) - ∑ i, (q i : ℚ) / ((p i : ℤ) : ℚ) = e := by
    rw [hb]
    push_cast
    ring
  have hE : ((-b : ℤ) : ℚ) - ∑ i, (q i : ℚ) / ((p i : ℤ) : ℚ) ≠ 0 := hEe ▸ he
  have hR := (firstHomologyOrder_star hI (-b) (fun i => (p i : ℤ)) q hp0 hpq hE
    (isTreeLink_keyChain _ hI n) T hT hM).1
  refine ⟨hR, exists_isValue M hR, fun z hz => ?_⟩
  obtain ⟨m, leaf, w, D, hinj, hne, hw0, hw, h0, h0', hoff, rfl⟩ :=
    exists_eq_starValue hH hI (-b) (fun i => (p i : ℤ)) q hp0 hpq hE
      (isTreeLink_keyChain _ hI n) T hT hM hz
  have hEc : ((-b : ℤ) : ℂ) - ∑ i, (q i : ℂ) / ((p i : ℤ) : ℂ) = (e : ℂ) := by
    rw [← hEe]
    push_cast
    rfl
  have hEr : ((-b : ℤ) : ℝ) - ∑ i, (q i : ℝ) / ((p i : ℤ) : ℝ) = (e : ℝ) := by
    rw [← hEe]
    push_cast
    rfl
  have hsign : ((Real.sign (e : ℝ) : ℝ) : ℂ) = (SignType.sign e : ℂ) := by
    rcases lt_trichotomy e 0 with h | h | h
    · rw [Real.sign_of_neg (by exact_mod_cast h), sign_neg h]
      simp
    · exact absurd h he
    · rw [Real.sign_of_pos (by exact_mod_cast h), sign_pos h]
      simp
  have hded : ∀ i, dedekindSum (Int.sign (p i : ℤ) * q i) (p i : ℤ).natAbs =
      dedekindSum (q i) (p i) := fun i => by
    rw [Int.sign_eq_one_of_pos (by have := hp i; omega), one_mul, Int.natAbs_natCast]
  rw [hEc, hEr, hsign, pairingSeries_star hinj hne (e : ℂ) hw0
    (fun i => by simpa using hw i) D h0 h0' hoff]
  simp only [hded]
  rw [← seriesPairing_wheels_wheels, seifertPairing]
  generalize Ring.inverse (seriesPairing (FullOpenSpace.wheels ℂ) (FullOpenSpace.wheels ℂ)) = I
  generalize seriesPairing _ _ = X
  rw [mul_assoc I, ← mul_assoc (thetaExp _) (thetaExp _) X, ← thetaExp_add, mul_assoc I,
    mul_comm (thetaExp _) X]
  congr 3
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

end Aarhus

end

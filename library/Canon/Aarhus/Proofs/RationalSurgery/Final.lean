/-
The rational surgery formula for the Århus integral.
-/
import Canon.Aarhus.Proofs.RationalSurgery.Main
import Canon.Aarhus.Proofs.RationalSurgery.SeifertValue
import Canon.Aarhus.Proofs.RationalSurgery.SurgeryFormula
import Canon.Aarhus.Proofs.RationalSurgery.WheeledHopf
import Canon.Aarhus.Statements
import Canon.Lemmas.Kontsevich.Combinatorial.Insertion.RingDraws

/-!
# The rational surgery formula for the Århus integral

The Hopf link of the inserted ring has with framings one the value that closes a chain.

## Main results

* `Aarhus.integral_rationalSurgery_proved`: the formula and the values of lens spaces and of
  Seifert fibred spaces.
-/

open scoped Manifold

noncomputable section

namespace Aarhus

open Jacobi Kontsevich

/-- The rational surgery formula for the Århus integral, and the values of lens spaces and of
Seifert fibred spaces over the sphere.

Route: the proof of Bar-Natan and Lawrence, to whom the source refers. A rational surgery is turned
into surgery on a chain by slam dunks (`Manifold3.IsOrientedDehnSurgery.exists_of_hasMeridian`), the
value of a Hopf link (`Aarhus.framedLinkIntegral_hopfLink_one_mem_closurePairs`) comes from the
Wheels theorem (`Kontsevich.ofCompletedChordSpace_finalFramedIntegral_eq_wheels`) and the Wheeling
theorem (`Jacobi.lineSymmetrization_wheelingMap_mul`), and chains are connected sums of Hopf links
by the general form of the Wheeling theorem (`Jacobi.closeStrands_wheeledSymmetrization_mul`).
Integration by parts (`Jacobi.GaussianParts.gaussianIntegral_wheelingOver`) leaves the pairing of
the knot times a series that does not see the knot (`Aarhus.exists_mul_surgeryPairing`), and that
series is fixed on the unknot, whose values come from pairings of wheels elements and reciprocity of
Dedekind sums (`dedekindSum_sign_reciprocity`). These pairings rest on the pseudo-linearity of the
logarithm of `Ω` (`Jacobi.FullOpenSpace.diffOp_ofSpace_component_wheels`), the values of chains on
two results of Kirby and Melvin: the corners of the inverse of their linking matrix
(`Aarhus.complexChain_inv_apply`) and the Dedekind sum from its trace and signature
(`Matrix.chain_dedekind`). A Seifert fibred space is surgery on a star of chains
(`Aarhus.exists_isSurgery_star`), whose linking matrix has an inverse of rank one up to the diagonal
at the ends (`Aarhus.pairingSeries_star`) and a determinant of absolute value `|e ∏ p_i|`, the order
of the first homology (`Aarhus.firstHomologyOrder_star`).
Departures:
* equal integrals give equal values by the formula, where one divides by the pairing of the unknot
  (`Aarhus.isUnit_surgeryPairing`);
* the meridian is inserted by `Aarhus.exists_hopf_insertion`, and the series of the Hopf link is
  read off the closed braid of `σ₁²` (`Aarhus.framedLinkIntegral_hopfLink_mem_closurePairs`) in
  place of the doubled unknot with framing one;
* the integral is taken over all circles at once
  (`Aarhus.exists_component_gaussianIntegral_wheeledKnotChain`), not first over the chains and then
  over the knot;
* values are compared through the elements `Ω_n` of the LMO invariant (`Aarhus.omega_eq_smul`), so
  that the integral need not be well defined on series modulo link relations. -/
theorem integral_rationalSurgery_proved :
    (∀ (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (p : ℕ) (q : ℤ),
      1 ≤ p → IsCoprime (p : ℤ) q →
        ∃ (T : Knot.Tube K.toSphere) (M : BordismB.ClosedOrientedManifold 3),
          T.IsZeroFramed ∧
            Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => (p : ℤ))
              (fun _ => q) M.orientation ∧
            Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier ∧ ∃ z, IsValue M z) ∧
    (∀ (K K' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (T : Knot.Tube K.toSphere)
        (T' : Knot.Tube K'.toSphere) (M M' : BordismB.ClosedOrientedManifold 3) (p : ℕ) (q : ℤ)
        (z z' : Space.Completed ℂ),
      1 ≤ p → q ≠ 0 → IsCoprime (p : ℤ) q → T.IsZeroFramed → T'.IsZeroFramed →
        Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => (p : ℤ))
          (fun _ => q) M.orientation →
        Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T' (fun _ => (p : ℤ))
          (fun _ => q) M'.orientation →
        knotOpenIntegral K = knotOpenIntegral K' →
          IsValue M z → IsValue M' z' → z = z') ∧
    (∀ (U : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1), U.IsUnknot →
      knotOpenIntegral U = FullOpenSpace.wheels ℂ) ∧
    (∀ (K U : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (T : Knot.Tube K.toSphere)
        (M : BordismB.ClosedOrientedManifold 3) (p : ℕ) (q : ℤ) (z : Space.Completed ℂ),
      U.IsUnknot → 1 ≤ p → q ≠ 0 → IsCoprime (p : ℤ) q → T.IsZeroFramed →
        Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => (p : ℤ))
          (fun _ => q) M.orientation →
        IsValue M z →
          IsUnit (surgeryPairing (knotOpenIntegral U) p q) ∧
            z * surgeryPairing (knotOpenIntegral U) p q =
              surgeryPairing (knotOpenIntegral K) p q *
                (lensPairing p * thetaExp (-(dedekindSum q p : ℂ) / 4))) ∧
    (∀ (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (T : Knot.Tube K.toSphere)
        (M : BordismB.ClosedOrientedManifold 3) (p : ℕ) (q : ℤ) (z : Space.Completed ℂ),
      K.IsUnknot → 1 ≤ p → IsCoprime (p : ℤ) q → T.IsZeroFramed →
        Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => (p : ℤ))
          (fun _ => q) M.orientation →
        IsValue M z →
          z = lensPairing p * thetaExp (-(dedekindSum q p : ℂ) / 4)) ∧
    ∀ (n : ℕ) (b : ℤ) (p : Fin n → ℕ) (q : Fin n → ℤ),
      (∀ i, 1 ≤ p i) → (∀ i, IsCoprime (p i : ℤ) (q i)) →
        let e : ℚ := -((b : ℚ) + ∑ i, (q i : ℚ) / p i)
        e ≠ 0 →
          (∃ M, IsSeifertSurgery b p q M) ∧
          ∀ M, IsSeifertSurgery b p q M →
            Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier ∧ (∃ z, IsValue M z) ∧
              ∀ z, IsValue M z →
                z = seifertPairing p e *
                  thetaExp ((-(e : ℂ) + 3 * (SignType.sign e : ℂ) -
                    12 * ∑ i, (dedekindSum (q i) (p i) : ℂ)) / 48) := by
  obtain ⟨L₀₀, hL, hI⟩ :=
    exists_hopf_insertion fun {_ _ _ _ _ _} h {_} hi {_} hT => h.exists_draws hi hT
  have hH := fun d => wheeledHopf_connectedSum_mem_closurePairs hL d
  obtain ⟨hexists, -, hlens⟩ := integral_rationalSurgery_of isReducedClosure_of_closesTo _ hI
    (fun a L h => closesLikeChain_of_framedLinkIntegral_eq hH a L h)
  have hform := mul_surgeryPairing_eq isReducedClosure_of_closesTo _ hH hI hlens
  refine ⟨hexists, fun K K' T T' M M' p q z z' hp hq hpq hT hT' hM hM' hK hz hz' => ?_,
    fun U hU => knotOpenIntegral_of_isUnknot U hU, hform, hlens,
    fun n b p q hp hpq he => seifertSurgery_spec hH hI n b p q hp hpq rfl he⟩
  obtain ⟨hu, h⟩ := hform K Knot.unknot T M p q z (Knot.Link.IsotopicB.refl _) hp hq hpq hT hM hz
  obtain ⟨-, h'⟩ := hform K' Knot.unknot T' M' p q z' (Knot.Link.IsotopicB.refl _) hp hq hpq hT'
    hM' hz'
  exact hu.mul_right_cancel (h.trans (by rw [hK, h']))

end Aarhus

end

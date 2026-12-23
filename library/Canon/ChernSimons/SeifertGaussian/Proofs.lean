/-
The proof of the sl(2) reduction of the LMO invariant of Seifert homology spheres.
-/
import Canon.Aarhus.Proofs.RationalSurgery.StarSlTwo
import Canon.Casson.Proofs.Existence
import Canon.ChernSimons.SeifertGaussian.Proofs.Weight
import Canon.ChernSimons.SeifertGaussian.Statements
import Canon.Lemmas.ChernSimons.SeifertGaussianIntegral
import Canon.Lemmas.Manifold3.KeyChainFibration
import Canon.Lemmas.Manifold3.KeyChainSurgery

/-!
# The Lawrence–Rozansky Gaussian integral: proof

The clauses are proved in `Canon/Lemmas/Manifold3/KeyChainSurgery`, `KeyChainFibration`, in
`Canon/Aarhus/Proofs/RationalSurgery/StarSlTwo` and in `Canon/Lemmas/ChernSimons`.

## Main result

* `ChernSimons.slWeightSeries_two_seifert_proved`.
-/

open scoped Manifold Real
open MeasureTheory

noncomputable section

namespace ChernSimons

/-- The sl(2) reduction of the LMO invariant of Seifert homology spheres, proved.

Route: the surgery, the fibration and the homology of `M` come from the key chain
(`Manifold3.KeyChainSurgery.exists_seifertFibration_keyChain`); its Århus value is that of a star
of chains of integral surgeries, evaluated through `sl_2` by Wick pairings
(`Aarhus.slWeightSeries_two_keyChain`, `ChernSimons.slWeightSeries_two_eq_seifertSeries`).  The
weights of the wheels and of the powers of a strut, for which the source cites D. Thurston, are
`Jacobi.so3Polynomial_atColour_wheel_two_mul` and `Jacobi.quadraticOperator_pow_colourNormSq_pow`.
The value of the Hopf link through wheels, on which the source's Hopf chains rest, is
`Aarhus.framedLinkIntegral_hopfLink_one_mem_closurePairs`; two wheels elements pair to
`sinh (ℏ/2) / (ℏ/2)` (`Jacobi.slWeightSeries_two_wheelsPairing_one`), and the formal Gaussian
integral is the true one by `ChernSimons.coeff_gaussianBracket_mul_pow`.
Departure: the source's rational surgery formula is not used; the chains are those of the continued
fractions of the coefficients (`Aarhus.exists_isSurgery_star`).
Departure: instead of the surgery formula of the Casson–Walker invariant, the exponent is read from
the linear term of the weight, which is six times the Casson invariant
(`ChernSimons.coeff_one_slWeightSeries_two_of_isValue`, `Casson.existsUnique_invariant_proved`),
since the coefficient of the theta graph is half of it and `W(θ) = 12ℏ`.
Departure: the source quotes that coefficient, from which it gets its surgery formula too; it is
proved here from the universality of the LMO invariant and the surgery on a trefoil
(`LMO.topPart_omega_one_eq_casson`).
Catalogue: qt-thm-w-lawrencerozansky-gaussian-integral-for-the-sl-2 -/
theorem slWeightSeries_two_seifert_proved (b : ℤ) (n : ℕ) (_hn : 1 ≤ n) (p : Fin n → ℕ)
    (q : Fin n → ℤ) (hp : ∀ i, 2 ≤ p i) (hq : ∀ i, IsCoprime (p i : ℤ) (q i))
    (_hpp : Pairwise fun i j => Nat.Coprime (p i) (p j))
    (hH : |(b : ℚ) + ∑ i, (q i : ℚ) / p i| * ∏ i, (p i : ℚ) = 1) :
    let e₀ : ℚ := (b : ℚ) + ∑ i, (q i : ℚ) / p i
    let c : ℚ := ((n : ℚ) - 2 - ∑ i, ((p i : ℚ) ^ 2)⁻¹) / (4 * e₀)
    let G : PowerSeries ℚ := sinhRatioSeries p
    let pc : Fin (n + 1) → ℤ := Fin.cons (-b) fun i => (p i : ℤ)
    let qc : Fin (n + 1) → ℤ := Fin.cons 1 q
    (∃ (T : Knot.Tube (Knot.keyChain n).toSphere) (M : BordismB.ClosedOrientedManifold 3),
      T.IsZeroFramed ∧
        Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T pc qc M.orientation) ∧
    (∀ (T : Knot.Tube (Knot.keyChain n).toSphere) (M : BordismB.ClosedOrientedManifold 3),
      T.IsZeroFramed →
      Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T pc qc M.orientation →
        (∃ (S : Manifold3.SeifertFibration M.carrier) (V : Fin (n + 1) → S.FibredTube),
          S.IsTubeSystem V ∧ Surface.IsOfType (Quotient S.fibres) 0 0 0 ∧
            ∀ i : Fin n, (V i.succ).α = p i) ∧
        Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier ∧
        (∃ z, Aarhus.IsValue M z) ∧
        (∃ lam, Casson.IsCassonInvariant lam) ∧
        ∀ lam, Casson.IsCassonInvariant lam →
        ∀ (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier)
          (z : Jacobi.Space.Completed ℂ), Aarhus.IsValue M z →
          Jacobi.slWeightSeries ℂ 2 z = PowerSeries.map (algebraMap ℚ ℂ)
            (halfSinhQuotient *
              PowerSeries.rescale (3 * (2 * (lam M.carrier M.orientation hM : ℚ)))
                (PowerSeries.exp ℚ) *
              PowerSeries.rescale c (PowerSeries.exp ℚ) * gaussianBracket e₀ G)) ∧
    PowerSeries.coeff 1 (Jacobi.slWeightSeries ℂ 2 (Aarhus.thetaExp 1)) = 12 ∧
    PowerSeries.constantCoeff G = 1 ∧
    (∃ r : ℝ, 0 < r ∧ ∀ u : ℝ, 0 < |u| → |u| < r →
      HasSum (fun m : ℕ => ((PowerSeries.coeff m G : ℚ) : ℝ) * u ^ (2 * m + 2))
        ((∏ i, (p i : ℝ) * Real.sinh (u / p i)) / Real.sinh u ^ ((n : ℤ) - 2))) ∧
    (0 < e₀ → ∀ h : ℝ, 0 < h →
      (∀ m : ℕ, Integrable fun β : ℝ => Real.exp (-(h * e₀ * β ^ 2 / 4)) *
        (((PowerSeries.coeff m G : ℚ) : ℝ) * (h * β / 2) ^ (2 * m + 2))) ∧
      ∀ m : ℕ,
        ((PowerSeries.coeff m (PowerSeries.rescale c (PowerSeries.exp ℚ) * gaussianBracket e₀ G) :
            ℚ) : ℝ) * h ^ m =
          ∑ a ∈ Finset.HasAntidiagonal.antidiagonal m, ((c : ℝ) * h) ^ a.1 / (a.1.factorial : ℝ) *
            (Real.sqrt ((e₀ : ℝ) ^ 3 / (π * h)) *
              ∫ β : ℝ, Real.exp (-(h * e₀ * β ^ 2 / 4)) *
                (((PowerSeries.coeff a.2 G : ℚ) : ℝ) * (h * β / 2) ^ (2 * a.2 + 2)))) := by
  intro e₀ c G pc qc
  have hp0 : ∀ i, p i ≠ 0 := fun i => by have := hp i; omega
  have hco : ∀ a, IsCoprime (pc a) (qc a) := fun a => by
    refine Fin.cases ?_ (fun i => ?_) a
    · simpa [pc, qc] using isCoprime_one_right
    · simpa [pc, qc] using hq i
  have he : e₀ ≠ 0 := fun h => by simp [e₀] at h; rw [h] at hH; simp at hH
  have hpz : ∀ i, (p i : ℤ) ≠ 0 := fun i => Int.natCast_ne_zero.2 (hp0 i)
  have hneg : ((-b : ℤ) : ℚ) - ∑ i, (q i : ℚ) / p i = -e₀ := by simp [e₀]; ring
  refine ⟨Manifold3.KeyChainSurgery.exists_closed_surgery_keyChain n hco, fun T M hT hM => ?_,
    coeff_one_slWeightSeries_two_thetaExp, constantCoeff_sinhRatioSeries_eq p,
    ⟨1, one_pos, fun u hu hu1 => hasSum_sinhRatioSeries p hp0 (abs_pos.1 hu) hu1⟩,
    fun he0 h hh => ⟨fun m => ?_, coeff_rescale_exp_mul_gaussianBracket he0 hh c G⟩⟩
  · obtain ⟨hS, hV⟩ := Aarhus.isIntegralHomologySphere_keyChain (-b) (fun i => (p i : ℤ)) q
      hpz hq T hT hM (by simp only [Int.cast_natCast, Nat.abs_cast, hneg, abs_neg]; exact hH)
    refine ⟨Manifold3.KeyChainSurgery.exists_seifertFibration_keyChain hp hT hM, hS,
      hV, (Casson.existsUnique_invariant_proved).exists,
      fun lam hlam hM' z hz => ?_⟩
    have hK := Aarhus.slWeightSeries_two_keyChain (-b) (fun i => (p i : ℤ)) q hpz hq T hT hM
      (by simp only [Int.cast_natCast, hneg]; exact neg_ne_zero.2 he) hz
    have hcast : ((-b : ℤ) : ℂ) - ∑ i, (q i : ℂ) / p i = -(e₀ : ℂ) := by
      have h := congrArg (fun x : ℚ => (x : ℂ)) hneg
      push_cast at h ⊢
      exact h
    simp only [Int.cast_natCast, hcast] at hK
    exact slWeightSeries_two_eq_seifertSeries hM' hlam hz p e₀ hK
  · exact integrable_gaussianBracket_term (by exact_mod_cast he0) hh _ _

end ChernSimons

end

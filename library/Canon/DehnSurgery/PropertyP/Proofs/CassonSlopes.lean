/-
Non-abelian representations of the surgeries of slope `1 / n` from the Casson invariant.
-/
import Canon.DehnSurgery.PropertyP.Proofs.CassonCase

/-!
# The surgeries of slope `1 / n` with non-zero Casson invariant

By the surgery formula the Casson invariant of the surgery of slope `1 / n` on a knot of the
3-sphere is `n` times half the second derivative at `1` of the normalised Alexander polynomial.
So where that derivative is not zero all these surgeries, `n ≠ 0`, have representations in
`SU(2)` with non-commutative image; all their slopes lie in `[-1, 1]`.

## Main results

* `GaugeAnalysis.exists_su2_nonabelian_of_natAbs_eq_one`: the surgeries of slope `± 1 / n`.
-/

open scoped Manifold ContDiff LaurentPolynomial
open Metric

noncomputable section

namespace GaugeAnalysis

/-- **Slopes `± 1 / n`.**  For a knot whose normalised Alexander polynomial has non-zero second
derivative at `1`, every surgery of slope `p / q` with `|p| = 1` and `q ≠ 0` has a representation
in `SU(2)` with non-commutative image. -/
theorem exists_su2_nonabelian_of_natAbs_eq_one
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
    {Δ : ℤ[T;T⁻¹]} (hΔ : Alexander.IsNormalizedAlexanderPolynomial K.complement Δ)
    (h2 : LaurentPolynomial.eval₂ (RingHom.id ℤ) 1
      (LaurentPolynomial.derivative (LaurentPolynomial.derivative Δ)) ≠ 0)
    {p q : ℤ} (hp : p.natAbs = 1) (hq : q ≠ 0)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (hM : DehnSurgery.IsKnotFilling T p q M) (x : M) :
    ∃ ρ : FundamentalGroup M x →* Matrix.specialUnitaryGroup (Fin 2) ℂ,
      ∃ a b, ρ a * ρ b ≠ ρ b * ρ a := by
  obtain ⟨hT, oM, hs⟩ := id hM
  -- the coefficient can be written `1 / m`
  obtain ⟨m, hm, hM'⟩ : ∃ m : ℤ, m ≠ 0 ∧ DehnSurgery.IsKnotFilling T 1 m M := by
    rcases Int.natAbs_eq_iff.1 hp with rfl | rfl
    · exact ⟨q, hq, hM⟩
    · exact ⟨-q, neg_ne_zero.2 hq, hT, oM,
        hs.neg_coefficients fun _ => Or.inr ⟨by simp, rfl⟩⟩
  have hTo : T.PreservesOrientation (Manifold.sphereOrientation 3) := hs.2.1
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  choose N hTop hT2 hCh hMan oN hN hH using fun n : ℤ =>
    Manifold3.exists_isOrientedDehnSurgery_and_isIntegralHomologySphere
      (Manifold.sphereOrientation 3) T hT hTo n
  obtain ⟨lam, hlam, -⟩ := Casson.existsUnique_invariant_proved
  have hS := HomologySphere.isIntegralHomologySphere_unitSphere
  have h00 := hlam.2.1 (Manifold.sphereOrientation 3) hS
  have hid := Manifold3.isOrientedDehnSurgery_one_zero (Manifold.sphereOrientation 3) T hTo
  set L : ℤ → ℤ := fun n => lam (N n) (oN n) (hH n) with hL
  set D : ℤ := LaurentPolynomial.eval₂ (RingHom.id ℤ) 1
    (LaurentPolynomial.derivative (LaurentPolynomial.derivative Δ)) with hD
  have hjump : ∀ n, 2 * (L (n + 1) - L n) = D := fun n =>
    hlam.2.2 _ (Manifold.sphereOrientation 3) hS K T (n + 1) n (N (n + 1)) (oN (n + 1))
      (hH (n + 1)) (N n) (oN n) (hH n) Δ hT rfl (hN (n + 1)) (hN n) hΔ
  have h10 : 2 * (L 1 - 0) = D := by
    have h := hlam.2.2 _ (Manifold.sphereOrientation 3) hS K T 1 0 (N 1) (oN 1) (hH 1) _ _ hS Δ
      hT (by norm_num [Casson.IsCassonInvariant.IsConsecutive]) (hN 1) hid hΔ
    rwa [Casson.IsCassonInvariant.IsSurgeryJump, h00] at h
  have hall : ∀ n, 2 * L n = n * D := by
    intro n
    induction n with
    | zero =>
      have h := hjump 0
      rw [zero_add] at h
      omega
    | succ n ih =>
      have h := hjump n
      linear_combination ih + h
    | pred n ih =>
      have h := hjump (-(n : ℤ) - 1)
      rw [sub_add_cancel] at h
      linear_combination ih - h
  have hne : L m ≠ 0 := fun h =>
    h2 ((mul_eq_zero.1 (by rw [← hall m, h, mul_zero])).resolve_left hm)
  obtain ⟨y, hρ⟩ :=
    LowDimensionalTopology.exists_nonabelian_of_cassonInvariant_ne_zero hlam (oN m) (hH m) hne
  obtain ⟨b, μ, l, hμ, hl⟩ := LowDimensionalTopology.exists_meridian_parallel T
  rw [LowDimensionalTopology.exists_nonabelian_hom_filling_iff
    (⟨hT, oN m, hN m⟩ : DehnSurgery.IsKnotFilling T 1 m (N m)) μ l hμ hl] at hρ
  exact (LowDimensionalTopology.exists_nonabelian_hom_filling_iff hM' μ l hμ hl _ x).2 hρ

end GaugeAnalysis

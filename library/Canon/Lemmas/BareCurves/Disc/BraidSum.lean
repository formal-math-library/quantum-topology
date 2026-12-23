/-
Sums over pairs of closed braids as sums over pairs of closed idempotents.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.Completion
import Canon.Lemmas.BareCurves.PlaneCircle
import Canon.Lemmas.BareCurves.Tube.BoundaryFunctions
import Canon.Lemmas.BareCurves.Value.Series

/-!
# Sums over pairs of closed braids

The curves in a tube around a plane circle bound pairs of closed braids.  The first one has a value
in space, the second one a value in the skein of the solid torus.  With a power series in place of
the framing variable, a sum over such pairs is a sum over the closed idempotents, with the values of
the unknot.

## Main results

* `BareCurves.sum_smul_braidClosure`: the sum over the closed idempotents.
* `BareCurves.IsBounded.exists_forall_mem_seriesTail`: bounded functionals and the orders in `z`.
-/

open LowDimensionalTopology.OoguriVafa (halfPower)
open Homfly SkeinCount
open scoped LaurentSeries PowerSeries

noncomputable section

namespace BareCurves

variable {a : ℚ⸨X⸩ˣ} {σ : Scalars →+* ℚ⸨X⸩} {ρ : CountSkein Annulus.region →+ RingSkein a}

/-- Closed braids go to closed braids. -/
theorem apply_smul_braidClosure (hρ : ∀ c D, ρ (c • linkClass D) = σ c • ClosedSkein.mk 1 a⁻¹ _ D)
    {k : ℕ} (c : Scalars) (β : Braid.BraidGroup k) :
    ρ (c • Annulus.braidClosure 1 framingVar⁻¹ _ β) = σ c • Annulus.braidClosure 1 a⁻¹ _ β := by
  obtain ⟨D, hD⟩ := Quot.exists_rep (Annulus.closureClass β)
  rw [Annulus.braidClosure, Annulus.braidClosure, ← hD]
  exact hρ c D

/-- A ring map that keeps the power series keeps the powers of `z`. -/
theorem apply_single
    (hσ : ∀ x : ℚ⟦X⟧, σ (HahnSeries.ofPowerSeries ℤ _ (x.map LaurentPolynomial.C)) = x) (n : ℤ) :
    σ (HahnSeries.single n 1) = HahnSeries.single n 1 := by
  have h (n : ℕ) : σ (HahnSeries.single (n : ℤ) 1) = HahnSeries.single (n : ℤ) 1 := by
    have h := hσ (PowerSeries.X ^ n)
    rwa [map_pow, PowerSeries.map_X, HahnSeries.ofPowerSeries_X_pow,
      HahnSeries.ofPowerSeries_X_pow] at h
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
  · exact h n
  · have h1 : σ (HahnSeries.single (-n : ℤ) 1) * HahnSeries.single (n : ℤ) 1 = 1 := by
      rw [← h, ← map_mul, HahnSeries.single_mul_single, neg_add_cancel, mul_one]
      exact map_one σ
    have h2 : (HahnSeries.single (n : ℤ) 1 : ℚ⸨X⸩) * HahnSeries.single (-n : ℤ) 1 = 1 := by
      rw [HahnSeries.single_mul_single, add_neg_cancel, mul_one]
      rfl
    exact left_inv_eq_right_inv h1 h2

/-- **A sum over pairs of closed braids** is a sum over pairs of closed idempotents: the first braid
counts with its value `H` in space, the second one with the value of a functional. -/
theorem sum_smul_braidClosure
    (hσ : ∀ x : ℚ⟦X⟧, σ (HahnSeries.ofPowerSeries ℤ _ (x.map LaurentPolynomial.C)) = x)
    (hρ : ∀ c D, ρ (c • linkClass D) = σ c • ClosedSkein.mk 1 a⁻¹ _ D) {k : ℕ} {M : ℤ}
    {H : Braid.BraidGroup k → ℚ⟦X⟧} {χ : Braid.BraidGroup k → YoungDiagram → ℚ⟦X⟧}
    (hχ : IsBraidCharacter k χ) (hH : ∀ β, ((H β : ℚ⟦X⟧) : ℚ⸨X⸩) =
      ∑ μ ∈ YoungDiagram.ofCard k, ((χ β μ : ℚ⟦X⟧) : ℚ⸨X⸩) * unknotValue M μ)
    {W : YoungDiagram → RingSkein a}
    (hW : ∀ μ, Annulus.IsIdempotentClosure 1 a⁻¹ (halfPower ℚ) μ (W μ))
    (g : RingSkein a →ₗ[ℚ⸨X⸩] ℚ⸨X⸩) (w : ℤ × Braid.BraidGroup k × Braid.BraidGroup k →₀ ℚ) :
    (w.sum fun p q => q • g (ρ ((HahnSeries.single (-p.1) 1 *
      HahnSeries.ofPowerSeries ℤ _ ((H p.2.1).map LaurentPolynomial.C) : Scalars) •
        Annulus.braidClosure 1 framingVar⁻¹ _ p.2.2))) =
      ∑ μ ∈ YoungDiagram.ofCard k, ∑ ν ∈ YoungDiagram.ofCard k,
        pairCoeff χ w μ ν * unknotValue M μ * g (W ν) := by
  have key (p : ℤ × Braid.BraidGroup k × Braid.BraidGroup k) (q : ℚ) :
      q • g (ρ ((HahnSeries.single (-p.1) 1 *
        HahnSeries.ofPowerSeries ℤ _ ((H p.2.1).map LaurentPolynomial.C) : Scalars) •
          Annulus.braidClosure 1 framingVar⁻¹ _ p.2.2)) =
        ∑ μ ∈ YoungDiagram.ofCard k, ∑ ν ∈ YoungDiagram.ofCard k,
          HahnSeries.single (-p.1) q * (χ p.2.1 μ * χ p.2.2 ν : ℚ⟦X⟧) * unknotValue M μ *
            g (W ν) := by
    rw [apply_smul_braidClosure hρ, map_mul, apply_single hσ, hσ, hH, map_smul,
      hχ ℚ⸨X⸩ (HahnSeries.ofPowerSeries ℤ ℚ) a⁻¹ (halfPower ℚ) rfl W hW]
    have hk : {μ : YoungDiagram | μ.card = k} = ↑(YoungDiagram.ofCard k) :=
      Set.ext fun μ => YoungDiagram.mem_ofCard.symm
    have hq : (HahnSeries.single (-p.1) q : ℚ⸨X⸩) = q • HahnSeries.single (-p.1) 1 :=
      HahnSeries.ext (funext fun m => by simp [HahnSeries.coeff_single])
    rw [hk, finsum_mem_coe_finset, map_sum, hq, Finset.mul_sum, smul_eq_mul, Finset.sum_mul_sum,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [map_smul, smul_eq_mul, map_mul]
    simp only [smul_mul_assoc]
    ring_nf
  simp only [pairCoeff, Finsupp.sum, key, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun μ _ => Finset.sum_comm

/-- A functional with values of order at least `P` at framed links changes the orders by `P`. -/
theorem apply_mem_seriesTail
    (hσ : ∀ x N, (∀ n < N, x.coeff n = 0) → ∀ n < N, (σ x).coeff n = 0)
    (hρ : ∀ c D, ρ (c • linkClass D) = σ c • ClosedSkein.mk 1 a⁻¹ _ D)
    {g : RingSkein a →ₗ[ℚ⸨X⸩] ℚ⸨X⸩} {P : ℤ}
    (hP : ∀ D, ∀ m < P, (g (ClosedSkein.mk 1 a⁻¹ _ D)).coeff m = 0) {N : ℤ}
    {x : CountSkein Annulus.region} (hx : x ∈ orderSubgroup Annulus.region N) :
    g (ρ x) ∈ seriesTail (N + P) := by
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨D, c, hc, rfl⟩ := hx
    intro j hj
    rw [hρ, map_smul, smul_eq_mul]
    exact coeff_mul_eq_zero_of_lt (hσ c N hc) (hP D) hj
  | zero => rw [map_zero, map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add, map_add]; exact add_mem hx hy
  | neg x _ hx => rw [map_neg, map_neg]; exact neg_mem hx

/-- A bounded functional keeps the orders up to a constant. -/
theorem IsBounded.exists_forall_mem_seriesTail
    (hσ : ∀ x N, (∀ n < N, x.coeff n = 0) → ∀ n < N, (σ x).coeff n = 0)
    (hρ : ∀ c D, ρ (c • linkClass D) = σ c • ClosedSkein.mk 1 a⁻¹ _ D)
    {g : RingSkein a →ₗ[ℚ⸨X⸩] ℚ⸨X⸩} (hg : IsBounded g) : ∃ P : ℤ, ∀ N : ℤ,
      ∀ x ∈ orderSubgroup Annulus.region N, g (ρ x) ∈ seriesTail (N + P) :=
  hg.imp fun _ hP _ _ => apply_mem_seriesTail hσ hρ hP

/-- Combinations of finitely many series have a high order if the coefficients do. -/
theorem exists_forall_sum_mem_seriesTail (k : ℕ) (x : YoungDiagram → YoungDiagram → ℚ⸨X⸩) (m : ℤ) :
    ∃ N : ℤ, ∀ c : YoungDiagram → YoungDiagram → ℚ⸨X⸩,
      (∀ μ ν : YoungDiagram, μ.card = k → ν.card = k → ∀ j < N, (c μ ν).coeff j = 0) →
        ∑ μ ∈ YoungDiagram.ofCard k, ∑ ν ∈ YoungDiagram.ofCard k, c μ ν * x μ ν ∈ seriesTail m := by
  obtain ⟨P, hP⟩ := ((YoungDiagram.ofCard k ×ˢ YoungDiagram.ofCard k).image
    fun p => (x p.1 p.2).order).bddBelow
  refine ⟨m - P, fun c hc => sum_mem fun μ hμ => sum_mem fun ν hν j hj => ?_⟩
  refine coeff_mul_eq_zero_of_lt (q := P)
    (hc μ ν (YoungDiagram.mem_ofCard.1 hμ) (YoungDiagram.mem_ofCard.1 hν))
    (fun b hb => HahnSeries.coeff_eq_zero_of_lt_order (hb.trans_le (hP ?_))) (by omega)
  exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨(μ, ν), Finset.mem_product.2 ⟨hμ, hν⟩, rfl⟩)

end BareCurves

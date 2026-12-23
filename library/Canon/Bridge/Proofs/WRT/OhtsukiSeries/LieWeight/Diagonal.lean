/-
The traces of the symmetrised integral are the coloured brackets.
-/
import Canon.Aarhus.Proofs.Assembly.Invariance
import Canon.Aarhus.Proofs.ReducedClosure
import Canon.Bridge.Proofs.WRT.OhtsukiSeries.LieWeight.ColouredThread
import Canon.Bridge.Proofs.WRT.OhtsukiSeries.LieWeight.Hump
import Canon.Bridge.Proofs.WRT.OhtsukiSeries.LieWeight.SymmetrizedIntegral
import Canon.Bridge.Proofs.WRT.OhtsukiSeries.LieWeight.ThreadBracket
import Canon.Lemmas.Kontsevich.Invariance.SmallFacts
import Canon.Other.Proofs.Lemmas.Knot.FramingHomotopy

/-!
# The coloured brackets as traces of the symmetrised integral

The weights of the framed integral in every colour are threaded brackets, so the traces of the spin matrices on the symmetrised integral are
the coloured brackets times the quantum integers over the dimensions.

## Main results

* `OhtsukiGauss.map_coloredBracket_eq_mk_spinTrace`
-/

noncomputable section

open Finset LaurentPolynomial Canon Canon.KnotPolynomial Canon.Skein.SpaceBracket
open Jacobi SlTwoTrace
open scoped Manifold

namespace OhtsukiGauss

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The weight of `ν` in an odd dimension is the quantum integer. -/
theorem colouredSeries_nu {N : ℕ} (hN : Even N) :
    colouredSeries (isSpinFamily_spinMatrix fun _ : Fin 1 => N + 1) (-(1 / 2))
        LMO.modifiedIntegral.nu =
      PowerSeries.rescale (1 / 4 : ℂ) (PowerSeries.map (algebraMap ℚ ℂ)
        (hbarSeries (qNat (isUnit_T (R := ℤ) 1).unit (N + 1)))) := by
  obtain ⟨v, hv, hf⟩ := Canon.SpatialFramedLink.exists_framingNumber_eq_apply
    _root_.Kontsevich.hump.toPeriodOne 0
  have h := colouredSeries_finalFramedIntegral_eq_threadValue
    (K := _root_.Kontsevich.hump) (D := _root_.Kontsevich.hump)
    _root_.Kontsevich.Invariance.isMorse_hump
    (Knot.Link.IsotopicB.refl _) (f₀ := 0) hv hf (fun _ : Fin 1 => N) fun _ => hN
  rw [LMO.nu_eq_finalFramedIntegral_hump]
  exact h.trans (threadValue_chebyshev_unknot _root_.Kontsevich.Invariance.unknot_isotopic_hump hv
    (fun i => by rw [hf i]; rfl) sixteenthUnit rfl hN)

/-- **The coloured brackets are the traces of the symmetrised integral**: the input of the
series of the surgered manifold. -/
theorem map_coloredBracket_eq_mk_spinTrace {m : ℕ} {T : TangleB m 0}
    {L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} (hT : T.IsMorse)
    (hTL : T.ClosesTo L.toLink) {v : Fin m → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hv : ∀ i, IsFraming (L.toLink.toPeriodOne.curve i) (v i))
    (hf : ∀ i, (⟨L.toLink.toPeriodOne, v, hv⟩ : SpatialFramedLink).framingNumber i = L.framing i)
    {D : LinkDiagram} (κ : D.Component ≃ Fin m)
    (hκ : ∀ n : Fin m → ℤ, evalAt (isUnit_T (R := ℤ) 1).unit (D.coloredBracket (n ∘ κ)) =
      threadValue (isUnit_T (R := ℤ) 1).unit
        (⟨L.toLink.toPeriodOne, v, hv⟩ : SpatialFramedLink).toFramedLink
        fun i : Fin m => Polynomial.Chebyshev.S ℤ[T;T⁻¹] (n i))
    (N : Fin m → ℕ) (hN : ∀ i, Even (N i)) :
    PowerSeries.map (algebraMap ℚ ℂ)
        (hbarSeries (∏ i, qNat (isUnit_T (R := ℤ) 1).unit (N i + 1)) *
          expSubst (1 / 4) (D.coloredBracket fun x => (N (κ x) : ℤ))) =
      (∏ i, ((N i + 1 : ℕ) : ℂ)) • PowerSeries.mk fun d => (-2 : ℂ) ^ d *
        spinTrace (fun i => N i + 1) (so3Polynomial ℂ m
          (GradedCompletion.component _ d (Aarhus.symmetrizedIntegral T L.framing))) := by
  classical
  obtain ⟨D', hD', hDm⟩ := L.toLink.exists_isotopic_isMorse
  set a : ℕ → ℂ := fun d => spinTrace (fun i => N i + 1) (so3Polynomial ℂ m
    (GradedCompletion.component _ d (Aarhus.symmetrizedIntegral T L.framing))) with ha
  have hred := Aarhus.isReducedClosure_of_closesTo hT (Aarhus.closesTo_of_isotopicB hTL hD')
  have h18 := Aarhus.mk_spinTrace_symmetrizedIntegral (fun i => N i + 1)
    (fun i => Nat.succ_ne_zero _) (-(1 / 2)) (D := ⟨D', L.framing⟩) hDm hred
  have hfin := colouredSeries_finalFramedIntegral_eq_threadValue (K := L.toLink) hDm hD' hv hf
    N hN
  have hbr := threadValue_chebyshev_even (K := L.toLink.toPeriodOne) hv hv κ hκ sixteenthUnit rfl
    N hN
  simp only [sub_self, zero_mul, zero_div, PowerSeries.rescale_zero_apply,
    PowerSeries.constantCoeff_exp, map_one, prod_const_one, one_mul] at hbr
  rw [hfin.trans hbr, prod_congr rfl fun i _ => congrArg (PowerSeries.C _ * ·)
    (colouredSeries_nu (hN i))] at h18
  dsimp only at h18
  have h4 := congrArg (PowerSeries.rescale (4 : ℂ)) h18
  have hr : ∀ x : PowerSeries ℂ,
      PowerSeries.rescale (4 : ℂ) (PowerSeries.rescale (1 / 4 : ℂ) x) = x := fun x => by
    rw [PowerSeries.rescale_rescale]; norm_num
  have hC : ∀ r : ℂ, PowerSeries.rescale (4 : ℂ) (PowerSeries.C r) = PowerSeries.C r := fun r => by
    ext d
    rcases d with _ | d <;> simp [PowerSeries.coeff_rescale, PowerSeries.coeff_C]
  have hmk : PowerSeries.rescale (4 : ℂ) (PowerSeries.mk fun d => (-(1 / 2) : ℂ) ^ d * a d) =
      PowerSeries.mk fun d => (-2 : ℂ) ^ d * a d := by
    ext d
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_mk, PowerSeries.coeff_mk, ← mul_assoc,
      ← mul_pow]
    norm_num
  simp only [ha] at hmk
  simp only [map_mul, map_prod, hr, hC, hmk, Finset.prod_mul_distrib] at h4
  have hone : (∏ i, PowerSeries.C (((N i + 1 : ℕ) : ℂ))) *
      ∏ i, PowerSeries.C (((N i + 1 : ℕ) : ℂ))⁻¹ = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => by
      rw [← map_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)), map_one]
  rw [h4, PowerSeries.smul_eq_C_mul, map_mul, map_prod, map_prod, map_prod, ← mul_assoc,
    ← mul_assoc, hone, one_mul]
  rfl

end OhtsukiGauss

end

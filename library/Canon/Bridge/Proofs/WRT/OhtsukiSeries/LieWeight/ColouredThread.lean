/-
The weights of the final framed integral in every colour.
-/
import Canon.Bridge.Proofs.QuantumLie.KillingColouredBracket
import Canon.Bridge.Proofs.WRT.OhtsukiSeries.LieWeight.ColourValue
import Canon.Bridge.Proofs.WRT.OhtsukiSeries.LieWeight.ThreadBracket
import Canon.Lemmas.Kontsevich.ClosedBraid.KillingValue
import Canon.Lemmas.Lie.Sl2Chevalley
import Canon.Lemmas.QuantumInvariant.KillingLinkValueExists
import Canon.Other.Proofs.Lemmas.Knot.FramingHomotopy

/-!
# The coloured weights of the final framed integral

The weights of the framed integral in sums of representations of `sl_2` are the invariants of
the Killing form, which are sums of threaded brackets over the colourings, and the framings
separate the colourings.

## Main results

* `OhtsukiGauss.colouredSeries_finalFramedIntegral_eq_threadValue`
-/

noncomputable section

open Finset LaurentPolynomial Canon Canon.KnotPolynomial Canon.Skein.SpaceBracket
open Jacobi SlTwoTrace
open scoped Manifold

namespace OhtsukiGauss

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The unit `exp (ħ / 16)`. -/
def sixteenthUnit : (PowerSeries ℂ)ˣ where
  val := PowerSeries.rescale (1 / 16 : ℂ) (PowerSeries.exp ℂ)
  inv := PowerSeries.rescale (-(1 / 16) : ℂ) (PowerSeries.exp ℂ)
  val_inv := by rw [PowerSeries.exp_mul_exp_eq_exp_add, add_neg_cancel]; simp
  inv_val := by rw [PowerSeries.exp_mul_exp_eq_exp_add, neg_add_cancel]; simp

/-- The product of exponentials is the exponential of the sum. -/
theorem prod_rescale_exp {ι : Type*} (s : Finset ι) (a : ι → ℂ) :
    ∏ i ∈ s, PowerSeries.rescale (a i) (PowerSeries.exp ℂ) =
      PowerSeries.rescale (∑ i ∈ s, a i) (PowerSeries.exp ℂ) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih => rw [prod_cons, sum_cons, ih, PowerSeries.exp_mul_exp_eq_exp_add]

/-- **The weight of the final framed integral in every colour** is the threaded bracket. -/
theorem colouredSeries_finalFramedIntegral_eq_threadValue {m : ℕ}
    {K D : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} (hD : D.IsMorse) (hKD : K.IsotopicB D)
    {f₀ : Fin m → ℤ} {v₀ : Fin m → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hv₀ : ∀ i, IsFraming (K.toPeriodOne.curve i) (v₀ i))
    (hf₀ : ∀ i, (⟨K.toPeriodOne, v₀, hv₀⟩ : SpatialFramedLink).framingNumber i = f₀ i)
    (N : Fin m → ℕ) (hN : ∀ i, Even (N i)) :
    colouredSeries (isSpinFamily_spinMatrix fun i => N i + 1) (-(1 / 2))
        (Kontsevich.finalFramedIntegral D f₀) =
      threadValue sixteenthUnit (⟨K.toPeriodOne, v₀, hv₀⟩ : SpatialFramedLink).toFramedLink
        fun i : Fin m => Polynomial.Chebyshev.S (PowerSeries ℂ) (N i : ℤ) := by
  classical
  set F₀ : SpatialFramedLink := ⟨K.toPeriodOne, v₀, hv₀⟩
  obtain ⟨E, hE⟩ := F₀.exists_representsFramed
  obtain ⟨e, -, he⟩ := hE.exists_evalAt_coloredBracket_eq (isUnit_T (R := ℤ) 1).unit
  set J := ∑ i, N i + 1
  let κ₀ : Fin m → Fin J := fun i => ⟨N i / 2, by
    have := single_le_sum (f := N) (fun _ _ => Nat.zero_le _) (mem_univ i)
    omega⟩
  have hκ₀ : ∀ i, 2 * (κ₀ i : ℕ) = N i := fun i => by
    obtain ⟨k, hk⟩ := hN i
    simp only [κ₀]
    omega
  have hB := Kontsevich.colouredSeries_finalFramedIntegral_eq_of_framedLinkIntegral (J := J) hD hKD
    (n := fun j => 2 * (j : ℕ) + 1) (fun j => Nat.succ_ne_zero _)
    (fun a b h => Fin.ext (by simp only at h; omega)) f₀
    (fun κ => threadValue sixteenthUnit F₀.toFramedLink
      fun i : Fin m => Polynomial.Chebyshev.S (PowerSeries ℂ) ((2 * (κ i : ℕ) : ℕ) : ℤ))
    (fun f => ?_) κ₀
  · have hn : (fun i => N i + 1) = fun i => 2 * (κ₀ i : ℕ) + 1 := funext fun i => by rw [hκ₀]
    have key : ∀ d : Fin m → ℕ, d = (fun i => 2 * (κ₀ i : ℕ) + 1) →
        colouredSeries (isSpinFamily_spinMatrix d) (-(1 / 2))
          (Kontsevich.finalFramedIntegral D f₀) =
        threadValue sixteenthUnit F₀.toFramedLink
          fun i : Fin m => Polynomial.Chebyshev.S (PowerSeries ℂ) ((2 * (κ₀ i : ℕ) : ℕ) : ℤ) := by
      rintro _ rfl
      exact hB
    refine (key _ hn).trans ?_
    simp only [hκ₀]
    rfl
  obtain ⟨v, hv, hf⟩ := Canon.SpatialFramedLink.exists_framingNumber_eq_apply K.toPeriodOne f
  set L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m := ⟨K, f⟩
  obtain ⟨x, hx⟩ := QuantumInvariant.IsKillingWordValue.exists_of_isSimple
    (spinRep fun j : Fin J => 2 * (j : ℕ) + 1) L.toSphere
  have hR4 := Kontsevich.lieWeightSeries_framedLinkIntegral_eq_of_isKillingWordValue killingBasis
    killingForm_killingBasis (spinRep fun j : Fin J => 2 * (j : ℕ) + 1) L hx
  rw [lieWeightSeries_spinRep] at hR4
  refine hR4.trans ((QuantumInvariant.eq_sum_threadValue_of_isKillingWordValue_spinRep L v hv hf
    sixteenthUnit rfl x hx).trans (sum_congr rfl fun κ _ => ?_))
  have h1 := threadValue_chebyshev_even (K := K.toPeriodOne) hv hv₀ e he sixteenthUnit rfl
    (fun i => 2 * (κ i : ℕ)) fun i => even_two_mul _
  have h0 := threadValue_chebyshev_even (K := K.toPeriodOne) hv₀ hv₀ e he sixteenthUnit rfl
    (fun i => 2 * (κ i : ℕ)) fun i => even_two_mul _
  simp only [sub_self, zero_mul, zero_div, PowerSeries.rescale_zero_apply,
    PowerSeries.constantCoeff_exp, map_one, prod_const_one, one_mul] at h0
  refine h1.trans (Eq.trans ?_ (congrArg _ h0.symm))
  rw [prod_rescale_exp]
  congr 3
  refine sum_congr rfl fun i _ => ?_
  rw [hf i, hf₀ i]
  push_cast
  ring

end OhtsukiGauss

end

/-
Signs of the degrees of fields on a seam in the Gaussian integral.
-/
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeamPairing.Linear
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamFactor.Expansion

/-!
# Twisted functions of fields on a seam

A variable that passes the fields on a seam multiplies a function of these fields by the sign of
their degrees.  In the Gaussian integral, such a sign of the fields `𝔹` moves the variable to the
place between both functions, and one of the fields `𝔸` is a common sign.

## Main results

* `BVBFV.IsFieldIntegral.twist_left`: signs of the fields `𝔹`.
* `BVBFV.IsFieldIntegral.twist_right`: signs of the fields `𝔸`.
-/

open Module Set
open scoped Manifold ContDiff
open FieldTheoryResults.BVBFV QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {M₁ M₂ M : PolarisedManifold n} {G : BoundaryGluing M₂ M₁ M}

section Term

variable {k : ℕ} {v₂ : ∀ q : Fin k → Fin (n + 1), FieldFunction M₂ false q}
  {v₁ : ∀ q : Fin k → Fin (n + 1), FieldFunction M₁ true q} {d : ℤ} {t : ℂ}

/-- A further variable between both functions changes the sign of Wick's rule. -/
theorem wickSign_add (q : Fin k → Fin (n + 1)) (d m : ℤ) :
    (((wickSign n q (d + m) : ℤˣ) : ℤ) : ℂ) =
      signParity (m * ∑ r, (1 + n + (q r : ℕ) : ℤ)) * (((wickSign n q d : ℤˣ) : ℤ) : ℂ) := by
  show signParity _ = _ * signParity _
  rw [← signParity_add]
  refine congrArg signParity ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun r _ => by ring

/-- Multiples of kernels. -/
theorem exists_isFieldKernel_mul {P : PolarisedManifold n} {j : G.S → P.N} {inA : Bool}
    {p : Fin k → Fin (n + 1)} (z : ℂ) {v : FieldFunction P inA p} {κ : SeamForm G k}
    (h : IsFieldKernel G j inA v κ) :
    ∃ κs, IsFieldKernel G j inA (fun β => z * v β) κs ∧ ∀ μ x y w,
      kernelProduct G κs.parts μ x y w = z * kernelProduct G κ.parts μ x y w ∧
        kernelProduct G μ κs.parts x y w = z * kernelProduct G μ κ.parts x y w := by
  simpa using exists_isFieldKernel_sum {()} (fun _ => z) (fun _ => v) (fun _ => κ) fun _ _ => h

/-- The term with signs of the fields `𝔹`. -/
theorem IsSeamTerm.twist_left (m : ℤ) (h : IsSeamTerm G v₂ v₁ d t) :
    IsSeamTerm G (fun q β => signParity (m * ∑ r, (1 + n + (q r : ℕ) : ℤ)) * v₂ q β) v₁ (d + m)
      t := by
  obtain ⟨κ₂, κ₁, h₂, h₁, hi, rfl⟩ := h
  choose κ hκ hprod using fun q => exists_isFieldKernel_mul
    (signParity (m * ∑ r, (1 + n + (q r : ℕ) : ℤ))) (h₂ q)
  have hF : contractionIntegrand G κ κ₁ (d + m) = contractionIntegrand G κ₂ κ₁ d := by
    funext x y w
    simp only [contractionIntegrand_eq, (hprod _ _ _ _ _).1]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [wickSign_add]
    linear_combination (((wickSign n q d : ℤˣ) : ℤ) : ℂ) *
      kernelProduct G (κ₂ q).parts (κ₁ fun r => (q r).rev).parts x y w *
        signParity_mul_self (m * ∑ r, (1 + n + (q r : ℕ) : ℤ))
  exact ⟨κ, κ₁, hκ, h₁, hF ▸ hi, hF ▸ rfl⟩

/-- The fields `𝔸` have degrees of the parity of those of the fields `𝔹` at the same places. -/
theorem signParity_rev (m : ℤ) {D : ℤ} {q : Fin k → Fin (n + 1)}
    (hq : ((∑ r, (1 + n + (q r : ℕ)) : ℤ) : ZMod 2) = D) :
    signParity (m * ∑ r, (1 + ((q r).rev : ℕ) : ℤ)) = signParity (m * D) := by
  refine signParity_congr ?_
  rw [Int.cast_mul, Int.cast_mul, ← hq, Int.cast_sum, Int.cast_sum]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun r _ => ?_)
  have h : ((q r).rev : ℤ) = n - (q r : ℕ) := by
    have := Fin.rev_add_cast (q r)
    omega
  rw [h]
  push_cast
  rw [CharTwo.sub_eq_add, add_assoc]

/-- The term with signs of the fields `𝔸`, if the fields `𝔹` have degrees of the parity of `D`. -/
theorem IsSeamTerm.twist_right (m D : ℤ) (h : IsSeamTerm G v₂ v₁ d t)
    (hD : ∀ q, ((∑ r, (1 + n + (q r : ℕ)) : ℤ) : ZMod 2) ≠ D → AgreeOnSeam G.seam₁ (v₂ q) 0) :
    IsSeamTerm G v₂ (fun q β => signParity (m * ∑ r, (1 + (q r : ℕ) : ℤ)) * v₁ q β) d
      (signParity (m * D) * t) := by
  classical
  obtain ⟨μ₂, κ₁, hμ₂, h₁, -⟩ := id h
  choose κ₂ h₂ h0 using fun q => exists_isFieldKernel_mul
    (if ((∑ r, (1 + n + (q r : ℕ)) : ℤ) : ZMod 2) = D then 1 else 0) (hμ₂ q)
  replace h₂ : ∀ q, IsFieldKernel G G.seam₁ false (v₂ q) (κ₂ q) := fun q =>
    (h₂ q).congr fun β hβ => by
      split_ifs with hq
      · exact one_mul _
      · exact (zero_mul _).trans (hD q hq β hβ).symm
  obtain ⟨hi, rfl⟩ := h.eq_integral h₂ h₁ (fun _ _ _ => rfl) (fun _ _ _ => rfl) (d' := d) (by simp)
  choose κ hκ hprod using fun q => exists_isFieldKernel_mul
    (signParity (m * ∑ r, (1 + (q r : ℕ) : ℤ))) (h₁ q)
  have hF : contractionIntegrand G κ₂ κ d = fun x y w =>
      signParity (m * D) * contractionIntegrand G κ₂ κ₁ d x y w := by
    funext x y w
    simp only [contractionIntegrand_eq, (hprod _ _ _ _ _).2]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [(h0 q _ _ _ _).1]
    split_ifs with hq
    · rw [signParity_rev m hq]
      ring
    · simp
  refine ⟨κ₂, κ, h₂, hκ, hF ▸ hi.mul_left _, ?_⟩
  rw [hF]
  exact (configurationIntegral_mul_left ..).symm

end Term

section Integral

variable {ι : Type} [Fintype ι] {v₂ : FieldSeries M₂ ι false} {v₁ : FieldSeries M₁ ι true} {d : ℤ}
  {w : StateRing}

/-- **Signs of the fields `𝔹`** move a variable between both functions. -/
theorem IsFieldIntegral.twist_left (m : ℤ) (h : IsFieldIntegral G v₂ v₁ d w) :
    IsFieldIntegral G (fun k i q β =>
      koszulSign StateRing m (∑ r, (1 + n + (q r : ℕ) : ℤ)) * v₂ k i q β) v₁ (d + m) w := by
  obtain ⟨t, ht, hw⟩ := h
  have hv : ∀ k (i : Fin k → ι) K e q (β : ∀ r, sideForms n M₂.N _ (q r)),
      fieldCoeff (fun k i q β => koszulSign StateRing m (∑ r, (1 + n + (q r : ℕ) : ℤ)) *
        v₂ k i q β) i K e q β =
          signParity (m * ∑ r, (1 + n + (q r : ℕ) : ℤ)) * fieldCoeff v₂ i K e q β :=
    fun k i K e q β => coeff_koszulSign_mul_stateRing _ _ _ _ _
  refine ⟨t, fun k i K₂ e₂ K₁ e₁ => ((ht k i K₂ e₂ K₁ e₁).twist_left m).congr
    (fun q β _ => (hv k i K₂ e₂ q β).symm) fun _ _ _ => rfl, fun K => ?_⟩
  obtain ⟨B, hB, he⟩ := hw K
  exact ⟨B, fun k i q K' hK e h β hβ => (hv k i K' e q β).trans
    (mul_eq_zero_of_right _ (hB k i q K' hK e h β hβ)), he⟩

/-- **Signs of the fields `𝔸`** give the integral a sign, if the fields `𝔹` have degrees of the
parity of `D`. -/
theorem IsFieldIntegral.twist_right (m D : ℤ) (h : IsFieldIntegral G v₂ v₁ d w)
    (hD : ∀ k i q β, (∀ r, ∀ z ∉ range G.seam₁, (β r).1 z = 0) →
      ((∑ r, (1 + n + (q r : ℕ)) : ℤ) : ZMod 2) ≠ D → v₂ k i q β = 0) :
    IsFieldIntegral G v₂ (fun k i q β =>
      koszulSign StateRing m (∑ r, (1 + (q r : ℕ) : ℤ)) * v₁ k i q β) d
        (koszulSign StateRing m D * w) := by
  obtain ⟨t, ht, hw⟩ := h
  refine ⟨fun k i K₂ e₂ K₁ e₁ => signParity (m * D) * t k i K₂ e₂ K₁ e₁, fun k i K₂ e₂ K₁ e₁ =>
    ((ht k i K₂ e₂ K₁ e₁).twist_right m D fun q hq β hβ => ?_).congr (fun _ _ _ => rfl)
      fun q β _ => (coeff_koszulSign_mul_stateRing _ _ _ _ _).symm, fun K => ?_⟩
  · rw [fieldCoeff, hD k i q β hβ hq]
    simp
  · obtain ⟨B, hB, he⟩ := hw K
    refine ⟨B, hB, fun e => ?_⟩
    rw [coeff_koszulSign_mul_stateRing, he]
    simpa using (termSum_sum {()} (fun _ => signParity (m * D)) (fun _ => t) K e B).symm

end Integral

end BVBFV

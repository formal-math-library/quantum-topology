/-
Kuperberg's scalar of a code in the two parts of the library.
-/
import Canon.Kuperberg.Invariant
import Canon.Lemmas.Hopf.InvolutoryIntegral
import Canon.Lemmas.Kuperberg.Contraction
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.CurveContraction
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.Moves.Integral

/-!
# The scalar of a code with integrals and with regular traces

The regular trace is a left integral on an involutory Hopf algebra, the regular trace of the dual
is evaluation at a left integral in it, and the first takes the value `dim H` at the second.
Integrals are unique up to a scalar.  So a normalised pair of integrals gives every code with `g`
circles of each kind the contraction by regular traces divided by `(dim H) ^ g`.

## Main results

* `Kuperberg.codeValue_smul_smul`: the scalars come out once for each circle;
* `Kuperberg.codeValue_eq_circleContraction`: with the two regular traces;
* `Kuperberg.codeValue_eq_of_normalised`: with any normalised pair of left integrals.
-/

open Module WithConv

noncomputable section

namespace Kuperberg

open IsValue (codeValue)

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] {ι : Type*} [Fintype ι] {g g' n : ℕ}

/-- The code value with the circles as indexed families. -/
theorem codeValue_ofFn (b : Basis ι k H) (Λ : H) (μ : H →ₗ[k] k)
    (lower : Fin g → List (Fin n)) (upper : Fin g' → List (Fin n)) (ε : Fin n → ℤˣ) :
    codeValue b Λ μ (List.ofFn lower) (List.ofFn upper) ε = ∑ a : Fin n → ι,
      (∏ j, ((lower j).map fun x => toConv (b.coord (a x))).prod Λ) *
        ∏ i, μ (((upper i).map fun x =>
          (if ε x = 1 then LinearMap.id else HopfAlgebra.antipode k) (b (a x))).prod) := by
  simp only [codeValue, contraction, circleWeight, List.map_ofFn, List.prod_ofFn,
    Function.comp_apply]

/-- Scalars on the lower and on the upper circles come out once for each circle. -/
theorem codeValue_smul_smul (b : Basis ι k H) (s t : k) (Λ : H) (μ : H →ₗ[k] k)
    (lower : Fin g → List (Fin n)) (upper : Fin g' → List (Fin n)) (ε : Fin n → ℤˣ) :
    codeValue b (s • Λ) (t • μ) (List.ofFn lower) (List.ofFn upper) ε =
      s ^ g * t ^ g' * codeValue b Λ μ (List.ofFn lower) (List.ofFn upper) ε := by
  simp only [codeValue_ofFn, Finset.mul_sum, map_smul, LinearMap.smul_apply, smul_eq_mul,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact Finset.sum_congr rfl fun a _ => by ring

variable [Module.Finite k H] [Canon.IsInvolutoryHopf k H] [NeZero (finrank k H : k)]

omit [NeZero (finrank k H : k)] in
/-- The regular trace is a left integral on an involutory Hopf algebra. -/
theorem isLeftIntegralOn_regularTrace : Hopf.IsLeftIntegralOn k (Canon.regularTrace k H) := by
  have hS : Function.Involutive (HopfAlgebra.antipode k (A := H)) :=
    Canon.IsInvolutoryHopf.antipode_antipode
  have h : Canon.regularTrace k H = Hopf.traceFunctional k H := LinearMap.ext fun x => by
    rw [Hopf.traceFunctional_apply, Canon.regularTrace_apply]
    exact congrArg _ (LinearMap.ext fun y => congrArg (x * ·) (hS y).symm)
  rw [h]
  exact Hopf.rid_lTensor_traceFunctional_comul hS.bijective

omit [Canon.IsInvolutoryHopf k H] [NeZero (finrank k H : k)] in
/-- With the two regular traces, Kuperberg's scalar is the contraction of the circle tensors. -/
theorem codeValue_eq_circleContraction (b : Basis ι k H)
    (lower : Fin g → List (Fin n)) (upper : Fin g' → List (Fin n)) (ε : Fin n → ℤˣ) :
    codeValue b (Canon.InvolutoryHopf.characterIntegral k H) (Canon.regularTrace k H)
        (List.ofFn lower) (List.ofFn upper) ε =
      Canon.Kuperberg.circleContraction k H b upper lower fun x => decide (ε x = 1) := by
  rw [codeValue_ofFn, Canon.Kuperberg.circleContraction]
  refine Finset.sum_congr rfl fun a _ => (mul_comm _ _).trans (congrArg₂ _ ?_ ?_)
  · refine Finset.prod_congr rfl fun i _ => ?_
    congr 2
    refine List.map_congr_left fun x _ => ?_
    by_cases h : ε x = 1 <;> simp [Canon.signedElement, h]
  · refine Finset.prod_congr rfl fun j _ => ?_
    rw [Canon.InvolutoryHopf.regularTrace_dualHopf]
    rfl

/-- With a normalised pair of left integrals, Kuperberg's scalar of a code with `g` circles of
each kind is the contraction of the circle tensors divided by `(dim H) ^ g`. -/
theorem codeValue_eq_of_normalised (b : Basis ι k H) {Λ : H} {μ : H →ₗ[k] k}
    (hΛ : Hopf.IsLeftIntegral k Λ) (hμ : Hopf.IsLeftIntegralOn k μ) (h1 : μ Λ = 1)
    (lower upper : Fin g → List (Fin n)) (ε : Fin n → ℤˣ) :
    codeValue b Λ μ (List.ofFn lower) (List.ofFn upper) ε = ((finrank k H : k) ^ g)⁻¹ *
      Canon.Kuperberg.circleContraction k H b upper lower fun x => decide (ε x = 1) := by
  have hd : (finrank k H : k) ≠ 0 := NeZero.ne _
  have htr := Canon.Kuperberg.regularTrace_characterIntegral (k := k) (H := H)
  have ht0 : Canon.InvolutoryHopf.characterIntegral k H ≠ 0 := fun e => by
    rw [e, map_zero] at htr
    exact hd htr.symm
  have hm0 : Canon.regularTrace k H ≠ 0 := fun e => by
    rw [e, LinearMap.zero_apply] at htr
    exact hd htr.symm
  obtain ⟨s, rfl⟩ := Hopf.IsLeftIntegral.exists_eq_smul
    (fun x => Canon.InvolutoryHopf.mul_characterIntegral x) ht0 hΛ
  obtain ⟨t, rfl⟩ := isLeftIntegralOn_regularTrace.exists_eq_smul hm0 hμ
  rw [LinearMap.smul_apply, map_smul, htr, smul_eq_mul, smul_eq_mul] at h1
  rw [codeValue_smul_smul, codeValue_eq_circleContraction, ← mul_pow, ← inv_pow]
  congr 2
  exact (inv_eq_of_mul_eq_one_left (by linear_combination h1)).symm

end Kuperberg

end

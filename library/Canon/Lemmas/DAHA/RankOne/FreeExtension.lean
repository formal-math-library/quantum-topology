/-
Free modules over the crossed product, extension of coefficients and preservation.
-/
import Canon.DAHA.RankOne.InducedModule
import Canon.DAHA.RankOne.Operators
import Canon.Lemmas.DAHA.RankOne.Denominator
import Canon.Lemmas.DAHA.RankOne.PolynomialsInX
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree

/-!
# Free modules and their extensions of coefficients

A module free over the Laurent polynomials in `X` embeds in its localisation, its extensions of
coefficients are free again, and if `1 - s Y` maps it into the multiples of `1 - q² X²` the deformed
algebra with `t₂ = 1` preserves it and its extensions.

## Main results

* `DAHA.RankOne.isFreeOverX_of_isCoefficientExtension`, `DAHA.RankOne.localizationMap_injective`
* `DAHA.RankOne.exists_smul_localizationMap_eq`: the deformed algebra preserves the module.
-/

open Skein LaurentPolynomial
open scoped TensorProduct

noncomputable section

namespace DAHA.RankOne

variable {R : Type*} [CommRing R] {q : Rˣ} {N : Type*} [AddCommGroup N] [Module R N]
  [Module (CrossedProduct R q) N]

/-- Monomials in `X` multiply. -/
theorem evalX_T_mul_T (m n : ℤ) :
    evalX q (T m : R[T;T⁻¹]) * evalX q (T n) = evalX q (T (m + n)) := by
  rw [← map_mul, T_add]

/-- The variable evaluates to `X`. -/
theorem evalX_T_one : evalX q (T 1 : R[T;T⁻¹]) = X q := evalX_T q 1

/-- The inverse of the variable evaluates to `X⁻¹`. -/
theorem evalX_T_neg_one : evalX q (T (-1) : R[T;T⁻¹]) = Xinv q := evalX_T q (-1)

section Extension

variable {S : Type*} [CommRing S] [Algebra R S] {q' : Sˣ} {N' : Type*} [AddCommGroup N']
  [Module S N'] [Module R N'] [IsScalarTower R S N'] [Module (CrossedProduct S q') N']
  [IsScalarTower R (CrossedProduct R q) N] [IsScalarTower S (CrossedProduct S q') N']
  {ψ : N →ₗ[R] N'} (hψ : IsCoefficientExtension (q := q) q' ψ)
include hψ

/-- An extension of coefficients commutes with the monomials in `X`. -/
theorem map_evalX_T_smul (n : ℤ) (x : N) :
    ψ (evalX q (T n) • x) = evalX q' (T n) • ψ x := by
  have hone : ∀ x, ψ (evalX q (T 1) • x) = evalX q' (T 1) • ψ x := fun x => by
    rw [evalX_T_one, evalX_T_one, hψ.2.1]
  have hneg : ∀ x, ψ (evalX q (T (-1)) • x) = evalX q' (T (-1)) • ψ x := fun x => by
    have h := hone (evalX q (T (-1)) • x)
    rw [smul_smul, evalX_T_mul_T, add_neg_cancel, T_zero, map_one, one_smul] at h
    conv_rhs => rw [h]
    rw [smul_smul, evalX_T_mul_T, neg_add_cancel, T_zero, map_one, one_smul]
  induction n using Int.induction_on generalizing x with
  | zero => simp
  | succ i hi =>
    rw [← evalX_T_mul_T, mul_smul, hi, hone, ← mul_smul, evalX_T_mul_T]
  | pred i hi =>
    rw [sub_eq_add_neg, ← evalX_T_mul_T, mul_smul, hi, hneg, ← mul_smul, evalX_T_mul_T]

/-- An extension of coefficients commutes with every monomial of the quantum torus. -/
theorem map_ofTorus_e_smul (v : ℤ × ℤ) (x : N) :
    ψ (ofTorus q (QuantumTorus.e q detForm v) • x) =
      ofTorus q' (QuantumTorus.e q' detForm v) • ψ x := by
  obtain ⟨m, l⟩ := v
  have hzero : ∀ a b : ℤ, detForm ((0 : ℤ), a) ((0 : ℤ), b) = 0 := fun a b =>
    show (0 : ℤ) * b - a * 0 = 0 by ring
  have hY : ∀ (l : ℤ) (x : N), ψ (ofTorus q (QuantumTorus.e q detForm (0, l)) • x) =
      ofTorus q' (QuantumTorus.e q' detForm (0, l)) • ψ x := by
    have h0 : ((0 : ℤ), (0 : ℤ)) = 0 := rfl
    intro l
    induction l using Int.induction_on with
    | zero => intro x; simp [h0, QuantumTorus.e_zero]
    | succ i hi =>
      intro x
      have h := hi (Y q • x)
      rw [hψ.2.2.1, Y, Y, smul_smul, smul_smul, ← map_mul, ← map_mul, QuantumTorus.e_mul_e,
        QuantumTorus.e_mul_e, hzero] at h
      simpa using h
    | pred i hi =>
      intro x
      have h := hi (ofTorus q (QuantumTorus.e q detForm (0, -1)) • x)
      have hback : ψ (ofTorus q (QuantumTorus.e q detForm (0, -1)) • x) =
          ofTorus q' (QuantumTorus.e q' detForm (0, -1)) • ψ x := by
        have h1 := hψ.2.2.1 (ofTorus q (QuantumTorus.e q detForm (0, -1)) • x)
        rw [Y, Y, smul_smul, ← map_mul, QuantumTorus.e_mul_e, hzero] at h1
        simp [h0, QuantumTorus.e_zero] at h1
        conv_rhs => rw [h1]
        rw [smul_smul, ← map_mul, QuantumTorus.e_mul_e, hzero]
        simp [h0, QuantumTorus.e_zero]
      rw [hback, smul_smul, smul_smul, ← map_mul, ← map_mul, QuantumTorus.e_mul_e,
        QuantumTorus.e_mul_e, hzero] at h
      simpa [sub_eq_add_neg] using h
  have hq : ((q' ^ (m * l) : Sˣ) : S) = algebraMap R S ((q ^ (m * l) : Rˣ) : R) := by
    rw [show q' = Units.map (algebraMap R S).toMonoidHom q from Units.ext hψ.2.2.2.2.symm,
      ← map_zpow]
    rfl
  have h := map_evalX_T_smul hψ m (ofTorus q (QuantumTorus.e q detForm (0, l)) • x)
  rw [hY, evalX_T, evalX_T, smul_smul, smul_smul, ← map_mul, ← map_mul, QuantumTorus.e_mul_e,
    QuantumTorus.e_mul_e, show detForm ((m, 0) : ℤ × ℤ) (0, l) = m * l from
      show m * l - 0 * 0 = m * l by ring, map_smul (ofTorus q), map_smul (ofTorus q'), smul_assoc,
    smul_assoc, LinearMap.map_smul, ← algebraMap_smul S ((q ^ (m * l) : Rˣ) : R), ← hq] at h
  simpa using (IsUnit.smul_left_cancel (Units.isUnit (q' ^ (m * l)))).1 h

/-- Extensions of coefficients keep freeness over the Laurent polynomials in `X`. -/
theorem isFreeOverX_of_isCoefficientExtension (hN : IsFreeOverX q N) : IsFreeOverX q' N' := by
  let _ : Module R[T;T⁻¹] N := Module.compHom N (evalX q).toRingHom
  let _ : Module S[T;T⁻¹] N' := Module.compHom N' (evalX q').toRingHom
  have : Module.Free R[T;T⁻¹] N := hN
  have : IsScalarTower R R[T;T⁻¹] N := ⟨fun r f x => by
    show evalX q (r • f) • x = r • evalX q f • x
    rw [map_smul, smul_assoc]⟩
  have : IsScalarTower S S[T;T⁻¹] N' := ⟨fun r f x => by
    show evalX q' (r • f) • x = r • evalX q' f • x
    rw [map_smul, smul_assoc]⟩
  let b := Module.Free.chooseBasis R[T;T⁻¹] N
  let c : Module.Basis (ℤ × Module.Free.ChooseBasisIndex R[T;T⁻¹] N) R N :=
    (AddMonoidAlgebra.basis ℤ R).smulTower b
  let d := hψ.1.basis c
  let d₀ : Module.Basis (ℤ × Module.Free.ChooseBasisIndex R[T;T⁻¹] N) S
      (Module.Free.ChooseBasisIndex R[T;T⁻¹] N →₀ S[T;T⁻¹]) :=
    (AddMonoidAlgebra.basis ℤ S).smulTower Finsupp.basisSingleOne
  let F := Finsupp.linearCombination S[T;T⁻¹] fun i => ψ (b i)
  have hF : F.restrictScalars S = (d₀.equiv d (Equiv.refl _)).toLinearMap := by
    refine d₀.ext fun p => ?_
    rw [LinearEquiv.coe_coe, Module.Basis.equiv_apply, Equiv.refl_apply]
    show F _ = _
    rw [IsBaseChange.basis_apply, Module.Basis.smulTower_apply, Module.Basis.smulTower_apply,
      Finsupp.coe_basisSingleOne, AddMonoidAlgebra.basis_apply, AddMonoidAlgebra.basis_apply]
    show F (Finsupp.single p.2 1 |> ((T p.1 : S[T;T⁻¹]) • ·)) = ψ (evalX q (T p.1) • b p.2)
    rw [map_evalX_T_smul hψ]
    show F (T p.1 • Finsupp.single p.2 (1 : S[T;T⁻¹])) = _
    rw [map_smul, Finsupp.linearCombination_single, one_smul]
    rfl
  have hbij : Function.Bijective F := by
    rw [show (F : _ → N') = F.restrictScalars S from rfl, hF]
    exact (d₀.equiv d (Equiv.refl _)).bijective
  exact Module.Free.of_equiv (LinearEquiv.ofBijective F hbij)

end Extension

variable [IsDomain R]

omit [Module R N] in
/-- A module free over the Laurent polynomials in `X` has no torsion over them. -/
theorem eq_zero_of_evalX_smul_eq_zero (hN : IsFreeOverX q N) {f : R[T;T⁻¹]} (hf : f ≠ 0) {x : N}
    (h : evalX q f • x = 0) : x = 0 := by
  let _ : Module R[T;T⁻¹] N := Module.compHom N (evalX q).toRingHom
  have : Module.Free R[T;T⁻¹] N := hN
  exact (smul_eq_zero.1 (show f • x = 0 from h)).resolve_left hf

variable [IsScalarTower R (CrossedProduct R q) N]

/-- A module free over the Laurent polynomials in `X` embeds in its localisation. -/
theorem localizationMap_injective (hN : IsFreeOverX q N) :
    Function.Injective (localizationMap q N) := fun x y h => by
  obtain ⟨u, v, h1, h2⟩ := OreLocalization.oreDiv_eq_iff.1 h
  obtain ⟨f, hf, hu⟩ := (mem_polynomialsInX_iff q).1 u.2
  have huv : (u : CrossedProduct R q) = v := by simpa using! h2
  rw [Submonoid.smul_def, huv] at h1
  refine (sub_eq_zero.1 (eq_zero_of_evalX_smul_eq_zero hN hf ?_)).symm
  rw [hu, huv, smul_sub, h1, sub_self]

/-- The crossed product acts on the localised module as on the module. -/
theorem toDifferenceAlgebra_smul_localizationMap (a : CrossedProduct R q) (x : N) :
    toDifferenceAlgebra q a • localizationMap q N x = localizationMap q N (a • x) :=
  (OreLocalization.oreDiv_one_smul a _).trans (OreLocalization.smul_oreDiv_one a x)

/-- The operator `T₀` at `t₂ = 1` on a vector divided by `1 - q² X²`. -/
theorem affineHeckeOperator_smul_localizationMap (t : Rˣ) {x d : N}
    (hd : x - (s q * Y q) • x = evalX q (1 - C ((q : R) ^ 2) * T 2) • d) :
    affineHeckeOperator q t 1 • localizationMap q N x =
      localizationMap q N ((t : R) • (s q * Y q) • x -
        evalX q ((((q : R) * (t - ↑t⁻¹)) • T 1) * ((q : R) • T 1)) • d) := by
  set den : R[T;T⁻¹] := ((q⁻¹ : Rˣ) : R) • T (-1) - (q : R) • T 1 with hden
  have hfac : (1 - C ((q : R) ^ 2) * T 2 : R[T;T⁻¹]) = den * ((q : R) • T 1) := by
    rw [hden, sub_mul, smul_mul_smul_comm, smul_mul_smul_comm, Units.inv_mul, ← T_add, ← T_add,
      neg_add_cancel, T_zero, one_smul, ← pow_two, smul_eq_C_mul]
    norm_num
  rw [affineHeckeOperator, show ((1 : Rˣ) : R) - ↑(1 : Rˣ)⁻¹ = 0 by simp, zero_smul, add_zero,
      sub_smul, mul_smul (_ * _) _ (localizationMap q N x), sub_smul, one_smul,
    smul_assoc, toDifferenceAlgebra_smul_localizationMap, ← map_sub (localizationMap q N) x, hd,
    mul_smul (toDifferenceAlgebra q _), hfac, map_mul, mul_smul (evalX q den),
    ← toDifferenceAlgebra_smul_localizationMap (evalX q den)]
  erw [smul_smul (overPolynomial q _ _),
    (toDifferenceAlgebra_evalX_mul_overPolynomial q den (operatorDenominator_ne_zero q)).1]
  rw [one_smul, toDifferenceAlgebra_smul_localizationMap, ← map_smul (localizationMap q N),
    ← map_sub, ← mul_smul (evalX q _), ← map_mul]

/-- If `1 - s Y` maps the module into the multiples of `1 - q² X²`, the deformed algebra at
`t₂ = 1` preserves it inside its localisation. -/
theorem exists_smul_localizationMap_eq (t : Rˣ)
    (hdiv : ∀ x : N, ∃ d : N, x - (s q * Y q) • x = evalX q (1 - C ((q : R) ^ 2) * T 2) • d)
    {a : DifferenceAlgebra R q} (ha : a ∈ deformedAlgebra q t 1) :
    ∀ x : N, ∃ y, a • localizationMap q N x = localizationMap q N y := by
  rw [deformedAlgebra_eq_adjoin] at ha
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
    intro x
    rcases ha with rfl | rfl | rfl | rfl
    · exact ⟨_, toDifferenceAlgebra_smul_localizationMap _ x⟩
    · exact ⟨_, toDifferenceAlgebra_smul_localizationMap _ x⟩
    · exact ⟨_, toDifferenceAlgebra_smul_localizationMap _ x⟩
    · obtain ⟨d, hd⟩ := hdiv x
      exact ⟨_, affineHeckeOperator_smul_localizationMap t hd⟩
  | algebraMap r =>
    exact fun x => ⟨r • x, by rw [algebraMap_smul, map_smul]⟩
  | add a b _ _ ha hb =>
    intro x
    obtain ⟨y, hy⟩ := ha x
    obtain ⟨z, hz⟩ := hb x
    exact ⟨y + z, by rw [add_smul, hy, hz, map_add]⟩
  | mul a b _ _ ha hb =>
    intro x
    obtain ⟨z, hz⟩ := hb x
    obtain ⟨y, hy⟩ := ha z
    exact ⟨y, by rw [mul_smul, hz, hy]⟩

omit [IsDomain R] in
/-- Extensions of coefficients keep the divisibility of `1 - s Y`. -/
theorem exists_sub_smul_eq_of_isCoefficientExtension {S : Type*} [CommRing S] [Algebra R S]
    {q' : Sˣ} {N' : Type*} [AddCommGroup N'] [Module S N'] [Module R N'] [IsScalarTower R S N']
    [Module (CrossedProduct S q') N'] [IsScalarTower S (CrossedProduct S q') N']
    {ψ : N →ₗ[R] N'} (hψ : IsCoefficientExtension (q := q) q' ψ)
    (hq : (q' : S) = algebraMap R S (q : R))
    (hdiv : ∀ x : N, ∃ d : N, x - (s q * Y q) • x = evalX q (1 - C ((q : R) ^ 2) * T 2) • d)
    (y : N') :
    ∃ d : N', y - (s q' * Y q') • y = evalX q' (1 - C ((q' : S) ^ 2) * T 2) • d := by
  induction y using hψ.1.inductionOn with
  | zero => exact ⟨0, by simp⟩
  | tmul x =>
    obtain ⟨d, hd⟩ := hdiv x
    refine ⟨ψ d, ?_⟩
    have h := congrArg ψ hd
    rw [map_sub, mul_smul, hψ.2.2.2.1, hψ.2.2.1, map_sub (evalX q), map_one, sub_smul, one_smul,
      map_sub, ← smul_eq_C_mul, map_smul (evalX q), smul_assoc, map_smul ψ,
          map_evalX_T_smul hψ] at h
    rw [mul_smul, h, map_sub (evalX q'), map_one, sub_smul, one_smul, hq, ← map_pow,
      ← smul_eq_C_mul, map_smul (evalX q'), smul_assoc, algebraMap_smul]
  | smul r y hy =>
    obtain ⟨d, hd⟩ := hy
    refine ⟨r • d, ?_⟩
    rw [smul_comm (s q' * Y q') r y, ← smul_sub, hd, smul_comm]
  | add y z hy hz =>
    obtain ⟨d, hd⟩ := hy
    obtain ⟨e, he⟩ := hz
    exact ⟨d + e, by rw [smul_add, smul_add, ← hd, ← he]; abel⟩

end DAHA.RankOne

end

/-
The quantum group at a value of the parameter in the two parts of the library.
-/
import Canon.Bridge.Proofs.QuantumGroup.Generic
import Canon.Bridge.Proofs.TensorProduct.SemilinearCongr
import Canon.Lemmas.Hopf.BialgHomAntipode
import Canon.Lemmas.QuantumGroup.RestrictedCharacter
import Canon.Lemmas.QuantumGroup.RestrictedHopf
import Canon.Other.Proofs.Lemmas.QuantumGroup.TensorAction
import Canon.QuantumGroup.IntegralFormHopf

/-!
# The restricted quantum group and the specialised Lusztig form

For a unit `ζ` of a field of characteristic zero the restricted quantum group of the root lattice
at `ζ` is the Lusztig quantum group at `ζ` of the other part of the library, as a bialgebra, and hence as a
Hopf algebra; divided powers, the `K μ` and the binomial elements correspond.

## Main definitions

* `QuantumGroup.RestrictedUq.otherEquiv`: the isomorphism of algebras.
* `QuantumGroup.RestrictedUq.otherBialgEquiv`: the isomorphism of bialgebras.
-/

noncomputable section

open TensorProduct

namespace QuantumGroup.RestrictedUq

open Canon (evalLaurent LusztigSpecialisation lusztigForm)
open Canon.LusztigSpecialisation (ofForm)

variable {I : Type} (C : CartanDatum I) (k : Type*) [Field k] [CharZero k] [Algebra ℚ k] (ζ : kˣ)

/-- The restricted quantum group at `ζ` is the specialised Lusztig form of the other part of the library. -/
def otherEquiv :
    RestrictedUq (RootDatum.rootLattice C) k ζ ≃ₐ[k] LusztigSpecialisation C.toOther ζ :=
  letI := fieldSpecializationAlgebra ℚ k ζ
  letI := (evalLaurent ζ).toAlgebra
  (rationalEquiv (RootDatum.rootLattice C) k ζ).trans
    (Algebra.TensorProduct.semilinearCongr genericLaurentEquiv.symm
      (evalLaurent_genericLaurentEquiv_symm ζ)
      (Uq.lusztigFormOtherEquiv C) (Uq.lusztigFormOtherEquiv_algebraMap C) :)

/-- The image of `1 ⊗ x` for `x` in the integral form. -/
theorem otherEquiv_ofLusztigForm (x : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)) :
    otherEquiv C k ζ (ofLusztigForm (RootDatum.rootLattice C) k ζ x) =
      ofForm C.toOther ζ (Uq.lusztigFormOtherEquiv C
        ⟨x.1, Uq.lusztigForm_le_of_algebra ℤ ℚ _ x.2⟩) := by
  let _ := specializationAlgebra k ζ
  let _ := fieldSpecializationAlgebra ℚ k ζ
  let _ := (evalLaurent ζ).toAlgebra
  refine Eq.trans ?_ (Algebra.TensorProduct.semilinearCongr_tmul genericLaurentEquiv.symm
    (evalLaurent_genericLaurentEquiv_symm ζ)
    (Uq.lusztigFormOtherEquiv C) (Uq.lusztigFormOtherEquiv_algebraMap C) (1 : k)
    ⟨x.1, Uq.lusztigForm_le_of_algebra ℤ ℚ _ x.2⟩)
  exact congrArg (Algebra.TensorProduct.semilinearCongr genericLaurentEquiv.symm
      (evalLaurent_genericLaurentEquiv_symm ζ) (Uq.lusztigFormOtherEquiv C)
      (Uq.lusztigFormOtherEquiv_algebraMap C))
    (rationalEquiv_tmul (RootDatum.rootLattice C) k ζ 1 x)

/-- The image of `E_i^(n)`. -/
@[simp]
theorem otherEquiv_E (i : I) (n : ℕ) :
    otherEquiv C k ζ (E (RootDatum.rootLattice C) k ζ i n) =
      ofForm C.toOther ζ (lusztigForm.dividedE C.toOther i n) :=
  (otherEquiv_ofLusztigForm C k ζ ⟨_, Uq.dividedPower_E_mem_lusztigForm i n⟩).trans
    (congrArg _ (Subtype.ext (Uq.genericEquiv_dividedPower_E C i n)))

/-- The image of `F_i^(n)`. -/
@[simp]
theorem otherEquiv_F (i : I) (n : ℕ) :
    otherEquiv C k ζ (F (RootDatum.rootLattice C) k ζ i n) =
      ofForm C.toOther ζ (lusztigForm.dividedF C.toOther i n) :=
  (otherEquiv_ofLusztigForm C k ζ ⟨_, Uq.dividedPower_F_mem_lusztigForm i n⟩).trans
    (congrArg _ (Subtype.ext (Uq.genericEquiv_dividedPower_F C i n)))

/-- The image of `K_μ`. -/
@[simp]
theorem otherEquiv_K (μ : I →₀ ℤ) :
    otherEquiv C k ζ (K (RootDatum.rootLattice C) k ζ μ) =
      ofForm C.toOther ζ (lusztigForm.K C.toOther μ) :=
  (otherEquiv_ofLusztigForm C k ζ ⟨_, Uq.K_mem_lusztigForm μ⟩).trans
    (congrArg _ (Subtype.ext (Uq.genericEquiv_K C μ)))

/-- The image of `[K_i; c choose t]`. -/
@[simp]
theorem otherEquiv_kBinomial (i : I) (c : ℤ) (t : ℕ) :
    otherEquiv C k ζ (kBinomial (RootDatum.rootLattice C) k ζ i c t) =
      ofForm C.toOther ζ (lusztigForm.kBinom C.toOther i c t) :=
  (otherEquiv_ofLusztigForm C k ζ ⟨_, Uq.kBinom_mem_lusztigForm_laurent (genericParameter ℚ)
    (RootDatum.rootLattice C) ℤ i
    (Uq.pow_pow_ne_one_of_eq_X (genericParameter ℚ) rfl (C.d_pos i).ne') c t⟩).trans
    (congrArg _ (Subtype.ext (Uq.genericEquiv_kBinom C i c t)))

omit [Algebra ℚ k] in
/-- The counit of a divided power or of a `K μ` in the other part of the library. -/
private theorem counit_ofForm_eq (u : lusztigForm C.toOther) (c : ℚ)
    (h : Coalgebra.counit (R := RatFunc ℚ) (u : Canon.GenericQuantumGroup C.toOther) =
      Canon.rationalLaurentHom (LaurentPolynomial.C c)) :
    Coalgebra.counit (R := k) (ofForm C.toOther ζ u) = (c : k) := by
  rw [Canon.LusztigSpecialisation.counit_ofForm]
  have e : Coalgebra.counit (R := LaurentPolynomial ℚ) u = LaurentPolynomial.C c := by
    refine (injective_iff_map_eq_zero _).2 ?_
      ((Canon.lusztigForm.rationalLaurentHom_counit _ u).trans h)
    intro a ha
    have := coe_genericLaurentEquiv a
    rw [ha] at this
    exact genericLaurentEquiv.map_eq_zero_iff.1 (Subtype.ext this)
  rw [e, evalLaurent, LaurentPolynomial.eval₂_C, eq_ratCast]

/-- The isomorphism commutes with the counits. -/
theorem counit_comp_otherEquiv :
    (Bialgebra.counitAlgHom k (LusztigSpecialisation C.toOther ζ)).comp
        (otherEquiv C k ζ).toAlgHom =
      Bialgebra.counitAlgHom k (RestrictedUq (RootDatum.rootLattice C) k ζ) := by
  refine algHom_ext _ k ζ (fun i n => ?_) (fun i n => ?_) fun μ => ?_ <;>
    simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, Bialgebra.counitAlgHom_apply,
      otherEquiv_E, otherEquiv_F, otherEquiv_K]
  · rw [counit_E, counit_ofForm_eq C k ζ _ (if n = 0 then 1 else 0)]
    · split <;> simp
    · rcases n with _ | n <;>
        simp [Canon.lusztigForm.dividedE, Canon.QuantumGroup.dividedE, Canon.qFactorial_zero]
  · rw [counit_F, counit_ofForm_eq C k ζ _ (if n = 0 then 1 else 0)]
    · split <;> simp
    · rcases n with _ | n <;>
        simp [Canon.lusztigForm.dividedF, Canon.QuantumGroup.dividedF, Canon.qFactorial_zero]
  · rw [counit_K, counit_ofForm_eq C k ζ _ 1]
    · simp
    · simp [Canon.lusztigForm.K]

omit [Algebra ℚ k] in
/-- A power of `K_μ` in the other part of the library. -/
private theorem ofForm_K_pow (μ : I →₀ ℤ) (n : ℕ) :
    ofForm C.toOther ζ (lusztigForm.K C.toOther μ) ^ n =
      ofForm C.toOther ζ (lusztigForm.K C.toOther ((n : ℤ) • μ)) := by
  induction n with
  | zero =>
    rw [pow_zero, ← map_one (ofForm C.toOther ζ)]
    exact congrArg _ (Subtype.ext (by simp [Canon.lusztigForm.K]))
  | succ n ih =>
    rw [pow_succ, ih, ← map_mul]
    exact congrArg _ (Subtype.ext (by
      simp [Canon.lusztigForm.K, Canon.QuantumGroup.K_mul_K, add_smul]))

/-- The isomorphism commutes with the coproducts. -/
theorem comul_comp_otherEquiv :
    (Bialgebra.comulAlgHom k (LusztigSpecialisation C.toOther ζ)).comp
        (otherEquiv C k ζ).toAlgHom =
      (Algebra.TensorProduct.map (otherEquiv C k ζ).toAlgHom
          (otherEquiv C k ζ).toAlgHom).comp
        (Bialgebra.comulAlgHom k (RestrictedUq (RootDatum.rootLattice C) k ζ)) := by
  refine algHom_ext _ k ζ (fun i n => ?_) (fun i n => ?_) fun μ => ?_ <;>
    simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, Bialgebra.comulAlgHom_apply,
      otherEquiv_E, otherEquiv_F, otherEquiv_K]
  · rw [comul_E, Canon.LusztigSpecialisation.comul_ofForm_of_eq_sum
      (Canon.LusztigSpecialisation.comul_dividedE_form i n), map_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [Canon.LusztigSpecialisation.ofForm_smul, Canon.evalLaurent_T, ← smul_tmul', map_smul,
      Algebra.TensorProduct.map_tmul, AlgEquiv.toAlgHom_apply, AlgEquiv.toAlgHom_apply,
      map_mul (otherEquiv C k ζ), map_pow, otherEquiv_E, otherEquiv_E, otherEquiv_K,
      ofForm_K_pow, map_mul (ofForm C.toOther ζ)]
    rw [zpow_mul, zpow_natCast]
    congr 1
    · rw [← Units.val_pow_eq_pow_val, inv_pow, ← zpow_natCast (ζ ^ C.d i), ← zpow_neg,
        Nat.cast_mul, Nat.cast_sub (Finset.mem_range_succ_iff.1 hs)]
      rfl
    · simp [RootDatum.rootLattice]
  · rw [comul_F, Canon.LusztigSpecialisation.comul_ofForm_of_eq_sum
      (Canon.lusztigForm.comul_dividedF i n), map_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [Canon.LusztigSpecialisation.ofForm_smul, Canon.evalLaurent_T, ← smul_tmul', map_smul,
      Algebra.TensorProduct.map_tmul, AlgEquiv.toAlgHom_apply, AlgEquiv.toAlgHom_apply,
      map_mul (otherEquiv C k ζ), map_pow, otherEquiv_F, otherEquiv_F, otherEquiv_K,
      ofForm_K_pow, map_mul (ofForm C.toOther ζ)]
    rw [zpow_mul, zpow_natCast]
    congr 1
    · rw [← Units.val_pow_eq_pow_val, ← zpow_natCast (ζ ^ C.d i),
        Nat.cast_mul, Nat.cast_sub (Finset.mem_range_succ_iff.1 hs)]
      rfl
    · simp [RootDatum.rootLattice]
  · rw [comul_K, Algebra.TensorProduct.map_tmul, AlgEquiv.toAlgHom_apply, otherEquiv_K]
    exact (Canon.LusztigSpecialisation.isGroupLikeElem_ofForm
      (Canon.lusztigForm.isGroupLikeElem_K _ μ)).comul_eq_tmul_self

/-- The isomorphism of bialgebras. -/
def otherBialgEquiv :
    RestrictedUq (RootDatum.rootLattice C) k ζ ≃ₐc[k] LusztigSpecialisation C.toOther ζ :=
  BialgEquiv.ofAlgEquiv (otherEquiv C k ζ) (counit_comp_otherEquiv C k ζ)
    (comul_comp_otherEquiv C k ζ).symm

/-- The isomorphism of bialgebras is `otherEquiv`. -/
@[simp]
theorem otherBialgEquiv_apply (u : RestrictedUq (RootDatum.rootLattice C) k ζ) :
    otherBialgEquiv C k ζ u = otherEquiv C k ζ u :=
  rfl

/-- The isomorphism commutes with the antipodes. -/
theorem otherEquiv_antipode (u : RestrictedUq (RootDatum.rootLattice C) k ζ) :
    otherEquiv C k ζ (HopfAlgebra.antipode k u) =
      HopfAlgebra.antipode k (otherEquiv C k ζ u) :=
  Hopf.bialgHom_antipode (otherBialgEquiv C k ζ).toBialgHom u

end QuantumGroup.RestrictedUq

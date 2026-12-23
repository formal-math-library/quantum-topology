/-
The generic quantum group of the root lattice and its divided power form in the two parts of the library.
-/
import Canon.Bridge.Proofs.QuantumLie.Antipode
import Canon.Bridge.Proofs.QuantumGroup.QNumber
import Canon.Lemmas.QuantumGroup.IntegralFormHopf
import Canon.Lemmas.QuantumGroup.KBinomial
import Canon.Lemmas.QuantumGroup.Presentation
import Canon.Other.Proofs.QuantumGroup.LusztigForm
import Canon.QuantumGroup.RootLattice

/-!
# The generic quantum group and its integral form in the two parts of the library

The quantum groups of the root lattice of a Cartan datum agree in the two parts of the library at every
parameter.  At the indeterminate the agreement carries divided powers to divided powers and
binomial elements to binomial elements, and restricts to an isomorphism of the forms over
`ℚ[q, q⁻¹]`, semilinear along the identification of this ring inside `ℚ(q)` with the ring of
Laurent polynomials.

## Main definitions

* `QuantumGroup.Uq.otherEquiv`, `QuantumGroup.Uq.genericEquiv`: the isomorphism of quantum
  groups, at any parameter and at the indeterminate.
* `QuantumGroup.genericLaurentEquiv`: the identification of the rings `ℚ[q, q⁻¹]`.
* `QuantumGroup.Uq.lusztigFormOtherEquiv`: the isomorphism of the integral forms.
-/

noncomputable section

namespace QuantumGroup

variable {I : Type*} (C : CartanDatum I)

namespace Uq

variable {k : Type*} [Field k] (q : kˣ)

/-- The pairing of the root lattice, read from the other part of the library, at a power of the parameter. -/
theorem pow_pairing_rootLattice (i : I) (μ : I →₀ ℤ) :
    q ^ (RootDatum.rootLattice C).pairing i μ =
      q ^ ((C.toOther.d i : ℤ) * C.toOther.rootLattice.coroot i μ) := by
  rw [pairing_rootLattice_eq]

/-- The map from the quantum group of the other part of the library that matches the generators. -/
def ofOther :
    Canon.QuantumGroup C.toOther.rootLattice q →ₐ[k] Uq k q (RootDatum.rootLattice C) :=
  Canon.QuantumGroup.lift (E k q _) (F k q _) (K k q _) fun a b h => by
    cases h with
    | K_zero => exact K_zero
    | K_add γ δ => exact K_mul_K γ δ
    | K_mul_E γ i => rw [← pow_pairing_rootLattice]; exact K_mul_E γ i
    | K_mul_F γ i =>
      rw [← pairing_rootLattice_eq]
      exact K_mul_F γ i
    | E_mul_F_self i => exact E_mul_F_sub i
    | E_mul_F_ne i j h => exact E_mul_F_comm h
    | serre_E i j h => rw [← qSerre_eq_quantumSerre]; exact qSerre_E h
    | serre_F i j h => rw [← qSerre_eq_quantumSerre]; exact qSerre_F h

/-- The image of `E_i` under `ofOther`. -/
@[simp]
theorem ofOther_E (i : I) :
    ofOther C q (Canon.QuantumGroup.E i) = E k q (RootDatum.rootLattice C) i :=
  Canon.QuantumGroup.lift_E _ _ _ _ i

/-- The image of `F_i` under `ofOther`. -/
@[simp]
theorem ofOther_F (i : I) :
    ofOther C q (Canon.QuantumGroup.F i) = F k q (RootDatum.rootLattice C) i :=
  Canon.QuantumGroup.lift_F _ _ _ _ i

/-- The image of `K_μ` under `ofOther`. -/
@[simp]
theorem ofOther_K (μ : I →₀ ℤ) :
    ofOther C q (Canon.QuantumGroup.K μ) = K k q (RootDatum.rootLattice C) μ :=
  Canon.QuantumGroup.lift_K _ _ _ _ μ

/-- The quantum groups of the root lattice of the two parts of the library are isomorphic. -/
def otherEquiv :
    Uq k q (RootDatum.rootLattice C) ≃ₐ[k] Canon.QuantumGroup C.toOther.rootLattice q :=
  AlgEquiv.ofAlgHom (toOther C q) (ofOther C q)
    (Canon.QuantumGroup.algHom_ext (fun i => by simp) (fun i => by simp) fun γ => by simp)
    (RingQuot.ringQuot_ext' k _ _ <| FreeAlgebra.hom_ext <| funext fun x => by
      rcases x with i | i | γ
      · change ofOther C q (toOther C q (E k q _ i)) = E k q _ i
        simp
      · change ofOther C q (toOther C q (F k q _ i)) = F k q _ i
        simp
      · change ofOther C q (toOther C q (K k q _ γ)) = K k q _ γ
        simp)

/-- The image of `E_i`. -/
@[simp]
theorem otherEquiv_E (i : I) :
    otherEquiv C q (E k q (RootDatum.rootLattice C) i) = Canon.QuantumGroup.E i :=
  toOther_E C q i

/-- The image of `F_i`. -/
@[simp]
theorem otherEquiv_F (i : I) :
    otherEquiv C q (F k q (RootDatum.rootLattice C) i) = Canon.QuantumGroup.F i :=
  toOther_F C q i

/-- The image of `K_μ`. -/
@[simp]
theorem otherEquiv_K (μ : I →₀ ℤ) :
    otherEquiv C q (K k q (RootDatum.rootLattice C) μ) = Canon.QuantumGroup.K μ :=
  toOther_K C q μ

/-- The isomorphism at the indeterminate, onto the generic quantum group of the other part of the library. -/
def genericEquiv :
    Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) ≃ₐ[RatFunc ℚ]
      Canon.GenericQuantumGroup C.toOther :=
  otherEquiv C (genericParameter ℚ)

/-- The image of `E_i` at the indeterminate. -/
@[simp]
theorem genericEquiv_E (i : I) :
    genericEquiv C (E (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i) =
      Canon.QuantumGroup.E i :=
  toOther_E C _ i

/-- The image of `F_i` at the indeterminate. -/
@[simp]
theorem genericEquiv_F (i : I) :
    genericEquiv C (F (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i) =
      Canon.QuantumGroup.F i :=
  toOther_F C _ i

/-- The image of `K_μ` at the indeterminate. -/
@[simp]
theorem genericEquiv_K (μ : I →₀ ℤ) :
    genericEquiv C (K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) μ) =
      Canon.QuantumGroup.K μ :=
  toOther_K C _ μ

/-- The image of a divided power of `E_i` at the indeterminate. -/
theorem genericEquiv_dividedPower_E (i : I) (n : ℕ) :
    genericEquiv C (dividedPowerB (genericParameter ℚ ^ C.d i)
      (E (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i) n) =
      Canon.QuantumGroup.dividedE i n := by
  rw [dividedPowerB, map_smul, map_pow, genericEquiv_E, Ring.inverse_eq_inv',
    ← otherQFactorial_eq]
  rfl

/-- The image of a divided power of `F_i` at the indeterminate. -/
theorem genericEquiv_dividedPower_F (i : I) (n : ℕ) :
    genericEquiv C (dividedPowerB (genericParameter ℚ ^ C.d i)
      (F (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i) n) =
      Canon.QuantumGroup.dividedF i n := by
  rw [dividedPowerB, map_smul, map_pow, genericEquiv_F, Ring.inverse_eq_inv',
    ← otherQFactorial_eq]
  rfl

/-- The image of a binomial element at the indeterminate. -/
theorem genericEquiv_kBinom (i : I) (c : ℤ) (t : ℕ) :
    genericEquiv C (kBinom (genericParameter ℚ ^ C.d i)
      (K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)
        ((RootDatum.rootLattice C).root i))
      (K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)
        (-(RootDatum.rootLattice C).root i)) c t) =
      Canon.QuantumGroup.kBinom i c t := by
  induction t with
  | zero => exact map_one _
  | succ t ih =>
    rw [kBinom, map_mul, ih, map_smul, kBracket, map_smul, map_sub, map_smul, map_smul,
      genericEquiv_K, genericEquiv_K, smul_smul, ← mul_inv, mul_comm (qInt _ _),
      Canon.QuantumGroup.kBinom, Canon.QuantumGroup.Ki_eq, neg_sub,
      ← Units.val_inv_eq_inv_val, sub_inv_mul_qInt]
    simp only [Units.val_zpow_eq_zpow_val]
    rfl

end Uq

section Laurent

-- `ℚ(q)` gets its `ℚ`-algebra structure from polynomials, as in the definition of `ℚ[q, q⁻¹]`.
attribute [local instance 2000] RatFunc.instAlgebraOfPolynomial

/-- The ring `ℚ[q, q⁻¹]` inside `ℚ(q)` is the ring of Laurent polynomials. -/
def genericLaurentEquiv : LaurentPolynomial ℚ ≃+* genericLaurent ℚ :=
  (laurentEquivAdjoin (genericParameter ℚ) RatFunc.transcendental_X).toRingEquiv

/-- The value in `ℚ(q)` of `genericLaurentEquiv`. -/
theorem coe_genericLaurentEquiv (f : LaurentPolynomial ℚ) :
    (genericLaurentEquiv f : RatFunc ℚ) = Canon.rationalLaurentHom f := by
  change laurentAEval (genericParameter ℚ) f = _
  induction f using LaurentPolynomial.induction_on' with
  | add p r hp hr => rw [map_add, map_add, hp, hr]
  | C_mul_T n a =>
    rw [map_mul, map_mul, laurentAEval_T, laurentAEval_C, Canon.rationalLaurentHom_T,
      Canon.rationalLaurentHom, LaurentPolynomial.eval₂_C, eq_ratCast, eq_ratCast]
    rfl

/-- Every element of `ℚ[q, q⁻¹]` inside `ℚ(q)` is the value of a Laurent polynomial. -/
theorem coe_genericLaurent_eq (a : genericLaurent ℚ) :
    (a : RatFunc ℚ) = Canon.rationalLaurentHom (genericLaurentEquiv.symm a) := by
  rw [← coe_genericLaurentEquiv, RingEquiv.apply_symm_apply]

/-- The specialisations at a non-zero scalar agree. -/
theorem algebraMap_genericLaurentEquiv {k : Type*} [Field k] [CharZero k] [Algebra ℚ k] (ζ : kˣ)
    (f : LaurentPolynomial ℚ) :
    adjoinUnitEval (genericParameter ℚ) RatFunc.transcendental_X ζ (genericLaurentEquiv f) =
      Canon.evalLaurent ζ f := by
  refine (adjoinUnitEval_laurentEquivAdjoin _ _ ζ f).trans ?_
  induction f using LaurentPolynomial.induction_on' with
  | add p r hp hr => rw [map_add, map_add, hp, hr]
  | C_mul_T n a =>
    rw [map_mul, map_mul, laurentAEval_T, laurentAEval_C, Canon.evalLaurent_T,
      Canon.evalLaurent, LaurentPolynomial.eval₂_C, eq_ratCast]
    rfl

/-- The specialisations agree on `ℚ[q, q⁻¹]` inside `ℚ(q)`. -/
theorem evalLaurent_genericLaurentEquiv_symm {k : Type*} [Field k] [CharZero k] [Algebra ℚ k]
    (ζ : kˣ) (a : genericLaurent ℚ) :
    Canon.evalLaurent ζ (genericLaurentEquiv.symm a) =
      adjoinUnitEval (genericParameter ℚ) RatFunc.transcendental_X ζ a := by
  rw [← algebraMap_genericLaurentEquiv, RingEquiv.apply_symm_apply]

end Laurent

namespace Uq

/-- The isomorphism of quantum groups sends the integral form into that of the other part of the library. -/
theorem genericEquiv_mem_lusztigForm {x : Uq (RatFunc ℚ) (genericParameter ℚ)
      (RootDatum.rootLattice C)}
    (hx : x ∈ lusztigFormOver (genericLaurent ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) :
    genericEquiv C x ∈ Canon.lusztigForm C.toOther := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with (⟨i, n, rfl⟩ | ⟨i, n, rfl⟩) | ⟨μ, rfl⟩
    · rw [genericEquiv_dividedPower_E]; exact Canon.lusztigForm.dividedE_mem _ i n
    · rw [genericEquiv_dividedPower_F]; exact Canon.lusztigForm.dividedF_mem _ i n
    · rw [genericEquiv_K]; exact Canon.lusztigForm.K_mem _ μ
  | algebraMap a =>
    have := isScalarTower (genericLaurent ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)
    refine (congrArg (· ∈ Canon.lusztigForm C.toOther) ((congrArg (genericEquiv C)
      (IsScalarTower.algebraMap_apply _ (RatFunc ℚ) _ a)).trans
        ((genericEquiv C).commutes _))).mpr ?_
    change algebraMap (RatFunc ℚ) _ (a : RatFunc ℚ) ∈ _
    rw [coe_genericLaurent_eq]
    exact Subalgebra.algebraMap_mem _ _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

/-- The inverse isomorphism sends the integral form of the other part of the library into that of this
one. -/
theorem genericEquiv_symm_mem_lusztigForm {y : Canon.GenericQuantumGroup C.toOther}
    (hy : y ∈ Canon.lusztigForm C.toOther) :
    (genericEquiv C).symm y ∈
      lusztigFormOver (genericLaurent ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) := by
  have := isScalarTower (genericLaurent ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)
  induction hy using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with (⟨⟨i, n⟩, rfl⟩ | ⟨⟨i, n⟩, rfl⟩) | ⟨μ, rfl⟩
    · change (genericEquiv C).symm (Canon.QuantumGroup.dividedE i n) ∈ _
      rw [← genericEquiv_dividedPower_E, AlgEquiv.symm_apply_apply]
      exact dividedPower_E_mem_lusztigForm i n
    · change (genericEquiv C).symm (Canon.QuantumGroup.dividedF i n) ∈ _
      rw [← genericEquiv_dividedPower_F, AlgEquiv.symm_apply_apply]
      exact dividedPower_F_mem_lusztigForm i n
    · rw [← genericEquiv_K, AlgEquiv.symm_apply_apply]
      exact K_mem_lusztigForm μ
  | algebraMap c =>
    change (genericEquiv C).symm
      (algebraMap (RatFunc ℚ) _ (Canon.rationalLaurentHom c)) ∈ _
    rw [AlgEquiv.commutes]
    exact algebraMap_mem_lusztigForm ⟨genericLaurentEquiv c, coe_genericLaurentEquiv c⟩
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

/-- The isomorphism of the integral forms over `ℚ[q, q⁻¹]`. -/
def lusztigFormOtherEquiv :
    lusztigFormOver (genericLaurent ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) ≃+*
      Canon.lusztigForm C.toOther where
  toFun x := ⟨genericEquiv C x.1, genericEquiv_mem_lusztigForm C x.2⟩
  invFun y := ⟨(genericEquiv C).symm y.1, genericEquiv_symm_mem_lusztigForm C y.2⟩
  left_inv x := Subtype.ext ((genericEquiv C).symm_apply_apply x.1)
  right_inv y := Subtype.ext ((genericEquiv C).apply_symm_apply y.1)
  map_mul' x y := Subtype.ext (map_mul (genericEquiv C) x.1 y.1)
  map_add' x y := Subtype.ext (map_add (genericEquiv C) x.1 y.1)

/-- The isomorphism of the integral forms is semilinear along `genericLaurentEquiv`. -/
theorem lusztigFormOtherEquiv_algebraMap (a : genericLaurent ℚ) :
    lusztigFormOtherEquiv C (algebraMap _ _ a) =
      algebraMap (LaurentPolynomial ℚ) _ (genericLaurentEquiv.symm a) := by
  refine Subtype.ext ?_
  have := isScalarTower (genericLaurent ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)
  change genericEquiv C (algebraMap (genericLaurent ℚ) _ a) =
    algebraMap (RatFunc ℚ) _ (Canon.rationalLaurentHom (genericLaurentEquiv.symm a))
  refine ((congrArg (genericEquiv C)
    (IsScalarTower.algebraMap_apply _ (RatFunc ℚ) _ a)).trans
      ((genericEquiv C).commutes _)).trans ?_
  exact congrArg _ (coe_genericLaurent_eq a)

end Uq

end QuantumGroup

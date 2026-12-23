/-
The representations of the multiplicative and of the additive group through their derivative.
-/
import Canon.Lemmas.AffineGroup.Multiplicative
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Distribution.ComoduleAction
import Canon.Lemmas.ClassicalLanglands.StackPoints.AdditiveGroup
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Representations of the multiplicative and of the additive group

Over a field of characteristic `0` an operator is the derivative of a representation of the
multiplicative group if and only if it is semisimple with integral eigenvalues, and the derivative
of a representation of the additive group if and only if it is locally nilpotent.

## Main results

All names are in `ComplementaryLemmas.HarishChandraModules`.

* `multiplicativeTangent`, `additiveTangent`: the tangent vectors at the unit.
* `exists_lieAction_multiplicativeTangent_iff`: the multiplicative group.
* `exists_lieAction_additiveTangent_iff`: the additive group.
-/

noncomputable section

open TensorProduct WithConv HopfAlgebra

universe u

namespace ComplementaryLemmas.HarishChandraModules

section Multiplicative

open LaurentPolynomial

variable (k : Type u) [Field k]

/-- The tangent vector of the multiplicative group at the unit: the form `T ^ n ↦ n`. -/
def multiplicativeTangent : PointDerivation k k[T;T⁻¹] :=
  PointDerivation.mk (AffineGroup.weightForm k).ofConv fun a b ↦
    AffineGroup.weightForm_mem_lieAlgebra k a b

/-- The values of `multiplicativeTangent`. -/
theorem toForm_multiplicativeTangent (n : ℤ) :
    PointDerivation.toForm k k[T;T⁻¹] (multiplicativeTangent k) (T n) = n := by
  have h := AffineGroup.weightForm_C_mul_T k 1 n
  rwa [map_one, one_mul, one_mul] at h

/-- The powers of `T` as a basis of the Laurent polynomials. -/
def basisT : Module.Basis ℤ k k[T;T⁻¹] :=
  .ofRepr (AddMonoidAlgebra.coeffLinearEquiv k)

/-- The vectors of `basisT`. -/
theorem basisT_apply (n : ℤ) : basisT k n = T n :=
  rfl

variable {k} {V : Type*} [AddCommGroup V] [Module k V]

/-- The derivative on the coefficients of a representation of the multiplicative group. -/
theorem lieAction_convAction_coord (c : RightComodule k k[T;T⁻¹] V) (n : ℤ) (v : V) :
    c.lieAction (multiplicativeTangent k) (c.convAction (toConv ((basisT k).coord n)) v) =
      (n : k) • c.convAction (toConv ((basisT k).coord n)) v := by
  have h : toConv (PointDerivation.toForm k _ (multiplicativeTangent k)) *
      toConv ((basisT k).coord n) = (n : k) • toConv ((basisT k).coord n) := by
    refine ofConv_injective ((basisT k).ext fun m ↦ ?_)
    have hm : Coalgebra.comul (R := k) (basisT k m) = basisT k m ⊗ₜ basisT k m :=
      comul_T m
    change LinearMap.mul' k k (TensorProduct.map _ _ (Coalgebra.comul (basisT k m))) =
      (n : k) * (basisT k).coord n (basisT k m)
    rw [hm, TensorProduct.map_tmul, LinearMap.mul'_apply]
    change PointDerivation.toForm k _ (multiplicativeTangent k) (T m) * (basisT k).coord n _ = _
    rw [toForm_multiplicativeTangent, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply]
    split_ifs with h
    · rw [h]
    · rw [mul_zero, mul_zero]
  rw [RightComodule.lieAction_apply, ← Module.End.mul_apply, ← map_mul, h, map_smul,
    LinearMap.smul_apply]

/-- The derivative of a representation of the multiplicative group is semisimple with integral
eigenvalues. -/
theorem iSup_eigenspace_lieAction (c : RightComodule k k[T;T⁻¹] V) :
    ⨆ n : ℤ, (c.lieAction (multiplicativeTangent k)).eigenspace (n : k) = ⊤ := by
  refine eq_top_iff.2 fun v _ ↦ ?_
  let b := TensorProduct.equivFinsuppOfBasisRight (basisT k) (c.coact v)
  have h₁ (n : ℤ) : b n = c.convAction (toConv ((basisT k).coord n)) v :=
    TensorProduct.equivFinsuppOfBasisRight_apply (basisT k) (c.coact v) n
  have h₂ : (b.sum fun _ m ↦ m) = v := by
    have h := c.rid_lTensor_counit_coact v
    rw [← (TensorProduct.equivFinsuppOfBasisRight (basisT k)).symm_apply_apply (c.coact v),
      TensorProduct.equivFinsuppOfBasisRight_symm_apply, map_finsuppSum, map_finsuppSum] at h
    refine Eq.trans (Finsupp.sum_congr fun n _ ↦ ?_) h
    rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, basisT_apply, counit_T, one_smul]
  rw [← h₂]
  refine Submodule.sum_mem _ fun n _ ↦ Submodule.mem_iSup_of_mem n ?_
  rw [Module.End.mem_eigenspace_iff, h₁, lieAction_convAction_coord]

section Eigenspace

variable {e : Module.End k V} (he : ⨆ n : ℤ, e.eigenspace (n : k) = ⊤)

include he in
/-- Linear maps are equal if they are equal on the eigenspaces. -/
theorem linearMap_ext_eigenspace {W : Type*} [AddCommGroup W] [Module k W] {f g : V →ₗ[k] W}
    (h : ∀ n : ℤ, ∀ v ∈ e.eigenspace (n : k), f v = g v) : f = g :=
  LinearMap.ext fun v ↦ (he.ge.trans (iSup_le fun n v hv ↦ h n v hv : _ ≤ LinearMap.eqLocus f g))
    (Submodule.mem_top (x := v))

variable [CharZero k]

include he in
/-- A semisimple operator with integral eigenvalues splits the space. -/
theorem isInternal_eigenspace : DirectSum.IsInternal fun n : ℤ ↦ e.eigenspace (n : k) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    ((Module.End.eigenspaces_iSupIndep e).comp Int.cast_injective) he

/-- The coaction of the multiplicative group on the eigenspaces of a semisimple operator with
integral eigenvalues. -/
def eigenspaceCoact : V →ₗ[k] V ⊗[k] k[T;T⁻¹] :=
  DirectSum.toModule k ℤ _ (fun n ↦ (TensorProduct.mk k V k[T;T⁻¹]).flip (T n) ∘ₗ
    (e.eigenspace (n : k)).subtype) ∘ₗ
      (LinearEquiv.ofBijective (DirectSum.coeLinearMap _)
        (isInternal_eigenspace he)).symm.toLinearMap

/-- The coaction on an eigenvector. -/
theorem eigenspaceCoact_of_mem {n : ℤ} {v : V} (hv : v ∈ e.eigenspace (n : k)) :
    eigenspaceCoact he v = v ⊗ₜ T n := by
  have h : (LinearEquiv.ofBijective (DirectSum.coeLinearMap _) (isInternal_eigenspace he)).symm v =
      DirectSum.lof k ℤ (fun n : ℤ ↦ e.eigenspace (n : k)) n ⟨v, hv⟩ := by
    rw [LinearEquiv.symm_apply_eq]
    exact (DirectSum.coeLinearMap_lof (fun n : ℤ ↦ e.eigenspace (n : k)) n ⟨v, hv⟩).symm
  refine (congrArg (DirectSum.toModule k ℤ _ _) h).trans (DirectSum.toModule_lof _ _ _)

/-- The representation of the multiplicative group of a semisimple operator with integral
eigenvalues. -/
def eigenspaceComodule : RightComodule k k[T;T⁻¹] V where
  coact := eigenspaceCoact he
  coassoc := linearMap_ext_eigenspace he fun n v hv ↦ by
    simp [eigenspaceCoact_of_mem he hv]
  coact_counit := linearMap_ext_eigenspace he fun n v hv ↦ by
    simp [eigenspaceCoact_of_mem he hv]

end Eigenspace

/-- Over a field of characteristic `0` an operator is the derivative of a representation of the
multiplicative group if and only if it is semisimple with integral eigenvalues. -/
theorem exists_lieAction_multiplicativeTangent_iff [CharZero k] (e : Module.End k V) :
    (∃ c : RightComodule k k[T;T⁻¹] V, c.lieAction (multiplicativeTangent k) = e) ↔
      ⨆ n : ℤ, e.eigenspace (n : k) = ⊤ := by
  refine ⟨fun ⟨c, hc⟩ ↦ hc ▸ iSup_eigenspace_lieAction c, fun he ↦ ⟨eigenspaceComodule he,
    linearMap_ext_eigenspace he fun n v hv ↦ ?_⟩⟩
  rw [RightComodule.lieAction_apply, RightComodule.convAction_apply]
  refine (congrArg (fun z ↦ TensorProduct.rid k V (LinearMap.lTensor V _ z))
    (eigenspaceCoact_of_mem he hv)).trans ?_
  rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, Module.End.mem_eigenspace_iff.1 hv]
  exact congrArg (· • v) (toForm_multiplicativeTangent k n)

end Multiplicative

section Additive

open Polynomial HopfPoint.AdditiveGroup Hopf.Dual
open scoped Nat

attribute [local instance] HopfPoint.AdditiveGroup.bialgebra HopfPoint.AdditiveGroup.hopfAlgebra

variable (k : Type) [Field k]

/-- The counit of the additive group is the value at zero. -/
theorem counit_eq_lcoeff : Coalgebra.counit (R := k) (A := k[X]) = lcoeff k 0 :=
  LinearMap.ext fun f ↦ (coeff_zero_eq_aeval_zero f).symm

/-- The tangent vector of the additive group at the unit: the derivative at zero. -/
def additiveTangent : PointDerivation k k[X] :=
  PointDerivation.mk (lcoeff k 1) fun a b ↦ by
    rw [counit_eq_lcoeff]
    exact mul_coeff_one a b

/-- The powers of the tangent vector. -/
theorem toConv_lcoeff_one_pow (n : ℕ) :
    (toConv (lcoeff k 1) : WithConv (k[X] →ₗ[k] k)) ^ n = (n ! : k) • toConv (lcoeff k n) := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.factorial_zero, Nat.cast_one, one_smul, ← counit_eq_lcoeff]
    exact ofConv_injective (LinearMap.ext fun x ↦ rfl)
  | succ n ih =>
    rw [pow_succ, ih, smul_mul_assoc]
    have h : (toConv (lcoeff k n) * toConv (lcoeff k 1) : WithConv (k[X] →ₗ[k] k)) =
        ((n + 1).choose n : k) • toConv (lcoeff k (n + 1)) :=
      ofConv_injective (mul'_map_lcoeff k n 1)
    rw [h, smul_smul, Nat.choose_succ_self_right, Nat.factorial_succ, ← Nat.cast_mul, mul_comm]

variable {k} {V : Type*} [AddCommGroup V] [Module k V]

/-- The coefficients of an element of `V ⊗ k[X]`. -/
theorem equivFinsuppOfBasisRight_monomials (z : V ⊗[k] k[X]) (n : ℕ) :
    TensorProduct.equivFinsuppOfBasisRight (basisMonomials k) z n =
      TensorProduct.rid k V ((lcoeff k n).lTensor V z) :=
  TensorProduct.equivFinsuppOfBasisRight_apply (basisMonomials k) z n

/-- The derivative of a representation of the additive group is locally nilpotent. -/
theorem exists_pow_lieAction_eq_zero (c : RightComodule k k[X] V) (v : V) :
    ∃ N, (c.lieAction (additiveTangent k) ^ N) v = 0 := by
  obtain ⟨N, hN⟩ := Infinite.exists_notMem_finset
    (TensorProduct.equivFinsuppOfBasisRight (basisMonomials k) (c.coact v)).support
  have h : c.lieAction (additiveTangent k) ^ N = c.convAction (toConv (lcoeff k 1) ^ N) :=
    (map_pow c.convAction (toConv (lcoeff k 1)) N).symm
  refine ⟨N, ?_⟩
  rw [h, toConv_lcoeff_one_pow, map_smul, LinearMap.smul_apply, RightComodule.convAction_apply,
    ← equivFinsuppOfBasisRight_monomials, Finsupp.notMem_support_iff.1 hN, smul_zero]

section Exponential

variable {e : Module.End k V} (he : ∀ v, ∃ N, (e ^ N) v = 0)

/-- The coefficients of `exp (X e) v` for a locally nilpotent operator `e`. -/
def expCoeff : V →ₗ[k] ℕ →₀ V where
  toFun v := Finsupp.ofSupportFinite (fun n ↦ (n ! : k)⁻¹ • (e ^ n) v) <| by
    obtain ⟨N, hN⟩ := he v
    refine (Set.finite_Iio N).subset fun n hn ↦ Set.mem_Iio.2 (lt_of_not_ge fun h ↦ hn ?_)
    change (n ! : k)⁻¹ • (e ^ n) v = 0
    rw [← Nat.sub_add_cancel h, pow_add, Module.End.mul_apply, hN, map_zero, smul_zero]
  map_add' v w := Finsupp.ext fun n ↦ (congrArg ((n ! : k)⁻¹ • ·) (map_add (e ^ n) v w)).trans
    (smul_add _ _ _)
  map_smul' r v := Finsupp.ext fun n ↦ (congrArg ((n ! : k)⁻¹ • ·) (map_smul (e ^ n) r v)).trans
    (smul_comm _ _ _)

/-- The coaction `v ↦ exp (X e) v` of the additive group. -/
def expCoact : V →ₗ[k] V ⊗[k] k[X] :=
  (TensorProduct.equivFinsuppOfBasisRight (basisMonomials k)).symm.toLinearMap ∘ₗ expCoeff he

/-- The coefficients of the coaction. -/
theorem comoduleAct_expCoact (n : ℕ) (v : V) :
    comoduleAct (expCoact he) (toConv (lcoeff k n)) v = (n ! : k)⁻¹ • (e ^ n) v := by
  refine (equivFinsuppOfBasisRight_monomials (expCoact he v) n).symm.trans ?_
  exact DFunLike.congr_fun ((TensorProduct.equivFinsuppOfBasisRight
    (basisMonomials k)).apply_symm_apply (expCoeff he v)) n

/-- The coaction is compatible with the sum. -/
theorem expCoact_coassoc [CharZero k] (v : V) :
    TensorProduct.assoc k V k[X] k[X] ((expCoact he).rTensor k[X] (expCoact he v)) =
      (Coalgebra.comul (R := k)).lTensor V (expCoact he v) := by
  refine (TensorProduct.equivFinsuppOfBasisRight
    ((basisMonomials k).tensorProduct (basisMonomials k))).injective (Finsupp.ext fun ⟨i, j⟩ ↦ ?_)
  have h : ((basisMonomials k).tensorProduct (basisMonomials k)).coord (i, j) =
      LinearMap.mul' k k ∘ₗ TensorProduct.map (lcoeff k i) (lcoeff k j) :=
    TensorProduct.ext' fun f g ↦ by
      rw [Module.Basis.coord_apply, Module.Basis.tensorProduct_repr_tmul_apply, smul_eq_mul,
        mul_comm]
      rfl
  rw [TensorProduct.equivFinsuppOfBasisRight_apply, TensorProduct.equivFinsuppOfBasisRight_apply, h]
  refine (rid_lTensor_mul_assoc_rTensor (expCoact he) (toConv (lcoeff k i)) (toConv (lcoeff k j))
    (expCoact he v)).trans ?_
  have h₁ : TensorProduct.rid k V (((LinearMap.mul' k k ∘ₗ TensorProduct.map (lcoeff k i)
      (lcoeff k j)).lTensor V) ((Coalgebra.comul (R := k)).lTensor V (expCoact he v))) =
      ((i + j).choose i : k) • comoduleAct (expCoact he) (toConv (lcoeff k (i + j))) v := by
    rw [← LinearMap.comp_apply (LinearMap.lTensor V _), ← LinearMap.lTensor_comp,
      LinearMap.comp_assoc, mul'_map_lcoeff, LinearMap.lTensor_smul, LinearMap.smul_apply, map_smul]
    rfl
  refine ((congrArg _ (comoduleAct_expCoact he j v)).trans ?_).trans h₁.symm
  rw [comoduleAct_expCoact, comoduleAct_expCoact, map_smul, ← Module.End.mul_apply, ← pow_add,
    smul_smul, smul_smul, ← Nat.add_choose_mul_factorial_mul_factorial i j]
  have h₂ (n : ℕ) : (n ! : k) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  have h₃ : ((i + j).choose j : k) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.choose_pos (Nat.le_add_left j i)).ne'
  congr 1
  rw [Nat.choose_symm_add]
  push_cast
  field_simp [h₂ i, h₂ j]

variable [CharZero k]

/-- The representation `t ↦ exp (t e)` of the additive group. -/
def expComodule : RightComodule k k[X] V where
  coact := expCoact he
  coassoc := LinearMap.ext (expCoact_coassoc he)
  coact_counit := LinearMap.ext fun v ↦ by
    rw [counit_eq_lcoeff]
    exact (comoduleAct_expCoact he 0 v).trans (by simp)

end Exponential

/-- Over a field of characteristic `0` an operator is the derivative of a representation of the
additive group if and only if it is locally nilpotent. -/
theorem exists_lieAction_additiveTangent_iff [CharZero k] (e : Module.End k V) :
    (∃ c : RightComodule k k[X] V, c.lieAction (additiveTangent k) = e) ↔
      ∀ v, ∃ N, (e ^ N) v = 0 :=
  ⟨fun ⟨c, hc⟩ ↦ hc ▸ exists_pow_lieAction_eq_zero c, fun he ↦ ⟨expComodule he,
    LinearMap.ext fun v ↦ (comoduleAct_expCoact he 1 v).trans (by simp)⟩⟩

end Additive

end ComplementaryLemmas.HarishChandraModules

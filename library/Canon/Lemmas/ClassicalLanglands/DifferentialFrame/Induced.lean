import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Induced modules over a ring of differential operators with a frame

A ring `D` with a differential frame is free as a right module over the functions on the monomials
of the frame. So `D ⊗[R] M` is the sum of copies of `M` indexed by the exponents. When `M` is a
`D`-module, its Spencer endomorphisms `P ⊗ m ↦ P ∂ᵢ ⊗ m - P ⊗ ∂ᵢ m` commute and are killed by the
action map to `M`.

## Main results

* `DifferentialFrame.rightBasis`: the monomials as a basis of the right module.
* `DifferentialFrame.spencerEnd`, `DifferentialFrame.spencerEnd_comm`: the Spencer endomorphisms.
-/

noncomputable section

open MvPolynomial TensorProduct

universe u

namespace DifferentialFrame

variable {R D : Type u} [CommRing R] [Ring D] {n : ℕ} (Φ : DifferentialFrame R D n)

/-- An additive map agreeing with the normal form up to lower order is bijective. -/
theorem bijective_of_sub_nf_mem (g : MvPolynomial (Fin n) R →+ D)
    (hg : ∀ d s, s ∈ polyLT R n (d + 1) → g s - Φ.nf s ∈ Φ.orderLT d) : Function.Bijective g := by
  refine ⟨(injective_iff_map_eq_zero g).2 fun s hs => ?_, fun P => ?_⟩
  · suffices ∀ d, s ∈ polyLT R n d → s = 0 from this _ (mem_polyLT_totalDegree s)
    intro d hd
    induction d with
    | zero => rwa [polyLT_zero, Submodule.mem_bot] at hd
    | succ d ih =>
      refine ih ?_
      have h := hg d s hd
      rw [hs, zero_sub, neg_mem_iff, mem_orderLT, AddEquiv.symm_apply_apply] at h
      exact h
  · obtain ⟨d, hP⟩ := Φ.exists_mem_orderLT P
    suffices ∀ d, ∀ P ∈ Φ.orderLT d, ∃ s, g s = P from this _ P hP
    intro d
    induction d with
    | zero =>
      intro P hP
      rw [orderLT_zero, AddSubgroup.mem_bot] at hP
      exact ⟨0, by rw [map_zero, hP]⟩
    | succ d ih =>
      intro P hP
      obtain ⟨s, hs, rfl⟩ := hP
      obtain ⟨t, ht⟩ := ih (Φ.nf s - g s) (by rw [← neg_sub]; exact neg_mem (hg d s hs))
      exact ⟨t + s, by rw [map_add, ht, sub_add_cancel]; rfl⟩

/-- The operator of a polynomial with the coefficients to the right of the monomials. -/
def rightNormalForm : MvPolynomial (Fin n) R →+ D :=
  (Finsupp.liftAddHom fun α : Fin n →₀ ℕ =>
    (AddMonoidHom.mulLeft (Φ.opMonomial α)).comp Φ.coeff.toAddMonoidHom).comp
    (MvPolynomial.basisMonomials (Fin n) R).repr.toLinearMap.toAddMonoidHom

/-- The right normal form of a monomial. -/
@[simp]
theorem rightNormalForm_monomial (α : Fin n →₀ ℕ) (c : R) :
    Φ.rightNormalForm (monomial α c) = Φ.opMonomial α * Φ.coeff c := by
  have h : (MvPolynomial.basisMonomials (Fin n) R).repr (monomial α c) = Finsupp.single α c := by
    rw [show monomial α c = c • MvPolynomial.basisMonomials (Fin n) R α by
      rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one], map_smul,
      Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one]
  simp [rightNormalForm, h]

/-- Right normal forms exhaust the operators, uniquely. -/
theorem rightNormalForm_bijective : Function.Bijective Φ.rightNormalForm :=
  Φ.bijective_of_sub_nf_mem _ fun d _ hs =>
    polyLT_induction (P := fun s => Φ.rightNormalForm s - Φ.nf s ∈ Φ.orderLT d)
      (by simp) (fun p q hp hq => by
        simpa [add_sub_add_comm] using add_mem hp hq)
      (fun α c hα => by
        rw [rightNormalForm_monomial, nf_monomial]
        refine Φ.commutator_coeff_mem ?_ c
        rw [← one_mul (Φ.opMonomial α), ← map_one Φ.coeff, ← nf_monomial]
        exact Φ.nf_mem_orderLT (monomial_mem_polyLT 1 hα)) hs

/-- The ring of operators as a right module over the functions. -/
def RightModule (_Φ : DifferentialFrame R D n) : Type u :=
  D

/-- An operator as an element of the right module. -/
def toRight : D ≃ Φ.RightModule :=
  Equiv.refl D

instance : AddCommGroup Φ.RightModule :=
  inferInstanceAs (AddCommGroup D)

/-- Operators act on the left. -/
instance : Module D Φ.RightModule :=
  inferInstanceAs (Module D D)

/-- Functions act on the right. -/
instance : Module R Φ.RightModule where
  smul r P := Φ.toRight (Φ.toRight.symm P * Φ.coeff r)
  one_smul P := show Φ.toRight.symm P * Φ.coeff 1 = Φ.toRight.symm P by rw [map_one, mul_one]
  mul_smul r s P := show Φ.toRight.symm P * Φ.coeff (r * s) =
      Φ.toRight.symm P * Φ.coeff s * Φ.coeff r by
    rw [mul_comm r s, map_mul, mul_assoc]
  smul_zero r := zero_mul (Φ.coeff r)
  smul_add r P Q := add_mul (Φ.toRight.symm P) (Φ.toRight.symm Q) (Φ.coeff r)
  add_smul r s P := show Φ.toRight.symm P * Φ.coeff (r + s) = _ by rw [map_add, mul_add]; rfl
  zero_smul P := show Φ.toRight.symm P * Φ.coeff 0 = (0 : D) by rw [map_zero, mul_zero]

/-- The right action is multiplication by functions on the right. -/
theorem smul_toRight (r : R) (P : D) : r • Φ.toRight P = Φ.toRight (P * Φ.coeff r) :=
  rfl

instance : SMulCommClass R D Φ.RightModule :=
  ⟨fun r P Q => mul_assoc P (Φ.toRight.symm Q) (Φ.coeff r)⟩

/-- Sums in the right module are those of operators. -/
theorem toRight_add (P Q : D) : Φ.toRight (P + Q) = Φ.toRight P + Φ.toRight Q :=
  rfl

/-- The monomials of the frame as a basis of the right module. -/
def rightBasis : Module.Basis (Fin n →₀ ℕ) R Φ.RightModule :=
  (MvPolynomial.basisMonomials (Fin n) R).map <| LinearEquiv.ofBijective
    { toFun := fun s => Φ.toRight (Φ.rightNormalForm s)
      map_add' := map_add Φ.rightNormalForm
      map_smul' := fun r s => by
        change Φ.toRight (Φ.rightNormalForm (r • s)) =
          Φ.toRight (Φ.rightNormalForm s * Φ.coeff r)
        congr 1
        induction s using MvPolynomial.induction_on' with
        | monomial α c =>
          rw [smul_monomial, rightNormalForm_monomial, rightNormalForm_monomial, smul_eq_mul,
            mul_comm r c, map_mul, mul_assoc]
        | add p q hp hq => rw [smul_add, map_add, map_add, hp, hq, add_mul] }
    Φ.rightNormalForm_bijective

/-- The basis vectors are the monomials. -/
theorem rightBasis_apply (α : Fin n →₀ ℕ) : Φ.rightBasis α = Φ.toRight (Φ.opMonomial α) := by
  change Φ.toRight (Φ.rightNormalForm (MvPolynomial.basisMonomials (Fin n) R α)) = _
  rw [coe_basisMonomials, rightNormalForm_monomial, map_one, mul_one]

section Induced

variable (M : Type u) [AddCommGroup M] [Module R M]

/-- The module induced from a module over the functions. -/
abbrev Induced : Type u :=
  Φ.RightModule ⊗[R] M

variable [Module D M] (hM : ∀ (r : R) (m : M), Φ.coeff r • m = r • m)

/-- The Spencer endomorphism, as an additive map. -/
def spencerAddHom (i : Fin n) : Φ.Induced M →+ Φ.Induced M :=
  liftAddHom
    (AddMonoidHom.mk'
      (fun P => AddMonoidHom.mk'
        (fun m => Φ.toRight (Φ.toRight.symm P * Φ.op i) ⊗ₜ[R] m - P ⊗ₜ[R] (Φ.op i • m))
        fun m m' => by rw [tmul_add, smul_add, tmul_add]; abel)
      fun P Q => AddMonoidHom.ext fun m => by
        obtain ⟨P, rfl⟩ := Φ.toRight.surjective P
        obtain ⟨Q, rfl⟩ := Φ.toRight.surjective Q
        simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, ← toRight_add,
          Equiv.symm_apply_apply, add_mul]
        simp only [toRight_add, add_tmul]
        abel)
    fun r P m => by
      obtain ⟨P, rfl⟩ := Φ.toRight.surjective P
      have h₁ : Φ.op i • r • m = r • Φ.op i • m + Φ.der i r • m := by
        rw [← hM r, smul_smul, Φ.op_coeff, add_smul, mul_smul, hM, hM]
      simp only [AddMonoidHom.mk'_apply, h₁, tmul_add, ← smul_tmul (R := R), smul_toRight,
        Equiv.symm_apply_apply, mul_assoc, Φ.op_coeff, mul_add, toRight_add, add_tmul]
      abel

/-- The Spencer endomorphism `P ⊗ m ↦ P ∂ᵢ ⊗ m - P ⊗ ∂ᵢ m`. -/
def spencerEnd (i : Fin n) : Φ.Induced M →ₗ[D] Φ.Induced M where
  toFun := Φ.spencerAddHom M hM i
  map_add' := map_add _
  map_smul' P x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul Q m =>
      change Φ.toRight ((P * Φ.toRight.symm Q) * Φ.op i) ⊗ₜ[R] m - (P • Q) ⊗ₜ[R] _ =
        P • (Φ.toRight (Φ.toRight.symm Q * Φ.op i) ⊗ₜ[R] m - Q ⊗ₜ[R] (Φ.op i • m))
      rw [smul_sub, TensorProduct.smul_tmul', TensorProduct.smul_tmul', mul_assoc]
      rfl
    | add x y hx hy =>
      simp only [RingHom.id_apply] at hx hy ⊢
      rw [smul_add, map_add, map_add, hx, hy, smul_add]

/-- The Spencer endomorphism on a pure tensor. -/
@[simp]
theorem spencerEnd_tmul (i : Fin n) (P : D) (m : M) :
    Φ.spencerEnd M hM i (Φ.toRight P ⊗ₜ[R] m) =
      Φ.toRight (P * Φ.op i) ⊗ₜ[R] m - Φ.toRight P ⊗ₜ[R] (Φ.op i • m) :=
  rfl

/-- The Spencer endomorphisms commute. -/
theorem spencerEnd_comm (i j : Fin n) :
    Φ.spencerEnd M hM i ∘ₗ Φ.spencerEnd M hM j = Φ.spencerEnd M hM j ∘ₗ Φ.spencerEnd M hM i := by
  refine LinearMap.ext fun x => ?_
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul P m =>
    obtain ⟨P, rfl⟩ := Φ.toRight.surjective P
    simp only [LinearMap.comp_apply, spencerEnd_tmul, map_sub, mul_assoc,
      (Φ.op_commute i j).eq, smul_smul]
    abel
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The action map of a module out of the induced one. -/
def actionMap : Φ.Induced M →ₗ[D] M where
  toFun := liftAddHom
    (AddMonoidHom.mk' (fun P => DistribSMul.toAddMonoidHom M (Φ.toRight.symm P))
      fun P Q => AddMonoidHom.ext fun m => add_smul (Φ.toRight.symm P) (Φ.toRight.symm Q) m)
    fun r P m => by
      change (Φ.toRight.symm P * Φ.coeff r) • m = Φ.toRight.symm P • (r • m)
      rw [mul_smul, hM]
  map_add' := map_add _
  map_smul' P x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul Q m => exact mul_smul P (Φ.toRight.symm Q) m
    | add x y hx hy =>
      simp only [RingHom.id_apply] at hx hy ⊢
      rw [smul_add, map_add, map_add, hx, hy, smul_add]

/-- The action map on a pure tensor. -/
@[simp]
theorem actionMap_tmul (P : D) (m : M) : Φ.actionMap M hM (Φ.toRight P ⊗ₜ[R] m) = P • m :=
  rfl

/-- The action map kills the Spencer endomorphisms. -/
theorem actionMap_comp_spencerEnd (i : Fin n) :
    Φ.actionMap M hM ∘ₗ Φ.spencerEnd M hM i = 0 := by
  refine LinearMap.ext fun x => ?_
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul P m =>
    obtain ⟨P, rfl⟩ := Φ.toRight.surjective P
    simp [mul_smul]
  | add x y hx hy => simp only [map_add, hx, hy]

omit [Module D M] in
/-- The induced module is the sum of copies of the coefficients indexed by the exponents. -/
theorem bijective_tmul_opMonomial : Function.Bijective
    (Finsupp.liftAddHom fun α : Fin n →₀ ℕ =>
      (TensorProduct.mk R Φ.RightModule M (Φ.toRight (Φ.opMonomial α))).toAddMonoidHom) := by
  convert (TensorProduct.equivFinsuppOfBasisLeft (N := M) Φ.rightBasis).symm.bijective using 1
  funext x
  rw [TensorProduct.equivFinsuppOfBasisLeft_symm_apply]
  simp [Finsupp.liftAddHom_apply, rightBasis_apply]
  rfl

end Induced

end DifferentialFrame

end

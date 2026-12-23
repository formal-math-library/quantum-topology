import Canon.DerivedGeometry.DG.DegreeZeroCycles
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Adjoining variables of degree zero to a commutative dg algebra

For a commutative dg algebra `B` and a type of variables `σ`, the algebra `B[x]` has the
coefficientwise grading and differential; the variables are central cycles of degree zero.

## Main definitions

* `CommDGAlgCat.adjoinVariables B σ`: the algebra `B[x]`.
* `CommDGAlgCat.toAdjoinVariables B σ`: the inclusion of `B`.
* `CommDGAlgCat.adjoinedVariable B σ i`: the variables, as cycles of degree zero.
-/

universe u v

open CategoryTheory DirectSum AddMonoidAlgebra

namespace CommDGAlgCat

variable {k : Type u} [CommRing k] (B : CommDGAlgCat.{v} k) (σ : Type)

/-- The underlying algebra of `B[x]`. -/
abbrev VariableExtension : Type v :=
  AddMonoidAlgebra B.obj.carrier (σ →₀ ℕ)

namespace VariableExtension

/-- The elements with all coefficients in degree `n`. -/
noncomputable def deg (n : ℤ) : Submodule k (VariableExtension B σ) where
  carrier := {p | ∀ e, p.coeff e ∈ B.obj.deg n}
  zero_mem' e := by simp
  add_mem' {p q} hp hq e := by simpa using add_mem (hp e) (hq e)
  smul_mem' c p hp e := by simpa using Submodule.smul_mem _ c (hp e)

variable {B σ}

theorem mem_deg {n : ℤ} {p : VariableExtension B σ} :
    p ∈ deg B σ n ↔ ∀ e, p.coeff e ∈ B.obj.deg n :=
  Iff.rfl

/-- A monomial has the degree of its coefficient. -/
theorem single_mem_deg {n : ℤ} {a : B.obj.carrier} (ha : a ∈ B.obj.deg n) (e : σ →₀ ℕ) :
    single e a ∈ deg B σ n := fun e' => by
  classical
  rw [coeff_single, Finsupp.single_apply]
  split_ifs <;> simp [ha]

/-- An element of degree `n` is a sum of monomials with coefficients in degree `n`. -/
theorem deg_induction {n : ℤ} {P : VariableExtension B σ → Prop} {p : VariableExtension B σ}
    (hp : p ∈ deg B σ n) (zero : P 0) (add : ∀ p q, P p → P q → P (p + q))
    (single : ∀ e a, a ∈ B.obj.deg n → P (single e a)) : P p := by
  rw [← sum_coeff_single p]
  exact Finset.sum_induction _ P add zero fun e _ => single e _ (hp e)

/-- A monomial of fixed exponent, on a homogeneous piece. -/
noncomputable def piece (e : σ →₀ ℕ) (n : ℤ) : B.obj.deg n →ₗ[k] deg B σ n where
  toFun a := ⟨single e a.1, single_mem_deg a.2 e⟩
  map_add' a b := Subtype.ext (single_add e a.1 b.1)
  map_smul' c a := Subtype.ext (smul_single c e a.1).symm

/-- The splitting of a monomial of fixed exponent. -/
noncomputable def splitAt (e : σ →₀ ℕ) : B.obj.carrier →ₗ[k] ⨁ n, deg B σ n :=
  (DirectSum.toModule k ℤ _ fun n => (lof k ℤ (fun n => deg B σ n) n).comp (piece e n)) ∘ₗ
    (decomposeLinearEquiv B.obj.deg).toLinearMap

theorem splitAt_coe (e : σ →₀ ℕ) {n : ℤ} (a : B.obj.deg n) :
    splitAt e a.1 = lof k ℤ (fun n => deg B σ n) n (piece e n a) := by
  simp only [splitAt, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    decomposeLinearEquiv_apply, DirectSum.decompose_coe, ← lof_eq_of k, DirectSum.toModule_lof]

/-- The splitting of an element into homogeneous parts. -/
noncomputable def split : VariableExtension B σ →+ ⨁ n, deg B σ n where
  toFun p := p.coeff.sum fun e a => splitAt e a
  map_zero' := by simp
  map_add' p q := by
    rw [AddMonoidAlgebra.coeff_add]
    exact Finsupp.sum_add_index' (fun e => map_zero _) fun e a b => map_add _ a b

theorem split_single (e : σ →₀ ℕ) (a : B.obj.carrier) : split (single e a) = splitAt e a := by
  show (single e a).coeff.sum _ = _
  rw [coeff_single]
  exact Finsupp.sum_single_index (map_zero _)

/-- The homogeneous parts of a monomial add up to it. -/
theorem coe_splitAt (e : σ →₀ ℕ) (a : B.obj.carrier) :
    DirectSum.coeAddMonoidHom (deg B σ) (splitAt e a) = single e a := by
  induction a using DirectSum.Decomposition.inductionOn B.obj.deg with
  | zero => rw [map_zero, map_zero, single_zero]
  | add a a' ha ha' => rw [map_add, map_add, ha, ha', ← single_add]
  | @homogeneous i a => rw [splitAt_coe, lof_eq_of, DirectSum.coeAddMonoidHom_of]; rfl

/-- The homogeneous parts add up to the element. -/
theorem coe_split (p : VariableExtension B σ) :
    DirectSum.coeAddMonoidHom (deg B σ) (split p) = p := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero, map_zero]
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | single e a => rw [split_single, coe_splitAt]

/-- A homogeneous element is its only part. -/
theorem split_coe {n : ℤ} (p : deg B σ n) : split p.1 = lof k ℤ (fun n => deg B σ n) n p := by
  obtain ⟨p, hp⟩ := p
  suffices ∃ h : p ∈ deg B σ n, split p = lof k ℤ (fun n => deg B σ n) n ⟨p, h⟩ from this.2
  refine deg_induction
    (P := fun p => ∃ h : p ∈ deg B σ n, split p = lof k ℤ (fun n => deg B σ n) n ⟨p, h⟩)
    hp ⟨zero_mem _, ?_⟩ ?_ fun e a ha => ⟨single_mem_deg ha e, ?_⟩
  · rw [map_zero]
    exact (map_zero (lof k ℤ (fun n => deg B σ n) n)).symm
  · rintro p q ⟨hp, ep⟩ ⟨hq, eq⟩
    exact ⟨add_mem hp hq, by rw [map_add, ep, eq, ← map_add]; rfl⟩
  · rw [split_single, splitAt_coe e ⟨a, ha⟩]
    rfl

noncomputable instance gradedMonoid : SetLike.GradedMonoid (deg B σ) where
  one_mem := single_mem_deg (SetLike.one_mem_graded B.obj.deg) 0
  mul_mem m n p q hp hq := by
    refine deg_induction (P := fun p => p * q ∈ deg B σ (m + n)) hp (by simp)
      (fun p p' h h' => by rw [add_mul]; exact add_mem h h') fun e a ha => ?_
    refine deg_induction (P := fun q => single e a * q ∈ deg B σ (m + n)) hq (by simp)
      (fun q q' h h' => by rw [mul_add]; exact add_mem h h') fun e' b hb => ?_
    rw [single_mul_single]
    exact single_mem_deg (SetLike.mul_mem_graded ha hb) _

noncomputable instance gradedAlgebra : GradedAlgebra (deg B σ) :=
  { gradedMonoid (B := B) (σ := σ) with
    decompose' := split
    left_inv := coe_split
    right_inv := fun x => by
      induction x using DirectSum.induction_on with
      | zero => exact (congrArg _ (map_zero _)).trans (map_zero _)
      | add x y hx hy => rw [map_add, map_add, hx, hy]
      | of n x => rw [DirectSum.coeAddMonoidHom_of, split_coe, lof_eq_of] }

variable (B σ)

/-- The coefficientwise differential. -/
noncomputable def d : VariableExtension B σ →ₗ[k] VariableExtension B σ where
  toFun p := .ofCoeff (p.coeff.mapRange B.obj.d (map_zero _))
  map_add' p q := by ext e; simp
  map_smul' c p := by ext e; simp

variable {B σ}

@[simp] theorem coeff_d (p : VariableExtension B σ) (e : σ →₀ ℕ) :
    (d B σ p).coeff e = B.obj.d (p.coeff e) := by
  simp [d]

theorem d_single (e : σ →₀ ℕ) (a : B.obj.carrier) : d B σ (single e a) = single e (B.obj.d a) := by
  classical
  ext e'
  simp only [coeff_d, coeff_single, Finsupp.single_apply]
  split_ifs <;> simp

/-- The differential lowers the degree by one. -/
theorem d_mem_deg {n : ℤ} {p : VariableExtension B σ} (hp : p ∈ deg B σ n) :
    d B σ p ∈ deg B σ (n - 1) := fun e => by
  rw [coeff_d]
  exact B.obj.d_mem (hp e)

/-- The Leibniz rule. -/
theorem d_mul {m : ℤ} {p : VariableExtension B σ} (q : VariableExtension B σ)
    (hp : p ∈ deg B σ m) :
    d B σ (p * q) = d B σ p * q + (m.negOnePow : ℤ) • (p * d B σ q) := by
  refine deg_induction (P := fun p => d B σ (p * q) = d B σ p * q + (m.negOnePow : ℤ) • (p * d B σ q))
    hp (by simp) (fun p p' h h' => ?_) fun e a ha => ?_
  · rw [add_mul, map_add, h, h', map_add, add_mul, add_mul, smul_add]
    abel
  induction q using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add q q' h h' =>
    rw [mul_add, map_add, h, h', map_add, mul_add, mul_add, smul_add]
    abel
  | single e' b =>
    rw [single_mul_single, d_single, d_single, d_single, single_mul_single, single_mul_single,
      B.obj.d_mul b ha, single_add, smul_single]

/-- Graded commutativity. -/
theorem mul_comm_deg {m n : ℤ} {p q : VariableExtension B σ} (hp : p ∈ deg B σ m)
    (hq : q ∈ deg B σ n) : p * q = ((m * n).negOnePow : ℤ) • (q * p) := by
  refine deg_induction (P := fun p => p * q = ((m * n).negOnePow : ℤ) • (q * p)) hp (by simp)
    (fun p p' h h' => by rw [add_mul, mul_add, h, h', smul_add]) fun e a ha => ?_
  refine deg_induction (P := fun q => single e a * q = ((m * n).negOnePow : ℤ) • (q * single e a))
    hq (by simp) (fun q q' h h' => by rw [add_mul, mul_add, h, h', smul_add]) fun e' b hb => ?_
  rw [single_mul_single, single_mul_single, smul_single, add_comm, B.property ha hb]

end VariableExtension

/-- The commutative dg algebra `B[x]` on variables of degree zero with vanishing differential. -/
noncomputable def adjoinVariables : CommDGAlgCat.{v} k where
  obj :=
    { carrier := VariableExtension B σ
      deg := VariableExtension.deg B σ
      d := VariableExtension.d B σ
      d_mem := VariableExtension.d_mem_deg
      d_d := fun p => AddMonoidAlgebra.ext (Finsupp.ext fun e => by simp [B.obj.d_d])
      d_mul := VariableExtension.d_mul }
  property := VariableExtension.mul_comm_deg

/-- The inclusion of `B` into `B[x]`. -/
noncomputable def toAdjoinVariables : B ⟶ adjoinVariables B σ :=
  ObjectProperty.homMk
    { toAlgHom := AddMonoidAlgebra.singleZeroAlgHom
      map_mem := fun ha => VariableExtension.single_mem_deg ha 0
      map_d := fun a => (VariableExtension.d_single (0 : σ →₀ ℕ) a).symm }

/-- A variable, as a cycle of degree zero. -/
noncomputable def adjoinedVariable (i : σ) : zeroCycles (adjoinVariables B σ) :=
  ⟨(single (Finsupp.single i 1) 1 : VariableExtension B σ),
    VariableExtension.single_mem_deg (SetLike.one_mem_graded B.obj.deg) _, by
      show VariableExtension.d B σ _ = 0
      rw [VariableExtension.d_single, DGAlgCat.d_unit, single_zero]⟩

/-- The map from polynomials over the cycles of degree zero to those of `B[x]`. -/
noncomputable def polynomialCycle :
    MvPolynomial σ (zeroCycles B) →+* zeroCycles (adjoinVariables B σ) :=
  MvPolynomial.eval₂Hom (zeroCyclesMap (toAdjoinVariables B σ)).toRingHom (adjoinedVariable B σ)

/-- A monomial cycle is the monomial. -/
theorem polynomialCycle_monomial (e : σ →₀ ℕ) (c : zeroCycles B) :
    ((polynomialCycle B σ (MvPolynomial.monomial e c)).1 : VariableExtension B σ) =
      single e c.1 := by
  have hpow : ∀ (i : σ) (r : ℕ),
      (((adjoinedVariable B σ i) ^ r : zeroCycles (adjoinVariables B σ)).1 :
        VariableExtension B σ) = single (Finsupp.single i r) 1 := by
    intro i r
    induction r with
    | zero => simp; rfl
    | succ r ih =>
      rw [pow_succ, Subalgebra.coe_mul]
      refine (congrArg (· * (adjoinedVariable B σ i).1) ih).trans ?_
      exact (AddMonoidAlgebra.single_mul_single (R := B.obj.carrier) (Finsupp.single i r)
        (Finsupp.single i 1) 1 1).trans (by rw [← Finsupp.single_add, one_mul])
  induction e using Finsupp.induction generalizing c with
  | zero =>
    rw [← MvPolynomial.C_apply, polynomialCycle, MvPolynomial.eval₂Hom_C]
    rfl
  | single_add i r e _ _ ih =>
    rw [MvPolynomial.monomial_single_add, map_mul, map_pow, polynomialCycle,
      MvPolynomial.eval₂Hom_X', Subalgebra.coe_mul]
    refine (congrArg₂ (· * ·) (hpow i r) (ih c)).trans ?_
    exact (AddMonoidAlgebra.single_mul_single (R := B.obj.carrier) (Finsupp.single i r) e 1
      c.1).trans (by rw [one_mul])

end CommDGAlgCat

/-
Members and non-members of the lower global basis of the negative part in rank two.
-/
import Canon.Crystal.GlobalBasis
import Canon.Lemmas.Crystal.RootFormGlobal
import Canon.Lemmas.Crystal.Global.RationalStrings
import Canon.Lemmas.Crystal.Infinity
import Canon.Lemmas.Crystal.Loop.Output
import Canon.Lemmas.QuantumGroup.IntegrableForm
import Canon.Lemmas.Crystal.InfinityImage
import Canon.Lemmas.Crystal.HighestWeightImage
import Canon.Lemmas.Crystal.GlobalImage

/-!
# The lower global basis in rank two

For two different indices `i`, `j` of any Cartan datum the products `θ_i^(a) θ_j^(b)` of divided
powers are members of the lower global basis of the negative part `f`: they are the monomials
`f̃_i^a f̃_j^b 1`, they are fixed by the bar involution, and their classes modulo `q L(∞)` are not
zero.

In type `A₂` the quantum Serre relation reads `θ_0 θ_1 θ_0 = θ_0^(2) θ_1 + θ_1 θ_0^(2)`.  Both
summands are members of the lower global basis, with different classes in `B(∞)`, and so the
bar-invariant element `θ_0 θ_1 θ_0` of the integral form and of `L(∞)` is not a member: its class
is a sum of two members of `B(∞)`.

## Main results

* `QuantumGroup.LusztigAlgebraB.dividedPower_mul_dividedPower_mem_globalBasis`
* `QuantumGroup.LusztigAlgebraB.typeA_two_mk_dividedPower_mul_theta_ne`
* `QuantumGroup.LusztigAlgebraB.typeA_two_theta_mul_theta_mul_theta_not_mem_globalBasis`
-/

namespace Crystal

variable {M : Type*} [AddCommGroup M] [Module ℚ M]

/-- In a set that is linearly independent over `ℚ`, the sum of two different members is not a
member. -/
theorem add_not_mem_of_linearIndependent {B : Set M}
    (hB : LinearIndependent ℚ (fun b : B => (b : M))) {b₁ b₂ : M} (h₁ : b₁ ∈ B) (h₂ : b₂ ∈ B)
    (hne : b₁ ≠ b₂) : b₁ + b₂ ∉ B := by
  classical
  intro h₃
  have hl := linearIndependent_iff.mp hB
    (Finsupp.single ⟨b₁, h₁⟩ 1 + Finsupp.single ⟨b₂, h₂⟩ 1 - Finsupp.single ⟨b₁ + b₂, h₃⟩ 1)
    (by
      rw [map_sub, map_add, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
        Finsupp.linearCombination_single, one_smul, one_smul, one_smul, sub_self])
  have e₁ := DFunLike.congr_fun hl ⟨b₁, h₁⟩
  have e₂ := DFunLike.congr_fun hl ⟨b₂, h₂⟩
  have n₁₂ : (⟨b₂, h₂⟩ : B) ≠ ⟨b₁, h₁⟩ := fun h => hne (congrArg Subtype.val h).symm
  have n₂₁ : (⟨b₁, h₁⟩ : B) ≠ ⟨b₂, h₂⟩ := fun h => hne (congrArg Subtype.val h)
  rw [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne n₁₂.symm, Finsupp.zero_apply] at e₁
  rw [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne n₂₁.symm, Finsupp.zero_apply] at e₂
  by_cases c₁ : (⟨b₁ + b₂, h₃⟩ : B) = ⟨b₁, h₁⟩
  · by_cases c₂ : (⟨b₁ + b₂, h₃⟩ : B) = ⟨b₂, h₂⟩
    · exact n₂₁ (c₁.symm.trans c₂)
    · rw [Finsupp.single_eq_of_ne (Ne.symm c₂)] at e₂
      norm_num at e₂
  · rw [Finsupp.single_eq_of_ne (Ne.symm c₁)] at e₁
    norm_num at e₁

end Crystal

namespace QuantumGroup

open scoped Pointwise

namespace LusztigAlgebraB

variable {I : Type*} (C : CartanDatum I)

/-- The monomial of the word `i, …, i, w` with `a` letters `i` in front is `f̃_i^a` of the
monomial of `w`. -/
theorem mono_replicate_append (i : I) (a : ℕ) (w : List I) :
    mono C (List.replicate a i ++ w) = (kashiwaraF C i ^ a) (mono C w) := by
  induction a with
  | zero => rw [List.replicate_zero, List.nil_append, pow_zero, Module.End.one_apply]
  | succ a ih =>
    rw [List.replicate_succ, List.cons_append, mono_cons, ih, pow_succ', Module.End.mul_apply]

/-- For `j ≠ i` the product `θ_i^(a) θ_j^(b)` of divided powers is the monomial
`f̃_i^a f̃_j^b 1`. -/
theorem mono_replicate_append_replicate {i j : I} (h : j ≠ i) (a b : ℕ) :
    mono C (List.replicate a i ++ List.replicate b j) =
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i) a *
        dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d j) (theta C j)
          b := by
  have hb : mono C (List.replicate b j) =
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d j) (theta C j) b :=
    kashiwaraF_monomial_replicate C j b
  rw [mono_replicate_append, hb,
    kashiwaraF_pow_apply_of_der_eq_zero C i a (der_dividedPower_theta_of_ne C h b)]

/-- `ẽ_i^a (θ_i^(a) u) = u` when `e'_i (u) = 0`. -/
theorem kashiwaraE_pow_dividedPower_mul (i : I) (a : ℕ) {u : LusztigAlgebraB C}
    (hu : der C i u = 0) :
    (kashiwaraE C i ^ a)
        (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i) a *
          u) = u := by
  induction a with
  | zero => rw [pow_zero, Module.End.one_apply, dividedPower_theta_zero, one_mul]
  | succ a ih =>
    rw [pow_succ, Module.End.mul_apply, kashiwaraE_dividedPower_succ_mul C i a hu, ih]

end LusztigAlgebraB

namespace IntegrableModule.RootForm

variable {I : Type*} {C : CartanDatum I}

/-- For `j ≠ i` the product `θ_i^(a) θ_j^(b)` does not lie in `q L(∞)`: the operator
`ẽ_j^b ẽ_i^a` sends it to `1`. -/
theorem LoopOutput.dividedPower_mul_dividedPower_not_mem_X_smul (h : LoopOutput C) {i j : I}
    (hij : j ≠ i) (a b : ℕ) :
    dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (LusztigAlgebraB.theta C i) a *
        dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d j)
          (LusztigAlgebraB.theta C j) b ∉
      (RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C := by
  intro hx
  have hpow : ∀ (k : I) (c : ℕ) (x : LusztigAlgebraB C),
      x ∈ (RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C →
      (LusztigAlgebraB.kashiwaraE C k ^ c) x ∈
        (RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C := by
    intro k c x hx
    induction c with
    | zero => rwa [pow_zero, Module.End.one_apply]
    | succ c ih =>
      rw [pow_succ', Module.End.mul_apply]
      exact h.kashiwaraE_mem_X_smul k ih
  have h1 := hpow j b _ (hpow i a _ hx)
  rw [LusztigAlgebraB.kashiwaraE_pow_dividedPower_mul C i a
    (LusztigAlgebraB.der_dividedPower_theta_of_ne C hij b)] at h1
  have h2 := LusztigAlgebraB.kashiwaraE_pow_dividedPower_mul C j b (LusztigAlgebraB.der_one C j)
  rw [mul_one] at h2
  rw [h2] at h1
  exact LusztigAlgebraB.one_not_mem_smul_monomialSpan C h1

end IntegrableModule.RootForm

namespace LusztigAlgebraB

variable {I : Type*} (C : CartanDatum I)

/-- For `j ≠ i` the class of `θ_i^(a) θ_j^(b)` modulo `q L(∞)` is a member of `B(∞)`. -/
theorem mk_dividedPower_mul_dividedPower_mem_crystalImage {i j : I} (h : j ≠ i) (a b : ℕ) :
    (Submodule.Quotient.mk
        (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i) a *
          dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d j) (theta C j)
            b) :
      LusztigAlgebraB C ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C) ∈ crystalImage C :=
  (mk_mem_crystalImage_iff C).mpr
    ⟨(IntegrableModule.RootForm.loopOutput C).dividedPower_mul_dividedPower_not_mem_X_smul h a b,
      List.replicate a i ++ List.replicate b j, by
        rw [mono_replicate_append_replicate C h, sub_self]
        exact zero_mem _⟩

/-- **Rank two members of the lower global basis.**  For two different indices `i`, `j` the
products `θ_i^(a) θ_j^(b)` of divided powers belong to the lower global basis of the negative
part. -/
theorem dividedPower_mul_dividedPower_mem_globalBasis {i j : I} (h : j ≠ i) (a b : ℕ) :
    dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i) a *
        dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d j) (theta C j) b ∈
      globalBasis C := by
  refine (mem_globalBasis_iff C).mpr
    ⟨mul_mem (Algebra.subset_adjoin ⟨i, a, rfl⟩) (Algebra.subset_adjoin ⟨j, b, rfl⟩), ?_, ?_,
      mk_dividedPower_mul_dividedPower_mem_crystalImage C h a b⟩
  · rw [← mono_replicate_append_replicate C h]
    exact mono_mem_crystalLattice C _
  · rw [map_mul, bar_dividedPower_theta, bar_dividedPower_theta]

/-- For two different indices `i`, `j` the product `θ_i θ_j` belongs to the lower global basis
of the negative part. -/
theorem theta_mul_theta_mem_globalBasis {i j : I} (h : j ≠ i) :
    theta C i * theta C j ∈ globalBasis C := by
  have h1 := dividedPower_mul_dividedPower_mem_globalBasis C h 1 1
  rwa [dividedPower_theta_one, dividedPower_theta_one] at h1

/-! ### Type `A₂` -/

/-- In type `A₂` the monomials `f̃_0 f̃_0 f̃_1 1` and `f̃_1 f̃_0 f̃_0 1` are not congruent modulo
`q L(∞)`: the operator `ẽ_1 ẽ_0 ẽ_0` sends their difference to `1` modulo `q L(∞)`. -/
theorem typeA_two_mono_sub_not_mem :
    mono (CartanDatum.typeA 2) [0, 0, 1] - mono (CartanDatum.typeA 2) [1, 0, 0] ∉
      (RatFunc.X : RatFunc ℚ) • crystalLattice (CartanDatum.typeA 2) := by
  intro hx
  have h := IntegrableModule.RootForm.loopOutput (CartanDatum.typeA 2)
  have h01 : (1 : Fin 2) ≠ 0 := by decide
  -- replace `f̃_1 f̃_0 f̃_0 1` by `f̃_0 f̃_1 f̃_0 1`
  have hsub : mono (CartanDatum.typeA 2) [0, 1, 0] - mono (CartanDatum.typeA 2) [1, 0, 0] ∈
      (RatFunc.X : RatFunc ℚ) • crystalLattice (CartanDatum.typeA 2) := by
    rw [mono_cons, mono_cons, mono_cons, mono_nil, mono_cons, mono_cons, mono_cons, mono_nil]
    exact (Submodule.Quotient.eq _).mp typeA_two_mk_kashiwaraF_monomial_eq
  have h1 := sub_mem hx hsub
  rw [sub_sub_sub_cancel_right] at h1
  -- apply `ẽ_0` twice
  have h2 := h.kashiwaraE_mem_X_smul 0 h1
  rw [map_sub, mono_cons _ 0 [0, 1], mono_cons _ 0 [1, 0], kashiwaraE_kashiwaraF_apply,
    kashiwaraE_kashiwaraF_apply] at h2
  have h3 := h.kashiwaraE_mem_X_smul 0 h2
  have e10 : mono (CartanDatum.typeA 2) [1, 0] =
      theta (CartanDatum.typeA 2) 1 * theta (CartanDatum.typeA 2) 0 := by
    rw [mono_cons, mono_cons, mono_nil]
    exact kashiwaraF_kashiwaraF_one_of_ne (CartanDatum.typeA 2) (i := 1) (j := 0) (by decide)
  have e1 : mono (CartanDatum.typeA 2) [1] = theta (CartanDatum.typeA 2) 1 := by
    rw [mono_cons, mono_nil, kashiwaraF_one]
  rw [map_sub, mono_cons _ 0 [1], kashiwaraE_kashiwaraF_apply, e10,
    kashiwaraE_theta_mul_theta_of_ne' (CartanDatum.typeA 2) h01, typeA_two_pairing_zero_one,
    neg_neg, zpow_one, e1] at h3
  -- `q θ_1` lies in `q L(∞)`, hence so does `θ_1`
  have h4 : (RatFunc.X : RatFunc ℚ) • theta (CartanDatum.typeA 2) 1 ∈
      (RatFunc.X : RatFunc ℚ) • crystalLattice (CartanDatum.typeA 2) := by
    refine Submodule.smul_mem_pointwise_smul _ _ _ ?_
    rw [← e1]
    exact mono_mem_crystalLattice _ _
  have h5 := add_mem h3 h4
  rw [sub_add_cancel] at h5
  -- apply `ẽ_1`
  have h6 := h.kashiwaraE_mem_X_smul 1 h5
  rw [kashiwaraE_theta] at h6
  exact one_not_mem_smul_monomialSpan (CartanDatum.typeA 2) h6

/-- In type `A₂`: `θ_0^(2) θ_1` is the monomial `f̃_0 f̃_0 f̃_1 1`. -/
theorem typeA_two_mono_zero_zero_one :
    mono (CartanDatum.typeA 2) [0, 0, 1] =
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (theta (CartanDatum.typeA 2) 0) 2 * theta (CartanDatum.typeA 2) 1 := by
  have h := mono_replicate_append_replicate (CartanDatum.typeA 2) (i := 0) (j := 1) (by decide)
    2 1
  have hd : (CartanDatum.typeA 2).d 0 = 1 := rfl
  rw [dividedPower_theta_one, hd, pow_one] at h
  exact h

/-- In type `A₂`: `θ_1 θ_0^(2)` is the monomial `f̃_1 f̃_0 f̃_0 1`. -/
theorem typeA_two_mono_one_zero_zero :
    mono (CartanDatum.typeA 2) [1, 0, 0] =
      theta (CartanDatum.typeA 2) 1 *
        dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          (theta (CartanDatum.typeA 2) 0) 2 := by
  have h := mono_replicate_append_replicate (CartanDatum.typeA 2) (i := 1) (j := 0) (by decide)
    1 2
  have hd : (CartanDatum.typeA 2).d 0 = 1 := rfl
  rw [dividedPower_theta_one, hd, pow_one] at h
  exact h

/-- In type `A₂` the element `θ_0^(2) θ_1` belongs to the lower global basis. -/
theorem typeA_two_dividedPower_mul_theta_mem_globalBasis :
    dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (theta (CartanDatum.typeA 2) 0) 2 * theta (CartanDatum.typeA 2) 1 ∈
      globalBasis (CartanDatum.typeA 2) := by
  have h := dividedPower_mul_dividedPower_mem_globalBasis (CartanDatum.typeA 2) (i := 0) (j := 1)
    (by decide) 2 1
  have hd : (CartanDatum.typeA 2).d 0 = 1 := rfl
  rw [dividedPower_theta_one, hd, pow_one] at h
  exact h

/-- In type `A₂` the element `θ_1 θ_0^(2)` belongs to the lower global basis. -/
theorem typeA_two_theta_mul_dividedPower_mem_globalBasis :
    theta (CartanDatum.typeA 2) 1 *
        dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          (theta (CartanDatum.typeA 2) 0) 2 ∈
      globalBasis (CartanDatum.typeA 2) := by
  have h := dividedPower_mul_dividedPower_mem_globalBasis (CartanDatum.typeA 2) (i := 1) (j := 0)
    (by decide) 1 2
  have hd : (CartanDatum.typeA 2).d 0 = 1 := rfl
  rw [dividedPower_theta_one, hd, pow_one] at h
  exact h

/-- In type `A₂` the members `θ_0^(2) θ_1` and `θ_1 θ_0^(2)` of the lower global basis have
different classes modulo `q L(∞)`. -/
theorem typeA_two_mk_dividedPower_mul_theta_ne :
    (Submodule.Quotient.mk
        (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          (theta (CartanDatum.typeA 2) 0) 2 * theta (CartanDatum.typeA 2) 1) :
      LusztigAlgebraB (CartanDatum.typeA 2) ⧸
        (RatFunc.X : RatFunc ℚ) • crystalLattice (CartanDatum.typeA 2)) ≠
      Submodule.Quotient.mk
        (theta (CartanDatum.typeA 2) 1 *
          dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
            (theta (CartanDatum.typeA 2) 0) 2) := by
  intro h
  rw [Submodule.Quotient.eq, ← typeA_two_mono_zero_zero_one, ← typeA_two_mono_one_zero_zero] at h
  exact typeA_two_mono_sub_not_mem h

/-- In type `A₂` the monomial `f̃_0 f̃_1 f̃_0 1` has the class modulo `q L(∞)` of the member
`θ_1 θ_0^(2)` of the lower global basis, without being equal to it. -/
theorem typeA_two_mk_kashiwaraF_monomial_eq_mk :
    (Submodule.Quotient.mk (kashiwaraF (CartanDatum.typeA 2) 0
          (kashiwaraF (CartanDatum.typeA 2) 1 (kashiwaraF (CartanDatum.typeA 2) 0 1))) :
        LusztigAlgebraB (CartanDatum.typeA 2) ⧸
          (RatFunc.X : RatFunc ℚ) • crystalLattice (CartanDatum.typeA 2)) =
        Submodule.Quotient.mk
          (theta (CartanDatum.typeA 2) 1 *
            dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
              (theta (CartanDatum.typeA 2) 0) 2) ∧
      kashiwaraF (CartanDatum.typeA 2) 0
          (kashiwaraF (CartanDatum.typeA 2) 1 (kashiwaraF (CartanDatum.typeA 2) 0 1)) ≠
        theta (CartanDatum.typeA 2) 1 *
          dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
            (theta (CartanDatum.typeA 2) 0) 2 := by
  have e : kashiwaraF (CartanDatum.typeA 2) 1
      (kashiwaraF (CartanDatum.typeA 2) 0 (kashiwaraF (CartanDatum.typeA 2) 0 1)) =
      theta (CartanDatum.typeA 2) 1 *
        dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          (theta (CartanDatum.typeA 2) 0) 2 := by
    rw [← typeA_two_mono_one_zero_zero, mono_cons, mono_cons, mono_cons, mono_nil]
  rw [← e]
  exact ⟨typeA_two_mk_kashiwaraF_monomial_eq, typeA_two_kashiwaraF_monomial_ne⟩

/-- In type `A₂` the element `θ_0 θ_1 θ_0` lies in the form over `ℚ[q, q⁻¹]` and in `L(∞)` and
is fixed by the bar involution. -/
theorem typeA_two_theta_mul_theta_mul_theta_mem :
    theta (CartanDatum.typeA 2) 0 * theta (CartanDatum.typeA 2) 1 *
          theta (CartanDatum.typeA 2) 0 ∈ rationalForm (CartanDatum.typeA 2) ∧
      theta (CartanDatum.typeA 2) 0 * theta (CartanDatum.typeA 2) 1 *
          theta (CartanDatum.typeA 2) 0 ∈ crystalLattice (CartanDatum.typeA 2) ∧
      bar (CartanDatum.typeA 2) (theta (CartanDatum.typeA 2) 0 * theta (CartanDatum.typeA 2) 1 *
          theta (CartanDatum.typeA 2) 0) =
        theta (CartanDatum.typeA 2) 0 * theta (CartanDatum.typeA 2) 1 *
          theta (CartanDatum.typeA 2) 0 := by
  have ht : ∀ i, theta (CartanDatum.typeA 2) i ∈ rationalForm (CartanDatum.typeA 2) := by
    intro i
    have h := (Algebra.subset_adjoin ⟨i, 1, rfl⟩ :
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^
        (CartanDatum.typeA 2).d i) (theta (CartanDatum.typeA 2) i) 1 ∈
        rationalForm (CartanDatum.typeA 2))
    rwa [dividedPower_theta_one] at h
  refine ⟨mul_mem (mul_mem (ht 0) (ht 1)) (ht 0), ?_, ?_⟩
  · rw [typeA_two_theta_mul_theta_mul_theta, ← typeA_two_mono_zero_zero_one,
      ← typeA_two_mono_one_zero_zero]
    exact add_mem (mono_mem_crystalLattice _ _) (mono_mem_crystalLattice _ _)
  · rw [map_mul, map_mul, bar_theta, bar_theta]

/-- **The Serre sum is not a member.**  In type `A₂` the element
`θ_0 θ_1 θ_0 = θ_0^(2) θ_1 + θ_1 θ_0^(2)` does not belong to the lower global basis: its class
modulo `q L(∞)` is the sum of two different members of `B(∞)`, and `B(∞)` is linearly
independent. -/
theorem typeA_two_theta_mul_theta_mul_theta_not_mem_globalBasis :
    theta (CartanDatum.typeA 2) 0 * theta (CartanDatum.typeA 2) 1 *
        theta (CartanDatum.typeA 2) 0 ∉ globalBasis (CartanDatum.typeA 2) := by
  intro hmem
  have h := mk_mem_crystalImage_of_mem_globalBasis hmem
  rw [typeA_two_theta_mul_theta_mul_theta, Submodule.Quotient.mk_add] at h
  exact Crystal.add_not_mem_of_linearIndependent
    (IntegrableModule.RootForm.loopOutput (CartanDatum.typeA 2)).basis_indep
    (mk_mem_crystalImage_of_mem_globalBasis typeA_two_dividedPower_mul_theta_mem_globalBasis)
    (mk_mem_crystalImage_of_mem_globalBasis typeA_two_theta_mul_dividedPower_mem_globalBasis)
    typeA_two_mk_dividedPower_mul_theta_ne h

end LusztigAlgebraB

end QuantumGroup

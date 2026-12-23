import Canon.RingTheory.HopfAlgebra.Weak.Basic
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.StdBasis

/-!
# The weak Hopf algebra of a finite group acting on a finite set

Let `G` be a finite group acting on a finite set `X`. The functions on `G` with values in the
matrices over `X` have the matrix units `e_g(x, y)` as a basis; the comultiplication sends
`e_g(x, y)` to the sum of the `e_h(x, y) ⊗ e_{h⁻¹g}(h⁻¹x, h⁻¹y)` over `h` in `G`.
-/

open Coalgebra TensorProduct WeakHopfAlgebra

namespace ComplementaryLemmas.WeakHopf

section Units

variable {G X R : Type*} [DecidableEq G] [DecidableEq X] [CommSemiring R]

/-- The matrix unit `e_g(x, y)`: at `g` the matrix with entry `1` at `(x, y)`, elsewhere zero. -/
def matrixUnit (R : Type*) [CommSemiring R] (g : G) (x y : X) : G → Matrix X X R :=
  Pi.single g (Matrix.single x y 1)

theorem matrixUnit_apply (g h : G) (x y : X) :
    matrixUnit R g x y h = if h = g then Matrix.single x y 1 else 0 := by
  rw [matrixUnit, Pi.single_apply]

variable [Fintype G] [Fintype X]

/-- Linear maps that agree on the matrix units are equal. -/
theorem hom_ext {M : Type*} [AddCommMonoid M] [Module R M] {φ ψ : (G → Matrix X X R) →ₗ[R] M}
    (h : ∀ g x y, φ (matrixUnit R g x y) = ψ (matrixUnit R g x y)) : φ = ψ := by
  refine LinearMap.pi_ext' fun g => Matrix.ext_linearMap R fun x y => LinearMap.ext_ring ?_
  exact h g x y

/-- The linear map with given values on the matrix units. -/
noncomputable def lift {M : Type*} [AddCommMonoid M] [Module R M] (v : G → X → X → M) :
    (G → Matrix X X R) →ₗ[R] M :=
  ∑ g, ∑ x, ∑ y, (Matrix.entryLinearMap R R x y ∘ₗ LinearMap.proj g).smulRight (v g x y)

omit [DecidableEq G] [DecidableEq X] in
theorem lift_apply {M : Type*} [AddCommMonoid M] [Module R M] (v : G → X → X → M)
    (f : G → Matrix X X R) : lift v f = ∑ g, ∑ x, ∑ y, f g x y • v g x y := by
  simp only [lift, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, Matrix.entryLinearMap_apply]

@[simp]
theorem lift_matrixUnit {M : Type*} [AddCommMonoid M] [Module R M] (v : G → X → X → M) (g : G)
    (x y : X) : lift v (matrixUnit R g x y) = v g x y := by
  rw [lift_apply, Finset.sum_eq_single g, Finset.sum_eq_single x, Finset.sum_eq_single y]
  · simp [matrixUnit_apply]
  · intro z _ hz
    simp [matrixUnit_apply, hz.symm]
  · simp
  · intro z _ hz
    simp [matrixUnit_apply, hz.symm]
  · simp
  · intro h _ hh
    simp [matrixUnit_apply, hh]
  · simp

/-- Every element is a sum of multiples of matrix units. -/
theorem induction_on {p : (G → Matrix X X R) → Prop} (f : G → Matrix X X R) (zero : p 0)
    (add : ∀ a b, p a → p b → p (a + b)) (smul : ∀ (c : R) g x y, p (c • matrixUnit R g x y)) :
    p f := by
  have h : lift (matrixUnit R (G := G) (X := X)) = LinearMap.id :=
    hom_ext fun g x y => lift_matrixUnit _ _ _ _
  rw [← LinearMap.id_apply (R := R) f, ← h, lift_apply]
  exact Finset.sum_induction _ p add zero fun g _ => Finset.sum_induction _ p add zero
    fun x _ => Finset.sum_induction _ p add zero fun y _ => smul _ _ _ _

omit [Fintype G] in
/-- Products of matrix units. -/
theorem matrixUnit_mul (g h : G) (x y z w : X) :
    matrixUnit R g x y * matrixUnit R h z w =
      if g = h ∧ y = z then matrixUnit R g x w else 0 := by
  by_cases hg : g = h
  · subst hg
    rw [matrixUnit, matrixUnit, ← Pi.single_mul]
    by_cases hy : y = z
    · rw [if_pos ⟨rfl, hy⟩, hy, Matrix.single_mul_single_same, mul_one, matrixUnit]
    · rw [if_neg fun e => hy e.2, Matrix.single_mul_single_of_ne (h := hy), Pi.single_zero]
  · rw [if_neg fun e => hg e.1]
    funext k
    rw [Pi.mul_apply, matrixUnit_apply, matrixUnit_apply]
    split_ifs with h1 h2
    · exact absurd (h1.symm.trans h2) hg
    all_goals simp only [mul_zero, zero_mul, Pi.zero_apply]

/-- The unit is the sum of the diagonal matrix units. -/
theorem one_eq_sum : (1 : G → Matrix X X R) = ∑ g, ∑ x, matrixUnit R g x x := by
  funext k
  simp only [Finset.sum_apply, matrixUnit_apply, Pi.one_apply]
  rw [Finset.sum_eq_single k]
  · simp only [if_true]
    rw [Matrix.sum_single_one]
  · intro h _ hh
    simp [hh.symm]
  · simp

end Units

section Structure

variable (G X R : Type*) [Group G] [Fintype G] [DecidableEq G] [Fintype X] [DecidableEq X]
  [MulAction G X] [CommSemiring R]

/-- The coalgebra of the group action on the functions on `G` with matrix values. -/
@[instance_reducible]
noncomputable def actionCoalgebra : Coalgebra R (G → Matrix X X R) where
  comul := lift fun g x y =>
    ∑ h : G, matrixUnit R h x y ⊗ₜ[R] matrixUnit R (h⁻¹ * g) (h⁻¹ • x) (h⁻¹ • y)
  counit := lift fun g _ _ => if g = 1 then 1 else 0
  coassoc := by
    refine hom_ext fun g x y => ?_
    simp only [LinearMap.comp_apply, lift_matrixUnit, map_sum, LinearMap.rTensor_tmul,
      LinearMap.lTensor_tmul, sum_tmul, tmul_sum, LinearEquiv.coe_coe, TensorProduct.assoc_tmul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Equiv.sum_comp (Equiv.mulLeft k)]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [Equiv.coe_mulLeft, inv_mul_cancel_left, mul_inv_rev, mul_assoc, mul_smul]
  rTensor_counit_comp_comul := by
    refine hom_ext fun g x y => ?_
    simp only [LinearMap.comp_apply, lift_matrixUnit, map_sum, LinearMap.rTensor_tmul, ite_tmul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, inv_one, one_mul, one_smul,
      TensorProduct.mk_apply]
  lTensor_counit_comp_comul := by
    refine hom_ext fun g x y => ?_
    simp only [LinearMap.comp_apply, lift_matrixUnit, map_sum, LinearMap.lTensor_tmul, tmul_ite,
      inv_mul_eq_one, Finset.sum_ite_eq', Finset.mem_univ, if_true, LinearMap.flip_apply,
      TensorProduct.mk_apply]

attribute [local instance] actionCoalgebra

variable {G X R}

theorem comul_matrixUnit (g : G) (x y : X) : comul (R := R) (matrixUnit R g x y) =
    ∑ h : G, matrixUnit R h x y ⊗ₜ[R] matrixUnit R (h⁻¹ * g) (h⁻¹ • x) (h⁻¹ • y) :=
  lift_matrixUnit _ _ _ _

theorem counit_matrixUnit (g : G) (x y : X) :
    counit (R := R) (matrixUnit R g x y) = if g = 1 then 1 else 0 :=
  lift_matrixUnit _ _ _ _

/-- The idempotent `p_x`: at every element of the group the diagonal matrix unit at `x`. -/
def targetIdempotent (G R : Type*) [DecidableEq G] [Fintype G] [CommSemiring R] (x : X) :
    G → Matrix X X R :=
  ∑ g, matrixUnit R g x x

/-- The idempotent `q_x`: at `g` the diagonal matrix unit at `g x`. -/
def sourceIdempotent (G R : Type*) [Group G] [MulAction G X] [DecidableEq G] [Fintype G]
    [CommSemiring R] (x : X) : G → Matrix X X R :=
  ∑ g : G, matrixUnit R g (g • x) (g • x)

omit [Group G] [MulAction G X] in
theorem targetIdempotent_mul (g : G) (x y z : X) : targetIdempotent G R z * matrixUnit R g x y =
    if z = x then matrixUnit R g x y else 0 := by
  simp only [targetIdempotent, Finset.sum_mul, matrixUnit_mul, ite_and, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  split_ifs with h
  · rw [h]
  · rfl

omit [Group G] [MulAction G X] in
theorem mul_targetIdempotent (g : G) (x y z : X) : matrixUnit R g x y * targetIdempotent G R z =
    if y = z then matrixUnit R g x y else 0 := by
  simp only [targetIdempotent, Finset.mul_sum, matrixUnit_mul, ite_and, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  split_ifs with h
  · rw [h]
  · rfl

theorem sourceIdempotent_mul (g : G) (x y z : X) : sourceIdempotent G R z * matrixUnit R g x y =
    if g • z = x then matrixUnit R g x y else 0 := by
  simp only [sourceIdempotent, Finset.sum_mul, matrixUnit_mul, ite_and, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  split_ifs with h
  · rw [h]
  · rfl

theorem mul_sourceIdempotent (g : G) (x y z : X) : matrixUnit R g x y * sourceIdempotent G R z =
    if y = g • z then matrixUnit R g x y else 0 := by
  simp only [sourceIdempotent, Finset.mul_sum, matrixUnit_mul, ite_and, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  split_ifs with h
  · rw [h]
  · rfl

/-- `Δ(1) = ∑ₓ q_x ⊗ p_x`. -/
theorem comul_one : comul (R := R) (1 : G → Matrix X X R) =
    ∑ x, sourceIdempotent G R x ⊗ₜ[R] targetIdempotent G R x := by
  simp only [one_eq_sum, map_sum, comul_matrixUnit, sourceIdempotent, targetIdempotent, sum_tmul,
    tmul_sum]
  calc _ = ∑ h : G, ∑ x : X, ∑ g : G,
        matrixUnit R h x x ⊗ₜ[R] matrixUnit R (h⁻¹ * g) (h⁻¹ • x) (h⁻¹ • x) := by
        rw [Finset.sum_comm,
          Finset.sum_comm (s := Finset.univ (α := G)) (t := Finset.univ (α := X))]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ h : G, ∑ x : X, ∑ g : G,
        matrixUnit R h (h • x) (h • x) ⊗ₜ[R] matrixUnit R g x x := by
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [← Equiv.sum_comp (MulAction.toPerm h)]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Equiv.sum_comp (Equiv.mulLeft h)]
        simp only [MulAction.toPerm_apply, Equiv.coe_mulLeft, inv_mul_cancel_left, inv_smul_smul]
    _ = _ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_comm

/-- `ε_t(e_g(x, y)) = p_x` for `g = 1`, and zero otherwise. -/
theorem targetCounitalMap_matrixUnit (g : G) (x y : X) :
    targetCounitalMap R (G → Matrix X X R) (matrixUnit R g x y) =
      if g = 1 then targetIdempotent G R x else 0 := by
  simp only [targetCounitalMap, comul_one, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearMap.flip_apply, TensorProduct.mk_apply, LinearMap.mulLeft_apply, Finset.sum_mul,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, map_sum, LinearMap.rTensor_tmul,
    TensorProduct.lid_tmul, sourceIdempotent_mul, apply_ite (counit (R := R)), counit_matrixUnit,
    map_zero]
  by_cases hg : g = 1
  · simp [hg]
  · simp [hg]

/-- `ε_s(e_g(x, y)) = q_y` for `g = 1`, and zero otherwise. -/
theorem sourceCounitalMap_matrixUnit (g : G) (x y : X) :
    sourceCounitalMap R (G → Matrix X X R) (matrixUnit R g x y) =
      if g = 1 then sourceIdempotent G R y else 0 := by
  simp only [sourceCounitalMap, comul_one, LinearMap.comp_apply, LinearEquiv.coe_coe,
    TensorProduct.mk_apply, LinearMap.mulRight_apply, Finset.mul_sum,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, map_sum, LinearMap.lTensor_tmul,
    TensorProduct.rid_tmul, mul_targetIdempotent, apply_ite (counit (R := R)), counit_matrixUnit,
    map_zero]
  by_cases hg : g = 1
  · simp [hg]
  · simp [hg]

variable (G X R)

/-- The antipode: `e_g(x, y)` goes to the matrix unit at `g⁻¹` with the entry `(g⁻¹y, g⁻¹x)`. -/
noncomputable def actionAntipode : (G → Matrix X X R) →ₗ[R] (G → Matrix X X R) :=
  lift fun g x y => matrixUnit R g⁻¹ (g⁻¹ • y) (g⁻¹ • x)

variable {G X R}

theorem actionAntipode_matrixUnit (g : G) (x y : X) :
    actionAntipode G X R (matrixUnit R g x y) = matrixUnit R g⁻¹ (g⁻¹ • y) (g⁻¹ • x) :=
  lift_matrixUnit _ _ _ _

theorem actionAntipode_targetIdempotent (x : X) :
    actionAntipode G X R (targetIdempotent G R x) = sourceIdempotent G R x := by
  simp only [targetIdempotent, sourceIdempotent, map_sum, actionAntipode_matrixUnit]
  exact Equiv.sum_comp (Equiv.inv G) fun g => matrixUnit R g (g • x) (g • x)

theorem actionAntipode_sourceIdempotent (x : X) :
    actionAntipode G X R (sourceIdempotent G R x) = targetIdempotent G R x := by
  simp only [targetIdempotent, sourceIdempotent, map_sum, actionAntipode_matrixUnit, inv_smul_smul]
  exact Equiv.sum_comp (Equiv.inv G) fun g => matrixUnit R g x x

theorem comul_matrixUnit_mul (g h : G) (x y z w : X) :
    comul (R := R) (matrixUnit R g x y * matrixUnit R h z w) =
      comul (R := R) (matrixUnit R g x y) * comul (R := R) (matrixUnit R h z w) := by
  simp only [comul_matrixUnit, Finset.sum_mul, Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul,
    matrixUnit_mul, ite_and, ite_tmul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  by_cases hg : g = h
  · subst hg
    by_cases hy : y = z
    · simp [hy, comul_matrixUnit]
    · simp [hy]
  · simp [hg]

theorem comul_sourceIdempotent (z : X) : comul (R := R) (sourceIdempotent G R z) =
    ∑ x, sourceIdempotent G R x ⊗ₜ[R] (targetIdempotent G R x * sourceIdempotent G R z) := by
  calc _ = ∑ h : G, ∑ g : G, matrixUnit R h (g • z) (g • z) ⊗ₜ[R]
        matrixUnit R (h⁻¹ * g) (h⁻¹ • g • z) (h⁻¹ • g • z) := by
        simp only [sourceIdempotent, map_sum, comul_matrixUnit]
        exact Finset.sum_comm
    _ = ∑ h : G, ∑ k : G, matrixUnit R h (h • k • z) (h • k • z) ⊗ₜ[R]
        matrixUnit R k (k • z) (k • z) := by
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [← Equiv.sum_comp (Equiv.mulLeft h)]
        simp only [Equiv.coe_mulLeft, inv_mul_cancel_left, mul_smul, inv_smul_smul]
    _ = ∑ k : G, ∑ x, sourceIdempotent G R x ⊗ₜ[R]
        (targetIdempotent G R x * matrixUnit R k (k • z) (k • z)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [targetIdempotent_mul, tmul_ite, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        rw [sourceIdempotent, sum_tmul]
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← tmul_sum, ← Finset.mul_sum, ← sourceIdempotent]

theorem sourceIdempotent_mul_targetIdempotent (x z : X) :
    sourceIdempotent G R z * targetIdempotent G R x =
      targetIdempotent G R x * sourceIdempotent G R z := by
  rw [sourceIdempotent, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [mul_targetIdempotent, targetIdempotent_mul]
  simp only [eq_comm]

theorem counit_matrixUnit_mul (a b : G) (x y z w : X) :
    counit (R := R) (matrixUnit R a x y * matrixUnit R b z w) =
      if a = 1 ∧ b = 1 ∧ y = z then 1 else 0 := by
  rw [matrixUnit_mul, apply_ite (counit (R := R)), counit_matrixUnit, map_zero]
  by_cases ha : a = 1
  · simp [ha, eq_comm, ite_and]
  · simp [ha]

theorem counit_mul_mul_matrixUnit (a b c : G) (x y z w u v : X) :
    counit (R := R) (matrixUnit R a x y * matrixUnit R b z w * matrixUnit R c u v) =
      if a = 1 ∧ b = 1 ∧ c = 1 ∧ y = z ∧ w = u then 1 else 0 := by
  rw [matrixUnit_mul]
  split_ifs with h1 h2 h2
  · rw [counit_matrixUnit_mul, if_pos ⟨h2.1, h2.2.2.1, h2.2.2.2.2⟩]
  · rw [counit_matrixUnit_mul, if_neg]
    rintro ⟨rfl, rfl, h⟩
    exact h2 ⟨rfl, h1.1.symm, rfl, h1.2, h⟩
  · exact absurd ⟨h2.1.trans h2.2.1.symm, h2.2.2.2.1⟩ h1
  · rw [zero_mul, map_zero]

theorem mul_rTensor_actionAntipode (h : G → Matrix X X R) :
    LinearMap.mul' R _ ((actionAntipode G X R).rTensor _ (comul (R := R) h)) =
      sourceCounitalMap R (G → Matrix X X R) h := by
  induction h using induction_on with
  | zero => simp only [map_zero]
  | add p q hp hq => simp only [map_add, hp, hq]
  | smul c g x y =>
    simp only [map_smul, comul_matrixUnit, map_sum, LinearMap.rTensor_tmul, LinearMap.mul'_apply,
      actionAntipode_matrixUnit, sourceCounitalMap_matrixUnit, matrixUnit_mul]
    by_cases hg : g = 1
    · simp only [hg, mul_one, and_self, if_true, sourceIdempotent]
      exact congrArg (c • ·) (Equiv.sum_comp (Equiv.inv G) fun g => matrixUnit R g (g • y) (g • y))
    · simp [hg]

variable (G X R)

/-- The weak Hopf algebra of a finite group `G` acting on a finite set `X`: the functions on `G`
with values in the matrices over `X`. -/
@[instance_reducible]
noncomputable def actionWeakHopfAlgebra : WeakHopfAlgebra R (G → Matrix X X R) where
  toAlgebra := inferInstance
  toCoalgebra := actionCoalgebra G X R
  comul_mul a b := by
    induction a using induction_on with
    | zero => simp only [zero_mul, map_zero]
    | add p q hp hq => simp only [add_mul, map_add, hp, hq]
    | smul c g x y =>
      induction b using induction_on with
      | zero => simp only [mul_zero, map_zero]
      | add p q hp hq => simp only [mul_add, map_add, hp, hq]
      | smul d h z w =>
        rw [smul_mul_smul_comm, map_smul, map_smul, map_smul, smul_mul_smul_comm,
          comul_matrixUnit_mul]
  rTensor_comul_comul_one := by
    simp only [comul_one, map_sum, LinearMap.rTensor_tmul, comul_sourceIdempotent, sum_tmul,
      tmul_sum, TensorProduct.assoc_symm_tmul, Finset.mul_sum, Finset.sum_mul,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rTensor_comul_comul_one' := by
    simp only [comul_one, map_sum, LinearMap.rTensor_tmul, comul_sourceIdempotent, sum_tmul,
      tmul_sum, TensorProduct.assoc_symm_tmul, Finset.mul_sum, Finset.sum_mul,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, sourceIdempotent_mul_targetIdempotent]
    exact Finset.sum_comm
  counit_mul_mul f g h := by
    induction g using induction_on with
    | zero => simp only [mul_zero, zero_mul, map_zero]
    | add p q hp hq => simp only [mul_add, add_mul, map_add, hp, hq]
    | smul t b z w =>
      simp only [map_smul, comul_matrixUnit, map_sum, TensorProduct.map_tmul, LinearMap.comp_apply,
        LinearMap.mul'_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, smul_mul_assoc,
        mul_smul_comm]
      congr 1
      induction f using induction_on with
      | zero => simp only [zero_mul, map_zero, Finset.sum_const_zero]
      | add p q hp hq => simp only [add_mul, map_add, hp, hq, Finset.sum_add_distrib]
      | smul r a x y =>
        induction h using induction_on with
        | zero => simp only [mul_zero, map_zero, Finset.sum_const_zero]
        | add p q hp hq => simp only [mul_add, map_add, hp, hq, Finset.sum_add_distrib]
        | smul s c u v =>
          simp only [smul_mul_assoc, mul_smul_comm, map_smul, counit_matrixUnit_mul,
            counit_mul_mul_matrixUnit, smul_eq_mul]
          rw [Finset.sum_eq_single 1 (fun k _ hk => by simp [hk]) (by simp)]
          by_cases ha : a = 1 <;> by_cases hb : b = 1 <;> by_cases hy : y = z <;>
            simp [ha, hb, hy, mul_comm]
  counit_mul_mul' f g h := by
    induction g using induction_on with
    | zero => simp only [mul_zero, zero_mul, map_zero]
    | add p q hp hq => simp only [mul_add, add_mul, map_add, hp, hq]
    | smul t b z w =>
      simp only [map_smul, comul_matrixUnit, map_sum, TensorProduct.map_tmul, LinearMap.comp_apply,
        LinearMap.mul'_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, smul_mul_assoc,
        mul_smul_comm]
      congr 1
      induction f using induction_on with
      | zero => simp only [zero_mul, mul_zero, map_zero, Finset.sum_const_zero]
      | add p q hp hq => simp only [add_mul, mul_add, map_add, hp, hq, Finset.sum_add_distrib]
      | smul r a x y =>
        induction h using induction_on with
        | zero => simp only [mul_zero, zero_mul, map_zero, Finset.sum_const_zero]
        | add p q hp hq => simp only [mul_add, add_mul, map_add, hp, hq, Finset.sum_add_distrib]
        | smul s c u v =>
          simp only [smul_mul_assoc, mul_smul_comm, map_smul, counit_matrixUnit_mul,
            counit_mul_mul_matrixUnit, smul_eq_mul]
          rw [Finset.sum_eq_single 1 (fun k _ hk => by simp [hk]) (by simp)]
          by_cases ha : a = 1 <;> by_cases hb : b = 1 <;> by_cases hy : y = z <;>
            simp [ha, hb, hy, mul_comm]
  antipode := actionAntipode G X R
  mul_antipode_lTensor_comul h := by
    induction h using induction_on with
    | zero => simp only [map_zero]
    | add p q hp hq => simp only [map_add, hp, hq]
    | smul c g x y =>
      simp only [map_smul, comul_matrixUnit, map_sum, LinearMap.lTensor_tmul, LinearMap.mul'_apply,
        actionAntipode_matrixUnit, targetCounitalMap_matrixUnit, matrixUnit_mul]
      by_cases hg : g = 1
      · simp [hg, targetIdempotent]
      · simp [hg]
  mul_antipode_rTensor_comul := mul_rTensor_actionAntipode
  antipode_mul_antipode h := by
    induction h using induction_on with
    | zero => simp only [map_zero]
    | add p q hp hq => simp only [map_add, hp, hq]
    | smul c g x y =>
      simp only [map_smul, comul_matrixUnit g, map_sum, LinearMap.rTensor_tmul,
        LinearMap.mul'_apply, TensorProduct.map_tmul, LinearMap.comp_apply,
        mul_rTensor_actionAntipode, sourceCounitalMap_matrixUnit, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true, inv_one, one_mul, one_smul,
        actionAntipode_matrixUnit, sourceIdempotent_mul]

end Structure

end ComplementaryLemmas.WeakHopf

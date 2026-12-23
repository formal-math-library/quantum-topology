import Canon.Lemmas.Subfactor.TensorPower
import Canon.Lemmas.Subfactor.CentralVectors

/-!
# The tensor powers of a crossed product by a finite group

Let the finite group `G` act on the algebra `N`, and let `M = N ⋊ G` be the crossed product: a
subalgebra `N` of `M` and a homomorphism `u` from `G` to the units of `M` with `u_g N u_g⁻¹ ⊆ N`,
such that every element of `M` is `∑ n_g u_g` in exactly one way.

* `Checks.CrossedProduct.exists_linearEquiv`: the tensor power `M_k = M ⊗_N ⋯ ⊗_N M` with `k`
  factors is the direct sum, over the `k`-tuples of elements of `G`, of the trivial `N`-`N`
  bimodule with the right action twisted by the product of the tuple. For `k = 1` this is the
  decomposition of `N ⋊ G` into twisted copies of `N`.
* `Checks.CrossedProduct.finrank_central`: when only the scalars commute with `N`, the trivial
  bimodule occurs in `M_k` with multiplicity `|G| ^ (k - 1)`. This is the number of closed walks of
  length `2 k` at an end of the star with `|G|` edges, the principal graph of `N ⊂ N ⋊ G`.
-/

open scoped TensorProduct
open MulOpposite Subfactor

universe u

namespace Checks.CrossedProduct

variable {M : Type u} [Ring M] [Algebra ℂ M] (N : Subalgebra ℂ M)
  {G : Type*} [Group G] [Fintype G] (u : G →* Mˣ)

section Coefficients

variable {N u} (hdec : ∀ y : M, ∃! n : G → N, y = ∑ g, (n g : M) * u g)

/-- The coefficients of an element in the basis of units. -/
noncomputable def coeff : M →ₗ[ℂ] (G → N) where
  toFun y := (hdec y).choose
  map_add' x y := by
    refine ((hdec (x + y)).choose_spec.2 _ ?_).symm
    refine (congrArg₂ (· + ·) (hdec x).choose_spec.1 (hdec y).choose_spec.1).trans ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun g _ => by simp [add_mul]
  map_smul' c x := by
    refine ((hdec (c • x)).choose_spec.2 _ ?_).symm
    refine (congrArg (c • ·) (hdec x).choose_spec.1).trans ?_
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun g _ => by simp

/-- An element is the sum of its coefficients times the units. -/
theorem sum_coeff (y : M) : ∑ g, (coeff hdec y g : M) * u g = y :=
  (hdec y).choose_spec.1.symm

/-- The coefficients are unique. -/
theorem coeff_eq {y : M} {n : G → N} (h : y = ∑ g, (n g : M) * u g) : coeff hdec y = n :=
  ((hdec y).choose_spec.2 n h).symm

/-- The coefficients are linear for the left multiplication by `N`. -/
theorem coeff_mul (n : N) (y : M) : coeff hdec (n * y) = fun g => n * coeff hdec y g := by
  refine coeff_eq hdec ?_
  refine (congrArg ((n : M) * ·) (sum_coeff hdec y).symm).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun g _ => by simp [mul_assoc]

/-- The coefficients of a unit `u_g`. -/
theorem coeff_unit [DecidableEq G] (g : G) : coeff hdec (u g : M) = Pi.single g 1 := by
  refine coeff_eq hdec ?_
  rw [Finset.sum_eq_single g]
  · simp
  · intro h _ hne
    simp [Pi.single_eq_of_ne hne]
  · simp

/-- The coefficient of a pure tensor at a tuple of group elements. -/
noncomputable def tupleCoeff : (k : ℕ) → (Fin k → G) → MultilinearMap ℂ (fun _ : Fin k => M) N
  | 0, _ => MultilinearMap.constOfIsEmpty ℂ _ 1
  | k + 1, g => LinearMap.uncurryLeft
      { toFun := fun x => (((LinearMap.proj (g 0)).comp (coeff hdec)).comp
          ((LinearMap.mulLeft ℂ x).comp N.val.toLinearMap)).compMultilinearMap
            (tupleCoeff k (Fin.tail g))
        map_add' := fun x y => by
          ext m
          simp [add_mul]
        map_smul' := fun c x => by
          ext m
          simp }

/-- The recursion for the coefficient at a tuple. -/
theorem tupleCoeff_succ (k : ℕ) (g : Fin (k + 1) → G) (m : Fin (k + 1) → M) :
    tupleCoeff hdec (k + 1) g m =
      coeff hdec (m 0 * tupleCoeff hdec k (Fin.tail g) (Fin.tail m)) (g 0) := by
  simp [tupleCoeff]

/-- The coefficient at a tuple is linear for the left multiplication of the first factor. -/
theorem tupleCoeff_mul (k : ℕ) (g : Fin (k + 1) → G) (m : Fin (k + 1) → M) (n : N) :
    tupleCoeff hdec (k + 1) g (Function.update m 0 (n * m 0)) =
      n * tupleCoeff hdec (k + 1) g m := by
  rw [tupleCoeff_succ, tupleCoeff_succ, Fin.tail_update_zero, Function.update_self, mul_assoc,
    coeff_mul]

/-- The coefficient at a tuple respects the relations of the tensor product over `N`. -/
theorem tupleCoeff_balanced (k : ℕ) (g : Fin (k + 1) → G) (m : Fin (k + 1) → M) (i : Fin k)
    (n : N) :
    tupleCoeff hdec (k + 1) g (Function.update m i.castSucc (m i.castSucc * n)) =
      tupleCoeff hdec (k + 1) g (Function.update m i.succ (n * m i.succ)) := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    rw [tupleCoeff_succ hdec (k + 1) g (Function.update m i.castSucc _),
      tupleCoeff_succ hdec (k + 1) g (Function.update m i.succ _)]
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · rw [Fin.castSucc_zero, Fin.tail_update_zero, Function.update_self,
        Fin.tail_update_succ, Function.update_of_ne (Fin.succ_ne_zero 0).symm, mul_assoc]
      exact congrArg (fun y : N => coeff hdec (m 0 * (y : M)) (g 0))
        (tupleCoeff_mul hdec k (Fin.tail g) (Fin.tail m) n).symm
    · rw [← Fin.succ_castSucc, Fin.tail_update_succ, Fin.tail_update_succ,
        Function.update_of_ne (Fin.succ_ne_zero _).symm,
        Function.update_of_ne (Fin.succ_ne_zero _).symm]
      exact congrArg (fun y : N => coeff hdec (m 0 * (y : M)) (g 0))
        (ih (Fin.tail g) (Fin.tail m) j)

/-- The coefficients of a tensor of units. -/
theorem tupleCoeff_unit [DecidableEq G] (k : ℕ) (g h : Fin k → G) :
    tupleCoeff hdec k g (fun i => (u (h i) : M)) = if g = h then 1 else 0 := by
  induction k with
  | zero => simp [tupleCoeff, Subsingleton.elim g h]
  | succ k ih =>
    have h1 : Fin.tail (fun i => (u (h i) : M)) = fun i => (u (Fin.tail h i) : M) := rfl
    rw [tupleCoeff_succ, h1, ih]
    by_cases ht : Fin.tail g = Fin.tail h
    · rw [if_pos ht, OneMemClass.coe_one, mul_one, coeff_unit]
      by_cases h0 : g 0 = h 0
      · rw [if_pos, h0, Pi.single_eq_same]
        rw [← Fin.cons_self_tail g, ← Fin.cons_self_tail h, h0, ht]
      · rw [if_neg, Pi.single_eq_of_ne h0]
        exact fun e => h0 (congrFun e 0)
    · rw [if_neg ht, ZeroMemClass.coe_zero, mul_zero, map_zero, Pi.zero_apply, if_neg]
      exact fun e => ht (congrArg Fin.tail e)

end Coefficients

/-- The class of `m ⊗ m 0 ⊗ ⋯ ⊗ m k`, linear in the first factor and multilinear in the others. -/
noncomputable def consMultilinear (k : ℕ) :
    M →ₗ[ℂ] MultilinearMap ℂ (fun _ : Fin (k + 1) => M) (TensorPowerSucc N (k + 1)) :=
  (((TensorPowerSucc.mk N (k + 1)).restrictScalars ℂ).compMultilinearMap
    (PiTensorProduct.tprod ℂ : MultilinearMap ℂ (fun _ : Fin (k + 1 + 1) => M)
      (FreePower M (k + 1)))).curryLeft

/-- The map `x ↦ m ⊗ x` on the tensor powers. -/
noncomputable def consMap (k : ℕ) (m : M) : TensorPowerSucc N k →ₗ[ℂ] TensorPowerSucc N (k + 1) :=
  TensorPowerSucc.lift N k (consMultilinear N k m)
    (fun m' i n => by
      have h := TensorPowerSucc.mk_tprod_update_mul N (k + 1) (Fin.cons m m' : Fin (k + 2) → M)
        i.succ n
      rw [← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ] at h
      rw [← Fin.cons_update, ← Fin.cons_update] at h
      exact h)

/-- The map `x ↦ m ⊗ x` on pure tensors. -/
theorem consMap_mk_tprod (k : ℕ) (m : M) (m' : Fin (k + 1) → M) :
    consMap N k m (TensorPowerSucc.mk N k (FreePower.tprod k m')) =
      TensorPowerSucc.mk N (k + 1) (FreePower.tprod (k + 1) (Fin.cons m m')) :=
  TensorPowerSucc.lift_mk_tprod N k _ _ m'

/-- The map `x ↦ m ⊗ x` is additive in `m`. -/
theorem consMap_sum (k : ℕ) {ι : Type*} (s : Finset ι) (f : ι → M) (x : TensorPowerSucc N k) :
    consMap N k (∑ i ∈ s, f i) x = ∑ i ∈ s, consMap N k (f i) x := by
  induction x using TensorPowerSucc.induction_on with
  | tprod m' =>
    have h (m : M) : consMap N k m (TensorPowerSucc.mk N k (FreePower.tprod k m')) =
        consMultilinear N k m m' := TensorPowerSucc.lift_mk_tprod N k _ _ m'
    simp only [h, map_sum, sum_apply]
  | add x y hx hy => simp only [map_add, hx, hy, Finset.sum_add_distrib]

/-- An element of `N` on the left of `x` moves to the right of `m`. -/
theorem consMap_tmul_one_smul (k : ℕ) (m : M) (n : N) (x : TensorPowerSucc N k) :
    consMap N k m (((n : M) ⊗ₜ[ℂ] op (1 : M)) • x) = consMap N k (m * n) x := by
  induction x using TensorPowerSucc.induction_on with
  | tprod m' =>
    have h := TensorPowerSucc.mk_tprod_update_mul N (k + 1) (Fin.cons m m' : Fin (k + 2) → M) 0 n
    rw [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, ← Fin.cons_update, Fin.update_cons_zero]
      at h
    rw [TensorPowerSucc.tmul_smul_mk_tprod, mul_one, Function.update_eq_self, consMap_mk_tprod,
      consMap_mk_tprod, h]
  | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy]

/-- The map `x ↦ m ⊗ x` commutes with the right multiplication. -/
theorem consMap_one_tmul_smul (k : ℕ) (m b : M) (x : TensorPowerSucc N k) :
    consMap N k m (((1 : M) ⊗ₜ[ℂ] op b) • x) = ((1 : M) ⊗ₜ[ℂ] op b) • consMap N k m x := by
  induction x using TensorPowerSucc.induction_on with
  | tprod m' =>
    rw [TensorPowerSucc.tmul_smul_mk_tprod, one_mul, Function.update_eq_self, consMap_mk_tprod,
      consMap_mk_tprod, TensorPowerSucc.tmul_smul_mk_tprod, one_mul, Function.update_eq_self,
      Fin.cons_update]
    rfl
  | add x y hx hy => rw [smul_add, map_add, map_add, smul_add, hx, hy]

/-- The left multiplication on `m ⊗ x` acts on `m`. -/
theorem tmul_one_smul_consMap (k : ℕ) (m a : M) (x : TensorPowerSucc N k) :
    (a ⊗ₜ[ℂ] op (1 : M)) • consMap N k m x = consMap N k (a * m) x := by
  induction x using TensorPowerSucc.induction_on with
  | tprod m' =>
    rw [consMap_mk_tprod, consMap_mk_tprod, TensorPowerSucc.tmul_smul_mk_tprod, mul_one,
      Function.update_eq_self, Fin.cons_zero, Fin.update_cons_zero]
  | add x y hx hy => rw [map_add, map_add, smul_add, hx, hy]

/-- The class of the tensor `u_{g 0} ⊗ ⋯ ⊗ u_{g k}`. -/
noncomputable def unitTensor (k : ℕ) (g : Fin (k + 1) → G) : TensorPowerSucc N k :=
  TensorPowerSucc.mk N k (FreePower.tprod k fun i => (u (g i) : M))

omit [Fintype G] in
/-- The first factor of a tensor of units. -/
theorem unitTensor_succ (k : ℕ) (g : Fin (k + 2) → G) :
    unitTensor N u (k + 1) g = consMap N k (u (g 0)) (unitTensor N u k (Fin.tail g)) := by
  rw [unitTensor, unitTensor, consMap_mk_tprod]
  congr 2
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

section

variable {N u} (hdec : ∀ y : M, ∃! n : G → N, y = ∑ g, (n g : M) * u g)

/-- Every pure tensor is the sum of its coefficients times the tensors of units. -/
theorem sum_tupleCoeff_smul (k : ℕ) (m : Fin (k + 1) → M) :
    ∑ g : Fin (k + 1) → G, ((tupleCoeff hdec (k + 1) g m : M) ⊗ₜ[ℂ] op (1 : M)) •
      unitTensor N u k g = TensorPowerSucc.mk N k (FreePower.tprod k m) := by
  induction k with
  | zero =>
    have h1 : ∀ m' : Fin 1 → M, TensorPowerSucc.mk N 0 (FreePower.tprod 0 m') =
        TensorPowerSucc.incl N 0 (m' 0) := by
      intro m'
      rw [TensorPowerSucc.incl_apply, FreePower.single_apply]
      congr 2
      funext i
      rw [Subsingleton.elim i 0, Pi.mulSingle_eq_same]
    rw [h1, ← Fintype.sum_equiv (Equiv.funUnique (Fin 1) G).symm
      (fun g : G => TensorPowerSucc.incl N 0 ((coeff hdec (m 0) g : M) * u g)) _ ?_,
      ← map_sum, sum_coeff]
    intro g
    rw [tupleCoeff_succ, unitTensor, h1, TensorPowerSucc.tmul_one_smul_incl]
    simp [tupleCoeff]
  | succ k ih =>
    have h2 : TensorPowerSucc.mk N (k + 1) (FreePower.tprod (k + 1) m) =
        consMap N k (m 0) (TensorPowerSucc.mk N k (FreePower.tprod k (Fin.tail m))) := by
      rw [consMap_mk_tprod, Fin.cons_self_tail]
    rw [h2, ← ih, map_sum,
      ← Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (k + 2) => G)
        (fun q : G × (Fin (k + 1) → G) =>
          (((coeff hdec (m 0 * tupleCoeff hdec (k + 1) q.2 (Fin.tail m)) q.1 : N) : M)
            ⊗ₜ[ℂ] op (1 : M)) • consMap N k (u q.1) (unitTensor N u k q.2)) _ ?_,
      Fintype.sum_prod_type_right]
    · refine Finset.sum_congr rfl fun g _ => ?_
      rw [consMap_tmul_one_smul]
      conv_rhs => rw [← sum_coeff hdec (m 0 * tupleCoeff hdec (k + 1) g (Fin.tail m))]
      rw [consMap_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [tmul_one_smul_consMap]
    · rintro ⟨g, g'⟩
      rw [tupleCoeff_succ, unitTensor_succ]
      rfl

/-- The coefficient at a tuple, on the tensor power. -/
noncomputable def powerCoeff (k : ℕ) (g : Fin (k + 1) → G) : TensorPowerSucc N k →ₗ[ℂ] N :=
  TensorPowerSucc.lift N k (tupleCoeff hdec (k + 1) g) (tupleCoeff_balanced hdec k g)

/-- The coefficients on the tensor power are linear for the left multiplication by `N`. -/
theorem powerCoeff_tmul_one_smul (k : ℕ) (g : Fin (k + 1) → G) (n : N) (x : TensorPowerSucc N k) :
    powerCoeff hdec k g (((n : M) ⊗ₜ[ℂ] op (1 : M)) • x) = n * powerCoeff hdec k g x := by
  induction x using TensorPowerSucc.induction_on with
  | tprod m =>
    rw [TensorPowerSucc.tmul_smul_mk_tprod, mul_one, Function.update_eq_self, powerCoeff,
      TensorPowerSucc.lift_mk_tprod, TensorPowerSucc.lift_mk_tprod, tupleCoeff_mul]
  | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, mul_add]

/-- The coefficients of the class of a tensor of units. -/
theorem powerCoeff_unitTensor [DecidableEq G] (k : ℕ) (g h : Fin (k + 1) → G) :
    powerCoeff hdec k g (unitTensor N u k h) = if g = h then 1 else 0 := by
  rw [powerCoeff, unitTensor, TensorPowerSucc.lift_mk_tprod, tupleCoeff_unit]

/-- Every element of the tensor power is the sum of its coefficients times the tensors of units. -/
theorem sum_powerCoeff_smul (k : ℕ) (x : TensorPowerSucc N k) :
    ∑ g : Fin (k + 1) → G, ((powerCoeff hdec k g x : M) ⊗ₜ[ℂ] op (1 : M)) • unitTensor N u k g =
      x := by
  induction x using TensorPowerSucc.induction_on with
  | tprod m =>
    simp only [powerCoeff, TensorPowerSucc.lift_mk_tprod]
    exact sum_tupleCoeff_smul hdec k m
  | add x y hx hy =>
    simp only [map_add, Subalgebra.coe_add, TensorProduct.add_tmul, add_smul,
      Finset.sum_add_distrib, hx, hy]

/-- The tensor power is free as a left module on the tensors of units. -/
noncomputable def powerEquiv (k : ℕ) : TensorPowerSucc N k ≃ₗ[ℂ] ((Fin (k + 1) → G) → N) where
  toLinearMap := LinearMap.pi (powerCoeff hdec k)
  invFun s := ∑ g : Fin (k + 1) → G, ((s g : M) ⊗ₜ[ℂ] op (1 : M)) • unitTensor N u k g
  left_inv := sum_powerCoeff_smul hdec k
  right_inv s := by
    classical
    funext g
    change powerCoeff hdec k g (∑ h : Fin (k + 1) → G, _) = s g
    rw [map_sum, Finset.sum_congr rfl fun h _ => powerCoeff_tmul_one_smul hdec k g (s h) _]
    simp [powerCoeff_unitTensor]

end

section

variable {N u} (hv : ∀ g, ∀ n ∈ N, (u g : M) * n * ↑(u g)⁻¹ ∈ N)

omit [Fintype G] in
include hv in
/-- The right multiplication moves to the left, twisted by the product of the group elements. -/
theorem one_tmul_smul_unitTensor (k : ℕ) (g : Fin (k + 1) → G) (b : N) :
    ((1 : M) ⊗ₜ[ℂ] op (b : M)) • unitTensor N u k g =
      (((u (List.ofFn g).prod : M) * b * ↑(u (List.ofFn g).prod)⁻¹) ⊗ₜ[ℂ] op (1 : M)) •
        unitTensor N u k g := by
  induction k with
  | zero =>
    rw [unitTensor, TensorPowerSucc.tmul_smul_mk_tprod, TensorPowerSucc.tmul_smul_mk_tprod]
    congr 2
    funext i
    obtain rfl := Fin.fin_one_eq_zero i
    simp [mul_assoc]
  | succ k ih =>
    have h := hv (List.ofFn (Fin.tail g)).prod b b.2
    rw [unitTensor_succ, ← consMap_one_tmul_smul, ih, tmul_one_smul_consMap,
      consMap_tmul_one_smul N k _ ⟨_, h⟩]
    have hp : (List.ofFn g).prod = g 0 * (List.ofFn (Fin.tail g)).prod := by
      rw [List.ofFn_succ, List.prod_cons]
      rfl
    rw [hp]
    congr 2
    simp [mul_assoc]

end

section

variable {N u} (hdec : ∀ y : M, ∃! n : G → N, y = ∑ g, (n g : M) * u g)
  (hv : ∀ g, ∀ n ∈ N, (u g : M) * n * ↑(u g)⁻¹ ∈ N)

include hv in
/-- The right multiplication on the coefficients. -/
theorem powerCoeff_one_tmul_smul (k : ℕ) (g : Fin (k + 1) → G) (b : N)
    (x : TensorPowerSucc N k) :
    (powerCoeff hdec k g (((1 : M) ⊗ₜ[ℂ] op (b : M)) • x) : M) =
      powerCoeff hdec k g x * (u (List.ofFn g).prod * b * ↑(u (List.ofFn g).prod)⁻¹) := by
  classical
  let σ (h : Fin (k + 1) → G) : N :=
    ⟨u (List.ofFn h).prod * b * ↑(u (List.ofFn h).prod)⁻¹, hv _ b b.2⟩
  have h1 (h : Fin (k + 1) → G) (n : N) :
      ((1 : M) ⊗ₜ[ℂ] op (b : M)) • ((n : M) ⊗ₜ[ℂ] op (1 : M)) • unitTensor N u k h =
        ((n * σ h : N) ⊗ₜ[ℂ] op (1 : M) : M ⊗[ℂ] Mᵐᵒᵖ) • unitTensor N u k h := by
    have h2 : ((1 : M) ⊗ₜ[ℂ] op (b : M)) * ((n : M) ⊗ₜ[ℂ] op (1 : M)) =
        ((n : M) ⊗ₜ[ℂ] op (1 : M)) * ((1 : M) ⊗ₜ[ℂ] op (b : M)) := by
      simp
    rw [smul_smul, h2, mul_smul, one_tmul_smul_unitTensor hv, smul_smul]
    simp [σ]
  conv_lhs => rw [← sum_powerCoeff_smul hdec k x]
  rw [Finset.smul_sum, Finset.sum_congr rfl fun h _ => h1 h _, map_sum,
    Finset.sum_congr rfl fun h _ => powerCoeff_tmul_one_smul hdec k g _ _]
  simp [powerCoeff_unitTensor, σ]

include hdec hv in
/-- The statement of `exists_linearEquiv` for `k + 1` factors. -/
theorem exists_linearEquiv_succ [DecidableEq G] (k : ℕ) :
    ∃ e : TensorPowerSucc N k ≃ₗ[ℂ] ((Fin (k + 1) → G) → N),
      (∀ g : Fin (k + 1) → G, e (unitTensor N u k g) = Pi.single g 1) ∧
      ∀ (a b : N) (t : TensorPowerSucc N k) (g : Fin (k + 1) → G),
        (e ((a ⊗ₜ[ℂ] op b : ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) • t) g : M) =
          a * e t g * (u (List.ofFn g).prod * b * ↑(u (List.ofFn g).prod)⁻¹) := by
  refine ⟨powerEquiv hdec k, fun g => ?_, fun a b t g => ?_⟩
  · funext h
    refine (powerCoeff_unitTensor hdec k h g).trans ?_
    rw [Pi.single_apply]
  · have h1 : (a ⊗ₜ[ℂ] op b : ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) • t =
        ((a : M) ⊗ₜ[ℂ] op (1 : M)) • ((1 : M) ⊗ₜ[ℂ] op (b : M)) • t := by
      rw [smul_smul, TensorPowerSucc.subalgebra_tmul_smul, Algebra.TensorProduct.tmul_mul_tmul,
        mul_one, ← op_mul, mul_one]
    refine (congrArg (fun y => (powerCoeff hdec k g y : M)) h1).trans ?_
    rw [powerCoeff_tmul_one_smul, Subalgebra.coe_mul, powerCoeff_one_tmul_smul hdec hv,
      ← mul_assoc (a : M)]
    rfl

include hdec hv in
/-- The tensor power `M_k` of a crossed product `M = N ⋊ G` is the direct sum, over the `k`-tuples
`g` of elements of `G`, of copies of `N`: the tensor `u_{g 0} ⊗ ⋯ ⊗ u_{g (k - 1)}` generates the
copy at `g`, on which `N` multiplies on the left as usual, and on the right after conjugation with
`u_p`, where `p` is the product of the tuple. -/
theorem exists_linearEquiv [DecidableEq G] (k : ℕ+) :
    ∃ e : TensorPower N k ≃ₗ[ℂ] ((Fin k → G) → N),
      (∀ g : Fin k → G, e (TensorPower.tprod N k fun i => u (g i)) = Pi.single g 1) ∧
      ∀ (a b : N) (t : TensorPower N k) (g : Fin k → G),
        (e ((a ⊗ₜ[ℂ] op b : ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) • t) g : M) =
          a * e t g * (u (List.ofFn g).prod * b * ↑(u (List.ofFn g).prod)⁻¹) := by
  obtain ⟨k, rfl⟩ : ∃ j : ℕ, k = Nat.succPNat j := ⟨k.natPred, (PNat.succPNat_natPred k).symm⟩
  exact exists_linearEquiv_succ hdec hv k

omit [Fintype G] in
include hv in
/-- A tensor of units with product `1` is central. -/
theorem unitTensor_mem_central (k : ℕ) (g : Fin (k + 1) → G) (hg : (List.ofFn g).prod = 1) :
    unitTensor N u k g ∈ TensorPowerSucc.central N k := by
  intro n
  rw [one_tmul_smul_unitTensor hv, hg]
  simp

include hdec in
/-- The tensors of units are linearly independent. -/
theorem linearIndependent_unitTensor [Nontrivial M] (k : ℕ) :
    LinearIndependent ℂ (unitTensor N u k) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc g
  have h := congrArg (powerCoeff hdec k g) hc
  rw [map_sum, map_zero] at h
  simp only [map_smul, powerCoeff_unitTensor] at h
  simpa using h

include hdec hv in
/-- When only the scalars commute with `N`, the central vectors of the tensor power are the
combinations of the tensors of units with product `1`. -/
theorem central_eq_span
    (hcent : ∀ m : M, (∀ n ∈ N, m * n = n * m) → ∃ c : ℂ, m = c • (1 : M)) (k : ℕ) :
    TensorPowerSucc.central N k = Submodule.span ℂ (Set.range
      fun g : {g : Fin (k + 1) → G // (List.ofFn g).prod = 1} => unitTensor N u k g) := by
  classical
  refine le_antisymm (fun t ht => ?_) (Submodule.span_le.2 ?_)
  · rw [← sum_powerCoeff_smul hdec k t]
    refine Submodule.sum_mem _ fun g _ => ?_
    obtain ⟨c, hc⟩ := hcent (powerCoeff hdec k g t * u (List.ofFn g).prod) fun n hn => by
      have h := congrArg (fun y => (powerCoeff hdec k g y : M)) (ht ⟨n, hn⟩)
      dsimp only at h
      rw [powerCoeff_tmul_one_smul hdec k g ⟨n, hn⟩ t,
        powerCoeff_one_tmul_smul hdec hv k g ⟨n, hn⟩ t, Subalgebra.coe_mul] at h
      rw [← mul_assoc n, h]
      simp [mul_assoc]
    have h1 : coeff hdec (powerCoeff hdec k g t * u (List.ofFn g).prod) = c • Pi.single 1 1 := by
      have h0 := coeff_unit hdec 1
      rw [map_one, Units.val_one] at h0
      rw [hc, map_smul, h0]
    rw [coeff_mul, coeff_unit] at h1
    have h2 := congrFun h1 (List.ofFn g).prod
    rw [Pi.single_eq_same, mul_one, Pi.smul_apply, Pi.single_apply] at h2
    have h3 (z : ℂ) : (((z • (1 : N) : N) : M) ⊗ₜ[ℂ] op (1 : M)) • unitTensor N u k g =
        z • unitTensor N u k g := by
      rw [← TensorPowerSucc.algebraMap_tmul_one_smul, Algebra.algebraMap_eq_smul_one]
      rfl
    by_cases hg : (List.ofFn g).prod = 1
    · rw [h2, if_pos hg, h3]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨g, hg⟩, rfl⟩)
    · rw [h2, if_neg hg, smul_zero, ← zero_smul ℂ (1 : N), h3, zero_smul]
      exact Submodule.zero_mem _
  · rintro _ ⟨g, rfl⟩
    exact unitTensor_mem_central hv k g g.2

/-- The number of tuples with product `1`. -/
theorem card_prod_eq_one (k : ℕ) [Fintype {g : Fin (k + 1) → G // (List.ofFn g).prod = 1}] :
    Fintype.card {g : Fin (k + 1) → G // (List.ofFn g).prod = 1} = Fintype.card G ^ k := by
  classical
  have hp (g : Fin (k + 1) → G) : (List.ofFn g).prod = g 0 * (List.ofFn (Fin.tail g)).prod := by
    rw [List.ofFn_succ, List.prod_cons]
    rfl
  let e : {g : Fin (k + 1) → G // (List.ofFn g).prod = 1} ≃ (Fin k → G) :=
    { toFun := fun g => Fin.tail g.1
      invFun := fun g => ⟨Fin.cons (List.ofFn g).prod⁻¹ g, by rw [hp]; simp⟩
      left_inv := fun g => by
        ext1
        have h := g.2
        rw [hp] at h
        dsimp only
        rw [← eq_inv_of_mul_eq_one_left h, Fin.cons_self_tail]
      right_inv := fun g => by simp }
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]

include hdec hv in
/-- When only the scalars commute with `N`, the central vectors of the tensor power with `k` factors
of `N ⋊ G`, those `t` with `n t = t n` for all `n` in `N`, form a space of dimension
`|G| ^ (k - 1)`. -/
theorem finrank_central [Nontrivial M]
    (hcent : ∀ m : M, (∀ n ∈ N, m * n = n * m) → ∃ c : ℂ, m = c • (1 : M)) (k : ℕ+) :
    Set.finrank ℂ {t : TensorPower N k | ∀ n : N,
      ((n : M) ⊗ₜ[ℂ] op (1 : M)) • t = ((1 : M) ⊗ₜ[ℂ] op (n : M)) • t} =
      Fintype.card G ^ ((k : ℕ) - 1) := by
  classical
  obtain ⟨k, rfl⟩ : ∃ j : ℕ, k = Nat.succPNat j := ⟨k.natPred, (PNat.succPNat_natPred k).symm⟩
  refine (TensorPowerSucc.setFinrank_central N k).trans ?_
  rw [central_eq_span hdec hv hcent k, finrank_span_eq_card, card_prod_eq_one]
  · rfl
  · exact (linearIndependent_unitTensor hdec k).comp _ Subtype.val_injective

end

end Checks.CrossedProduct

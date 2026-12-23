import Canon.BraidRep.Homological.GenericVerma
import Canon.Lemmas.YangBaxter.GenericVermaPower

/-!
# The action on tensor powers of the generic Verma module, on pure tensors

The values of the generators of `U_q(sl₂)` on the basis `v_j` of the generic Verma module, in
which `E` lowers the index with coefficient one, and on the basis of the vectors `F^j v_0`, which
exists when no coefficient of `F` vanishes (`QuantumGroup.GenericVerma.vermaBasis`).  They act on
a pure tensor of `V^{⊗n}` by the familiar coproduct sums
(`QuantumGroup.GenericVerma.powRep_E_tprod`, `powRep_F_tprod`, `powRep_K_tprod`).  The normalised
braiding is given by the closed formula of Jackson and Kerler on the `v_j`
(`QuantumGroup.GenericVerma.braiding_single`) and is the operator of
`Canon.Lemmas.YangBaxter.GenericVerma` on the `F^j v_0`
(`QuantumGroup.GenericVerma.braiding_vermaBasis`).
-/

open scoped TensorProduct

namespace QuantumGroup

namespace GenericVerma

noncomputable section

variable {k : Type*} [Field k] {q s : kˣ}

variable (q s) in
/-- `E` kills the top vector. -/
theorem rep_E_single_zero : rep q s (Uq.E k q _ 0) (Finsupp.single 0 1) = 0 := by
  rw [rep, Uq.liftRootLattice_E, opE_single_zero]

variable (q s) in
/-- `E` lowers the index with coefficient one. -/
theorem rep_E_single_succ (j : ℕ) :
    rep q s (Uq.E k q _ 0) (Finsupp.single (j + 1) 1) = Finsupp.single j 1 := by
  rw [rep, Uq.liftRootLattice_E, opE_single_succ]

variable (q s) in
/-- The value of `F` on a basis vector. -/
theorem rep_F_single (j : ℕ) :
    rep q s (Uq.F k q _ 0) (Finsupp.single j 1) =
      lowerCoeff q s j • Finsupp.single (j + 1) 1 := by
  rw [rep, Uq.liftRootLattice_F, opF_single]

variable (q s) in
/-- The value of `K` on a basis vector. -/
theorem rep_K_single (j : ℕ) :
    rep q s (Uq.K k q _ (Finsupp.single 0 1)) (Finsupp.single j 1) =
      ((s : k) * ((q⁻¹ : kˣ) : k) ^ (2 * j)) • Finsupp.single j 1 := by
  rw [rep, Uq.liftRootLattice_K_single]
  simp only [opK, opDiag_single]
  congr 1
  simp [zpow_neg, zpow_mul, pow_mul, zpow_ofNat, mul_comm]

variable (q s) in
/-- The value of `K⁻¹` on a basis vector. -/
theorem rep_K_neg_single (j : ℕ) :
    rep q s (Uq.K k q _ (-Finsupp.single 0 1)) (Finsupp.single j 1) =
      (((s⁻¹ : kˣ) : k) * (q : k) ^ (2 * j)) • Finsupp.single j 1 := by
  rw [rep, Uq.liftRootLattice_K, ofAdd_neg, map_inv, Uq.torusHom_single]
  simp only [opK, Units.inv_mk, opDiag_single]
  congr 1
  simp [zpow_neg, zpow_mul, pow_mul, zpow_ofNat, mul_comm]

/-- The identification of `V^{⊗n} ⊗ V` with `V^{⊗(n+1)}` puts the vector at the last place. -/
theorem mulEquiv_tprod_tmul (n : ℕ) (g : Fin n → ℕ →₀ k) (x : ℕ →₀ k) :
    ((TensorProduct.congr (LinearEquiv.refl k (⨂[k]^n (ℕ →₀ k)))
        (PiTensorProduct.subsingletonEquiv (0 : Fin 1)).symm).trans TensorPower.mulEquiv)
        (PiTensorProduct.tprod k g ⊗ₜ[k] x) =
      PiTensorProduct.tprod k (Fin.snoc g x) := by
  rw [LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply]
  have h : (PiTensorProduct.subsingletonEquiv (0 : Fin 1)).symm x =
      PiTensorProduct.tprod k fun _ : Fin 1 => x := by
    rw [LinearEquiv.symm_apply_eq, PiTensorProduct.subsingletonEquiv_apply_tprod]
  rw [h, ← Fin.append_right_eq_snoc g (fun _ : Fin 1 => x)]
  exact TensorPower.tprod_mul_tprod k g fun _ => x

/-- The tensor product of two representations on an element of known coproduct. -/
theorem tensorRep_eq {V W : Type*} [AddCommMonoid V] [Module k V] [AddCommMonoid W] [Module k W]
    (ρ : Uq k q (RootDatum.rootLattice CartanDatum.slTwo) →ₐ[k] Module.End k V)
    (σ : Uq k q (RootDatum.rootLattice CartanDatum.slTwo) →ₐ[k] Module.End k W)
    (u : Uq k q (RootDatum.rootLattice CartanDatum.slTwo)) :
    Hopf.tensorRep ρ σ u = Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (M := V) (N := W)
      (Algebra.TensorProduct.map ρ σ (Uq.comul k q _ u)) :=
  rfl

/-- The coproduct sum one factor higher. -/
theorem ite_snoc {n : ℕ} (l : Fin n) (A B C : Module.End k (ℕ →₀ k)) (g : Fin n → ℕ →₀ k)
    (x : ℕ →₀ k) :
    (fun m => (if m < l.castSucc then A else if m = l.castSucc then B else C)
        ((Fin.snoc g x : Fin (n + 1) → ℕ →₀ k) m)) =
      Fin.snoc (fun m => (if m < l then A else if m = l then B else C) (g m)) (C x) := by
  funext m
  cases m using Fin.lastCases with
  | last => simp [Fin.not_lt.2 (Fin.le_last _), (Fin.castSucc_lt_last l).ne']
  | cast m => simp

/-- The last term of the coproduct sum. -/
theorem ite_snoc_last {n : ℕ} (A B C : Module.End k (ℕ →₀ k)) (g : Fin n → ℕ →₀ k)
    (x : ℕ →₀ k) :
    (fun m => (if m < Fin.last n then A else if m = Fin.last n then B else C)
        ((Fin.snoc g x : Fin (n + 1) → ℕ →₀ k) m)) =
      Fin.snoc (fun m => A (g m)) (B x) := by
  funext m
  cases m using Fin.lastCases with
  | last => simp
  | cast m => simp [Fin.castSucc_lt_last]

/-- The action on the tensor power one higher. -/
theorem powRep_succ_snoc (n : ℕ) (u : Uq k q (RootDatum.rootLattice CartanDatum.slTwo))
    (g : Fin n → ℕ →₀ k) (x : ℕ →₀ k) :
    powRep q s (n + 1) u (PiTensorProduct.tprod k (Fin.snoc g x)) =
      ((TensorProduct.congr (LinearEquiv.refl k (⨂[k]^n (ℕ →₀ k)))
        (PiTensorProduct.subsingletonEquiv (0 : Fin 1)).symm).trans TensorPower.mulEquiv)
        (Hopf.tensorRep (powRep q s n) (rep q s) u (PiTensorProduct.tprod k g ⊗ₜ[k] x)) := by
  rw [← mulEquiv_tprod_tmul, powRep, Hopf.tensorPowerRep]
  simp [powRep]

/-- `K μ` acts on every factor. -/
theorem powRep_K_tprod (n : ℕ) (μ : Fin 1 →₀ ℤ) (f : Fin n → ℕ →₀ k) :
    powRep q s n (Uq.K k q _ μ) (PiTensorProduct.tprod k f) =
      PiTensorProduct.tprod k fun m => rep q s (Uq.K k q _ μ) (f m) := by
  induction n with
  | zero =>
    have hc : CoalgebraStruct.counit (R := k)
        (Uq.K k q (RootDatum.rootLattice CartanDatum.slTwo) μ) = 1 := Uq.counit_K μ
    simp [powRep, Hopf.tensorPowerRep, Hopf.trivialRep, hc]
    exact congrArg _ (funext fun m => m.elim0)
  | succ n ih =>
    rw [← Fin.snoc_init_self f, powRep_succ_snoc, tensorRep_eq, Uq.comul_K]
    simp only [Algebra.TensorProduct.map_tmul, Module.endTensorEndAlgHom_apply,
      TensorProduct.AlgebraTensorModule.map_tmul, ih, mulEquiv_tprod_tmul]
    congr 1
    funext m
    cases m using Fin.lastCases <;> simp

/-- `E` acts by the coproduct sum. -/
theorem powRep_E_tprod (n : ℕ) (f : Fin n → ℕ →₀ k) :
    powRep q s n (Uq.E k q _ 0) (PiTensorProduct.tprod k f) =
      ∑ l : Fin n, PiTensorProduct.tprod k fun m => (if m < l then (1 : Module.End k (ℕ →₀ k))
        else if m = l then rep q s (Uq.E k q _ 0)
        else rep q s (Uq.K k q _ (Finsupp.single 0 1))) (f m) := by
  induction n with
  | zero =>
    have hc : CoalgebraStruct.counit (R := k)
        (Uq.E k q (RootDatum.rootLattice CartanDatum.slTwo) 0) = 0 := Uq.counit_E 0
    simp [powRep, Hopf.tensorPowerRep, Hopf.trivialRep, hc]
  | succ n ih =>
    rw [← Fin.snoc_init_self f, powRep_succ_snoc, Fin.sum_univ_castSucc, tensorRep_eq,
      Uq.comul_E]
    simp only [ite_snoc, ite_snoc_last, ← mulEquiv_tprod_tmul, map_add,
      Algebra.TensorProduct.map_tmul, map_one, Module.endTensorEndAlgHom_apply,
      TensorProduct.AlgebraTensorModule.map_tmul, LinearMap.add_apply, Module.End.one_apply,
      ih, TensorProduct.sum_tmul, map_sum]
    rfl

/-- `F` acts by the coproduct sum. -/
theorem powRep_F_tprod (n : ℕ) (f : Fin n → ℕ →₀ k) :
    powRep q s n (Uq.F k q _ 0) (PiTensorProduct.tprod k f) =
      ∑ l : Fin n, PiTensorProduct.tprod k fun m =>
        (if m < l then rep q s (Uq.K k q _ (-Finsupp.single 0 1))
        else if m = l then rep q s (Uq.F k q _ 0)
        else (1 : Module.End k (ℕ →₀ k))) (f m) := by
  induction n with
  | zero =>
    have hc : CoalgebraStruct.counit (R := k)
        (Uq.F k q (RootDatum.rootLattice CartanDatum.slTwo) 0) = 0 := Uq.counit_F 0
    simp [powRep, Hopf.tensorPowerRep, Hopf.trivialRep, hc]
  | succ n ih =>
    rw [← Fin.snoc_init_self f, powRep_succ_snoc, Fin.sum_univ_castSucc, tensorRep_eq,
      Uq.comul_F]
    simp only [ite_snoc, ite_snoc_last, ← mulEquiv_tprod_tmul, map_add,
      Algebra.TensorProduct.map_tmul, map_one, Module.endTensorEndAlgHom_apply,
      TensorProduct.AlgebraTensorModule.map_tmul, LinearMap.add_apply, Module.End.one_apply,
      ih, TensorProduct.sum_tmul, map_sum, powRep_K_tprod]
    rfl

variable (q s) in
/-- The coefficient of `v_(j-1)` in `E v_j` for the basis vectors `v_j = F^j v_0`. -/
def raiseCoeff (j : ℕ) : k :=
  (((q : k) - ((q⁻¹ : kˣ) : k)) ^ 2)⁻¹ * YangBaxter.raiseScalar q s j

/-- It is zero at the top. -/
theorem raiseCoeff_zero : raiseCoeff q s 0 = 0 := by
  simp [raiseCoeff, YangBaxter.raiseScalar]

/-- It is the coefficient of `F` on the vector above. -/
theorem raiseCoeff_succ (j : ℕ) : raiseCoeff q s (j + 1) = lowerCoeff q s j := by
  rw [raiseCoeff, YangBaxter.raiseScalar, lowerCoeff, ← sub_inv_mul_qInt q ((j + 1 : ℕ) : ℤ),
    show (1 : ℤ) - ((j + 1 : ℕ) : ℤ) = -(j : ℤ) by push_cast; ring,
    show ((j + 1 : ℕ) : ℤ) - 1 = (j : ℤ) by push_cast; ring, Nat.cast_succ]
  by_cases hd : (q : k) - ((q⁻¹ : kˣ) : k) = 0
  · rw [hd]
    simp
  · field_simp

/-- The powers of `E` on a basis vector. -/
theorem rep_E_pow_single {a m : ℕ} (h : m ≤ a) :
    (rep q s (Uq.E k q _ 0) ^ m) (Finsupp.single a 1) = Finsupp.single (a - m) 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply, ih (by omega), show a - m = a - (m + 1) + 1 by omega,
      rep_E_single_succ]

/-- The powers of `E` beyond the index kill a basis vector. -/
theorem rep_E_pow_single_of_lt {a m : ℕ} (h : a < m) :
    (rep q s (Uq.E k q _ 0) ^ m) (Finsupp.single a 1) = 0 := by
  obtain ⟨d, rfl⟩ : ∃ d, m = d + (a + 1) := ⟨m - (a + 1), by omega⟩
  rw [pow_add, Module.End.mul_apply, pow_succ', Module.End.mul_apply, rep_E_pow_single le_rfl,
    Nat.sub_self, rep_E_single_zero, map_zero]

/-- The powers of `F` on a basis vector. -/
theorem rep_F_pow_single (c m : ℕ) :
    (rep q s (Uq.F k q _ 0) ^ m) (Finsupp.single c 1) =
      (∏ i ∈ Finset.range m, lowerCoeff q s (c + i)) • Finsupp.single (c + m) 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply, ih, map_smul, rep_F_single, smul_smul,
      Finset.prod_range_succ, add_assoc]

/-- For `q` not a root of unity no q-factorial vanishes. -/
theorem qFactorial_ne_zero_of_pow_ne_one (hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1) (m : ℕ) :
    qFactorial q m ≠ (0 : k) := by
  induction m with
  | zero => simp [qFactorial_zero]
  | succ m ih =>
    rw [qFactorial_succ]
    refine mul_ne_zero ih fun h => YangBaxter.zpow_sub_zpow_neg_ne_zero hq m ?_
    rw [← sub_inv_mul_qInt q ((m : ℤ) + 1), h, mul_zero]

/-- **The coefficient of the divided power** `(q - q⁻¹)^n / [n]! F^n` on `v_j` is
`[n+j choose j] ∏_{i<n} (s q^(-i-j) - s⁻¹ q^(i+j))`. -/
theorem divided_coeff (hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1) (j n : ℕ) :
    ((q : k) - ((q⁻¹ : kˣ) : k)) ^ n / qFactorial q n *
        ∏ i ∈ Finset.range n, lowerCoeff q s (j + i) =
      qBinomial q (n + j) j * ∏ i ∈ Finset.range n,
        ((s : k) * ((q ^ (-((i : ℤ) + j)) : kˣ) : k) -
          ((s⁻¹ : kˣ) : k) * ((q ^ ((i : ℤ) + j) : kˣ) : k)) := by
  have hd : (q : k) - ((q⁻¹ : kˣ) : k) ≠ 0 := by
    simpa using YangBaxter.zpow_sub_zpow_neg_ne_zero hq 0
  have hfac := qFactorial_ne_zero_of_pow_ne_one hq
  induction n with
  | zero => simp [qFactorial_zero, qBinomial_self]
  | succ n ih =>
    have hb := qBinomial_eq_div q (K := k) (n := n + 1 + j) (k := j) (by omega)
      (mul_ne_zero (hfac _) (hfac _))
    have hb' := qBinomial_eq_div q (K := k) (n := n + j) (k := j) (by omega)
      (mul_ne_zero (hfac _) (hfac _))
    rw [Nat.add_sub_cancel] at hb hb'
    have hm : n + 1 + j = n + j + 1 := by omega
    rw [hm, qFactorial_succ] at hb
    push_cast at hb
    have hl : lowerCoeff q s (j + n) = qInt q ((n : ℤ) + j + 1) *
        ((s : k) * ((q ^ (-((n : ℤ) + j)) : kˣ) : k) -
          ((s⁻¹ : kˣ) : k) * ((q ^ ((n : ℤ) + j) : kˣ) : k)) /
            ((q : k) - ((q⁻¹ : kˣ) : k)) := by
      rw [lowerCoeff, Nat.cast_add, add_comm (j : ℤ) (n : ℤ)]
    rw [Finset.prod_range_succ, Finset.prod_range_succ, hl, hm, hb, qFactorial_succ]
    rw [hb'] at ih
    have h1 := hfac n
    have h2 := hfac j
    have h3 : qInt q ((n : ℤ) + 1) ≠ (0 : k) := fun h => hfac (n + 1) (by
      rw [qFactorial_succ, h, mul_zero])
    generalize (s : k) * ((q ^ (-((n : ℤ) + j)) : kˣ) : k) -
      ((s⁻¹ : kˣ) : k) * ((q ^ ((n : ℤ) + j) : kˣ) : k) = P at ih ⊢
    generalize ∏ i ∈ Finset.range n, lowerCoeff q s (j + i) = L at ih ⊢
    field_simp at ih ⊢
    linear_combination (qInt q ((n : ℤ) + j + 1) * P * ((q : k) - ((q⁻¹ : kˣ) : k))) * ih

/-- The value of the series of the R-matrix on a pair of basis vectors. -/
theorem quasiR_single (a c : ℕ) :
    quasiR q s (Finsupp.single a 1 ⊗ₜ[k] Finsupp.single c 1) =
      ∑ m ∈ Finset.range (a + 1),
        ((q : k) ^ (m * (m - 1) / 2) * ((q : k) - ((q⁻¹ : kˣ) : k)) ^ m / qFactorial q m) •
          ((rep q s (Uq.E k q _ 0) ^ m) (Finsupp.single a 1) ⊗ₜ[k]
            (rep q s (Uq.F k q _ 0) ^ m) (Finsupp.single c 1)) := by
  rw [quasiR, show Finsupp.single a (1 : k) ⊗ₜ[k] Finsupp.single c (1 : k) =
    Finsupp.basisSingleOne.tensorProduct Finsupp.basisSingleOne (a, c) by
      simp [Module.Basis.tensorProduct_apply], Module.Basis.constr_basis]

/-- The diagonal factor of the R-matrix on a pair of basis vectors. -/
theorem cartanFactor_single (a c : ℕ) :
    cartanFactor q s (Finsupp.single a 1 ⊗ₜ[k] Finsupp.single c 1) =
      (((s⁻¹ : kˣ) : k) ^ (a + c) * (q : k) ^ (2 * a * c)) •
        (Finsupp.single a 1 ⊗ₜ[k] Finsupp.single c 1) := by
  have h := ((Finsupp.basisSingleOne (R := k) (ι := ℕ)).tensorProduct
      (Finsupp.basisSingleOne (R := k) (ι := ℕ))).constr_basis k
    (fun p : ℕ × ℕ => ((s ^ (-((p.1 : ℤ) + p.2)) * q ^ (2 * (p.1 : ℤ) * p.2) : kˣ) : k) •
      (Finsupp.single p.1 (1 : k) ⊗ₜ[k] Finsupp.single p.2 (1 : k))) (a, c)
  rw [Module.Basis.tensorProduct_apply, Finsupp.coe_basisSingleOne] at h
  rw [cartanFactor, h]
  congr 1
  rw [zpow_neg, ← Nat.cast_add, zpow_natCast,
    show (2 * (a : ℤ) * c) = ((2 * a * c : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
  simp

/-- **The closed formula of Jackson and Kerler for the braiding**:
`Ř (v_a ⊗ v_c) = s^(-(a+c)) ∑ q^(2(a-n)(c+n)) q^(n(n-1)/2) [n+c choose c]
∏_{i<n} (s q^(-i-c) - s⁻¹ q^(i+c)) v_(c+n) ⊗ v_(a-n)`. -/
theorem braiding_single (hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1) (a c : ℕ) :
    braiding q s (Finsupp.single a 1 ⊗ₜ[k] Finsupp.single c 1) =
      ∑ n ∈ Finset.range (a + 1),
        (((s⁻¹ : kˣ) : k) ^ (a + c) * (q : k) ^ (2 * (a - n) * (c + n)) *
          (q : k) ^ (n * (n - 1) / 2) * qBinomial q (n + c) c *
          ∏ i ∈ Finset.range n, ((s : k) * ((q ^ (-((i : ℤ) + c)) : kˣ) : k) -
            ((s⁻¹ : kˣ) : k) * ((q ^ ((i : ℤ) + c) : kˣ) : k))) •
          (Finsupp.single (c + n) 1 ⊗ₜ[k] Finsupp.single (a - n) 1) := by
  simp only [braiding, LinearMap.comp_apply, quasiR_single, map_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn' : n ≤ a := Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
  rw [rep_E_pow_single hn', rep_F_pow_single]
  simp only [map_smul, TensorProduct.tmul_smul, cartanFactor_single, LinearEquiv.coe_coe,
    TensorProduct.comm_tmul, smul_smul]
  rw [show a - n + (c + n) = a + c by omega]
  congr 1
  have := divided_coeff (s := s) hq c n
  linear_combination (((s⁻¹ : kˣ) : k) ^ (a + c) * (q : k) ^ (2 * (a - n) * (c + n)) *
    (q : k) ^ (n * (n - 1) / 2)) * this

section VermaBasis

variable (hs : ∀ j : ℕ, lowerCoeff q s j ≠ 0)

/-- When no coefficient of `F` vanishes, the vectors `F^j v_0` are a basis: the one of the Verma
module. -/
def vermaBasis : Module.Basis ℕ k (ℕ →₀ k) :=
  Finsupp.basisSingleOne.unitsSMul fun j =>
    Units.mk0 (∏ i ∈ Finset.range j, lowerCoeff q s i)
      (Finset.prod_ne_zero_iff.2 fun i _ => hs i)

/-- The values of that basis. -/
theorem vermaBasis_apply (j : ℕ) :
    vermaBasis hs j = (∏ i ∈ Finset.range j, lowerCoeff q s i) • Finsupp.single j 1 := by
  rw [vermaBasis, Module.Basis.unitsSMul_apply, Units.smul_def, Units.val_mk0,
    Finsupp.coe_basisSingleOne]

/-- It starts at the top vector. -/
theorem vermaBasis_zero : vermaBasis hs 0 = Finsupp.single 0 1 := by
  simp [vermaBasis_apply]

/-- `F` raises the index of that basis with coefficient one. -/
theorem rep_F_vermaBasis (j : ℕ) :
    rep q s (Uq.F k q _ 0) (vermaBasis hs j) = vermaBasis hs (j + 1) := by
  rw [vermaBasis_apply, vermaBasis_apply, map_smul, rep_F_single, smul_smul,
    Finset.prod_range_succ]

/-- The powers of `F` on that basis. -/
theorem rep_F_pow_vermaBasis (c m : ℕ) :
    (rep q s (Uq.F k q _ 0) ^ m) (vermaBasis hs c) = vermaBasis hs (c + m) := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', Module.End.mul_apply, ih, rep_F_vermaBasis, add_assoc]

/-- The values of `E` on that basis. -/
theorem rep_E_vermaBasis (j : ℕ) :
    rep q s (Uq.E k q _ 0) (vermaBasis hs j) = raiseCoeff q s j • vermaBasis hs (j - 1) := by
  rcases j with _ | j
  · rw [vermaBasis_zero, rep_E_single_zero, raiseCoeff_zero, zero_smul]
  · rw [vermaBasis_apply, map_smul, rep_E_single_succ, Nat.add_sub_cancel, vermaBasis_apply,
      raiseCoeff_succ, smul_smul, Finset.prod_range_succ, mul_comm]

/-- The powers of `E` on that basis. -/
theorem rep_E_pow_vermaBasis (a m : ℕ) :
    (rep q s (Uq.E k q _ 0) ^ m) (vermaBasis hs a) =
      (∏ i ∈ Finset.range m, raiseCoeff q s (a - i)) • vermaBasis hs (a - m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply, ih, map_smul, rep_E_vermaBasis, smul_smul,
      Finset.prod_range_succ, Nat.sub_add_eq]

/-- The values of `K` on that basis. -/
theorem rep_K_vermaBasis (j : ℕ) :
    rep q s (Uq.K k q _ (Finsupp.single 0 1)) (vermaBasis hs j) =
      ((s : k) * ((q⁻¹ : kˣ) : k) ^ (2 * j)) • vermaBasis hs j := by
  rw [vermaBasis_apply, map_smul, rep_K_single, smul_comm]

/-- The values of `K⁻¹` on that basis. -/
theorem rep_K_neg_vermaBasis (j : ℕ) :
    rep q s (Uq.K k q _ (-Finsupp.single 0 1)) (vermaBasis hs j) =
      (((s⁻¹ : kˣ) : k) * (q : k) ^ (2 * j)) • vermaBasis hs j := by
  rw [vermaBasis_apply, map_smul, rep_K_neg_single, smul_comm]

/-- **The braiding on the vectors `F^j v_0`.** The coefficients satisfy the recursion used by
`YangBaxter.yangBaxter_genericVerma`. -/
theorem braiding_vermaBasis (hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1) :
    ∃ γ : ℕ → ℕ → k, (∀ a, γ a 0 = 1) ∧
      (∀ a n, γ a (n + 1) *
          (((q ^ ((n : ℤ) + 1) : kˣ) : k) - ((q ^ (-((n : ℤ) + 1)) : kˣ) : k)) =
        γ a n * (q : k) ^ n * YangBaxter.raiseScalar q s (a - n)) ∧
      ∀ a c, braiding q s (vermaBasis hs a ⊗ₜ[k] vermaBasis hs c) =
        ∑ n ∈ Finset.range (a + 1),
          (((s⁻¹ : kˣ) : k) ^ (a + c) * (q : k) ^ (2 * (a - n) * (c + n)) * γ a n) •
            (vermaBasis hs (c + n) ⊗ₜ[k] vermaBasis hs (a - n)) := by
  have hne := YangBaxter.zpow_sub_zpow_neg_ne_zero hq
  have hd : (q : k) - ((q⁻¹ : kˣ) : k) ≠ 0 := by simpa using hne 0
  have hfac := qFactorial_ne_zero_of_pow_ne_one hq
  refine ⟨fun a m => (q : k) ^ (m * (m - 1) / 2) * ((q : k) - ((q⁻¹ : kˣ) : k)) ^ m /
    qFactorial q m * ∏ i ∈ Finset.range m, raiseCoeff q s (a - i), fun a => ?_, fun a n => ?_,
    fun a c => ?_⟩
  · simp
  · obtain ⟨t, ht⟩ : ∃ t, (n + 1) * (n + 1 - 1) / 2 = n * (n - 1) / 2 + t ∧ t = n := by
      refine ⟨n, ?_, rfl⟩
      rw [← Finset.sum_range_id, ← Finset.sum_range_id, Finset.sum_range_succ]
    beta_reduce
    rw [ht.1, ht.2, Finset.prod_range_succ, raiseCoeff.eq_1 q s (a - n), qFactorial_succ,
      ← sub_inv_mul_qInt q ((n : ℤ) + 1)]
    have h1 := hfac (n + 1)
    rw [qFactorial_succ, mul_ne_zero_iff] at h1
    have := hfac n
    generalize qInt q ((n : ℤ) + 1) = A at h1 ⊢
    have := h1.2
    field_simp
    ring
  · have hquasi : quasiR q s (vermaBasis hs a ⊗ₜ[k] vermaBasis hs c) =
        ∑ m ∈ Finset.range (a + 1),
          ((q : k) ^ (m * (m - 1) / 2) * ((q : k) - ((q⁻¹ : kˣ) : k)) ^ m / qFactorial q m) •
            ((rep q s (Uq.E k q _ 0) ^ m) (vermaBasis hs a) ⊗ₜ[k]
              (rep q s (Uq.F k q _ 0) ^ m) (vermaBasis hs c)) := by
      simp only [vermaBasis_apply, TensorProduct.smul_tmul_smul, map_smul, quasiR_single,
        Finset.smul_sum]
      exact Finset.sum_congr rfl fun m _ => smul_comm _ _ _
    have hcartan : ∀ a c : ℕ, cartanFactor q s (vermaBasis hs a ⊗ₜ[k] vermaBasis hs c) =
        (((s⁻¹ : kˣ) : k) ^ (a + c) * (q : k) ^ (2 * a * c)) •
          (vermaBasis hs a ⊗ₜ[k] vermaBasis hs c) := by
      intro a c
      simp only [vermaBasis_apply, TensorProduct.smul_tmul_smul, map_smul, cartanFactor_single]
      rw [smul_comm]
    simp only [braiding, LinearMap.comp_apply, hquasi, map_sum, map_smul, rep_E_pow_vermaBasis,
      rep_F_pow_vermaBasis, ← TensorProduct.smul_tmul', hcartan, LinearEquiv.coe_coe,
      TensorProduct.comm_tmul, smul_smul]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' : m ≤ a := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
    rw [show a - m + (c + m) = a + c by omega]
    congr 1
    ring

end VermaBasis

end

end GenericVerma

end QuantumGroup

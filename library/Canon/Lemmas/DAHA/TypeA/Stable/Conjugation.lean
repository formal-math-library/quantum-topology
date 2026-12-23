/-
Invariance of the Macdonald polynomials under the inversion of both parameters.
-/
import Canon.Lemmas.DAHA.TypeA.Stable.Triangular
import Canon.Lemmas.DAHA.TypeA.Stable.SymmetricWords
import Canon.Lemmas.DAHA.TypeA.Stable.StableOperators
import Canon.Lemmas.DAHA.TypeA.BoxMacdonald

/-!
# The inversion of `q` and `t`

If `σ` inverts `q` and `v`, the substitution `X ↦ X⁻¹` and the map `σ` on coefficients followed
by that substitution both carry a Macdonald polynomial to a symmetric eigenfunction of the
Macdonald operator with one extreme coefficient, so they agree.

## Main results

* `DAHA.TypeA.IsMacdonaldPolynomial.map_eq`: the coefficients are fixed by `σ`.
-/

noncomputable section

namespace DAHA.TypeA

variable {K : Type*} [Field K] {n : ℕ} {q e v : Kˣ}

/-! ### Inversion of the coefficients and the variables -/

/-- A map of the coefficients followed by `X ↦ X⁻¹`. -/
def conjugateVars (σ : K →+* K) : Laurent K n →+* Laurent K n :=
  (AddMonoidAlgebra.mapRingHom (Exponent n) σ).comp (invertVars (K := K) (n := n)).toRingHom

/-- The coefficients of the conjugate. -/
theorem coeff_conjugateVars (σ : K →+* K) (f : Laurent K n) (a : Exponent n) :
    (conjugateVars σ f).coeff a = σ (f.coeff (-a)) := by
  simp [conjugateVars, invertVars]

/-- The conjugate of a scalar multiple. -/
theorem conjugateVars_smul (σ : K →+* K) (c : K) (f : Laurent K n) :
    conjugateVars σ (c • f) = σ c • conjugateVars σ f :=
  AddMonoidAlgebra.ext (Finsupp.ext fun a => by simp [coeff_conjugateVars])

/-- The conjugate of a monomial. -/
theorem conjugateVars_mon (σ : K →+* K) (a : Exponent n) :
    conjugateVars σ (mon a : Laurent K n) = mon (-a) := by
  simp [conjugateVars, invertVars, mon]

/-- The conjugation commutes with the exchanges. -/
theorem conjugateVars_simpleSwap (σ : K →+* K) (i : Fin n) (f : Laurent K n) :
    conjugateVars σ (simpleSwap i f) = simpleSwap i (conjugateVars σ f) := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun a => ?_)
  simp only [coeff_conjugateVars, simpleSwap, AddMonoidAlgebra.coeff_domCongr, map_neg]

variable {σ : K →+* K}

/-- A power of an inverted unit. -/
theorem map_zpow_of_inv {u : Kˣ} (h : σ (u : K) = ↑u⁻¹) (m : ℤ) :
    σ ((u ^ m : Kˣ) : K) = ((u ^ (-m) : Kˣ) : K) := by
  have hu : Units.map (σ : K →* K) u = u⁻¹ := Units.ext h
  have := congrArg Units.val (map_zpow (Units.map (σ : K →* K)) u m)
  rw [hu, inv_zpow'] at this
  exact this

/-- The conjugation carries `T` to `T⁻¹` when `σ` inverts `v`. -/
theorem conjugateVars_heckeUnit (hv : σ (v : K) = ↑v⁻¹) {i : ℕ} (hi : i < n) (f : Laurent K n) :
    conjugateVars σ ((heckeUnit (n := n) v i).val f) =
      ((heckeUnit (n := n) v i)⁻¹).val (conjugateVars σ f) := by
  set j : Fin n := ⟨i, hi⟩
  have hv' : σ ((↑v⁻¹ : K)) = v := by rw [Units.val_inv_eq_inv_val, map_inv₀, hv]; simp
  rw [heckeUnit_apply v hi, heckeUnit_inv_apply v hi]
  refine mul_left_cancel₀ (mon_sub_one_ne_zero (K := K) (root_ne_zero j)) ?_
  have h := congrArg (conjugateVars σ) (demazureLusztig_spec v j f)
  simp only [map_mul, map_add, map_sub, map_one, conjugateVars_smul, conjugateVars_mon,
    conjugateVars_simpleSwap, hv, hv'] at h
  set z : Laurent K n := mon (root j)
  set g := conjugateVars σ f
  have hz : z * mon (-root j) = 1 := by rw [mon_mul, add_neg_cancel, mon_zero]
  rw [mul_sub, demazureLusztig_spec]
  calc (z - 1) * conjugateVars σ (demazureLusztig v j f)
      = -z * ((mon (-root j) - 1) * conjugateVars σ (demazureLusztig v j f)) := by
        linear_combination (conjugateVars σ (demazureLusztig v j f)) * hz
    _ = -z * ((↑v⁻¹ : K) • ((mon (-root j) - 1) * simpleSwap j g) +
          ((↑v⁻¹ : K) - v) • (simpleSwap j g - g)) := by rw [h]
    _ = _ := by
        simp only [mul_add, mul_smul_comm, ← mul_assoc,
          show -z * (mon (-root j) - 1) = z - 1 by linear_combination -hz]
        simp only [neg_mul, sub_smul, sub_mul, mul_sub, one_mul]
        module

/-- The conjugation commutes with the shift when `σ` inverts `q`. -/
theorem conjugateVars_shift (hq : σ (q : K) = ↑q⁻¹) (f : Laurent K n) :
    conjugateVars σ (scaledShift q 1 f) = scaledShift q 1 (conjugateVars σ f) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | single a c =>
    rw [show (AddMonoidAlgebra.single a c : Laurent K n) = c • mon a by
      simp [mon, AddMonoidAlgebra.smul_single]]
    simp only [map_smul, conjugateVars_smul, conjugateVars_mon, shift_mon, map_neg]
    congr 2
    simp [shiftScalar, map_zpow_of_inv hq, -Units.val_zpow_eq_zpow_val]

/-- The conjugation carries a unit to another one if it intertwines them. -/
def Conjugates (σ : K →+* K) (W W' : (Module.End K (Laurent K n))ˣ) : Prop :=
  ∀ f, conjugateVars σ (W.val f) = W'.val (conjugateVars σ f)

/-- Intertwined units multiply. -/
theorem Conjugates.mul {W W' V V' : (Module.End K (Laurent K n))ˣ} (hW : Conjugates σ W W')
    (hV : Conjugates σ V V') : Conjugates σ (W * V) (W' * V') := fun f => by
  simp only [Units.val_mul, Module.End.mul_apply, hW _, hV _]

/-- Intertwined units invert. -/
theorem Conjugates.inv {W W' : (Module.End K (Laurent K n))ˣ} (hW : Conjugates σ W W') :
    Conjugates σ W⁻¹ W'⁻¹ := fun f => by
  have h := congrArg (W'⁻¹).val (hW ((W⁻¹).val f))
  rw [← Module.End.mul_apply W.val, Units.mul_inv, Module.End.one_apply,
    ← Module.End.mul_apply (W'⁻¹).val, Units.inv_mul, Module.End.one_apply] at h
  exact h.symm

/-- The conjugation on the products `T_(k-1) ⋯ T_0`. -/
theorem conjugates_down (hv : σ (v : K) = ↑v⁻¹) {k : ℕ} (hk : k ≤ n) :
    Conjugates σ (Words.down (heckeUnit (n := n) v) k)
      (Words.down (fun i => (heckeUnit (n := n) v i)⁻¹) k) := by
  induction k with
  | zero => exact fun _ => rfl
  | succ k ih =>
    exact Conjugates.mul (fun f => conjugateVars_heckeUnit hv (by omega) f) (ih (by omega))

/-! ### The two chains -/

/-- A letter fixes the chains that start beyond it. -/
theorem heckeUnit_chain_apply {u : Laurent K n}
    (hu : ∀ i, i + 1 < n → (heckeUnit (n := n) v i).val u = (v : K) • u) {m k : ℕ}
    (hmk : m + 2 ≤ k) (hk : k ≤ n) :
    (heckeUnit (n := n) v m).val ((Words.down (fun i => (heckeUnit (n := n) v i)⁻¹) k *
        (Words.down (fun i => (heckeUnit (n := n) v i)⁻¹) n)⁻¹).val u) =
      (v : K) • (Words.down (fun i => (heckeUnit (n := n) v i)⁻¹) k *
        (Words.down (fun i => (heckeUnit (n := n) v i)⁻¹) n)⁻¹).val u := by
  induction hd : n - k generalizing k with
  | zero =>
    obtain rfl : k = n := by omega
    rw [mul_inv_cancel, Units.val_one, Module.End.one_apply]
    exact hu m (by omega)
  | succ d ih =>
    have h := ih (k := k + 1) (by omega) (by omega) (by omega)
    have hcomm := ((operator_rels (n := n) (1 : Kˣ) 1 v).far m k (by omega) (by omega)).eq
    have hstep : Words.down (fun i => (heckeUnit (n := n) v i)⁻¹) k *
        (Words.down (fun i => (heckeUnit (n := n) v i)⁻¹) n)⁻¹ = heckeUnit v k *
          (Words.down (fun i => (heckeUnit (n := n) v i)⁻¹) (k + 1) *
            (Words.down (fun i => (heckeUnit (n := n) v i)⁻¹) n)⁻¹) := by
      simp [Words.down, mul_assoc]
    rw [hstep, Units.val_mul, Module.End.mul_apply, ← Module.End.mul_apply
      (heckeUnit v m).val, ← Units.val_mul, hcomm, Units.val_mul, Module.End.mul_apply, h, map_smul]

/-- The weighted sums of the chains of the `T⁻¹` and of the `T` agree. -/
theorem sum_chain_inv_eq {u : Laurent K n}
    (hu : ∀ i, i + 1 < n → (heckeUnit (n := n) v i).val u = (v : K) • u) :
    ∑ k ∈ Finset.range (n + 1), ((v ^ k : Kˣ) : K) •
        (Words.down (heckeUnit (n := n) v) k * (Words.down (heckeUnit (n := n) v) n)⁻¹).val u =
      ∑ k ∈ Finset.range (n + 1), ((v ^ (-(k : ℤ)) : Kˣ) : K) •
        (Words.down (fun i => (heckeUnit (n := n) v i)⁻¹) k *
          (Words.down (fun i => (heckeUnit (n := n) v i)⁻¹) n)⁻¹).val u := by
  set B : ℕ → Laurent K n := fun k =>
    (Words.down (heckeUnit (n := n) v) k * (Words.down (heckeUnit (n := n) v) n)⁻¹).val u
  set A : ℕ → Laurent K n := fun k => (Words.down (fun i => (heckeUnit (n := n) v i)⁻¹) k *
    (Words.down (fun i => (heckeUnit (n := n) v i)⁻¹) n)⁻¹).val u
  set t : K := (v : K) ^ 2
  set U : ℕ → Laurent K n := fun m =>
    ∑ k ∈ Finset.Ico m (n + 1), ((v ^ (-(k : ℤ)) : Kˣ) : K) • A k
  have hv : (v : K) ≠ 0 := v.ne_zero
  have key : ∀ m, m ≤ n → ((v ^ m : Kˣ) : K) • B m =
      (t ^ m * ((v ^ (-(m : ℤ)) : Kˣ) : K)) • A m + (t ^ m - t ^ (m + 1)) • U (m + 1) := by
    intro m hm
    induction hd : n - m generalizing m with
    | zero =>
      obtain rfl : m = n := by omega
      have h0 : U (m + 1) = 0 := by simp [U]
      simp only [B, A, h0, smul_zero, add_zero, mul_inv_cancel, Units.val_one,
        Module.End.one_apply]
      congr 1
      simp only [t, zpow_neg, zpow_natCast, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
      field_simp
      ring
    | succ d ih =>
      have hmn : m < n := by omega
      have hA : A m = (heckeUnit (n := n) v m).val (A (m + 1)) := by
        simp only [A, ← Module.End.mul_apply, ← Units.val_mul]
        congr 2
        simp [Words.down, mul_assoc]
      have hB : B m = ((heckeUnit (n := n) v m)⁻¹).val (B (m + 1)) := by
        simp only [B, ← Module.End.mul_apply, ← Units.val_mul]
        congr 2
        simp [Words.down, mul_assoc]
      have hU : U (m + 1) = ((v ^ (-((m + 1 : ℕ) : ℤ)) : Kˣ) : K) • A (m + 1) + U (m + 2) :=
        Finset.sum_eq_sum_Ico_succ_bot (by omega) _
      have hinv : ((heckeUnit (n := n) v m)⁻¹).val (U (m + 2)) = (↑v⁻¹ : K) • U (m + 2) := by
        have h : (heckeUnit (n := n) v m).val (U (m + 2)) = (v : K) • U (m + 2) := by
          simp only [U, map_sum, map_smul, Finset.smul_sum]
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [Finset.mem_Ico] at hk
          rw [heckeUnit_chain_apply hu (by omega) (by omega), smul_comm]
        have h' := congrArg ((heckeUnit (n := n) v m)⁻¹).val h
        rw [← Module.End.mul_apply, Units.inv_mul, Module.End.one_apply, map_smul] at h'
        conv_rhs => rw [h', smul_smul, Units.inv_mul, one_smul]
      have hAinv : ((heckeUnit (n := n) v m)⁻¹).val (A (m + 1)) =
          A m - ((v : K) - ↑v⁻¹) • A (m + 1) := by
        rw [hA, heckeUnit_inv_apply v hmn, heckeUnit_apply v hmn]
      have h := ih (m + 1) (by omega) (by omega)
      have hB' : B (m + 1) = ((v ^ (-((m + 1 : ℕ) : ℤ)) : Kˣ) : K) •
          ((v ^ (m + 1) : Kˣ) : K) • B (m + 1) := by
        rw [smul_smul, ← Units.val_mul, ← zpow_natCast v (m + 1), ← zpow_add, neg_add_cancel,
          zpow_zero, Units.val_one, one_smul]
      rw [hB, hB', h, map_smul, map_add, map_smul, map_smul, hinv, hAinv, hU, show m + 1 + 1 =
        m + 2 from rfl]
      simp only [t, zpow_neg, zpow_natCast, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
      match_scalars <;> field_simp <;> ring
  have hS : ∀ m, m ≤ n + 1 →
      ∑ k ∈ Finset.Ico m (n + 1), ((v ^ k : Kˣ) : K) • B k = t ^ m • U m := by
    intro m hm
    induction hd : n + 1 - m generalizing m with
    | zero =>
      obtain rfl : m = n + 1 := by omega
      simp [U]
    | succ d ih =>
      have hU : U m = ((v ^ (-(m : ℤ)) : Kˣ) : K) • A m + U (m + 1) :=
        Finset.sum_eq_sum_Ico_succ_bot (by omega) _
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega), key m (by omega),
        ih (m + 1) (by omega) (by omega), hU, smul_add, smul_smul, sub_smul]
      abel
  have := hS 0 (Nat.zero_le _)
  simpa only [U, pow_zero, one_smul, Finset.range_eq_Ico] using this

/-- The shift moves a letter down. -/
theorem heckeUnit_shiftInv_apply {g : Laurent K n} {i : ℕ} (hi : i + 1 < n)
    (hg : (heckeUnit (n := n) v (i + 1)).val g = (v : K) • g) :
    (heckeUnit (n := n) v i).val ((shiftUnit q 1)⁻¹.val g) =
      (v : K) • (shiftUnit q (1 : Kˣ))⁻¹.val g := by
  have h : heckeUnit (n := n) v i * (shiftUnit q (1 : Kˣ))⁻¹ =
      (shiftUnit q 1)⁻¹ * heckeUnit v (i + 1) := by
    rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, (operator_rels (n := n) q 1 v).p_shift i hi,
      mul_inv_cancel_right]
  rw [← Module.End.mul_apply, ← Units.val_mul, h, Units.val_mul, Module.End.mul_apply, hg,
    map_smul]

/-- The Macdonald operator on the conjugate of a symmetric polynomial. -/
theorem macdonaldOperator_conjugateVars (hq : σ (q : K) = ↑q⁻¹) (hv : σ (v : K) = ↑v⁻¹)
    {f : Laurent K n} (hf : ∀ i, simpleSwap i f = f) :
    macdonaldOperator n q v (conjugateVars σ f) =
      ((v : K) ^ 2) ^ n • conjugateVars σ (macdonaldOperator n q v f) := by
  set g := conjugateVars σ f
  have hg : ∀ i, simpleSwap i g = g := fun i => by rw [← conjugateVars_simpleSwap, hf]
  set u := (shiftUnit q (1 : Kˣ))⁻¹.val g
  have hu : ∀ i, i + 1 < n → (heckeUnit (n := n) v i).val u = (v : K) • u := fun i hi =>
    heckeUnit_shiftInv_apply hi (heckeUnit_of_symmetric hg hi)
  have hπ : Conjugates σ (shiftUnit (n := n) q 1)⁻¹ (shiftUnit q 1)⁻¹ :=
    Conjugates.inv fun f => conjugateVars_shift hq f
  have hL : macdonaldOperator n q v g = ((v ^ n : Kˣ) : K) •
      ∑ k ∈ Finset.range (n + 1), ((v ^ k : Kˣ) : K) •
        (Words.down (heckeUnit (n := n) v) k * (Words.down (heckeUnit (n := n) v) n)⁻¹).val u := by
    rw [macdonaldOperator_eq, LinearMap.smul_apply, LinearMap.sum_apply]
    refine congrArg _ (Finset.sum_congr rfl fun k hk => ?_)
    rw [polynomialRep_yInv_symmetric hg (by simpa using Nat.le_of_lt_succ (Finset.mem_range.1 hk))]
    rfl
  have hR : conjugateVars σ (macdonaldOperator n q v f) = ((v ^ (-(n : ℤ)) : Kˣ) : K) •
      ∑ k ∈ Finset.range (n + 1), ((v ^ (-(k : ℤ)) : Kˣ) : K) •
        (Words.down (fun i => (heckeUnit (n := n) v i)⁻¹) k *
          (Words.down (fun i => (heckeUnit (n := n) v i)⁻¹) n)⁻¹).val u := by
    rw [macdonaldOperator_eq, LinearMap.smul_apply, LinearMap.sum_apply, conjugateVars_smul,
      map_sum, ← zpow_natCast, map_zpow_of_inv hv]
    refine congrArg _ (Finset.sum_congr rfl fun k hk => ?_)
    have hk' : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 hk)
    rw [polynomialRep_yInv_symmetric hf hk', conjugateVars_smul, ← zpow_natCast,
      map_zpow_of_inv hv, ((conjugates_down hv hk').mul (conjugates_down hv le_rfl).inv).mul hπ f]
    rfl
  rw [hL, hR, sum_chain_inv_eq hu, smul_smul]
  congr 1
  simp only [zpow_neg, zpow_natCast, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
  field_simp
  ring

/-! ### The reflection -/

/-- The exponent map `a ↦ -a ∘ rev`. -/
def reflectExponent (n : ℕ) : Exponent n ≃+ Exponent n where
  toFun a j := -a j.rev
  invFun a j := -a j.rev
  left_inv a := funext fun j => by simp
  right_inv a := funext fun j => by simp
  map_add' a b := funext fun j => by simp [add_comm]

/-- The substitution `X_(j+1) ↦ X_(N-j)⁻¹`. -/
def reflectVars : Laurent K n ≃ₐ[K] Laurent K n :=
  AddMonoidAlgebra.domCongr K K (reflectExponent n)

/-- The reflection of a monomial. -/
theorem reflectVars_mon (a : Exponent n) :
    reflectVars (mon a : Laurent K n) = mon (reflectExponent n a) := by
  simp [reflectVars, mon]

/-- The reflection carries `T_(i+1)` to `T_(n-i)`. -/
theorem reflectVars_demazureLusztig (v : Kˣ) (i : Fin n) (f : Laurent K n) :
    reflectVars (demazureLusztig v i f) = demazureLusztig v i.rev (reflectVars f) := by
  have e1 : i.castSucc.rev = i.rev.succ := Fin.rev_castSucc i
  have e2 : i.succ.rev = i.rev.castSucc := Fin.rev_succ i
  refine intertwine v reflectVars.toAlgHom ?_ (fun g => ?_) f
  · show reflectVars (mon (root i)) = _
    rw [reflectVars_mon]
    congr 1
    funext j
    simp only [reflectExponent, AddEquiv.coe_mk, Equiv.coe_fn_mk, root, eps, Pi.sub_apply,
      Pi.single_apply, ← e1, ← e2, Fin.rev_eq_iff]
    split_ifs <;> simp
  · refine AlgHom.congr_fun (φ₁ := reflectVars.toAlgHom.comp (simpleSwap i).toAlgHom)
      (φ₂ := (simpleSwap i.rev).toAlgHom.comp reflectVars.toAlgHom)
      (laurent_algHom_ext fun k => ?_) g
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, simpleSwap_mon, reflectVars_mon]
    congr 1
    funext j
    show -eps k (Equiv.swap i.castSucc i.succ j.rev) =
      -eps k (Equiv.swap i.rev.castSucc i.rev.succ j).rev
    rw [← e2, ← e1]
    have h := (Fin.revPerm (n := n + 1)).injective.swap_apply i.succ i.castSucc j.rev
    simp only [Fin.revPerm_apply, Fin.rev_rev] at h
    rw [h, Fin.rev_rev, Equiv.swap_comm]

/-- The reflection inverts the shift. -/
theorem reflectVars_shift (f : Laurent K n) :
    reflectVars (scaledShift q 1 f) = (scaledShift q 1).symm (reflectVars f) := by
  rw [AlgEquiv.eq_symm_apply]
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | single a c =>
    rw [show (AddMonoidAlgebra.single a c : Laurent K n) = c • mon a by
      simp [mon, AddMonoidAlgebra.smul_single]]
    have h0 : rotate n a 0 = a (Fin.last n) :=
      congrArg a ((Equiv.symm_apply_eq _).2 finRotate_last.symm)
    have hfin : ∀ i : Fin (n + 1), i.rev = finRotate (n + 1) (finRotate (n + 1) i).rev :=
      fun i => by
      ext
      simp only [coe_finRotate, Fin.val_rev, Fin.ext_iff, Fin.val_last]
      split_ifs <;> omega
    simp only [map_smul, shift_mon, reflectVars_mon, smul_smul]
    congr 1
    · rw [mul_assoc, ← Units.val_mul]
      simp [shiftScalar, reflectExponent, h0, -Units.val_zpow_eq_zpow_val]
    · congr 1
      funext j
      show -a ((finRotate (n + 1)).symm ((finRotate (n + 1)).symm j).rev) = -a j.rev
      rw [(Equiv.symm_apply_eq _).2 (show ((finRotate (n + 1)).symm j).rev =
        finRotate (n + 1) j.rev by rw [hfin, Equiv.apply_symm_apply])]

/-- The reflection of the variables intertwines the reflection of the algebra. -/
theorem polynomialRep_reflectHom (H : ScaledAlgebra n q 1 v) (f : Laurent K n) :
    scaledRep n q 1 v (reflectHom H) (reflectVars f) =
      reflectVars (scaledRep n q 1 v H f) := by
  let R : (Module.End K (Laurent K n))ˣ :=
    ⟨reflectVars.toLinearMap, reflectVars.symm.toLinearMap,
      LinearMap.ext reflectVars.apply_symm_apply, LinearMap.ext reflectVars.symm_apply_apply⟩
  obtain ⟨hX, hP, hT⟩ := polynomialRep_units n q 1 v
  obtain ⟨hrx, hrp, hrt⟩ := reflectHom_apply (n := n) (q := q) (e := 1) (v := v)
  have hunit : ∀ {w : (ScaledAlgebra n q 1 v)ˣ} {W : (Module.End K (Laurent K n))ˣ},
      Units.map (scaledRep n q 1 v : ScaledAlgebra n q 1 v →* Module.End K (Laurent K n)) w = W →
        ∀ g, scaledRep n q 1 v (w : ScaledAlgebra n q 1 v) g = W.val g :=
    fun h g => LinearMap.congr_fun (congrArg Units.val h) g
  have key : (scaledRep n q 1 v).comp reflectHom = (conj R).comp (scaledRep n q 1 v) := by
    refine hom_ext ?_ ?_ fun i hi => ?_ <;> refine LinearMap.ext fun g => ?_
    · show scaledRep n q 1 v (reflectHom (xUnit : (ScaledAlgebra n q 1 v)ˣ)) g =
        reflectVars (scaledRep n q 1 v (xUnit : (ScaledAlgebra n q 1 v)ˣ) (reflectVars.symm g))
      rw [hunit hX, monUnit_apply, map_mul, AlgEquiv.apply_symm_apply, reflectVars_mon]
      have hx : scaledRep n q 1 v (reflectHom (xUnit : (ScaledAlgebra n q 1 v)ˣ)) g =
          scaledRep n q 1 v (scaledOfLaurent (invertVars (mon (eps (Fin.last n))))) g := by
        rw [algHom_invertVars_mon_eps _ (ofLaurent_mon_eps (Fin.last n))]
        exact LinearMap.congr_fun (congrArg (scaledRep n q 1 v) (congrArg Units.val hrx)) g
      rw [hx, polynomialRep_ofLaurent, invertVars_mon]
      congr 2
      funext j
      simp [reflectExponent, eps, Pi.single_apply, Fin.rev_eq_iff]
    · show scaledRep n q 1 v (reflectHom (piUnit : (ScaledAlgebra n q 1 v)ˣ)) g =
        reflectVars (scaledRep n q 1 v (piUnit : (ScaledAlgebra n q 1 v)ˣ) (reflectVars.symm g))
      rw [hunit hP, shiftUnit_apply, reflectVars_shift, AlgEquiv.apply_symm_apply]
      refine (LinearMap.congr_fun
        (congrArg (scaledRep n q 1 v) (congrArg Units.val hrp)) g).trans ?_
      exact hunit (W := (shiftUnit q 1)⁻¹) (by rw [map_inv, hP]) g
    · show scaledRep n q 1 v (reflectHom (tUnit i : (ScaledAlgebra n q 1 v)ˣ)) g =
        reflectVars (scaledRep n q 1 v (tUnit i : (ScaledAlgebra n q 1 v)ˣ) (reflectVars.symm g))
      rw [hunit (hT i), heckeUnit_apply v hi, reflectVars_demazureLusztig,
        AlgEquiv.apply_symm_apply]
      refine (LinearMap.congr_fun (congrArg (scaledRep n q 1 v)
        (congrArg Units.val ((hrt i).trans (if_pos hi)))) g).trans ?_
      rw [hunit (hT _), heckeUnit_apply v (show n - 1 - i < n by omega)]
      congr 2
      ext
      simp [Fin.val_rev]
      omega
  have h := LinearMap.congr_fun (AlgHom.congr_fun key H) (reflectVars f)
  refine h.trans ?_
  show reflectVars (scaledRep n q 1 v H (reflectVars.symm (reflectVars f))) = _
  rw [AlgEquiv.symm_apply_apply]

/-- The reflection of a symmetric polynomial inverts its variables. -/
theorem reflectVars_of_symmetric {f : Laurent K n} (hf : ∀ i, simpleSwap i f = f) :
    reflectVars f = invertVars f := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun a => ?_)
  simp only [reflectVars, invertVars, AddMonoidAlgebra.coeff_domCongr]
  exact coeff_comp_perm hf (-a) Fin.revPerm

/-! ### The Macdonald polynomials -/

/-- The Macdonald operator as a function of the `Y`. -/
theorem macdonaldOperator_eq_yLaurent (n : ℕ) (q v : Kˣ) :
    macdonaldOperator n q v = ((v ^ n : Kˣ) : K) •
      scaledRep n q 1 v (yLaurent (invertVars (variableSum K n))) := by
  rw [macdonaldOperator_eq, variableSum, map_sum, map_sum, map_sum,
    Finset.sum_range fun i => scaledRep n q 1 v _]
  refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
  rw [algHom_invertVars_mon_eps _ (yLaurent_mon_eps j)]

/-- A symmetric function of the `Y` keeps symmetric polynomials symmetric. -/
theorem simpleSwap_polynomialRep_yLaurent {b f : Laurent K n} (hb : ∀ i, simpleSwap i b = b)
    (hf : ∀ i, simpleSwap i f = f) (i : Fin n) :
    simpleSwap i (scaledRep n q e v (yLaurent b) f) =
      scaledRep n q e v (yLaurent b) f := by
  refine simpleSwap_eq_of_heckeUnit (v := v) ?_
  have hT : ∀ g, scaledRep n q e v (tUnit i : (ScaledAlgebra n q e v)ˣ) g =
      (heckeUnit (n := n) v i).val g := fun g =>
    LinearMap.congr_fun (congrArg Units.val ((polynomialRep_units n q e v).2.2 i)) g
  rw [← hT, ← Module.End.mul_apply, ← map_mul, (commute_tUnit_yLaurent hb (i : ℕ)).eq, map_mul,
    Module.End.mul_apply, hT,
    heckeUnit_of_symmetric hf i.2, map_smul]

/-- The potential for the weight `0` does not see `a ↦ -a`. -/
theorem potential_zero_neg (a : Exponent n) : potential 0 (-a) = potential 0 a := by
  simp [potential, weightMax]

/-- **The Macdonald polynomials are fixed by the inversion of `q` and `t`.** -/
theorem IsMacdonaldPolynomial.map_eq (h : IndependentParameters q v) (hq : σ (q : K) = ↑q⁻¹)
    (hv : σ (v : K) = ↑v⁻¹) {μ : YoungDiagram} {P : Laurent K n}
    (hP : IsMacdonaldPolynomial q v μ P) (a : Exponent n) : σ (P.coeff a) = P.coeff a := by
  have hne : P ≠ 0 := fun h0 => by simpa [h0] using hP.monic
  have hB := simpleSwap_variableSum (K := K) (n := n)
  -- `∑ Y` acts on `P` by a scalar, as it commutes with `D`
  set Y := scaledRep n q 1 v (yLaurent (variableSum K n))
  obtain ⟨s, hs⟩ : ∃ s : K, Y P = s • P := by
    refine ⟨(Y P).coeff (partitionExponent n μ), ?_⟩
    refine eq_of_eigen h (simpleSwap_polynomialRep_yLaurent hB hP.symmetric)
      (fun i => by rw [map_smul, hP.symmetric]) (b := partitionExponent n μ ∘ Fin.revPerm)
      ?_ (by rw [map_smul, ← macdonaldEigenvalue_eq, hP.eigen, smul_comm]) ?_
    · rw [← macdonaldEigenvalue_eq]
      have hc : macdonaldOperator n q v * Y = Y * macdonaldOperator n q v := by
        simp only [Y, macdonaldOperator_eq_yLaurent, smul_mul_assoc, mul_smul_comm, ← map_mul,
          mul_comm (invertVars _) (variableSum K n)]
      rw [← Module.End.mul_apply, hc, Module.End.mul_apply, hP.eigen, map_smul]
    · rw [coeff_comp_perm (simpleSwap_polynomialRep_yLaurent hB hP.symmetric),
        AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, coeff_comp_perm hP.symmetric, hP.monic,
        smul_eq_mul, mul_one]
  -- the two inverted polynomials
  set G := conjugateVars σ P
  set F := invertVars P
  have hGs : ∀ i, simpleSwap i G = G := fun i => by
    rw [← conjugateVars_simpleSwap, hP.symmetric]
  have hFs : ∀ i, simpleSwap i F = F := simpleSwap_invertVars hP.symmetric
  have hGe : ∃ x : K, macdonaldOperator n q v G = x • G := by
    refine ⟨((v : K) ^ 2) ^ n * σ (macdonaldEigenvalue n q v μ), ?_⟩
    rw [macdonaldOperator_conjugateVars hq hv hP.symmetric, hP.eigen, conjugateVars_smul,
      smul_smul]
  have hFe : ∃ x : K, macdonaldOperator n q v F = x • F := by
    refine ⟨((v ^ n : Kˣ) : K) * s, ?_⟩
    rw [macdonaldOperator_eq_yLaurent, LinearMap.smul_apply, ← reflectHom_yLaurent hB,
      show F = reflectVars P from (reflectVars_of_symmetric hP.symmetric).symm,
      polynomialRep_reflectHom, hs, map_smul, smul_smul]
  set a₀ := -partitionExponent n μ
  have hcoeff : G.coeff a₀ = 1 ∧ F.coeff a₀ = 1 := by
    simp [G, F, a₀, coeff_conjugateVars, invertVars, hP.monic]
  have hbound : ∀ c, P.coeff (-c) ≠ 0 → potential 0 c ≤ potential 0 a₀ := fun c hc => by
    have he := hP.eigen
    rw [macdonaldEigenvalue_eq] at he
    have := (potential_le_of_eigen h hP.symmetric hne he 0).2 (-c) hc
    rwa [potential_comp_perm, potential_zero_neg, ← potential_zero_neg (partitionExponent n μ)]
      at this
  have heq : ∀ {Q : Laurent K n}, (∀ i, simpleSwap i Q = Q) → Q.coeff a₀ = 1 →
      (∀ c, Q.coeff c ≠ 0 → P.coeff (-c) ≠ 0) → (∃ x : K, macdonaldOperator n q v Q = x • Q) →
      macdonaldOperator n q v Q = exponentEigenvalue q v (a₀ ∘ Tuple.sort a₀) • Q := by
    rintro Q hQ h1 hsup ⟨x, hx⟩
    rw [hx, eigenvalue_of_extreme hQ hx (w := 0) (a := a₀) (by rw [h1]; exact one_ne_zero)
      fun c hc => hbound c (hsup c hc)]
  have hGF : G = F := by
    refine eq_of_eigen h hGs hFs
      (heq hGs hcoeff.1 (fun c hc h0 => hc (by simp [G, coeff_conjugateVars, h0])) hGe)
      (heq hFs hcoeff.2 (fun c hc h0 => hc (by simp [F, invertVars, h0])) hFe) ?_
    rw [coeff_comp_perm hGs, coeff_comp_perm hFs, hcoeff.1, hcoeff.2]
  have := congrArg (fun g : Laurent K n => g.coeff (-a)) hGF
  simpa [G, F, coeff_conjugateVars, invertVars] using this

end DAHA.TypeA

/-
The extremal vectors of the integrable highest weight modules along a reduced word.
-/
import Canon.Lemmas.Crystal.Extremal
import Canon.Lemmas.QuantumGroup.HighestWeight.GradedAction

/-!
# Extremal vectors along a reduced word

Let `C` be a Cartan datum of finite type, `V(λ) = IntegrableModule.RootForm C n` and `S_i = braidOp C n i`
Lusztig's braid operators.  Along a reduced word `(i_1, …, i_k)` one reaches from the highest
weight vector the vectors `x_r = F_{i_r}^(N_r) ⋯ F_{i_1}^(N_1) v_λ`, where `N_r` is the number
with `K_{i_r} x_{r-1} = q_{i_r} ^ N_r x_{r-1}`, that is `N_r = ⟨h_{i_r}, s_{i_(r-1)} ⋯ s_{i_1} λ⟩`.
This file proves the step of this recursion: the vector reached so far is killed by the next
`E_{i_r}`, the number `N_r` is a natural number, the next vector is the bottom of the string
through `x_{r-1}`, and `S_{i_1} ⋯ S_{i_r} x_r = v_λ`.

## Main results

* `QuantumGroup.IntegrableModule.RootForm.dividedPower_F_smul`: the divided powers of the generators
  `F_i` of the quantum group act as the divided powers of the operators `F_i`.
* `QuantumGroup.IntegrableModule.RootForm.exists_dividedPower_opF_of_prod_map_braidOp_eq_vector`: the
  step of the recursion.
-/

namespace QuantumGroup

namespace IntegrableModule.RootForm

variable {I : Type*} (C : CartanDatum I) (n : I → ℕ)

/-- The divided power `F_i^(N)` of the generator `F_i` of the quantum group acts on `V(λ)` as
the divided power of the operator `F_i`. -/
theorem dividedPower_F_smul (i : I) (N : ℕ) (x : IntegrableModule.RootForm C n) :
    dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          (RootDatum.rootLattice C) i) N • x =
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (opF C n i) N x := by
  change Carrier.uqRep C n _ x = _
  rw [map_dividedPower, uqRep_F]

/-- `K_j` multiplies the vectors of weight `λ - ν` by `q_j ^ ⟨h_j, λ - ν⟩`, where
`⟨h_j, λ - ν⟩ = n j - ∑ ν_k a_{jk}`. -/
theorem opK_of_mem_weightSpace_cartan (j : I) {ν : I →₀ ℕ} {x : IntegrableModule.RootForm C n}
    (hx : x ∈ weightSpace C n ν) :
    opK C n j x =
      ((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d j : (RatFunc ℚ)ˣ) :
        RatFunc ℚ) ^ ((n j : ℤ) - ν.sum fun k m => (m : ℤ) * C.cartan j k) • x := by
  rw [opK_of_mem_weightSpace C n j hx]
  congr 1
  rw [Units.val_pow_eq_pow_val, Units.val_mk0, ← zpow_natCast, ← zpow_mul]
  congr 1
  rw [mul_sub, Finsupp.mul_sum]
  congr 1
  refine Finsupp.sum_congr fun k _ => ?_
  rw [CartanDatum.pairing]
  ring

variable [Fintype I] [DecidableEq I]

/-- **The step along a reduced word.**  Let `u ++ [j]` be a reduced word and let `x` be a vector
of weight `λ - ν` that the braid operators of `u` map to the highest weight vector.  Then
`E_j x = 0`, the number `N = ⟨h_j, λ - ν⟩` is a natural number, the bottom `F_j^(N) x` of the
string of `j` through `x` has weight `λ - ν - N α_j`, the braid operators of `u ++ [j]` map it
to the highest weight vector, and `F_j` kills it. -/
theorem exists_dividedPower_opF_of_prod_map_braidOp_eq_vector (hC : C.IsFiniteType)
    {u : List I} {j : I} (hu : C.IsReducedWord (u ++ [j])) {ν : I →₀ ℕ}
    {x : IntegrableModule.RootForm C n} (hx : x ∈ weightSpace C n ν)
    (hS : (u.map (braidOp C n)).prod x = vector C n) :
    opE C n j x = 0 ∧ ∃ N : ℕ, ((n j : ℤ) - ν.sum fun k m => (m : ℤ) * C.cartan j k) = N ∧
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d j)
        (opF C n j) N x ∈ weightSpace C n (ν + Finsupp.single j N) ∧
      ((u ++ [j]).map (braidOp C n)).prod
        (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d j)
          (opF C n j) N x) = vector C n ∧
      opF C n j (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d j)
        (opF C n j) N x) = 0 := by
  have hE : opE C n j x = 0 := opE_eq_zero_of_prod_map_braidOp_eq_vector C n hC hu hS
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hS
    exact vector_ne_zero C n hS.symm
  have hK := opK_of_mem_weightSpace_cartan C n j hx
  have hsl := isSl2WeightModule C n hC j
  obtain ⟨N, hN⟩ := (hsl.eq_zero_or_exists_nat hK hE).resolve_left hx0
  rw [hN] at hK
  refine ⟨hE, N, hN, ?_, ?_, ?_⟩
  · rw [dividedPower_opF_apply]
    exact dividedPower_theta_smul_mem_weightSpace C n j N hx
  · rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
      Module.End.mul_apply, braidOp_dividedPower_opF C n hC j hK hE, hS]
  · have h1 := hsl.dividedPower_apply_eq_zero hK hE (Nat.lt_succ_self N)
    have hq := KBinomial.qFactorial_ne_zero (qUnit_pow_ne_one C j) (N + 1)
    rw [dividedPower_eq_inv_smul, LinearMap.smul_apply] at h1
    have h2 := (smul_eq_zero.mp h1).resolve_left (inv_ne_zero hq)
    rw [dividedPower_eq_inv_smul, LinearMap.smul_apply, map_smul, ← Module.End.mul_apply,
      ← pow_succ', h2, smul_zero]

omit [DecidableEq I] in
/-- The inverse braid operators of a word undo the braid operators of the reversed word. -/
theorem prod_map_braidOpInv_mul_prod_map_braidOp_reverse (hC : C.IsFiniteType) (l : List I) :
    (l.map (braidOpInv C n)).prod * (l.reverse.map (braidOp C n)).prod = 1 := by
  induction l with
  | nil => rw [List.map_nil, List.prod_nil, List.reverse_nil, List.map_nil, List.prod_nil, one_mul]
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, List.reverse_cons, List.map_append, List.prod_append,
      List.map_singleton, List.prod_singleton, mul_assoc, ← mul_assoc _ _ (braidOp C n i), ih,
      one_mul, braidOpInv_mul_braidOp C n hC]

/-! ### No weight above the highest weight -/

omit [Fintype I] [DecidableEq I] in
/-- A vector of `V(λ)` on which the torus acts through a character that is none of the weights
`λ - ν` is zero. -/
theorem eq_zero_of_mem_uq_weightSpace {χ : (I →₀ ℤ) →+ ℤ}
    (hχ : ∀ ν : I →₀ ℕ, ∃ μ, χ μ ≠ torusExp C (RootDatum.rootLattice C) (rootWeight C n) μ ν)
    {x : IntegrableModule.RootForm C n}
    (hx : x ∈ QuantumGroup.weightSpace (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      (RootDatum.rootLattice C) (IntegrableModule.RootForm C n) χ) : x = 0 := by
  classical
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap (Carrier.weightSpace C n))
    (isInternal_weightSpace C n)
  have hd : ∀ ν, (e.symm x) ν = 0 := by
    intro ν
    obtain ⟨μ, hμ⟩ := hχ ν
    have h1 := hx μ
    change rep C n (RootDatum.rootLattice C) (rootWeight_root C n) _ x = _ at h1
    rw [rep_K, val_mk0_X_zpow] at h1
    have h2 : DirectSum.lmap (fun ν => ((RatFunc.X : RatFunc ℚ) ^
          torusExp C (RootDatum.rootLattice C) (rootWeight C n) μ ν) •
        (LinearMap.id : Carrier.weightSpace C n ν →ₗ[RatFunc ℚ] _)) (e.symm x) =
        ((RatFunc.X : RatFunc ℚ) ^ χ μ) • e.symm x := by
      apply e.injective
      rw [map_smul, e.apply_symm_apply]
      exact h1
    have h3 := DFunLike.congr_fun h2 ν
    rw [DirectSum.lmap_apply] at h3
    have h4 : ((RatFunc.X : RatFunc ℚ) ^
          torusExp C (RootDatum.rootLattice C) (rootWeight C n) μ ν -
        (RatFunc.X : RatFunc ℚ) ^ χ μ) • (e.symm x) ν = 0 := by
      rw [sub_smul, sub_eq_zero]
      exact h3
    exact (smul_eq_zero.mp h4).resolve_left
      (sub_ne_zero.mpr fun h => hμ (ratFunc_X_zpow_injective h).symm)
  have h5 : e.symm x = 0 := DFinsupp.ext hd
  rw [← e.apply_symm_apply x, h5, map_zero]

omit [DecidableEq I] in
/-- **No weight above `λ`.**  In finite type the weight `λ + β` of `V(λ)`, for a sum `β ≠ 0` of
simple roots, has no vector other than zero. -/
theorem eq_zero_of_mem_uq_weightSpace_add (hC : C.IsFiniteType) {β : I →₀ ℕ} (hβ : β ≠ 0)
    {x : IntegrableModule.RootForm C n}
    (hx : x ∈ QuantumGroup.weightSpace (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      (RootDatum.rootLattice C) (IntegrableModule.RootForm C n)
      (rootWeight C n + β.sum fun j k => (k : ℤ) • (RootDatum.rootLattice C).pairing j)) :
    x = 0 := by
  refine eq_zero_of_mem_uq_weightSpace C n (fun ν => ?_) hx
  have hne : ν + β ≠ 0 := fun h => hβ (by
    refine Finsupp.ext fun i => ?_
    have h1 := DFunLike.congr_fun h i
    rw [Finsupp.add_apply, Finsupp.zero_apply] at h1
    rw [Finsupp.zero_apply]
    omega)
  obtain ⟨μ, hμ⟩ := exists_torusExp_ne C hC (rootWeight C n) hne
  refine ⟨μ, fun h => hμ ?_⟩
  have h1 : (rootWeight C n + β.sum fun j k => (k : ℤ) • (RootDatum.rootLattice C).pairing j) μ =
      rootWeight C n μ + β.sum fun j k => (k : ℤ) * (RootDatum.rootLattice C).pairing j μ := by
    simp [Finsupp.sum]
  rw [h1] at h
  unfold torusExp at h ⊢
  rw [Finsupp.sum_add_index' (fun _ => by rw [Nat.cast_zero, zero_mul])
    (fun _ _ _ => by rw [Nat.cast_add, add_mul]), Finsupp.sum_zero_index]
  linarith

omit [DecidableEq I] in
/-- The weight `λ + β` in coordinates: for `β = ∑ β_j α_j` the character `C.weight` of
`λ + ∑ β_j α_j` is the character of `λ` plus `∑ β_j (α_j | ·)`. -/
theorem weight_add_toWeight (β : I →₀ ℕ) :
    C.weight ((fun i => (n i : ℤ)) + C.toWeight fun i => (β i : ℤ)) =
      rootWeight C n + β.sum fun j k => (k : ℤ) • (RootDatum.rootLattice C).pairing j := by
  refine CartanDatum.weight_ext fun i => ?_
  rw [CartanDatum.weight_single, one_mul, AddMonoidHom.add_apply, Pi.add_apply,
    CartanDatum.toWeight_apply, mul_add, Finset.mul_sum]
  have h1 : rootWeight C n (Finsupp.single i 1) = (C.d i : ℤ) * n i := by
    have h := rootWeight_root C n i
    rwa [LatticeDatum.rootLattice_root] at h
  have h2 : (β.sum fun j k => (k : ℤ) • (RootDatum.rootLattice C).pairing j)
      (Finsupp.single i 1) = ∑ j, (C.d i : ℤ) * ((β j : ℤ) * C.cartan i j) := by
    rw [Finsupp.sum_fintype _ _ (fun j => by rw [Nat.cast_zero, zero_smul]),
      AddMonoidHom.finsetSum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [AddMonoidHom.smul_apply, LatticeDatum.rootLattice_pairing, CartanDatum.weight_single,
      one_mul, smul_eq_mul, CartanDatum.simpleRoot]
    ring
  rw [h1, h2]

/-- In finite type an element of the quantum group that is homogeneous of a degree `β ≠ 0` with
coefficients `≥ 0` on the simple roots kills the highest weight vector of `V(λ)`. -/
theorem uqRep_apply_vector_eq_zero_of_mem_gradedPart (hC : C.IsFiniteType) {β : I →₀ ℤ}
    (hβ : 0 ≤ β) (hβ0 : β ≠ 0)
    {y : Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      (RootDatum.rootLattice C)}
    (hy : y ∈ Uq.gradedPart (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      (RootDatum.rootLattice C) β) :
    Carrier.uqRep C n y (vector C n) = 0 := by
  have hv : vector C n ∈ QuantumGroup.weightSpace
      (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (RootDatum.rootLattice C)
      (IntegrableModule.RootForm C n) (C.weight fun i => (n i : ℤ)) := by
    have h := weightSpace_le_uq_weightSpace C n (RootDatum.rootLattice C) (rootWeight_root C n) 0
      (vector_mem_weightSpace C n)
    rwa [Finsupp.sum_zero_index, sub_zero] at h
  have h1 := Uq.smul_mem_weightSpace_of_mem_gradedPart hy hv
  set β' : I →₀ ℕ := Finsupp.mapRange Int.toNat Int.toNat_zero β with hβ'
  have hcoe : (⇑β : I → ℤ) = fun i => ((β' i : ℕ) : ℤ) := by
    funext i
    rw [hβ', Finsupp.mapRange_apply, Int.toNat_of_nonneg (hβ i)]
  have hβ'0 : β' ≠ 0 := by
    intro h0
    refine hβ0 (Finsupp.ext fun i => ?_)
    have h2 := congrFun hcoe i
    rw [h0] at h2
    simpa using h2
  rw [hcoe, weight_add_toWeight] at h1
  exact eq_zero_of_mem_uq_weightSpace_add C n hC hβ'0 h1

/-! ### The lowest weight vector -/

omit [DecidableEq I] in
/-- In finite type a vector `x ≠ 0` of `V(λ)` killed by `F_j`, on which `K_j` acts by
`q_j ^ m`, has `m ≤ 0`. -/
theorem nonpos_of_opF_eq_zero (hC : C.IsFiniteType) (j : I) {x : IntegrableModule.RootForm C n}
    (hx : x ≠ 0) {m : ℤ}
    (hK : opK C n j x =
      ((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d j : (RatFunc ℚ)ˣ) :
        RatFunc ℚ) ^ m • x)
    (hF : opF C n j x = 0) : m ≤ 0 := by
  have hsl := (isSl2WeightModule C n hC j).swap
  have hv : ((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d j : (RatFunc ℚ)ˣ) :
      RatFunc ℚ) ≠ 0 := Units.ne_zero _
  have hK' : opKInv C n j x =
      ((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d j : (RatFunc ℚ)ˣ) :
        RatFunc ℚ) ^ (-m) • x := by
    have h1 := congrArg (opKInv C n j) hK
    rw [← Module.End.mul_apply, opKInv_mul_opK, Module.End.one_apply, map_smul] at h1
    have h2 : ((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d j : (RatFunc ℚ)ˣ) :
        RatFunc ℚ) ^ (-m) • x = opKInv C n j x := by
      conv_lhs => rw [h1]
      rw [smul_smul, ← zpow_add₀ hv, neg_add_cancel, zpow_zero, one_smul]
    exact h2.symm
  obtain ⟨N, hN⟩ := (hsl.eq_zero_or_exists_nat hK' hF).resolve_left hx
  have := Int.natCast_nonneg N
  omega

/-- **The vector of a longest word is a lowest weight vector.**  In finite type, if the braid
operators of a longest reduced word map `x` to the highest weight vector, then every `F_j`
kills `x`. -/
theorem opF_eq_zero_of_prod_map_braidOp_eq_vector (hC : C.IsFiniteType) {u : List I}
    (hu : C.IsLongestWord u) {x : IntegrableModule.RootForm C n}
    (hx : (u.map (braidOp C n)).prod x = vector C n) (j : I) : opF C n j x = 0 := by
  refine prod_map_braidOp_injective C n hC u ?_
  have h := LinearMap.congr_fun
    (prod_map_braidOp_mul_lift C n hC u (FreeAlgebra.ι (RatFunc ℚ) (Sum.inr (Sum.inl j)))) x
  rw [Module.End.mul_apply, Module.End.mul_apply, FreeAlgebra.lift_ι_apply, Sum.elim_inr,
    Sum.elim_inl, hx] at h
  rw [h, map_zero]
  have hq := mk0_X_pow_ne_one
  set T : I → Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      (RootDatum.rootLattice C) →ₐ[RatFunc ℚ] Uq (RatFunc ℚ)
      (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (RootDatum.rootLattice C) :=
    fun i => (Uq.braid (RatFunc ℚ) _ hC hq i : _ →ₐ[RatFunc ℚ] _) with hTdef
  have hlift := fun (i : I) (x : FreeAlgebra (RatFunc ℚ) (I ⊕ I ⊕ I ⊕ I)) =>
    Uq.lift_braidSubst (C := C) hq i (T i) (Uq.braid_E hC hq i) (Uq.braid_F hC hq i)
      (Uq.braid_K hC hq i) x
  rw [← uqRep_lift, lift_foldr_braidSubst _ C _ _ _ _ T hlift, FreeAlgebra.lift_ι_apply,
    Sum.elim_inr, Sum.elim_inl]
  have hgr : ∀ (w : List I), w.foldr (fun i y => T i y) (Uq.F (RatFunc ℚ)
      (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (RootDatum.rootLattice C) j) ∈
      Uq.gradedPart (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice C) (-C.wordProd w (Finsupp.single j 1)) := by
    intro w
    induction w with
    | nil =>
      have h0 := Uq.F_mem_gradedPart (RatFunc ℚ)
        (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (RootDatum.rootLattice C) j
      rwa [LatticeDatum.rootLattice_root] at h0
    | cons i w ih =>
      have h1 := (Uq.isBraidOp_braid hC hq i).map_gradedPart _ _ ih
      rwa [map_neg] at h1
  refine uqRep_apply_vector_eq_zero_of_mem_gradedPart C n hC ?_ ?_ (hgr u)
  · exact neg_nonneg.mpr (CartanDatum.IsLongestWord.wordProd_single_nonpos C hu j)
  · exact neg_ne_zero.mpr (C.wordProd_single_ne_zero u j)

end IntegrableModule.RootForm

end QuantumGroup

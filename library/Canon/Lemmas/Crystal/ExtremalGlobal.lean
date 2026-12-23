/-
The extremal vectors of the integrable highest weight modules belong to the lower global basis.
-/
import Canon.Crystal.GlobalBasis
import Canon.Lemmas.Crystal.RootFormGlobal
import Canon.Lemmas.Crystal.ExtremalVector
import Canon.Lemmas.Crystal.Loop.Step
import Canon.Lemmas.QuantumGroup.IntegrableForm
import Canon.Lemmas.Crystal.GlobalImage

/-!
# Extremal vectors and the lower global basis

Let `C` be a Cartan datum of finite type and `V(λ) = IntegrableModule.RootForm C n`.  Along a reduced word
`(i_1, …, i_k)` the vector `x = F_{i_k}^(N_k) ⋯ F_{i_1}^(N_1) v_λ`, with
`N_r = ⟨h_{i_r}, s_{i_(r-1)} ⋯ s_{i_1} λ⟩`, is the vector that Lusztig's braid operators
`S_{i_1} ⋯ S_{i_k}` carry to `v_λ`.  It is a monomial in the divided powers applied to `v_λ`, so
it lies in the form over `ℚ[q, q⁻¹]` and is fixed by the bar involution; each step goes from the
head of a string to its bottom, so `x = f̃_{i_k}^(N_k) ⋯ f̃_{i_1}^(N_1) v_λ` lies in `L(λ)`, and
`ẽ_{i_1}^(N_1) ⋯ ẽ_{i_k}^(N_k) x = v_λ`, so `x` is not in `q L(λ)`.  Hence `x` is a member of the
lower global basis.

## Main results

* `QuantumGroup.IntegrableModule.RootForm.exists_mem_globalBasis_prod_map_braidOp_eq_vector`: for a
  reduced word `u` some member `x` of the lower global basis has `S_{u_1} ⋯ S_{u_k} x = v_λ`.
* `QuantumGroup.IntegrableModule.RootForm.prod_map_braidOpInv_vector_mem_globalBasis`: the vector
  `S_{i_k}⁻¹ ⋯ S_{i_1}⁻¹ v_λ` of a reduced word `[i_k, …, i_1]` is a member of the lower global
  basis.
-/

namespace QuantumGroup

open scoped Pointwise

namespace IntegrableModule.RootForm

variable {I : Type*} (C : CartanDatum I) (n : I → ℕ)

/-- `ẽ_i` maps `q L(λ)` into itself. -/
theorem kashiwaraE_mem_X_smul_crystalLattice (i : I) {x : IntegrableModule.RootForm C n}
    (hx : x ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) :
    kashiwaraE C n i x ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n := by
  obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
  rw [map_smul]
  exact Submodule.smul_mem_pointwise_smul _ _ _
    (kashiwaraE_mem_crystalLattice_of_loopInv (loopInv C) n i hy)

/-- A word in the operators `ẽ_i` maps `q L(λ)` into itself. -/
theorem prod_map_kashiwaraE_mem_X_smul_crystalLattice (w : List I) {x : IntegrableModule.RootForm C n}
    (hx : x ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) :
    (w.map (kashiwaraE C n)).prod x ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n := by
  induction w with
  | nil => rwa [List.map_nil, List.prod_nil, Module.End.one_apply]
  | cons i w ih =>
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply]
    exact kashiwaraE_mem_X_smul_crystalLattice C n i ih

/-- `ẽ_i ^ c (θ_i^(c) • u) = u` when `u` has weight `λ - ν`, `E_i u = 0` and
`c ≤ ⟨h_i, λ - ν⟩`: the operator `ẽ_i` climbs the string back to its head. -/
theorem kashiwaraE_pow_dividedPower_smul (i : I) {ν : I →₀ ℕ} {u : IntegrableModule.RootForm C n}
    (hu : u ∈ weightSpace C n ν) (hE : opE C n i u = 0) (c : ℕ)
    (hc : (c : ℤ) ≤ (n i : ℤ) - ν.sum fun j k => (k : ℤ) * C.cartan i j) :
    (kashiwaraE C n i ^ c)
        (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (LusztigAlgebraB.theta C i) c • u) = u := by
  induction c with
  | zero => rw [pow_zero, Module.End.one_apply, dividedPower_zero, one_smul]
  | succ c ih =>
    rw [pow_succ, Module.End.mul_apply,
      kashiwaraE_dividedPower_succ_smul_of_mem_weightSpace C n i hu hE (by exact_mod_cast hc)]
    exact ih (le_trans (by exact_mod_cast Nat.le_succ c) hc)

variable [Fintype I] [DecidableEq I]

/-- **Extremal vectors are members of the lower global basis.**  For a reduced word
`u = (i_1, …, i_k)` of a Cartan datum of finite type, some member `x` of the lower global basis
of `V(λ)` is carried to the highest weight vector by the braid operators:
`S_{i_1} ⋯ S_{i_k} x = v_λ`. -/
theorem exists_mem_globalBasis_prod_map_braidOp_eq_vector (hC : C.IsFiniteType) {u : List I}
    (hu : C.IsReducedWord u) :
    ∃ x ∈ globalBasis C n, (u.map (braidOp C n)).prod x = vector C n := by
  -- the invariant of the induction along the word
  have key : ∃ (x : IntegrableModule.RootForm C n) (ν : I →₀ ℕ) (P : LusztigAlgebraB C) (w w' : List I),
      x ∈ weightSpace C n ν ∧ (u.map (braidOp C n)).prod x = vector C n ∧
      P ∈ LusztigAlgebraB.rationalForm C ∧ LusztigAlgebraB.bar C P = P ∧ x = P • vector C n ∧
      x = (w.map (kashiwaraF C n)).prod (vector C n) ∧
      (w'.map (kashiwaraE C n)).prod x = vector C n := by
    induction u using List.reverseRecOn with
    | nil =>
      refine ⟨vector C n, 0, 1, [], [], vector_mem_weightSpace C n, ?_, one_mem _, map_one _,
        (one_smul _ _).symm, ?_, ?_⟩
      · rw [List.map_nil, List.prod_nil, Module.End.one_apply]
      · rw [List.map_nil, List.prod_nil, Module.End.one_apply]
      · rw [List.map_nil, List.prod_nil, Module.End.one_apply]
    | append_singleton u j ih =>
      obtain ⟨x, ν, P, w, w', hmem, hS, hP, hbar, hxP, hxw, hxw'⟩ := ih hu.of_append_left
      obtain ⟨hE, N, hN, hmem', hS', -⟩ :=
        exists_dividedPower_opF_of_prod_map_braidOp_eq_vector C n hC hu hmem hS
      rw [dividedPower_opF_apply] at hmem' hS'
      refine ⟨_, _, dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d j)
        (LusztigAlgebraB.theta C j) N * P, List.replicate N j ++ w, w' ++ List.replicate N j,
        hmem', hS', ?_, ?_, ?_, ?_, ?_⟩
      · exact mul_mem (LusztigAlgebraB.dividedPower_theta_mem_integralForm C _ j N) hP
      · rw [map_mul, LusztigAlgebraB.bar_dividedPower_theta, hbar]
      · rw [mul_smul, ← hxP]
      · rw [List.map_append, List.prod_append, List.map_replicate, List.prod_replicate,
          Module.End.mul_apply, ← hxw]
        have h := kashiwaraF_pow_dividedPower_smul C n j N 0 hmem hE
        rw [dividedPower_zero, one_smul, add_zero] at h
        exact h.symm
      · rw [List.map_append, List.prod_append, List.map_replicate, List.prod_replicate,
          Module.End.mul_apply, kashiwaraE_pow_dividedPower_smul C n j hmem hE N hN.ge, hxw']
  obtain ⟨x, ν, P, w, w', -, hS, hP, hbar, hxP, hxw, hxw'⟩ := key
  refine ⟨x, (mem_globalBasis_iff C n).mpr ⟨?_, ?_, ?_, ?_, w, ?_⟩, hS⟩
  · rw [hxP]
    exact Submodule.subset_span ⟨P, hP, rfl⟩
  · rw [hxw]
    exact monomial_mem_crystalLattice C n w
  · rw [hxP, bar_smul_vector, hbar]
  · intro h0
    have h1 := prod_map_kashiwaraE_mem_X_smul_crystalLattice C n w'
      ((Submodule.Quotient.mk_eq_zero _).mp h0)
    rw [hxw'] at h1
    exact vector_not_mem_smul_crystalLattice C n h1
  · rw [hxw]

/-- For a reduced word `[i_k, …, i_1]` of a Cartan datum of finite type the vector
`S_{i_k}⁻¹ ⋯ S_{i_1}⁻¹ v_λ`, the image of the highest weight vector under the inverses of the
braid operators, is a member of the lower global basis of `V(λ)`. -/
theorem prod_map_braidOpInv_vector_mem_globalBasis (hC : C.IsFiniteType) {l : List I}
    (hl : C.IsReducedWord l) :
    (l.map (braidOpInv C n)).prod (vector C n) ∈ globalBasis C n := by
  obtain ⟨x, hx, hS⟩ := exists_mem_globalBasis_prod_map_braidOp_eq_vector C n hC
    (CartanDatum.IsReducedWord.reverse C hl)
  rw [← hS, ← Module.End.mul_apply, prod_map_braidOpInv_mul_prod_map_braidOp_reverse C n hC,
    Module.End.one_apply]
  exact hx

end IntegrableModule.RootForm

end QuantumGroup

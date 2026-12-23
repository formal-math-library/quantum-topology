/-
The braid operators of the integrable modules along a reduced word, and the weights of a word.
-/
import Canon.Lemmas.Crystal.Extremal
import Canon.Lemmas.QuantumGroup.HighestWeight.RootLattice
import Canon.Lemmas.RootSystem.WeightReflection
import Canon.Lemmas.RootSystem.WordPositivity

/-!
# The braid operators along a reduced word

Let `C` be a Cartan datum of finite type, `V(λ) = IntegrableModule.RootForm C n` the integrable
highest weight module and `T_i = braidOp C n i` Lusztig's braid operators `T''_{i,1}` of it.

* On the head `η` of a string of `i`, with `E_i η = 0` and `K_i η = q_i ^ N η`, the braid
  operator takes the value `T_i η = (-1) ^ N q_i ^ N F_i^(N) η`
  (`IntegrableModule.RootForm.braidOp_apply_of_opE_eq_zero`).
* Along a reduced word `[i_k, …, i_1]`, read from the right, the vector
  `T_{i_k} ⋯ T_{i_1} v_λ` is `(-1) ^ |ν| q ^ (∑ d_j ν_j)` times the vector
  `x = T_{i_k}⁻¹ ⋯ T_{i_1}⁻¹ v_λ`, where `λ - ν` is the weight of `x` and `|ν| = ∑ ν_j`
  (`IntegrableModule.RootForm.prod_map_braidOp_apply_vector`); if `[j, i_k, …, i_1]` is reduced then
  `E_j` kills it (`IntegrableModule.RootForm.opE_prod_map_braidOp_apply_vector`).
-/

namespace QuantumGroup

open Finsupp

namespace IntegrableModule.RootForm

variable {I : Type*} (C : CartanDatum I) (n : I → ℕ)

/-- A nonzero vector of `V(λ)` has at most one weight. -/
theorem eq_of_mem_weightSpace_of_mem_weightSpace {ν ν' : I →₀ ℕ} {x : IntegrableModule.RootForm C n}
    (hx0 : x ≠ 0) (hx : x ∈ weightSpace C n ν) (hx' : x ∈ weightSpace C n ν') : ν = ν' := by
  by_contra hne
  exact hx0 (Submodule.disjoint_def.mp ((iSupIndep_weightSpace C n).pairwiseDisjoint hne) x hx hx')

/-- The highest weight vector has the weight `λ` only. -/
theorem eq_zero_of_vector_mem_weightSpace {ν : I →₀ ℕ} (h : vector C n ∈ weightSpace C n ν) :
    ν = 0 :=
  (eq_of_mem_weightSpace_of_mem_weightSpace C n (vector_ne_zero C n)
    (vector_mem_weightSpace C n) h).symm

variable [Fintype I]

/-- **The braid operator on the head of a string.**  If `η` is killed by `E_i` and `K_i` acts on
it by `q_i ^ N`, the braid operator `T_i` sends `η` to `(-1) ^ N q_i ^ N F_i^(N) η`. -/
theorem braidOp_apply_of_opE_eq_zero (hC : C.IsFiniteType) (i : I) {η : IntegrableModule.RootForm C n}
    {N : ℕ}
    (hη : opK C n i η =
      ((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^
        (N : ℤ) • η)
    (hE : opE C n i η = 0) :
    braidOp C n i η =
      ((-1 : RatFunc ℚ) ^ N *
        ((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i : (RatFunc ℚ)ˣ) :
          RatFunc ℚ) ^ N) •
        dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (opF C n i) N η := by
  have h := (isSl2WeightModule C n hC i).braidElt_apply_string hη hE (j := 0) (Nat.zero_le N)
  rw [dividedPower_zero, Module.End.one_apply] at h
  rw [braidOp_eq_braidElt C n hC, h]
  simp

variable [DecidableEq I]

/-- **The braid operators along a reduced word.**  Let `l = [i_k, …, i_1]` be a reduced word and
let `x` be the vector of weight `λ - ν` that the braid operators carry back to the highest weight
vector, `T_{i_1} ⋯ T_{i_k} x = v_λ`.  Then
`T_{i_k} ⋯ T_{i_1} v_λ = (-1) ^ |ν| q ^ (∑ d_j ν_j) x`, where `|ν| = ∑ ν_j`: each step
`T_i η = (-1) ^ N q_i ^ N F_i^(N) η` contributes its sign and its power of `q_i = q ^ d_i`, and
`N` copies of `α_i` to `ν`. -/
theorem prod_map_braidOp_apply_vector (hC : C.IsFiniteType) {l : List I}
    (hl : C.IsReducedWord l) {ν : I →₀ ℕ} {x : IntegrableModule.RootForm C n}
    (hx : x ∈ weightSpace C n ν)
    (hS : (l.reverse.map (braidOp C n)).prod x = vector C n) :
    (l.map (braidOp C n)).prod (vector C n) =
      ((-1 : RatFunc ℚ) ^ (ν.sum fun _ m => m) *
        (RatFunc.X : RatFunc ℚ) ^ (ν.sum fun k m => C.d k * m)) • x := by
  induction l generalizing ν x with
  | nil =>
    rw [List.reverse_nil, List.map_nil, List.prod_nil, Module.End.one_apply] at hS
    subst hS
    have hν := eq_zero_of_vector_mem_weightSpace C n hx
    subst hν
    rw [List.map_nil, List.prod_nil, Module.End.one_apply, Finsupp.sum_zero_index,
      Finsupp.sum_zero_index, pow_zero, pow_zero, one_mul, one_smul]
  | cons i l ih =>
    have hl' : C.IsReducedWord l := CartanDatum.IsReducedWord.of_append_right (u := [i]) C hl
    have hr : C.IsReducedWord (l.reverse ++ [i]) := by
      have h := CartanDatum.IsReducedWord.reverse C hl
      rwa [List.reverse_cons] at h
    obtain ⟨l', ν', hmem, hS'⟩ :=
      exists_prod_kashiwaraF_of_isReducedWord C n hC (CartanDatum.IsReducedWord.reverse C hl')
    set y := (l'.map (kashiwaraF C n)).prod (vector C n) with hy
    have hTx : braidOp C n i x = y := by
      refine prod_map_braidOp_injective C n hC l.reverse ?_
      rw [hS', ← hS, List.reverse_cons, List.map_append, List.prod_append, List.map_singleton,
        List.prod_singleton, Module.End.mul_apply]
    have hE : opE C n i y = 0 := opE_eq_zero_of_prod_map_braidOp_eq_vector C n hC hr hS'
    have hy0 : y ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hS'
      exact vector_ne_zero C n hS'.symm
    have hK : opK C n i y =
        ((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i : (RatFunc ℚ)ˣ) :
          RatFunc ℚ) ^ ((n i : ℤ) - ν'.sum fun k m => (m : ℤ) * C.cartan i k) • y := by
      rw [opK_of_mem_weightSpace C n i hmem]
      congr 1
      rw [Units.val_pow_eq_pow_val, Units.val_mk0, ← zpow_natCast, ← zpow_mul]
      congr 1
      rw [mul_sub, Finsupp.mul_sum]
      congr 1
      refine Finsupp.sum_congr fun k _ => ?_
      rw [CartanDatum.pairing]
      ring
    obtain ⟨N, hN⟩ :=
      ((isSl2WeightModule C n hC i).eq_zero_or_exists_nat hK hE).resolve_left hy0
    rw [hN] at hK
    have hinj : Function.Injective (braidOp C n i) := by
      intro a b hab
      have h2 := congrArg (braidOpInv C n i) hab
      rwa [← Module.End.mul_apply, ← Module.End.mul_apply, braidOpInv_mul_braidOp C n hC,
        Module.End.one_apply, Module.End.one_apply] at h2
    have hx' : x = dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (opF C n i) N y :=
      hinj (hTx.trans (braidOp_dividedPower_opF C n hC i hK hE).symm)
    have hmem' : x ∈ weightSpace C n (ν' + Finsupp.single i N) := by
      rw [hx', dividedPower_opF_apply]
      exact dividedPower_theta_smul_mem_weightSpace C n i N hmem
    have hx0 : x ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hTx
      exact hy0 hTx.symm
    have hν : ν = ν' + Finsupp.single i N :=
      eq_of_mem_weightSpace_of_mem_weightSpace C n hx0 hx hmem'
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, ih hl' hmem hS', map_smul,
      braidOp_apply_of_opE_eq_zero C n hC i hK hE, ← hx', smul_smul, hν]
    have e1 : ((ν' + Finsupp.single i N).sum fun _ m => m) = (ν'.sum fun _ m => m) + N := by
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_single_index rfl]
    have e2 : ((ν' + Finsupp.single i N).sum fun k m => C.d k * m) =
        (ν'.sum fun k m => C.d k * m) + C.d i * N := by
      rw [Finsupp.sum_add_index' (h := fun k m => C.d k * m) (fun _ => Nat.mul_zero _)
        (fun _ _ _ => Nat.mul_add _ _ _),
        Finsupp.sum_single_index (h := fun k m => C.d k * m) (Nat.mul_zero _)]
    rw [e1, e2, Units.val_pow_eq_pow_val, Units.val_mk0, pow_add, pow_add, pow_mul]
    congr 1
    ring

/-- If `[j, i_k, …, i_1]` is a reduced word, `E_j` kills the vector `T_{i_k} ⋯ T_{i_1} v_λ`
reached from the highest weight vector by the braid operators of the word `[i_k, …, i_1]`. -/
theorem opE_prod_map_braidOp_apply_vector (hC : C.IsFiniteType) {l : List I} {j : I}
    (hl : C.IsReducedWord (j :: l)) :
    opE C n j ((l.map (braidOp C n)).prod (vector C n)) = 0 := by
  have hl' : C.IsReducedWord l := CartanDatum.IsReducedWord.of_append_right (u := [j]) C hl
  have hr : C.IsReducedWord (l.reverse ++ [j]) := by
    have h := CartanDatum.IsReducedWord.reverse C hl
    rwa [List.reverse_cons] at h
  obtain ⟨l', ν', hmem, hS'⟩ :=
    exists_prod_kashiwaraF_of_isReducedWord C n hC (CartanDatum.IsReducedWord.reverse C hl')
  rw [prod_map_braidOp_apply_vector C n hC hl' hmem hS', map_smul,
    opE_eq_zero_of_prod_map_braidOp_eq_vector C n hC hr hS', smul_zero]

end IntegrableModule.RootForm

end QuantumGroup

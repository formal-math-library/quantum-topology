/-
Extremal vectors of `V(λ)` along a reduced word.
-/
import Canon.Lemmas.QuantumGroup.IntegrableRootForm
import Canon.Lemmas.QuantumGroup.IntegrableRep
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.Crystal.ExtremalVector
import Canon.Lemmas.Crystal.ExtremalBraid
import Canon.Lemmas.Crystal.ExtremalLongest
import Canon.Lemmas.RootSystem.LongestWords
import Canon.Lemmas.QuantumGroup.Sl3VectorModule

/-!
# Extremal vectors of `V(λ)` along a reduced word

Let `V(λ)` be the integrable highest weight module of a Cartan datum of finite type in its root
lattice form `QuantumGroup.IntegrableModule.RootForm C n`, with `n i = ⟨h_i, λ⟩`.  Following
Kamnitzer and Tingley, along a reduced word `[i_k, …, i_1]` the vectors
`F_{i_k}^(N_k) ⋯ F_{i_1}^(N_1) v_λ` with `N_r = ⟨h_{i_r}, s_{i_(r-1)} ⋯ s_{i_1} λ⟩` are not zero,
have the weight `s_{i_k} ⋯ s_{i_1} λ`, are killed by `E_j` when `[j, i_k, …, i_1]` is reduced,
and are the images of `v_λ` under the inverses of Lusztig's braid operators, while the braid
operators themselves send `v_λ` to the vector times
`(-1) ^ (N_1 + ⋯ + N_k) q ^ (d_{i_1} N_1 + ⋯ + d_{i_k} N_k)` (Lemma 5.6 and Proposition 5.7).
For a reduced word of the longest element of the Weyl group the vector is a lowest weight vector,
the same for every such word (Proposition 5.9), and the braid operators of every such word carry
it back to `v_λ` (Comment 5.10).

## Main definitions

* `QuantumGroup.IntegrableModule.RootForm.extremalWeight`: the integers
  `⟨h_j, s_{i_k} ⋯ s_{i_1} λ⟩`.
* `QuantumGroup.IntegrableModule.RootForm.extremalVector`: the vector
  `F_{i_k}^(N_k) ⋯ F_{i_1}^(N_1) v_λ`.

## Main results

* `QuantumGroup.IntegrableModule.RootForm.prod_braidOp_extremalVector`,
  `prod_braidOpInv_vector`, `prod_braidOp_vector`: the vectors and the braid operators.
* `QuantumGroup.IntegrableModule.RootForm.extremalVector_cons`: the next letter of a reduced word.
* `QuantumGroup.IntegrableModule.RootForm.extremalVector_of_isLongestWord`,
  `extremalVector_eq_of_isLongestWord`: the lowest weight vector.
* `QuantumGroup.IntegrableModule.RootForm.extremalVector_typeA_two`, `extremalVector_typeA_two_eq`:
  the two reduced words of the longest element for quantum `sl₃`.
-/

namespace QuantumGroup

namespace IntegrableModule.RootForm

variable {I : Type*} (C : CartanDatum I) (n : I → ℕ)

/-- The weight `s_{i_k} ⋯ s_{i_1} λ` of the word `[i_k, …, i_1]`, in coordinates: the integers
`⟨h_j, s_{i_k} ⋯ s_{i_1} λ⟩`.  The empty word gives `⟨h_j, λ⟩ = n j`, and a reflection acts by
`⟨h_j, s_i μ⟩ = ⟨h_j, μ⟩ - ⟨h_i, μ⟩ a_{ji}`. -/
def extremalWeight : List I → I → ℤ
  | [] => fun j => n j
  | i :: l => fun j => extremalWeight l j - extremalWeight l i * C.cartan j i

/-- The vector `F_{i_k}^(N_k) ⋯ F_{i_1}^(N_1) v_λ` of the word `[i_k, …, i_1]`, where
`N_r = ⟨h_{i_r}, s_{i_(r-1)} ⋯ s_{i_1} λ⟩` and `F_i^(N)` is the divided power at
`q_i = q ^ d_i`.  A negative number `N_r` is read as `0`; along a reduced word of a Cartan datum
of finite type no `N_r` is negative (`extremalVector_cons`). -/
noncomputable def extremalVector : List I → IntegrableModule.RootForm C n
  | [] => vector C n
  | i :: l =>
    dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
      (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice C) i) (extremalWeight C n l i).toNat • extremalVector l

/-- The vector of a one-letter word is the bottom `F_i^(n i) v_λ` of the string of `i` through
the highest weight vector: `N_1 = ⟨h_i, λ⟩`. -/
theorem extremalVector_singleton (i : I) :
    extremalVector C n [i] =
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          (RootDatum.rootLattice C) i) (n i) • vector C n := by
  rw [← Int.toNat_natCast (n i)]
  rfl

section Extremal

variable [Fintype I] [DecidableEq I]

/-- Kamnitzer–Tingley, Proposition 5.7 (ii), in finite type: for a reduced word `[i_k, …, i_1]`
the vector `x = F_{i_k}^(N_k) ⋯ F_{i_1}^(N_1) v_λ` has the weight `s_{i_k} ⋯ s_{i_1} λ`, and
Lusztig's braid operators `T''_{i,1}` of `V(λ)` carry it back to the highest weight vector:
`T_{i_1} ⋯ T_{i_k} x = v_λ`. -/
theorem prod_braidOp_extremalVector (hC : C.IsFiniteType) {l : List I}
    (hl : C.IsReducedWord l) :
    ∃ ν : I →₀ ℕ, extremalVector C n l ∈ IntegrableModule.RootForm.weightSpace C n ν ∧
      (∀ j, extremalWeight C n l j = (n j : ℤ) - ν.sum fun k m => (m : ℤ) * C.cartan j k) ∧
      (l.reverse.map (braidOp C n)).prod (extremalVector C n l) = vector C n := by
  induction l with
  | nil =>
    refine ⟨0, IntegrableModule.vector_mem_weightSpace C n, fun j => ?_, ?_⟩
    · rw [Finsupp.sum_zero_index, sub_zero]
      rfl
    · rw [List.reverse_nil, List.map_nil, List.prod_nil, Module.End.one_apply]
      rfl
  | cons i l ih =>
    obtain ⟨ν, hmem, hwt, hS⟩ := ih (CartanDatum.IsReducedWord.of_append_right (u := [i]) C hl)
    have hr : C.IsReducedWord (l.reverse ++ [i]) := by
      have h := CartanDatum.IsReducedWord.reverse C hl
      rwa [List.reverse_cons] at h
    obtain ⟨-, N, hN, hmem', hS', -⟩ :=
      exists_dividedPower_opF_of_prod_map_braidOp_eq_vector C n hC hr hmem hS
    have hx : extremalVector C n (i :: l) =
        dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (opF C n i) N (extremalVector C n l) := by
      rw [← dividedPower_F_smul, ← Int.toNat_natCast N, ← hN, ← hwt i]
      rfl
    refine ⟨ν + Finsupp.single i N, hx ▸ hmem', fun j => ?_, ?_⟩
    · rw [Finsupp.sum_add_index' (fun _ => by rw [Nat.cast_zero, zero_mul])
        (fun _ _ _ => by rw [Nat.cast_add, add_mul]),
        Finsupp.sum_single_index (by rw [Nat.cast_zero, zero_mul]), ← sub_sub, ← hwt j,
        ← hN, ← hwt i]
      rfl
    · rw [List.reverse_cons, hx]
      exact hS'

/-- Kamnitzer–Tingley, Proposition 5.7 (ii), with the inverses `(T''_{i,1})⁻¹` of Lusztig's
braid operators, which send the head of a string to its bottom `F_i^(N) η` without a scalar:
for a reduced word `[i_k, …, i_1]`,
`T_{i_k}⁻¹ ⋯ T_{i_1}⁻¹ v_λ = F_{i_k}^(N_k) ⋯ F_{i_1}^(N_1) v_λ`. -/
theorem prod_braidOpInv_vector (hC : C.IsFiniteType) {l : List I} (hl : C.IsReducedWord l) :
    (l.map (braidOpInv C n)).prod (vector C n) = extremalVector C n l := by
  obtain ⟨ν, -, -, hS⟩ := prod_braidOp_extremalVector C n hC hl
  rw [← hS, ← Module.End.mul_apply, prod_map_braidOpInv_mul_prod_map_braidOp_reverse C n hC,
    Module.End.one_apply]

/-- The vectors along a reduced word are not zero. -/
theorem extremalVector_ne_zero (hC : C.IsFiniteType) {l : List I} (hl : C.IsReducedWord l) :
    extremalVector C n l ≠ 0 := by
  obtain ⟨ν, -, -, hS⟩ := prod_braidOp_extremalVector C n hC hl
  intro h0
  rw [h0, map_zero] at hS
  exact IntegrableModule.vector_ne_zero C n hS.symm

/-- The vector of a reduced word `[i_k, …, i_1]` has the weight `s_{i_k} ⋯ s_{i_1} λ`: `K_j`
multiplies it by `q_j ^ ⟨h_j, s_{i_k} ⋯ s_{i_1} λ⟩`. -/
theorem uq_K_root_smul_extremalVector (hC : C.IsFiniteType) {l : List I}
    (hl : C.IsReducedWord l) (j : I) :
    Uq.K (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root j) • extremalVector C n l =
        ((RatFunc.X : RatFunc ℚ) ^ ((C.d j : ℤ) * extremalWeight C n l j)) •
          extremalVector C n l := by
  obtain ⟨ν, hmem, hwt, -⟩ := prod_braidOp_extremalVector C n hC hl
  change rep C n (RootDatum.rootLattice C) (rootWeight_root C n) _ _ = _
  rw [rep_K_root, opK_of_mem_weightSpace_cartan C n j hmem, hwt j, Units.val_pow_eq_pow_val,
    Units.val_mk0, ← zpow_natCast, ← zpow_mul]

/-- Kamnitzer–Tingley, Proposition 5.7 (i), in finite type: if `[j, i_k, …, i_1]` is a reduced
word then `E_j` kills `F_{i_k}^(N_k) ⋯ F_{i_1}^(N_1) v_λ`, the number
`⟨h_j, s_{i_k} ⋯ s_{i_1} λ⟩` is not negative, and the next vector `F_j^(N) F_{i_k}^(N_k) ⋯ v_λ`
is the bottom of its string: `F_j` kills it. -/
theorem extremalVector_cons (hC : C.IsFiniteType) {l : List I} {j : I}
    (hl : C.IsReducedWord (j :: l)) :
    Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice C) j • extremalVector C n l = 0 ∧
      0 ≤ extremalWeight C n l j ∧
      Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice C) j • extremalVector C n (j :: l) = 0 := by
  obtain ⟨ν, hmem, hwt, hS⟩ := prod_braidOp_extremalVector C n hC
    (CartanDatum.IsReducedWord.of_append_right (u := [j]) C hl)
  have hr : C.IsReducedWord (l.reverse ++ [j]) := by
    have h := CartanDatum.IsReducedWord.reverse C hl
    rwa [List.reverse_cons] at h
  obtain ⟨hE, N, hN, -, -, hF⟩ :=
    exists_dividedPower_opF_of_prod_map_braidOp_eq_vector C n hC hr hmem hS
  have hx : extremalVector C n (j :: l) =
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d j)
        (opF C n j) N (extremalVector C n l) := by
    rw [← dividedPower_F_smul, ← Int.toNat_natCast N, ← hN, ← hwt j]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · change rep C n (RootDatum.rootLattice C) (rootWeight_root C n) _ _ = _
    rw [rep_E]
    exact hE
  · rw [hwt j, hN]
    exact Int.natCast_nonneg N
  · change rep C n (RootDatum.rootLattice C) (rootWeight_root C n) _ _ = _
    rw [rep_F, hx]
    exact hF

/-- Kamnitzer–Tingley, Proposition 5.9, in finite type: for a reduced word `[i_m, …, i_1]` of
the longest element of the Weyl group the vector `F_{i_m}^(N_m) ⋯ F_{i_1}^(N_1) v_λ` is a
lowest weight vector of `V(λ)`: it is not zero, every `F_j` kills it, and its weight
`w_0 λ` has `⟨h_j, w_0 λ⟩ ≤ 0` for every `j`. -/
theorem extremalVector_of_isLongestWord (hC : C.IsFiniteType) {l : List I}
    (hl : C.IsLongestWord l) (j : I) :
    extremalVector C n l ≠ 0 ∧
      Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice C) j • extremalVector C n l = 0 ∧
      extremalWeight C n l j ≤ 0 := by
  obtain ⟨ν, hmem, hwt, hS⟩ := prod_braidOp_extremalVector C n hC hl.1
  have h0 := extremalVector_ne_zero C n hC hl.1
  have hF := opF_eq_zero_of_prod_map_braidOp_eq_vector C n hC
    (CartanDatum.IsLongestWord.reverse C hl) hS j
  refine ⟨h0, ?_, ?_⟩
  · change rep C n (RootDatum.rootLattice C) (rootWeight_root C n) _ _ = _
    rw [rep_F]
    exact hF
  · rw [hwt j]
    exact nonpos_of_opF_eq_zero C n hC j h0 (opK_of_mem_weightSpace_cartan C n j hmem) hF

/-- Kamnitzer–Tingley, Proposition 5.9, in finite type: the lowest weight vector does not depend
on the reduced word of the longest element of the Weyl group.  Two such words `[i_m, …, i_1]`
and `[j_m, …, j_1]` give the same vector:
`F_{i_m}^(N_m) ⋯ F_{i_1}^(N_1) v_λ = F_{j_m}^(N'_m) ⋯ F_{j_1}^(N'_1) v_λ`. -/
theorem extremalVector_eq_of_isLongestWord (hC : C.IsFiniteType) {l l' : List I}
    (hl : C.IsLongestWord l) (hl' : C.IsLongestWord l') :
    extremalVector C n l = extremalVector C n l' := by
  rw [← prod_braidOpInv_vector C n hC hl.1, ← prod_braidOpInv_vector C n hC hl'.1]
  exact prod_map_braidOpInv_vector_eq_of_isLongestWord C n hC hl hl'

/-- Kamnitzer–Tingley, Comment 5.10, in finite type: the braid operators of a reduced word of
the longest element of the Weyl group carry the lowest weight vector back to the highest weight
vector, `T_{w_0} v^low = v_λ`, for every reduced word `[j_m, …, j_1]` of the operator
`T_{j_m} ⋯ T_{j_1}` and every reduced word `[i_m, …, i_1]` of the vector
`F_{i_m}^(N_m) ⋯ F_{i_1}^(N_1) v_λ`. -/
theorem prod_braidOp_extremalVector_of_isLongestWord (hC : C.IsFiniteType) {l l' : List I}
    (hl : C.IsLongestWord l) (hl' : C.IsLongestWord l') :
    (l'.map (braidOp C n)).prod (extremalVector C n l) = vector C n := by
  obtain ⟨ν, -, -, hS⟩ :=
    prod_braidOp_extremalVector C n hC (CartanDatum.IsLongestWord.reverse C hl').1
  rw [List.reverse_reverse] at hS
  rw [extremalVector_eq_of_isLongestWord C n hC hl (CartanDatum.IsLongestWord.reverse C hl')]
  exact hS

end Extremal

/-- The weight of a word is the iterate of the simple reflections of the weight lattice on the
coordinates `⟨h_j, λ⟩ = n j`: for the word `[i_k, …, i_1]` it is `s_{i_k} ⋯ s_{i_1} λ`. -/
theorem extremalWeight_eq_foldr (l : List I) :
    extremalWeight C n l = l.foldr C.simpleReflection fun j => (n j : ℤ) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    funext j
    rw [List.foldr_cons, ← ih]
    simp [extremalWeight, CartanDatum.simpleReflection, CartanDatum.simpleRoot]

/-- The numbers `N_r` of Kamnitzer–Tingley, Proposition 5.7, through the roots of the word: the
last root of the word `[i_1, …, i_k, i]` is `γ = s_{i_1} ⋯ s_{i_k} α_i`, and
`d_i ⟨h_i, s_{i_k} ⋯ s_{i_1} λ⟩ = (γ | λ)`, that is, the number is
`⟨γ^∨, λ⟩ = ⟨s_{i_1} ⋯ s_{i_k} α_i^∨, λ⟩`. -/
theorem d_mul_extremalWeight (l : List I) (i : I) :
    (C.d i : ℤ) * extremalWeight C n l i =
      rootWeight C n (C.wordRoot (l.reverse ++ [i]) ⟨l.length, by simp⟩) := by
  have h : C.wordRoot (l.reverse ++ [i]) ⟨l.length, by simp⟩ =
      C.wordProd l.reverse (Finsupp.single i 1) := by
    simp [CartanDatum.wordRoot]
  rw [h, extremalWeight_eq_foldr, CartanDatum.d_mul_foldr_simpleReflection]
  rfl

/-- The weights along the word `s_1 s_2 s_1` of quantum `sl₃` (letters `0, 1, 0`): the numbers of
Proposition 5.7 are `⟨h_1, λ⟩ = n 0`, `⟨h_2, s_1 λ⟩ = n 0 + n 1` and `⟨h_1, s_2 s_1 λ⟩ = n 1`. -/
theorem extremalWeight_typeA_two (n : Fin 2 → ℕ) :
    extremalWeight (CartanDatum.typeA 2) n [] 0 = n 0 ∧
      extremalWeight (CartanDatum.typeA 2) n [0] 1 = (n 0 + n 1 : ℕ) ∧
      extremalWeight (CartanDatum.typeA 2) n [1, 0] 0 = n 1 := by
  have h01 : (CartanDatum.typeA 2).cartan 0 1 = -1 := by decide
  have h10 : (CartanDatum.typeA 2).cartan 1 0 = -1 := by decide
  have h00 : (CartanDatum.typeA 2).cartan 0 0 = 2 := by decide
  refine ⟨rfl, ?_, ?_⟩
  · simp only [extremalWeight, h10]
    push_cast
    ring
  · simp only [extremalWeight, h10, h01, h00]
    ring

/-- Quantum `sl₃`, the reduced word `s_1 s_2 s_1` of the longest element (letters `0, 1, 0`):
the vector of Proposition 5.9 is `F_1^(n 1) F_2^(n 0 + n 1) F_1^(n 0) v_λ`, where
`⟨h_1, λ⟩ = n 0` and `⟨h_2, λ⟩ = n 1`. -/
theorem extremalVector_typeA_two (n : Fin 2 → ℕ) :
    extremalVector (CartanDatum.typeA 2) n [0, 1, 0] =
      dividedPowerB
        (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ (CartanDatum.typeA 2).d 0)
        (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          (RootDatum.rootLattice (CartanDatum.typeA 2)) 0) (n 1) •
      dividedPowerB
        (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ (CartanDatum.typeA 2).d 1)
        (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          (RootDatum.rootLattice (CartanDatum.typeA 2)) 1) (n 0 + n 1) •
      dividedPowerB
        (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ (CartanDatum.typeA 2).d 0)
        (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          (RootDatum.rootLattice (CartanDatum.typeA 2)) 0) (n 0) •
      vector (CartanDatum.typeA 2) n := by
  obtain ⟨h1, h2, h3⟩ := extremalWeight_typeA_two n
  rw [extremalVector, extremalVector, extremalVector, extremalVector, h1, h2, h3,
    Int.toNat_natCast, Int.toNat_natCast, Int.toNat_natCast]

/-- Quantum `sl₃`: the vector `F_1^(n 1) F_2^(n 0 + n 1) F_1^(n 0) v_λ` is a lowest weight
vector of `V(λ)`, as Proposition 5.9 says for the reduced word `s_1 s_2 s_1` of the longest
element: it is not zero and both `F_1` and `F_2` kill it. -/
theorem extremalVector_typeA_two_lowest (n : Fin 2 → ℕ) (j : Fin 2) :
    extremalVector (CartanDatum.typeA 2) n [0, 1, 0] ≠ 0 ∧
      Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice (CartanDatum.typeA 2)) j •
          extremalVector (CartanDatum.typeA 2) n [0, 1, 0] = 0 :=
  ⟨(extremalVector_of_isLongestWord _ n Sl3Vector.isFiniteType_typeA_two
      CartanDatum.isLongestWord_typeA_two j).1,
    (extremalVector_of_isLongestWord _ n Sl3Vector.isFiniteType_typeA_two
      CartanDatum.isLongestWord_typeA_two j).2.1⟩

/-- Quantum `sl₃`: the two reduced words `s_1 s_2 s_1` and `s_2 s_1 s_2` of the longest element
give the same lowest weight vector,
`F_1^(n 1) F_2^(n 0 + n 1) F_1^(n 0) v_λ = F_2^(n 0) F_1^(n 0 + n 1) F_2^(n 1) v_λ`. -/
theorem extremalVector_typeA_two_eq (n : Fin 2 → ℕ) :
    dividedPowerB
        (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ (CartanDatum.typeA 2).d 0)
        (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          (RootDatum.rootLattice (CartanDatum.typeA 2)) 0) (n 1) •
      dividedPowerB
        (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ (CartanDatum.typeA 2).d 1)
        (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          (RootDatum.rootLattice (CartanDatum.typeA 2)) 1) (n 0 + n 1) •
      dividedPowerB
        (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ (CartanDatum.typeA 2).d 0)
        (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          (RootDatum.rootLattice (CartanDatum.typeA 2)) 0) (n 0) •
      vector (CartanDatum.typeA 2) n =
    dividedPowerB
        (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ (CartanDatum.typeA 2).d 1)
        (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          (RootDatum.rootLattice (CartanDatum.typeA 2)) 1) (n 0) •
      dividedPowerB
        (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ (CartanDatum.typeA 2).d 0)
        (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          (RootDatum.rootLattice (CartanDatum.typeA 2)) 0) (n 0 + n 1) •
      dividedPowerB
        (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ (CartanDatum.typeA 2).d 1)
        (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
          (RootDatum.rootLattice (CartanDatum.typeA 2)) 1) (n 1) •
      vector (CartanDatum.typeA 2) n := by
  have h01 : (CartanDatum.typeA 2).cartan 0 1 = -1 := by decide
  have h10 : (CartanDatum.typeA 2).cartan 1 0 = -1 := by decide
  have h11 : (CartanDatum.typeA 2).cartan 1 1 = 2 := by decide
  have h1 : extremalWeight (CartanDatum.typeA 2) n [] 1 = n 1 := rfl
  have h2 : extremalWeight (CartanDatum.typeA 2) n [1] 0 = (n 0 + n 1 : ℕ) := by
    simp only [extremalWeight, h01]
    push_cast
    ring
  have h3 : extremalWeight (CartanDatum.typeA 2) n [0, 1] 1 = n 0 := by
    simp only [extremalWeight, h01, h10, h11]
    ring
  have h := extremalVector_eq_of_isLongestWord (CartanDatum.typeA 2) n
    Sl3Vector.isFiniteType_typeA_two CartanDatum.isLongestWord_typeA_two
    CartanDatum.isLongestWord_typeA_two'
  rw [extremalVector_typeA_two] at h
  rw [h, extremalVector, extremalVector, extremalVector, extremalVector, h1, h2, h3,
    Int.toNat_natCast, Int.toNat_natCast, Int.toNat_natCast]

section Braid

variable [Fintype I] [DecidableEq I]

/-- Kamnitzer–Tingley, Proposition 5.7 (ii), with Lusztig's braid operators `T_i = T''_{i,1}`
themselves: for a reduced word `[i_k, …, i_1]`, `T_{i_k} ⋯ T_{i_1} v_λ` is
`(-1) ^ (N_1 + ⋯ + N_k) q ^ (d_{i_1} N_1 + ⋯ + d_{i_k} N_k) F_{i_k}^(N_k) ⋯ F_{i_1}^(N_1) v_λ`.
The two exponents are read off the weight `λ - ν` of the vector: `N_1 + ⋯ + N_k = ∑ ν_j` and
`d_{i_1} N_1 + ⋯ + d_{i_k} N_k = ∑ d_j ν_j`, because `F_i^(N)` lowers the weight by `N α_i`. -/
theorem prod_braidOp_vector (hC : C.IsFiniteType) {l : List I} (hl : C.IsReducedWord l) :
    ∃ ν : I →₀ ℕ, extremalVector C n l ∈ IntegrableModule.RootForm.weightSpace C n ν ∧
      (l.map (braidOp C n)).prod (vector C n) =
        ((-1 : RatFunc ℚ) ^ (ν.sum fun _ m => m) *
          (RatFunc.X : RatFunc ℚ) ^ (ν.sum fun k m => C.d k * m)) • extremalVector C n l := by
  obtain ⟨ν, hmem, -, hS⟩ := prod_braidOp_extremalVector C n hC hl
  exact ⟨ν, hmem, prod_map_braidOp_apply_vector C n hC hl hmem hS⟩

/-- Kamnitzer–Tingley, Proposition 5.7 (i), as printed: if `[j, i_k, …, i_1]` is a reduced word
then `E_j T_{i_k} ⋯ T_{i_1} v_λ = 0`. -/
theorem uq_E_smul_prod_braidOp_vector (hC : C.IsFiniteType) {l : List I} {j : I}
    (hl : C.IsReducedWord (j :: l)) :
    Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      (RootDatum.rootLattice C) j • (l.map (braidOp C n)).prod (vector C n) = 0 := by
  change rep C n (RootDatum.rootLattice C) (rootWeight_root C n) _ _ = _
  rw [rep_E]
  exact opE_prod_map_braidOp_apply_vector C n hC hl

omit [DecidableEq I] in
/-- Kamnitzer–Tingley, Lemma 5.6, at the highest weight vector: the braid operator `T_i` sends
`v_λ` to `(-1) ^ n_i q_i ^ n_i F_i^(n_i) v_λ`, where `n_i = ⟨h_i, λ⟩` and `q_i = q ^ d_i`. -/
theorem braidOp_vector (hC : C.IsFiniteType) (i : I) :
    braidOp C n i (vector C n) =
      ((-1 : RatFunc ℚ) ^ n i * (RatFunc.X : RatFunc ℚ) ^ (C.d i * n i)) •
        extremalVector C n [i] := by
  have hK : opK C n i (vector C n) =
      ((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i : (RatFunc ℚ)ˣ) :
        RatFunc ℚ) ^ (n i : ℤ) • vector C n := by
    rw [opK_vector, Units.val_pow_eq_pow_val, Units.val_mk0, zpow_natCast, pow_mul]
  rw [braidOp_apply_of_opE_eq_zero C n hC i hK (opE_vector C n i), extremalVector_singleton,
    dividedPower_F_smul, Units.val_pow_eq_pow_val, Units.val_mk0, pow_mul]

end Braid

end IntegrableModule.RootForm

end QuantumGroup

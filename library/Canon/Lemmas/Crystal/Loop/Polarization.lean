/-
The polarization of the integrable highest weight modules of a quantum group.
-/
import Canon.Lemmas.Crystal.KashiwaraModule
import Canon.Lemmas.QuantumGroup.IntegrableRep

/-!
# The polarization of `V(λ)`

For a Cartan datum `C` and a dominant weight `λ` (given by `n i = ⟨h_i, λ⟩`), the module
`V(λ) = QuantumGroup.IntegrableModule.RootForm C n` carries a unique symmetric bilinear form with
`(v_λ, v_λ) = 1` for which `F_i` and `E'_i = q_i⁻¹ K_i E_i` are adjoint.  It is built here from the
presentation of `V(λ)` alone, without any irreducibility: the pairing of a word `w` with a vector
`y` is the coefficient of `v_λ` in `E'_{wᵣ} ⋯ E'_{w₁} y`; it is symmetric on the vectors
`θ_w v_λ` by an induction on the length that uses only the commutation
`E'_i F_j = q^(-i·j) F_j E'_i + δ_ij q_i⁻¹ K_i (K_i - K_i⁻¹) / (q_i - q_i⁻¹)`, and therefore
descends to `V(λ)`.

## Main definitions

* `QuantumGroup.IntegrableModule.RootForm.opG C n i`: the operator `q_i⁻¹ K_i E_i`.
* `QuantumGroup.IntegrableModule.RootForm.polarization C n`: the polarization of `V(λ)`.

## Main results

* `polarization_vector`: `(v_λ, v_λ) = 1`.
* `polarization_opF`, `polarization_opE`: `(F_i x, y) = (x, q_i⁻¹ K_i E_i y)` and
  `(E_i x, y) = (x, q_i⁻¹ K_i⁻¹ F_i y)`.
* `polarization_symm`, `polarization_opK`: the form is symmetric and `K_i` is self-adjoint.
* `polarization_eq_zero_of_mem_weightSpace`: weight spaces are orthogonal.
* `eq_polarization`: uniqueness.
-/

namespace QuantumGroup

namespace IntegrableModule.RootForm

variable {I : Type*} (C : CartanDatum I) (n : I → ℕ)

/-! ### Word vectors -/

/-- The vector `θ_{w₁} ⋯ θ_{wᵣ} v_λ` of `V(λ)` attached to a word `w = [w₁, …, wᵣ]`. -/
noncomputable def wordVector (w : List I) : IntegrableModule.RootForm C n :=
  LusztigAlgebraB.mk C (LusztigFree.word w) • vector C n

/-- The vector of the empty word is `v_λ`. -/
theorem wordVector_nil : wordVector C n [] = vector C n := by
  rw [wordVector, LusztigFree.word_nil, map_one, one_smul]

/-- The vector of `i :: w` is `F_i` applied to the vector of `w`. -/
theorem wordVector_cons (i : I) (w : List I) :
    wordVector C n (i :: w) = opF C n i (wordVector C n w) := by
  rw [wordVector, LusztigFree.word_cons, map_mul, mul_smul, opF_apply]
  rfl

/-- The vector of a word `w` has weight `λ - |w|`. -/
theorem wordVector_mem_weightSpace (w : List I) :
    wordVector C n w ∈ weightSpace C n (LusztigFree.weight w) :=
  smul_vector_mem_weightSpace C n (LusztigAlgebraB.mk_word_mem_weightSpace C w)

/-- The weight space of weight `λ - ν` is spanned by the vectors of the words of weight `ν`. -/
theorem weightSpace_le_span_wordVector (ν : I →₀ ℕ) :
    weightSpace C n ν ≤ Submodule.span (RatFunc ℚ)
      {x | ∃ w : List I, LusztigFree.weight w = ν ∧ x = wordVector C n w} := by
  intro x hx
  obtain ⟨P, hP, rfl⟩ := exists_smul_vector_of_mem_weightSpace C n hx
  clear hx
  induction hP using Submodule.span_induction with
  | mem P hP =>
    obtain ⟨w, hw, rfl⟩ := hP
    exact Submodule.subset_span ⟨w, hw, rfl⟩
  | zero =>
    rw [zero_smul]
    exact Submodule.zero_mem _
  | add P Q _ _ hP hQ =>
    rw [add_smul]
    exact Submodule.add_mem _ hP hQ
  | smul a P _ hP =>
    rw [smul_assoc]
    exact Submodule.smul_mem _ a hP

/-- The length of a word is the sum of the coefficients of its weight. -/
theorem sum_weight_eq_length (w : List I) :
    ((LusztigFree.weight w).sum fun _ k => k) = w.length := by
  induction w with
  | nil => rw [LusztigFree.weight_nil, Finsupp.sum_zero_index, List.length_nil]
  | cons j w ih =>
    rw [LusztigFree.weight_cons, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl, ih, List.length_cons, add_comm]

/-- Words of the same weight have the same length. -/
theorem length_eq_of_weight_eq {w v : List I} (h : LusztigFree.weight w = LusztigFree.weight v) :
    w.length = v.length := by
  rw [← sum_weight_eq_length, ← sum_weight_eq_length, h]

/-! ### The operators `q_i⁻¹ K_i E_i` -/

/-- `K_i` maps each weight space into itself. -/
theorem opK_mem_weightSpace (i : I) {ν : I →₀ ℕ} {x : IntegrableModule.RootForm C n}
    (hx : x ∈ weightSpace C n ν) : opK C n i x ∈ weightSpace C n ν := by
  rw [opK_of_mem_weightSpace C n i hx]
  exact Submodule.smul_mem _ _ hx

/-- The pairing of `α_i` with `ν + α_j` is that with `ν` plus `i·j`. -/
theorem sum_pairing_add_single (i j : I) (ν : I →₀ ℕ) :
    ((ν + Finsupp.single j 1).sum fun k m => (m : ℤ) * C.pairing i k) =
      (ν.sum fun k m => (m : ℤ) * C.pairing i k) + C.pairing i j := by
  rw [Finsupp.sum_add_index' (fun _ => by rw [Nat.cast_zero, zero_mul])
    (fun _ _ _ => by rw [Nat.cast_add, add_mul]),
    Finsupp.sum_single_index (by rw [Nat.cast_zero, zero_mul]), Nat.cast_one, one_mul]

/-- `K_i F_j = q^(-i·j) F_j K_i` on `V(λ)`. -/
theorem opK_opF_general (i j : I) (x : IntegrableModule.RootForm C n) :
    opK C n i (opF C n j x) =
      ((RatFunc.X : RatFunc ℚ) ^ (-C.pairing i j)) • opF C n j (opK C n i x) := by
  have h : opK C n i ∘ₗ opF C n j =
      ((RatFunc.X : RatFunc ℚ) ^ (-C.pairing i j)) • (opF C n j ∘ₗ opK C n i) := by
    refine ext_weightSpace C n fun ν y hy => ?_
    rw [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      opK_of_mem_weightSpace C n i (opF_mem_weightSpace C n j hy),
      opK_of_mem_weightSpace C n i hy, map_smul, sum_pairing_add_single, smul_smul]
    congr 1
    rw [← zpow_add₀ RatFunc.X_ne_zero]
    congr 1
    ring
  exact LinearMap.congr_fun h x

/-- The operator `q_i⁻¹ K_i E_i` of `V(λ)`, the adjoint of `F_i` for the polarization. -/
noncomputable def opG (i : I) : Module.End (RatFunc ℚ) (IntegrableModule.RootForm C n) :=
  ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ • (opK C n i * opE C n i)

/-- The value of `q_i⁻¹ K_i E_i`. -/
theorem opG_apply (i : I) (x : IntegrableModule.RootForm C n) :
    opG C n i x = ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ • opK C n i (opE C n i x) :=
  rfl

/-- `q_i⁻¹ K_i E_i` kills the highest weight vector. -/
theorem opG_vector (i : I) : opG C n i (vector C n) = 0 := by
  rw [opG_apply, opE_vector, map_zero, smul_zero]

/-- `q_i⁻¹ K_i E_i` maps the vectors of weight `λ - ν - α_i` to vectors of weight `λ - ν`. -/
theorem opG_mem_weightSpace (i : I) {ν : I →₀ ℕ} {x : IntegrableModule.RootForm C n}
    (hx : x ∈ weightSpace C n (ν + Finsupp.single i 1)) : opG C n i x ∈ weightSpace C n ν :=
  Submodule.smul_mem _ _ (opK_mem_weightSpace C n i (opE_mem_weightSpace C n i hx))

/-- `q_i⁻¹ K_i E_i` kills the vectors of weight `λ - ν` when `α_i` does not occur in `ν`. -/
theorem opG_eq_zero_of_mem_weightSpace (i : I) {ν : I →₀ ℕ} {x : IntegrableModule.RootForm C n}
    (hx : x ∈ weightSpace C n ν) (hν : ν i = 0) : opG C n i x = 0 := by
  rw [opG_apply, opE_eq_zero_of_mem_weightSpace C n i hx hν, map_zero, smul_zero]

/-- `K_i⁻¹` multiplies the vectors of weight `λ - ν` by the inverse of the scalar of `K_i`. -/
theorem opKInv_of_mem_weightSpace (i : I) {ν : I →₀ ℕ} {x : IntegrableModule.RootForm C n}
    (hx : x ∈ weightSpace C n ν) :
    opKInv C n i x =
      ((RatFunc.X : RatFunc ℚ) ^
        ((C.d i : ℤ) * n i - ν.sum fun j k => (k : ℤ) * C.pairing i j))⁻¹ • x := by
  have h := opKInv_opK C n i x
  rw [opK_of_mem_weightSpace C n i hx, map_smul] at h
  rw [eq_inv_smul_iff₀ (zpow_ne_zero _ RatFunc.X_ne_zero)]
  exact h

/-- The scalar by which `q_i⁻¹ K_i (K_i - K_i⁻¹) / (q_i - q_i⁻¹)` multiplies the vectors of weight
`λ - ν`. -/
noncomputable def polarScalar (i : I) (ν : I →₀ ℕ) : RatFunc ℚ :=
  ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ *
    ((RatFunc.X : RatFunc ℚ) ^ C.d i - ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹)⁻¹ *
      ((RatFunc.X : RatFunc ℚ) ^
        (2 * ((C.d i : ℤ) * n i - ν.sum fun j k => (k : ℤ) * C.pairing i j)) - 1)

open Classical in
/-- The commutation of `q_i⁻¹ K_i E_i` with `F_j`, on the vectors of weight `λ - ν`:
`E'_i F_j = q^(-i·j) F_j E'_i + δ_ij c`, with the scalar `c = polarScalar C n i ν`. -/
theorem opG_opF (i j : I) {ν : I →₀ ℕ} {x : IntegrableModule.RootForm C n}
    (hx : x ∈ weightSpace C n ν) :
    opG C n i (opF C n j x) =
      ((RatFunc.X : RatFunc ℚ) ^ (-C.pairing i j)) • opF C n j (opG C n i x) +
        if j = i then polarScalar C n i ν • x else 0 := by
  by_cases h : j = i
  · subst h
    have h1 := opE_opF_sub_eq C n j x
    rw [sub_eq_iff_eq_add, opKInv_of_mem_weightSpace C n j hx, opK_of_mem_weightSpace C n j hx,
      ← sub_smul, smul_smul] at h1
    rw [if_pos rfl, opG_apply, h1, map_add, map_smul, opK_of_mem_weightSpace C n j hx, smul_smul,
      opK_opF_general, opG_apply, map_smul, smul_add, smul_smul, smul_smul, smul_smul, add_comm]
    congr 1
    · rw [mul_comm]
    · congr 1
      rw [polarScalar, two_mul, zpow_add₀ RatFunc.X_ne_zero]
      have ha : (RatFunc.X : RatFunc ℚ) ^
          ((C.d j : ℤ) * n j - ν.sum fun k m => (m : ℤ) * C.pairing j k) ≠ 0 :=
        zpow_ne_zero _ RatFunc.X_ne_zero
      field_simp
  · rw [if_neg h, add_zero, opG_apply, opG_apply, opE_opF_of_ne C n h, opK_opF_general, map_smul,
      smul_comm]

/-! ### The pairing of a word with a vector -/

/-- The operator `E'_{wᵣ} ⋯ E'_{w₁}` of `V(λ)` attached to a word `w = [w₁, …, wᵣ]`, where
`E'_i = q_i⁻¹ K_i E_i`. -/
noncomputable def raiseWord : List I → Module.End (RatFunc ℚ) (IntegrableModule.RootForm C n)
  | [] => 1
  | i :: w => raiseWord w * opG C n i

/-- The operator of the empty word is the identity. -/
theorem raiseWord_nil (y : IntegrableModule.RootForm C n) : raiseWord C n [] y = y :=
  rfl

/-- The operator of `i :: w` applies `E'_i` first. -/
theorem raiseWord_cons (i : I) (w : List I) (y : IntegrableModule.RootForm C n) :
    raiseWord C n (i :: w) y = raiseWord C n w (opG C n i y) :=
  rfl

/-- The coefficient of `v_λ` in `E'_{wᵣ} ⋯ E'_{w₁} y` vanishes when the weight of `y` is not
`λ - |w|`. -/
theorem counit_raiseWord_eq_zero (w : List I) {ν : I →₀ ℕ} {y : IntegrableModule.RootForm C n}
    (hy : y ∈ weightSpace C n ν) (hν : ν ≠ LusztigFree.weight w) :
    counit C n (raiseWord C n w y) = 0 := by
  induction w generalizing ν y with
  | nil =>
    rw [LusztigFree.weight_nil] at hν
    exact counit_eq_zero_of_mem_weightSpace C n hν hy
  | cons i w ih =>
    rw [raiseWord_cons]
    by_cases hi : ν i = 0
    · rw [opG_eq_zero_of_mem_weightSpace C n i hy hi, map_zero, map_zero]
    · obtain ⟨μ, rfl⟩ : ∃ μ, ν = μ + Finsupp.single i 1 :=
        ⟨_, LusztigAlgebraB.eq_tsub_add_single hi⟩
      refine ih (opG_mem_weightSpace C n i hy) fun h => hν ?_
      rw [LusztigFree.weight_cons, h, add_comm]

/-- The pairs `(θ_w v_λ, y ↦ coefficient of v_λ in E'_{wᵣ} ⋯ E'_{w₁} y)`, for the words `w` of
length less than `l`, span a submodule of `V(λ) × V(λ)*`: the graph of the polarization on the
vectors of height less than `l`. -/
noncomputable def wordGraph (l : ℕ) :
    Submodule (RatFunc ℚ)
      (IntegrableModule.RootForm C n × Module.Dual (RatFunc ℚ) (IntegrableModule.RootForm C n)) :=
  Submodule.span (RatFunc ℚ)
    {p | ∃ t : List I, t.length < l ∧ p = (wordVector C n t, counit C n ∘ₗ raiseWord C n t)}

/-- The graphs grow with the bound on the length. -/
theorem wordGraph_mono {l l' : ℕ} (h : l ≤ l') : wordGraph C n l ≤ wordGraph C n l' :=
  Submodule.span_mono fun _ ⟨t, ht, hp⟩ => ⟨t, lt_of_lt_of_le ht h, hp⟩

/-- The pair of a word belongs to the graph. -/
theorem mk_mem_wordGraph {l : ℕ} {t : List I} (ht : t.length < l) :
    (wordVector C n t, counit C n ∘ₗ raiseWord C n t) ∈ wordGraph C n l :=
  Submodule.subset_span ⟨t, ht, rfl⟩

/-- If `(x, φ)` is in the graph then so is `(F_j x, φ ∘ E'_j)`, one step higher. -/
theorem opF_mem_wordGraph (j : I) {l : ℕ}
    {p : IntegrableModule.RootForm C n × Module.Dual (RatFunc ℚ) (IntegrableModule.RootForm C n)}
    (hp : p ∈ wordGraph C n l) :
    (opF C n j p.1, p.2 ∘ₗ opG C n j) ∈ wordGraph C n (l + 1) := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨t, ht, rfl⟩ := hp
    refine Submodule.subset_span ⟨j :: t, by simpa using ht, ?_⟩
    rw [wordVector_cons]
    rfl
  | zero =>
    rw [Prod.fst_zero, Prod.snd_zero, map_zero, LinearMap.zero_comp]
    exact Submodule.zero_mem _
  | add p p' _ _ hp hp' =>
    rw [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_comp]
    exact Submodule.add_mem _ hp hp'
  | smul a p _ hp =>
    rw [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_comp]
    exact Submodule.smul_mem _ a hp

open Classical in
/-- The vector `E'_i θ_v v_λ` has a partner in the graph of the words shorter than `v`. -/
theorem exists_opG_wordVector_mem_wordGraph (i : I) (v : List I) :
    ∃ φ : Module.Dual (RatFunc ℚ) (IntegrableModule.RootForm C n),
      (opG C n i (wordVector C n v), φ) ∈ wordGraph C n v.length := by
  induction v with
  | nil =>
    refine ⟨0, ?_⟩
    rw [wordVector_nil, opG_vector]
    exact Submodule.zero_mem _
  | cons j t ih =>
    obtain ⟨φ, hφ⟩ := ih
    refine ⟨((RatFunc.X : RatFunc ℚ) ^ (-C.pairing i j)) • (φ ∘ₗ opG C n j) +
      if j = i then polarScalar C n i (LusztigFree.weight t) •
        (counit C n ∘ₗ raiseWord C n t) else 0, ?_⟩
    rw [wordVector_cons, opG_opF C n i j (wordVector_mem_weightSpace C n t), List.length_cons]
    have h1 := Submodule.smul_mem _ ((RatFunc.X : RatFunc ℚ) ^ (-C.pairing i j))
      (opF_mem_wordGraph C n j hφ)
    have h2 : ((if j = i then polarScalar C n i (LusztigFree.weight t) • wordVector C n t else 0 :
          IntegrableModule.RootForm C n),
        (if j = i then polarScalar C n i (LusztigFree.weight t) •
          (counit C n ∘ₗ raiseWord C n t) else 0 :
          Module.Dual (RatFunc ℚ) (IntegrableModule.RootForm C n))) ∈ wordGraph C n (t.length + 1) := by
      split_ifs
      · exact Submodule.smul_mem _ _ (mk_mem_wordGraph C n (Nat.lt_succ_self _))
      · exact Submodule.zero_mem _
    exact Submodule.add_mem _ h1 h2

open Classical in
/-- The step of the symmetry of the pairing of words: if the graph of height less than `l` is
symmetric, then `⟨w, θ_v v_λ⟩ = ⟨v, θ_w v_λ⟩` for the words `w`, `v` of length at most `l`. -/
theorem counit_raiseWord_wordVector_of_symm {l : ℕ}
    (ih : ∀ p ∈ wordGraph C n l, ∀ p' ∈ wordGraph C n l, p.2 p'.1 = p'.2 p.1)
    {w v : List I} (hw : w.length < l + 1) (hv : v.length < l + 1) :
    counit C n (raiseWord C n w (wordVector C n v)) =
      counit C n (raiseWord C n v (wordVector C n w)) := by
  by_cases hwt : LusztigFree.weight v = LusztigFree.weight w
  swap
  · rw [counit_raiseWord_eq_zero C n w (wordVector_mem_weightSpace C n v) hwt,
      counit_raiseWord_eq_zero C n v (wordVector_mem_weightSpace C n w) (Ne.symm hwt)]
  have hlen := length_eq_of_weight_eq hwt
  cases w with
  | nil =>
    rw [List.length_nil, List.length_eq_zero_iff] at hlen
    rw [hlen]
  | cons i w' =>
    cases v with
    | nil => exact absurd hlen (by simp)
    | cons j v' =>
      obtain ⟨φ, hφ⟩ := exists_opG_wordVector_mem_wordGraph C n i v'
      obtain ⟨φ', hφ'⟩ := exists_opG_wordVector_mem_wordGraph C n j w'
      have hwl : w'.length < l := by simpa using hw
      have hvl : v'.length < l := by simpa using hv
      have h1 : counit C n (raiseWord C n w' (opF C n j (opG C n i (wordVector C n v')))) =
          φ (opG C n j (wordVector C n w')) :=
        ih _ (mk_mem_wordGraph C n hwl) _
          (wordGraph_mono C n (Nat.succ_le_of_lt hvl) (opF_mem_wordGraph C n j hφ))
      have h2 : counit C n (raiseWord C n v' (opF C n i (opG C n j (wordVector C n w')))) =
          φ' (opG C n i (wordVector C n v')) :=
        ih _ (mk_mem_wordGraph C n hvl) _
          (wordGraph_mono C n (Nat.succ_le_of_lt hwl) (opF_mem_wordGraph C n i hφ'))
      have h3 : φ (opG C n j (wordVector C n w')) = φ' (opG C n i (wordVector C n v')) :=
        ih _ (wordGraph_mono C n hvl.le hφ) _ (wordGraph_mono C n hwl.le hφ')
      have h4 : counit C n (raiseWord C n w' (wordVector C n v')) =
          counit C n (raiseWord C n v' (wordVector C n w')) :=
        ih _ (mk_mem_wordGraph C n hwl) _ (mk_mem_wordGraph C n hvl)
      rw [raiseWord_cons, raiseWord_cons, wordVector_cons, wordVector_cons,
        opG_opF C n i j (wordVector_mem_weightSpace C n v'),
        opG_opF C n j i (wordVector_mem_weightSpace C n w'), map_add, map_add, map_add, map_add,
        map_smul, map_smul, map_smul, map_smul, h1, h2, h3,
        show C.pairing j i = C.pairing i j from C.symm j i]
      congr 1
      by_cases hij : j = i
      · subst hij
        rw [if_pos rfl, if_pos rfl, map_smul, map_smul, map_smul, map_smul, h4]
        by_cases hwt' : LusztigFree.weight v' = LusztigFree.weight w'
        · rw [hwt']
        · rw [← h4, counit_raiseWord_eq_zero C n w' (wordVector_mem_weightSpace C n v') hwt',
            smul_zero, smul_zero]
      · rw [if_neg hij, if_neg (Ne.symm hij), map_zero, map_zero, map_zero, map_zero]

/-- The pairing of words is symmetric on the graph: for `(x, φ)` and `(x', φ')` in the graph of
height less than `l`, `φ x' = φ' x`. -/
theorem wordGraph_symm (l : ℕ) :
    ∀ p ∈ wordGraph C n l, ∀ p' ∈ wordGraph C n l, p.2 p'.1 = p'.2 p.1 := by
  induction l with
  | zero =>
    have h0 : wordGraph C n 0 = ⊥ := by
      rw [wordGraph, Submodule.span_eq_bot]
      rintro p ⟨t, ht, -⟩
      exact absurd ht (Nat.not_lt_zero _)
    intro p hp p' hp'
    rw [h0, Submodule.mem_bot] at hp hp'
    rw [hp, hp']
  | succ l ih =>
    intro p hp p' hp'
    induction hp, hp' using Submodule.span_induction₂ with
    | mem_mem p p' hp hp' =>
      obtain ⟨w, hw, rfl⟩ := hp
      obtain ⟨v, hv, rfl⟩ := hp'
      exact counit_raiseWord_wordVector_of_symm C n ih hw hv
    | zero_left p' _ => rw [Prod.snd_zero, Prod.fst_zero, LinearMap.zero_apply, map_zero]
    | zero_right p _ => rw [Prod.snd_zero, Prod.fst_zero, LinearMap.zero_apply, map_zero]
    | add_left p q p' _ _ _ hp hq =>
      rw [Prod.snd_add, Prod.fst_add, LinearMap.add_apply, map_add, hp, hq]
    | add_right p p' q' _ _ _ hp hq =>
      rw [Prod.snd_add, Prod.fst_add, LinearMap.add_apply, map_add, hp, hq]
    | smul_left a p p' _ _ hp =>
      rw [Prod.smul_snd, Prod.smul_fst, LinearMap.smul_apply, map_smul, hp]
    | smul_right a p p' _ _ hp =>
      rw [Prod.smul_snd, Prod.smul_fst, LinearMap.smul_apply, map_smul, hp]

/-- The pairing of words is symmetric: the coefficient of `v_λ` in `E'_{wᵣ} ⋯ E'_{w₁} θ_v v_λ`
equals that in `E'_{vᵣ} ⋯ E'_{v₁} θ_w v_λ`. -/
theorem counit_raiseWord_wordVector_comm (w v : List I) :
    counit C n (raiseWord C n w (wordVector C n v)) =
      counit C n (raiseWord C n v (wordVector C n w)) :=
  wordGraph_symm C n (max w.length v.length + 1) _
    (mk_mem_wordGraph C n (Nat.lt_succ_of_le (le_max_left _ _))) _
    (mk_mem_wordGraph C n (Nat.lt_succ_of_le (le_max_right _ _)))

/-! ### The polarization -/

/-- The linear map from the formal combinations of words onto `V(λ)`, `w ↦ θ_w v_λ`. -/
noncomputable def wordMap : (List I →₀ RatFunc ℚ) →ₗ[RatFunc ℚ] IntegrableModule.RootForm C n :=
  Finsupp.linearCombination (RatFunc ℚ) (wordVector C n)

/-- The value of the map `w ↦ θ_w v_λ` on a word. -/
theorem wordMap_single (w : List I) (a : RatFunc ℚ) :
    wordMap C n (Finsupp.single w a) = a • wordVector C n w :=
  Finsupp.linearCombination_single _ _ _

/-- Every vector of `V(λ)` is a combination of the vectors `θ_w v_λ`. -/
theorem wordMap_surjective : Function.Surjective (wordMap C n) := by
  intro x
  induction x using induction_word_smul_vector C n with
  | hw w => exact ⟨Finsupp.single w 1, by rw [wordMap_single, one_smul]; rfl⟩
  | hadd x y hx hy =>
    obtain ⟨c, rfl⟩ := hx
    obtain ⟨c', rfl⟩ := hy
    exact ⟨c + c', map_add _ _ _⟩
  | hsmul a x hx =>
    obtain ⟨c, rfl⟩ := hx
    exact ⟨a • c, map_smul _ _ _⟩

/-- The linear map from the formal combinations of words to the dual of `V(λ)`,
`w ↦ (y ↦ coefficient of v_λ in E'_{wᵣ} ⋯ E'_{w₁} y)`. -/
noncomputable def wordDual :
    (List I →₀ RatFunc ℚ) →ₗ[RatFunc ℚ] Module.Dual (RatFunc ℚ) (IntegrableModule.RootForm C n) :=
  Finsupp.linearCombination (RatFunc ℚ) fun w => counit C n ∘ₗ raiseWord C n w

/-- The value of the map to the dual on a word. -/
theorem wordDual_single (w : List I) (a : RatFunc ℚ) :
    wordDual C n (Finsupp.single w a) = a • (counit C n ∘ₗ raiseWord C n w) :=
  Finsupp.linearCombination_single _ _ _

/-- The pairing of formal combinations of words is symmetric. -/
theorem wordDual_wordMap_comm (c c' : List I →₀ RatFunc ℚ) :
    wordDual C n c (wordMap C n c') = wordDual C n c' (wordMap C n c) := by
  induction c using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero, LinearMap.zero_apply, map_zero]
  | add c₁ c₂ h₁ h₂ => rw [map_add, map_add, LinearMap.add_apply, map_add, h₁, h₂]
  | single w a =>
    induction c' using Finsupp.induction_linear with
    | zero => rw [map_zero, map_zero, map_zero, LinearMap.zero_apply]
    | add c₁ c₂ h₁ h₂ => rw [map_add, map_add, map_add, LinearMap.add_apply, h₁, h₂]
    | single v b =>
      rw [wordMap_single, wordMap_single, wordDual_single, wordDual_single, LinearMap.smul_apply,
        LinearMap.smul_apply, map_smul, map_smul, LinearMap.comp_apply, LinearMap.comp_apply,
        counit_raiseWord_wordVector_comm C n w v, smul_smul, smul_smul, mul_comm]

/-- A formal combination of words that vanishes in `V(λ)` pairs to zero with every vector. -/
theorem wordDual_eq_zero_of_wordMap_eq_zero {c : List I →₀ RatFunc ℚ}
    (h : wordMap C n c = 0) : wordDual C n c = 0 := by
  ext y
  obtain ⟨c', rfl⟩ := wordMap_surjective C n y
  rw [wordDual_wordMap_comm, h, map_zero, LinearMap.zero_apply]

/-- The polarization of `V(λ)`: the symmetric bilinear form with `(v_λ, v_λ) = 1` for which
`q_i⁻¹ K_i E_i` is the adjoint of `F_i`.  On a vector `θ_{w₁} ⋯ θ_{wᵣ} v_λ` it is the coefficient
of `v_λ` in `E'_{wᵣ} ⋯ E'_{w₁} y`, where `E'_i = q_i⁻¹ K_i E_i`. -/
noncomputable def polarization : LinearMap.BilinForm (RatFunc ℚ) (IntegrableModule.RootForm C n) :=
  (LinearMap.ker (wordMap C n)).liftQ (wordDual C n)
      (fun _ hc => LinearMap.mem_ker.mpr
        (wordDual_eq_zero_of_wordMap_eq_zero C n (LinearMap.mem_ker.mp hc))) ∘ₗ
    ((wordMap C n).quotKerEquivOfSurjective (wordMap_surjective C n)).symm.toLinearMap

/-- The polarization with a combination of the vectors `θ_w v_λ`. -/
theorem polarization_wordMap (c : List I →₀ RatFunc ℚ) :
    polarization C n (wordMap C n c) = wordDual C n c := by
  have h : ((wordMap C n).quotKerEquivOfSurjective (wordMap_surjective C n)).symm
      (wordMap C n c) = Submodule.Quotient.mk c :=
    (LinearEquiv.symm_apply_eq _).mpr
      (LinearMap.quotKerEquivOfSurjective_apply_mk _ _ _).symm
  rw [polarization, LinearMap.comp_apply, LinearEquiv.coe_coe, h, Submodule.liftQ_apply]

/-- The polarization with `θ_{w₁} ⋯ θ_{wᵣ} v_λ` is the coefficient of `v_λ` after
`E'_{wᵣ} ⋯ E'_{w₁}`. -/
theorem polarization_wordVector (w : List I) (y : IntegrableModule.RootForm C n) :
    polarization C n (wordVector C n w) y = counit C n (raiseWord C n w y) := by
  have h := polarization_wordMap C n (Finsupp.single w 1)
  rw [wordMap_single, one_smul, wordDual_single, one_smul] at h
  rw [h, LinearMap.comp_apply]

/-- The polarization with the highest weight vector is the coefficient of `v_λ`. -/
theorem polarization_vector_left (y : IntegrableModule.RootForm C n) :
    polarization C n (vector C n) y = counit C n y := by
  rw [← wordVector_nil, polarization_wordVector, raiseWord_nil]

/-- `(v_λ, v_λ) = 1`. -/
theorem polarization_vector : polarization C n (vector C n) (vector C n) = 1 := by
  rw [polarization_vector_left, counit_vector]

/-- `q_i⁻¹ K_i E_i` is the adjoint of `F_i`: `(F_i x, y) = (x, q_i⁻¹ K_i E_i y)`. -/
theorem polarization_opF (i : I) (x y : IntegrableModule.RootForm C n) :
    polarization C n (opF C n i x) y = polarization C n x (opG C n i y) := by
  induction x using induction_word_smul_vector C n with
  | hw w =>
    change polarization C n (opF C n i (wordVector C n w)) y =
      polarization C n (wordVector C n w) (opG C n i y)
    rw [← wordVector_cons, polarization_wordVector, polarization_wordVector, raiseWord_cons]
  | hadd x x' hx hx' =>
    rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hx, hx']
  | hsmul a x hx =>
    rw [map_smul, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, hx]

/-- The polarization is symmetric. -/
theorem polarization_symm (x y : IntegrableModule.RootForm C n) :
    polarization C n x y = polarization C n y x := by
  obtain ⟨c, rfl⟩ := wordMap_surjective C n x
  obtain ⟨c', rfl⟩ := wordMap_surjective C n y
  rw [polarization_wordMap, polarization_wordMap, wordDual_wordMap_comm]

/-- Vectors of different weights are orthogonal for the polarization. -/
theorem polarization_eq_zero_of_mem_weightSpace {ν ν' : I →₀ ℕ} {x y : IntegrableModule.RootForm C n}
    (hx : x ∈ weightSpace C n ν) (hy : y ∈ weightSpace C n ν') (h : ν ≠ ν') :
    polarization C n x y = 0 := by
  have hspan := weightSpace_le_span_wordVector C n ν hx
  clear hx
  induction hspan using Submodule.span_induction with
  | mem x hw =>
    obtain ⟨w, hw, rfl⟩ := hw
    rw [polarization_wordVector]
    exact counit_raiseWord_eq_zero C n w hy fun h' => h (by rw [h', hw])
  | zero => rw [map_zero, LinearMap.zero_apply]
  | add x x' _ _ h₁ h₂ => rw [map_add, LinearMap.add_apply, h₁, h₂, add_zero]
  | smul a x _ h₁ => rw [map_smul, LinearMap.smul_apply, h₁, smul_zero]

/-- `K_i` is self-adjoint for the polarization. -/
theorem polarization_opK (i : I) (x y : IntegrableModule.RootForm C n) :
    polarization C n (opK C n i x) y = polarization C n x (opK C n i y) := by
  have h : polarization C n ∘ₗ opK C n i = (polarization C n).compl₂ (opK C n i) := by
    refine ext_weightSpace C n fun ν x hx => ?_
    refine ext_weightSpace C n fun ν' y hy => ?_
    rw [LinearMap.comp_apply, LinearMap.compl₂_apply]
    by_cases hν : ν = ν'
    · subst hν
      rw [opK_of_mem_weightSpace C n i hx, opK_of_mem_weightSpace C n i hy, map_smul, map_smul,
        LinearMap.smul_apply]
    · rw [polarization_eq_zero_of_mem_weightSpace C n (opK_mem_weightSpace C n i hx) hy hν,
        polarization_eq_zero_of_mem_weightSpace C n hx (opK_mem_weightSpace C n i hy) hν]
  exact LinearMap.congr_fun (LinearMap.congr_fun h x) y

/-- `K_i K_i⁻¹ = 1` on `V(λ)`. -/
theorem opK_opKInv (i : I) (x : IntegrableModule.RootForm C n) : opK C n i (opKInv C n i x) = x := by
  have h : opK C n i ∘ₗ opKInv C n i = LinearMap.id := by
    refine ext_weightSpace C n fun ν y hy => ?_
    rw [LinearMap.comp_apply, LinearMap.id_apply, opKInv_of_mem_weightSpace C n i hy, map_smul,
      opK_of_mem_weightSpace C n i hy, smul_smul,
      inv_mul_cancel₀ (zpow_ne_zero _ RatFunc.X_ne_zero), one_smul]
  exact LinearMap.congr_fun h x

/-- `K_i⁻¹` is self-adjoint for the polarization. -/
theorem polarization_opKInv (i : I) (x y : IntegrableModule.RootForm C n) :
    polarization C n (opKInv C n i x) y = polarization C n x (opKInv C n i y) := by
  have h := polarization_opK C n i (opKInv C n i x) (opKInv C n i y)
  rwa [opK_opKInv, opK_opKInv, eq_comm] at h

/-- `F_i` is the adjoint of `q_i⁻¹ K_i E_i`: `(q_i⁻¹ K_i E_i x, y) = (x, F_i y)`. -/
theorem polarization_opG (i : I) (x y : IntegrableModule.RootForm C n) :
    polarization C n (opG C n i x) y = polarization C n x (opF C n i y) := by
  rw [polarization_symm, ← polarization_opF, polarization_symm]

/-- The adjunction of `F_i` for the polarization, with `q_i` written as the unit of
`QuantumGroup.IntegrableModule.RootForm.isSl2`: `(F_i x, y) = (x, q_i⁻¹ K_i E_i y)`. -/
theorem polarization_opF_units (i : I) (x y : IntegrableModule.RootForm C n) :
    polarization C n (opF C n i x) y =
      polarization C n x
        (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i : (RatFunc ℚ)ˣ) :
          RatFunc ℚ)⁻¹ • opK C n i (opE C n i y)) := by
  rw [polarization_opF, opG_apply, Units.val_pow_eq_pow_val, Units.val_mk0]

/-- `q_i⁻¹ K_i⁻¹ F_i` is the adjoint of `E_i`: `(E_i x, y) = (x, q_i⁻¹ K_i⁻¹ F_i y)`. -/
theorem polarization_opE (i : I) (x y : IntegrableModule.RootForm C n) :
    polarization C n (opE C n i x) y =
      polarization C n x
        (((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ • opKInv C n i (opF C n i y)) := by
  have h : opG C n i (opKInv C n i x) = ((RatFunc.X : RatFunc ℚ) ^ C.d i) • opE C n i x := by
    rw [opG_apply, opK_opE, opK_opKInv, smul_smul, pow_mul', pow_two,
      inv_mul_cancel_left₀ (pow_ne_zero _ RatFunc.X_ne_zero)]
  rw [map_smul, ← polarization_opKInv, polarization_symm C n _ (opF C n i y), polarization_opF,
    h, map_smul, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ RatFunc.X_ne_zero), one_smul,
    polarization_symm]

/-- The polarization is the only bilinear form on `V(λ)` whose pairing with `v_λ` is the
coefficient of `v_λ` and for which `q_i⁻¹ K_i E_i` is the adjoint of `F_i`. -/
theorem eq_polarization_of_counit (B : LinearMap.BilinForm (RatFunc ℚ) (IntegrableModule.RootForm C n))
    (hv : ∀ y, B (vector C n) y = counit C n y)
    (hF : ∀ i x y, B (opF C n i x) y = B x (opG C n i y)) : B = polarization C n := by
  ext x y
  induction x using induction_word_smul_vector C n with
  | hw w =>
    change B (wordVector C n w) y = polarization C n (wordVector C n w) y
    rw [polarization_wordVector]
    induction w generalizing y with
    | nil => rw [wordVector_nil, hv, raiseWord_nil]
    | cons i w ih => rw [wordVector_cons, hF, ih, raiseWord_cons]
  | hadd x x' hx hx' => rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hx, hx']
  | hsmul a x hx => rw [map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, hx]

/-- The polarization is the only symmetric bilinear form on `V(λ)` with `(v_λ, v_λ) = 1` for
which `q_i⁻¹ K_i E_i` is the adjoint of `F_i`. -/
theorem eq_polarization (B : LinearMap.BilinForm (RatFunc ℚ) (IntegrableModule.RootForm C n))
    (hsymm : ∀ x y, B x y = B y x) (hv : B (vector C n) (vector C n) = 1)
    (hF : ∀ i x y, B (opF C n i x) y = B x (opG C n i y)) : B = polarization C n := by
  refine eq_polarization_of_counit C n B (fun y => ?_) hF
  induction y using induction_word_smul_vector C n with
  | hw w =>
    change B (vector C n) (wordVector C n w) = counit C n (wordVector C n w)
    cases w with
    | nil => rw [wordVector_nil, hv, counit_vector]
    | cons i w =>
      rw [wordVector_cons, hsymm, hF, opG_vector, map_zero, opF_apply, counit_theta_smul]
  | hadd y y' hy hy' => rw [map_add, map_add, hy, hy']
  | hsmul a y hy => rw [map_smul, map_smul, hy]

end IntegrableModule.RootForm

end QuantumGroup

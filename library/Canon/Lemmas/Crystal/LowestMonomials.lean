/-
Monomials of an integrable highest weight module below its lowest weight.
-/
import Canon.Lemmas.Crystal.ExtremalWord
import Canon.Lemmas.Crystal.KashiwaraModule

/-!
# Monomials below the lowest weight

Let `C` be a Cartan datum of finite type and `x` the vector `extremalVector C n l` of a longest
word `l`, of weight `λ - ν₀`. The vectors `E_(l') x` span `V(λ)`: their span is stable under the
`F_j`, and it contains `v_λ` because each divided power `F_i^(N)` along `l` is undone by `E_i`.
Hence a monomial `F_u v_λ` is zero unless the content of `u` is at most `ν₀`, and a multiple of
`x` when it is equal to `ν₀`.

## Main results

* `QuantumGroup.IntegrableModule.RootForm.vector_mem_of_extremalVector_mem`.
* `QuantumGroup.IntegrableModule.RootForm.prod_map_opF_vector_eq_zero`,
  `prod_map_opF_vector_mem_span`: monomials below and at the lowest weight.
* `QuantumGroup.IntegrableModule.RootForm.exists_smul_extremalVector_eq_prod_map_opF`: a monomial
  that is a nonzero multiple of an extremal vector.
-/

namespace QuantumGroup

namespace IntegrableModule.RootForm

variable {I : Type*} (C : CartanDatum I) (n : I → ℕ)

/-- The monomial `F_u v_λ` has the weight of the word `u`. -/
theorem prod_map_opF_vector_mem_weightSpace (u : List I) :
    (u.map (opF C n)).prod (vector C n) ∈ weightSpace C n (LusztigFree.weight u) := by
  induction u with
  | nil =>
    rw [List.map_nil, List.prod_nil, LusztigFree.weight_nil]
    exact IntegrableModule.vector_mem_weightSpace C n
  | cons i u ih =>
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, LusztigFree.weight_cons, add_comm]
    exact opF_mem_weightSpace C n i ih

/-- A word in the `E_i` takes a vector of weight `λ - ν` to zero or to a vector whose weight is
higher by the content of the word. -/
theorem prod_map_opE_mem_weightSpace {ν : I →₀ ℕ} {x : IntegrableModule.RootForm C n}
    (hx : x ∈ weightSpace C n ν) (l : List I) :
    (l.map (opE C n)).prod x = 0 ∨ ∃ μ, μ + LusztigFree.weight l = ν ∧
      (l.map (opE C n)).prod x ∈ weightSpace C n μ := by
  induction l with
  | nil =>
    rw [List.map_nil, List.prod_nil]
    exact Or.inr ⟨ν, by rw [LusztigFree.weight_nil, add_zero], hx⟩
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply]
    rcases ih with h | ⟨μ, hμ, h⟩
    · exact Or.inl (by rw [h, map_zero])
    · by_cases hi : μ i = 0
      · exact Or.inl (opE_eq_zero_of_mem_weightSpace C n i h hi)
      · obtain ⟨μ', rfl⟩ : ∃ μ', μ = μ' + Finsupp.single i 1 :=
          ⟨_, LusztigAlgebraB.eq_tsub_add_single hi⟩
        exact Or.inr ⟨μ', by rw [LusztigFree.weight_cons, ← add_assoc, hμ],
          opE_mem_weightSpace C n i h⟩

/-- If every `F_j` kills a weight vector `x`, then the span of the vectors `E_l x` is stable
under the `F_j`. -/
theorem opF_mem_span_prod_map_opE {ν : I →₀ ℕ} {x : IntegrableModule.RootForm C n}
    (hx : x ∈ weightSpace C n ν) (hF : ∀ j, opF C n j x = 0) (j : I)
    {y : IntegrableModule.RootForm C n}
    (hy : y ∈ Submodule.span (RatFunc ℚ) (Set.range fun l : List I => (l.map (opE C n)).prod x)) :
    opF C n j y ∈
      Submodule.span (RatFunc ℚ) (Set.range fun l : List I => (l.map (opE C n)).prod x) := by
  set S := Submodule.span (RatFunc ℚ) (Set.range fun l : List I => (l.map (opE C n)).prod x)
  have hE : ∀ i, S ≤ S.comap (opE C n i) := fun i => Submodule.span_le.2 (by
    rintro _ ⟨l, rfl⟩
    exact Submodule.subset_span ⟨i :: l, by simp [Module.End.mul_apply]⟩)
  have key : ∀ (l : List I) (j : I), opF C n j ((l.map (opE C n)).prod x) ∈ S := by
    intro l
    induction l with
    | nil => intro j; simp [hF j]
    | cons i l ih =>
      intro j
      rw [List.map_cons, List.prod_cons, Module.End.mul_apply]
      rcases eq_or_ne j i with rfl | h
      · rcases prod_map_opE_mem_weightSpace C n hx l with h0 | ⟨μ, -, hmem⟩
        · rw [h0, map_zero, map_zero]
          exact zero_mem _
        · have h2 := opE_opF_sub C n j (opK_eq_val_zpow_of_mem_weightSpace C n j hmem)
          rw [sub_eq_iff_eq_add] at h2
          rw [eq_sub_of_add_eq (add_comm _ _ |>.trans h2.symm)]
          exact sub_mem (hE j (ih j)) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩))
      · rw [← opE_opF_of_ne C n h]
        exact hE i (ih j)
  refine (Submodule.span_le.2 ?_ : S ≤ S.comap (opF C n j)) hy
  rintro _ ⟨l, rfl⟩
  exact key l j

variable [Fintype I] [DecidableEq I]

/-- The step of the recursion of `extremalVector` along a reduced word `i :: l`: the vector of
`l` is killed by `E_i` and has a weight `N` at `i`, and that of `i :: l` is the bottom of its
string. -/
theorem exists_extremalVector_cons (hC : C.IsFiniteType) {i : I} {l : List I}
    (hl : C.IsReducedWord (i :: l)) :
    ∃ N : ℕ, opE C n i (extremalVector C n l) = 0 ∧
      opK C n i (extremalVector C n l) =
        (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) ^ (N : ℤ) :
          (RatFunc ℚ)ˣ) : RatFunc ℚ) • extremalVector C n l ∧
      extremalVector C n (i :: l) =
        dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (opF C n i) N (extremalVector C n l) := by
  obtain ⟨ν, hν, hwt, -⟩ := prod_braidOp_extremalVector C n hC
    (CartanDatum.IsReducedWord.of_append_right (u := [i]) C hl)
  obtain ⟨hE, hN, -⟩ := extremalVector_cons C n hC hl
  obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le hN
  refine ⟨N, ?_, ?_, ?_⟩
  · rw [← hE]
    change _ = rep C n (RootDatum.rootLattice C) (rootWeight_root C n) _ _
    rw [rep_E]
  · rw [opK_eq_val_zpow_of_mem_weightSpace C n i hν, ← hwt i, hN]
  · rw [← dividedPower_F_smul]
    change dividedPowerB _ _ (extremalWeight C n l i).toNat • _ = _
    rw [hN]
    rfl

/-- A subspace stable under the `E_i` that contains the vector of a reduced word contains the
highest weight vector. -/
theorem vector_mem_of_extremalVector_mem (hC : C.IsFiniteType) {l : List I}
    (hl : C.IsReducedWord l) (W : Submodule (RatFunc ℚ) (IntegrableModule.RootForm C n))
    (hW : ∀ i, W ≤ W.comap (opE C n i)) (hmem : extremalVector C n l ∈ W) :
    vector C n ∈ W := by
  induction l with
  | nil => exact hmem
  | cons i l ih =>
    have hl' := CartanDatum.IsReducedWord.of_append_right (u := [i]) C hl
    obtain ⟨N, hEu, hK, hx⟩ := exists_extremalVector_cons C n hC hl
    rw [dividedPower_opF_apply] at hx
    set u := extremalVector C n l with hu
    suffices h : ∀ a b : ℕ, a + b = N →
        dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (LusztigAlgebraB.theta C i) b • u ∈ W from
      ih hl' (by simpa [dividedPower_eq_inv_smul] using h N 0 (add_zero N))
    intro a
    induction a with
    | zero =>
      intro b hb
      rw [zero_add] at hb
      rw [hb, ← hx]
      exact hmem
    | succ a iha =>
      intro b hb
      have h1 := hW i (iha (b + 1) (by omega))
      rw [Submodule.mem_comap, opE_dividedPower_succ_smul C n i hK hEu b] at h1
      exact (Submodule.smul_mem_iff W (Crystal.qInt_ne_zero_of_not_root
        (LusztigAlgebraB.mk0_X_pow_zpow_ne_one C i) (by omega))).1 h1

/-- In finite type the vectors `E_l' x` of the lowest weight vector `x` span every monomial. -/
theorem prod_map_opF_vector_mem_span_prod_map_opE (hC : C.IsFiniteType) {l : List I}
    (hl : C.IsLongestWord l) (u : List I) :
    (u.map (opF C n)).prod (vector C n) ∈ Submodule.span (RatFunc ℚ)
      (Set.range fun l' : List I => (l'.map (opE C n)).prod (extremalVector C n l)) := by
  induction u with
  | nil =>
    rw [List.map_nil, List.prod_nil, Module.End.one_apply]
    refine vector_mem_of_extremalVector_mem C n hC hl.1 _ (fun i => Submodule.span_le.2 ?_)
      (Submodule.subset_span ⟨[], rfl⟩)
    rintro _ ⟨l', rfl⟩
    exact Submodule.subset_span ⟨i :: l', by simp [Module.End.mul_apply]⟩
  | cons j u ih =>
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply]
    obtain ⟨ν, hν, -, hS⟩ := prod_braidOp_extremalVector C n hC hl.1
    exact opF_mem_span_prod_map_opE C n hν
      (opF_eq_zero_of_prod_map_braidOp_eq_vector C n hC (CartanDatum.IsLongestWord.reverse C hl) hS)
      j ih

/-- In finite type a monomial `F_u v_λ` whose content is not at most that of the lowest weight
vector is zero. -/
theorem prod_map_opF_vector_eq_zero (hC : C.IsFiniteType) {l : List I}
    (hl : C.IsLongestWord l) {ν : I →₀ ℕ} (hν : extremalVector C n l ∈ weightSpace C n ν)
    {u : List I} (hu : ¬LusztigFree.weight u ≤ ν) :
    (u.map (opF C n)).prod (vector C n) = 0 := by
  classical
  let c : (I →₀ ℕ) → RatFunc ℚ := fun μ => if μ = LusztigFree.weight u then 1 else 0
  have h0 : diag C n c ((u.map (opF C n)).prod (vector C n)) =
      (u.map (opF C n)).prod (vector C n) := by
    rw [diag_of_mem C n c (prod_map_opF_vector_mem_weightSpace C n u)]
    simp [c]
  rw [← h0]
  refine (Submodule.span_le.2 ?_ : _ ≤ LinearMap.ker (diag C n c))
    (prod_map_opF_vector_mem_span_prod_map_opE C n hC hl u)
  rintro _ ⟨l', rfl⟩
  simp only [SetLike.mem_coe, LinearMap.mem_ker]
  rcases prod_map_opE_mem_weightSpace C n hν l' with h | ⟨μ, hμ, h⟩
  · rw [h, map_zero]
  · rw [diag_of_mem C n c h]
    have hc : μ ≠ LusztigFree.weight u := fun hc => hu (hc ▸ hμ ▸ le_self_add)
    simp [c, hc]

/-- In finite type a monomial `F_u v_λ` of the lowest weight is a multiple of the lowest weight
vector. -/
theorem prod_map_opF_vector_mem_span (hC : C.IsFiniteType) {l : List I}
    (hl : C.IsLongestWord l) {ν : I →₀ ℕ} (hν : extremalVector C n l ∈ weightSpace C n ν)
    {u : List I} (hu : LusztigFree.weight u = ν) :
    (u.map (opF C n)).prod (vector C n) ∈
      Submodule.span (RatFunc ℚ) {extremalVector C n l} := by
  classical
  let c : (I →₀ ℕ) → RatFunc ℚ := fun μ => if μ = ν then 1 else 0
  have h0 : diag C n c ((u.map (opF C n)).prod (vector C n)) =
      (u.map (opF C n)).prod (vector C n) := by
    rw [diag_of_mem C n c (prod_map_opF_vector_mem_weightSpace C n u)]
    simp [c, hu]
  rw [← h0]
  refine (Submodule.span_le.2 ?_ : _ ≤
      (Submodule.span (RatFunc ℚ) {extremalVector C n l}).comap (diag C n c))
    (prod_map_opF_vector_mem_span_prod_map_opE C n hC hl u)
  rintro _ ⟨l', rfl⟩
  simp only [SetLike.mem_coe, Submodule.mem_comap]
  rcases prod_map_opE_mem_weightSpace C n hν l' with h | ⟨μ, hμ, h⟩
  · rw [h, map_zero]
    exact zero_mem _
  · rw [diag_of_mem C n c h]
    by_cases hc : μ = ν
    · obtain rfl : l' = [] := by
        rcases l' with _ | ⟨i, l'⟩
        · rfl
        · subst hc
          have h2 := add_eq_left.1 hμ
          simp [LusztigFree.weight_cons] at h2
      simp [c, hc]
    · simp [c, hc]

/-- The vector of a reduced word is, up to a nonzero scalar, a monomial of its weight. -/
theorem exists_smul_extremalVector_eq_prod_map_opF (hC : C.IsFiniteType) {l : List I}
    (hl : C.IsReducedWord l) {ν : I →₀ ℕ} (hν : extremalVector C n l ∈ weightSpace C n ν) :
    ∃ u : List I, LusztigFree.weight u = ν ∧ ∃ c : RatFunc ℚ, c ≠ 0 ∧
      c • extremalVector C n l = (u.map (opF C n)).prod (vector C n) := by
  have key : ∀ l : List I, C.IsReducedWord l → ∃ u : List I, ∃ c : RatFunc ℚ, c ≠ 0 ∧
      c • extremalVector C n l = (u.map (opF C n)).prod (vector C n) := by
    intro l
    induction l with
    | nil => exact fun _ => ⟨[], 1, one_ne_zero, by rw [one_smul]; rfl⟩
    | cons i l ih =>
      intro hl
      obtain ⟨u, c, hc, hu⟩ := ih (CartanDatum.IsReducedWord.of_append_right (u := [i]) C hl)
      refine ⟨List.replicate (extremalWeight C n l i).toNat i ++ u,
        c * qFactorial (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (extremalWeight C n l i).toNat,
        mul_ne_zero hc (qFactorial_X_pow_ne_zero (C.d_pos i) _), ?_⟩
      rw [List.map_append, List.map_replicate, List.prod_append, List.prod_replicate,
        Module.End.mul_apply, ← hu, map_smul, mul_smul]
      congr 1
      change _ • (dividedPowerB _ _ _ • extremalVector C n l) = _
      rw [dividedPower_F_smul, dividedPower_eq_inv_smul, LinearMap.smul_apply,
        smul_inv_smul₀ (qFactorial_X_pow_ne_zero (C.d_pos i) _)]
  obtain ⟨u, c, hc, hu⟩ := key l hl
  refine ⟨u, ?_, c, hc, hu⟩
  classical
  by_contra hne
  have h1 := diag_of_mem C n (fun μ => if μ = ν then 1 else 0)
    (prod_map_opF_vector_mem_weightSpace C n u)
  rw [if_neg hne, zero_smul, ← hu, map_smul, diag_of_mem C n _ hν, if_pos rfl, one_smul] at h1
  exact smul_ne_zero hc (extremalVector_ne_zero C n hC hl) h1

end IntegrableModule.RootForm

end QuantumGroup

import Canon.Lemmas.ComplementaryLemmas.KacMoody.PolynomialSL2
import Canon.Lemmas.ComplementaryLemmas.KacMoody.TypeA1

/-!
# Regular functions in type `A₁`

The regular functions on the minimal Kac–Moody group of type `A₁`, which is `SL₂(ℚ)`, are the
integral polynomials in the entries of a matrix.
-/

open ComplementaryLemmas.MinimalKacMoody ComplementaryLemmas.PolynomialSL2 Finsupp MvPolynomial

noncomputable section

namespace ComplementaryLemmas.TypeA1

/-- An integral polynomial as a function on the minimal group of type `A₁`. -/
def polynomialFunction : MvPolynomial (Fin 4) ℤ →+* datum.MinimalKacMoodyGroup ℚ → ℚ :=
  RingHom.pi fun g ↦ evalAt (matrixRep ℚ g 0 0) (matrixRep ℚ g 0 1) (matrixRep ℚ g 1 0)
    (matrixRep ℚ g 1 1)

theorem polynomialFunction_apply (P : MvPolynomial (Fin 4) ℤ) (g : datum.MinimalKacMoodyGroup ℚ) :
    polynomialFunction P g = evalAt (matrixRep ℚ g 0 0) (matrixRep ℚ g 0 1) (matrixRep ℚ g 1 0)
      (matrixRep ℚ g 1 1) P :=
  rfl

/-- An element whose upper left entry is not zero lies in the big cell. -/
theorem eq_mul_of_ne_zero {g : datum.MinimalKacMoodyGroup ℚ} (h : matrixRep ℚ g 0 0 ≠ 0) :
    g = rootHom datum ℚ (-1) () (.ofAdd (matrixRep ℚ g 1 0 / matrixRep ℚ g 0 0)) *
      torus datum ℚ (zpowersHom _ (Units.mk0 _ h)) *
      rootHom datum ℚ 1 () (.ofAdd (matrixRep ℚ g 0 1 / matrixRep ℚ g 0 0)) := by
  refine (equivSL ℚ).injective (Subtype.ext ?_)
  change matrixRep ℚ g = matrixRep ℚ _
  have hd := det_matrixRep ℚ g
  rw [Matrix.det_fin_two] at hd
  rw [map_mul, map_mul, matrixRep_rootHom_one, matrixRep_rootHom_neg_one, matrixRep_torus]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · field_simp
  · field_simp
  · field_simp
    linear_combination hd

/-- The torus acts on a vector of weight `μ` through `μ`. -/
theorem torusEnd_ofInt (M : IntegrableLattice datum) (t : Multiplicative ℤ →* ℚˣ) (μ : ℤ)
    {v : M.basis →₀ ℤ} (hv : ∀ b, v b ≠ 0 → M.weight b = μ) :
    M.torusEnd ℚ t (IntegrableLattice.ofInt ℚ v) =
      (t (.ofAdd μ) : ℚ) • IntegrableLattice.ofInt ℚ v := by
  ext b
  rw [M.torusEnd_apply, Finsupp.smul_apply, smul_eq_mul]
  by_cases h : v b = 0
  · have : IntegrableLattice.ofInt ℚ v b = 0 := by simp [IntegrableLattice.ofInt, h]
    rw [this, mul_zero, mul_zero]
  · rw [hv b h]

/-- An element of the big cell acts through finitely many divided powers. -/
theorem rep_cell_single (M : IntegrableLattice datum) {b : M.basis} {N L : ℕ}
    (hN : ∀ n ≥ N, IntegrableLattice.baseChange ℚ (M.divPow 1 () n) (single b 1) = 0)
    (hL : ∀ n < N, ∀ m ≥ L, IntegrableLattice.baseChange ℚ (M.divPow (-1) () m)
      (IntegrableLattice.ofInt ℚ (M.divPow 1 () n (single b 1))) = 0)
    (a c : ℚ) (t : Multiplicative ℤ →* ℚˣ) :
    rep ℚ M (rootHom datum ℚ (-1) () (.ofAdd c) * torus datum ℚ t *
      rootHom datum ℚ 1 () (.ofAdd a)) (single b 1) =
      ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range L,
        (a ^ n * t (.ofAdd (M.weight b + 2 * n)) * c ^ m) •
          IntegrableLattice.ofInt ℚ (M.divPow (-1) () m (M.divPow 1 () n (single b 1))) := by
  rw [map_mul, map_mul, MinimalKacMoody.rep_rootHom, MinimalKacMoody.rep_rootHom,
    MinimalKacMoody.rep_torus]
  change M.rootAction ℚ (-1) () c (M.torusEnd ℚ t (M.rootAction ℚ 1 () a (single b 1))) = _
  rw [M.rootAction_apply 1 () a hN, map_sum, map_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [map_smul, map_smul, IntegrableLattice.baseChange_single, torusEnd_ofInt M t
    (M.weight b + 2 * n) fun b' hb' ↦ ?_, map_smul,
    M.rootAction_apply (-1) () c (hL n (Finset.mem_range.1 hn)), Finset.smul_sum, Finset.smul_sum]
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [IntegrableLattice.baseChange_ofInt, smul_smul, smul_smul]
  · rw [M.weight_of_ne_zero 1 () n b b' hb']
    simp [datum, mul_comm]

/-- The functional `ψ` is integral on the lattice. -/
def IsIntegral (M : IntegrableLattice datum) (ψ : (M.basis →₀ ℚ) →ₗ[ℚ] ℚ) : Prop :=
  ∀ v, ∃ n : ℤ, ψ (IntegrableLattice.ofInt ℚ v) = n

theorem exists_pow_mul_mem (M : IntegrableLattice datum) {ψ : (M.basis →₀ ℚ) →ₗ[ℚ] ℚ}
    (hψ : IsIntegral M ψ) (b : M.basis) : ∃ N : ℕ,
      (fun g ↦ matrixRep ℚ g 0 0 ^ N * ψ (rep ℚ M g (single b 1))) ∈ polynomialFunction.range := by
  obtain ⟨N, hN⟩ := M.exists_forall_divPow_eq_zero 1 () (single b (1 : ℚ))
  have h2 (n : ℕ) := M.exists_forall_divPow_eq_zero (-1) ()
    (IntegrableLattice.ofInt ℚ (M.divPow 1 () n (single b 1)))
  choose L' hL' using h2
  choose c hc using hψ
  let L := (Finset.range N).sup L'
  have hL : ∀ n < N, ∀ m ≥ L, IntegrableLattice.baseChange ℚ (M.divPow (-1) () m)
      (IntegrableLattice.ofInt ℚ (M.divPow 1 () n (single b 1))) = 0 := fun n hn m hm ↦
    hL' n m ((Finset.le_sup (Finset.mem_range.2 hn)).trans hm)
  let K := L + (M.weight b).natAbs + 1
  let e (n m : ℕ) : ℕ := (K + M.weight b + n - m).toNat
  refine ⟨K, ?_⟩
  have key : (fun g ↦ matrixRep ℚ g 0 0 ^ K * ψ (rep ℚ M g (single b 1))) =
      polynomialFunction (∑ n ∈ Finset.range N, ∑ m ∈ Finset.range L,
        C (c (M.divPow (-1) () m (M.divPow 1 () n (single b 1)))) * X 1 ^ n * X 2 ^ m *
          X 0 ^ e n m) := by
    funext g
    rw [polynomialFunction_apply, map_sum]
    simp only [map_sum, map_mul, map_pow]
    have hX (i : Fin 4) : evalAt (matrixRep ℚ g 0 0) (matrixRep ℚ g 0 1) (matrixRep ℚ g 1 0)
      (matrixRep ℚ g 1 1) (X i) = ![matrixRep ℚ g 0 0, matrixRep ℚ g 0 1, matrixRep ℚ g 1 0,
        matrixRep ℚ g 1 1] i := by simp [evalAt]
    have hC (z : ℤ) : evalAt (matrixRep ℚ g 0 0) (matrixRep ℚ g 0 1) (matrixRep ℚ g 1 0)
      (matrixRep ℚ g 1 1) (C z) = z := by simp [evalAt]
    simp only [hX, hC, Matrix.cons_val]
    have he (n m : ℕ) (hm : m ∈ Finset.range L) : (e n m : ℤ) = K + M.weight b + n - m ∧
        e n m ≠ 0 := by
      rw [Finset.mem_range] at hm
      simp only [e, K]
      omega
    by_cases h : matrixRep ℚ g 0 0 = 0
    · rw [h, zero_pow (Nat.succ_ne_zero _), zero_mul]
      exact (Finset.sum_eq_zero fun n _ ↦ Finset.sum_eq_zero fun m hm ↦ by
        rw [zero_pow (he n m hm).2, mul_zero]).symm
    · have h1 := congrArg (fun x ↦ ψ (rep ℚ M x (single b 1))) (eq_mul_of_ne_zero h)
      beta_reduce at h1
      rw [h1, rep_cell_single M hN hL, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [map_smul, hc, smul_eq_mul]
      have h2 : ((zpowersHom _ (Units.mk0 _ h) (.ofAdd (M.weight b + 2 * n)) : ℚˣ) : ℚ) =
          matrixRep ℚ g 0 0 ^ (M.weight b + 2 * n) := by simp [zpowersHom_apply]
      have h3 : matrixRep ℚ g 0 0 ^ e n m * matrixRep ℚ g 0 0 ^ m * matrixRep ℚ g 0 0 ^ n =
          matrixRep ℚ g 0 0 ^ K * matrixRep ℚ g 0 0 ^ (M.weight b + 2 * n) := by
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ h,
          ← zpow_add₀ h, ← zpow_add₀ h, (he n m hm).1]
        congr 1
        ring
      rw [h2, div_pow, div_pow]
      field_simp
      linear_combination (-(c (M.divPow (-1) () m (M.divPow 1 () n (single b 1))) : ℚ) *
        matrixRep ℚ g 0 1 ^ n * matrixRep ℚ g 1 0 ^ m) * h3
  exact key ▸ ⟨_, rfl⟩

/-- Translation by an integral unipotent matrix carries polynomial functions to such functions. -/
theorem translate_mem {f : datum.MinimalKacMoodyGroup ℚ → ℚ} (hf : f ∈ polynomialFunction.range) :
    (fun g ↦ f (rootHom datum ℚ 1 () (.ofAdd 1) * g)) ∈ polynomialFunction.range := by
  obtain ⟨P, rfl⟩ := hf
  refine ⟨eval₂Hom (Int.castRingHom _) ![X 0 + X 2, X 1 + X 3, X 2, X 3] P, funext fun g ↦ ?_⟩
  rw [polynomialFunction_apply, polynomialFunction_apply, evalAt, eval_substitute, evalAt, map_mul,
    matrixRep_rootHom_one]
  congr 2
  ext i
  fin_cases i <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem polynomialFunction_X (i : Fin 4) : polynomialFunction (X i) = fun g ↦
    ![matrixRep ℚ g 0 0, matrixRep ℚ g 0 1, matrixRep ℚ g 1 0, matrixRep ℚ g 1 1] i := by
  funext g
  simp [polynomialFunction_apply, evalAt]

/-- The matrix entries of integrable lattices are integral polynomials. -/
theorem entry_mem (M : IntegrableLattice datum) (b b' : M.basis) :
    (fun g ↦ rep ℚ M g (single b 1) b') ∈ polynomialFunction.range := by
  have hint (v : M.basis →₀ ℤ) : IntegrableLattice.ofInt ℚ v b' = v b' := by
    simp [IntegrableLattice.ofInt]
  obtain ⟨N, hN⟩ := exists_pow_mul_mem M (ψ := lapply b') (fun v ↦ ⟨v b', hint v⟩) b
  obtain ⟨N', hN'⟩ := exists_pow_mul_mem M
    (ψ := lapply b' ∘ₗ rep ℚ M (rootHom datum ℚ 1 () (.ofAdd (-1)))) (fun v ↦ by
      obtain ⟨L, hL⟩ := M.exists_forall_divPow_eq_zero 1 () (IntegrableLattice.ofInt ℚ v)
      refine ⟨∑ n ∈ Finset.range L, (-1) ^ n * M.divPow 1 () n v b', ?_⟩
      rw [LinearMap.comp_apply, MinimalKacMoody.rep_rootHom]
      refine (congrArg (lapply b') (M.rootAction_apply 1 () (-1) hL)).trans ?_
      rw [map_sum]
      push_cast
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [map_smul, IntegrableLattice.baseChange_ofInt, lapply_apply, hint, smul_eq_mul]) b
  let p : polynomialFunction.range := ⟨_, X 0, rfl⟩
  let q : polynomialFunction.range := ⟨_, X 1, rfl⟩
  let r : polynomialFunction.range := ⟨_, X 2, rfl⟩
  let s : polynomialFunction.range := ⟨_, X 3, rfl⟩
  have hp : IsCoprime p (p + r) := ⟨s + q, -q, by
    refine Subtype.ext (funext fun g ↦ ?_)
    have hd := det_matrixRep ℚ g
    rw [Matrix.det_fin_two] at hd
    change (polynomialFunction (X 3) g + polynomialFunction (X 1) g) * polynomialFunction (X 0) g +
      -polynomialFunction (X 1) g * (polynomialFunction (X 0) g + polynomialFunction (X 2) g) = 1
    simp only [polynomialFunction_X, Matrix.cons_val]
    linear_combination hd⟩
  obtain ⟨u, v, huv⟩ := hp.pow (m := N) (n := N')
  have h1 : (fun g ↦ rep ℚ M g (single b 1) b') =
      u.1 * (fun g ↦ matrixRep ℚ g 0 0 ^ N * rep ℚ M g (single b 1) b') +
      v.1 * (fun g ↦ (matrixRep ℚ (rootHom datum ℚ 1 () (.ofAdd 1) * g) 0 0) ^ N' *
        rep ℚ M (rootHom datum ℚ 1 () (.ofAdd (-1)))
          (rep ℚ M (rootHom datum ℚ 1 () (.ofAdd 1) * g) (single b 1)) b') := by
    funext g
    have h2 := congrFun (congrArg Subtype.val huv) g
    change u.1 g * polynomialFunction (X 0) g ^ N + v.1 g *
      (polynomialFunction (X 0) g + polynomialFunction (X 2) g) ^ N' = 1 at h2
    simp only [polynomialFunction_X, Matrix.cons_val] at h2
    have h3 : matrixRep ℚ (rootHom datum ℚ 1 () (.ofAdd 1) * g) 0 0 =
        matrixRep ℚ g 0 0 + matrixRep ℚ g 1 0 := by
      rw [map_mul, matrixRep_rootHom_one]
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    have h4 : rep ℚ M (rootHom datum ℚ 1 () (.ofAdd (-1)))
        (rep ℚ M (rootHom datum ℚ 1 () (.ofAdd 1) * g) (single b 1)) = rep ℚ M g (single b 1) := by
      rw [← Module.End.mul_apply, ← map_mul, ofAdd_neg, map_inv, inv_mul_cancel_left]
    simp only [Pi.add_apply, Pi.mul_apply, h3, h4]
    linear_combination (-(rep ℚ M g (single b 1) b')) * h2
  rw [h1]
  exact add_mem (mul_mem u.2 hN) (mul_mem v.2 (translate_mem hN'))

end ComplementaryLemmas.TypeA1

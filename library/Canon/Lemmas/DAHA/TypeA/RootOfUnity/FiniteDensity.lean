/-
The density of the Macdonald polynomials for `t = q^β` and its constant term.
-/
import Canon.Lemmas.DAHA.TypeA.RootOfUnity.Norm

/-!
# The density for `t = q^β`

For `t = q^β` with a natural number `β` the density of the Macdonald polynomials is the Laurent
polynomial `∏ (1 - q^m X_i / X_j)` over `i ≠ j` and `0 ≤ m < β`.  Its constant term is
`N! ∏ (1 - q^(β(j-i)+m)) / (1 - q^(β(j-i)-m))` over `i < j` and `0 ≤ m < β`, the constant term
identity of Macdonald for the root system of type `A`.

The proof is that of Károlyi and Nagy.  Lagrange interpolation gives the constant term as a sum of
values of the density at the points with coordinates in `{1, q, …, q^(β(N-1))}`, and only the `N!`
orders of `(1, q^β, …, q^(β(N-1)))` contribute.

## Main definitions

* `DAHA.TypeA.finiteDensity n β q`: the density.

## Main results

* `DAHA.TypeA.coeff_zero_eq_sum`: constant terms by interpolation.
* `DAHA.TypeA.coeff_zero_finiteDensity`: the constant term of the density.
-/

noncomputable section

open Finset

namespace DAHA.TypeA

variable {K : Type*} [Field K] {n β : ℕ} {q : Kˣ}

/-! ### Interpolation -/

/-- A product over the blocks of a range. -/
theorem prod_range_mul_eq (f : ℕ → K) (β j : ℕ) :
    ∏ a ∈ range (β * j), f a = ∏ i ∈ range j, ∏ t ∈ range β, f (β * i + t) := by
  induction j with
  | zero => simp
  | succ j ih => rw [mul_add, mul_one, prod_range_add, ih, prod_range_succ]

/-- Points `0, …, n` with distances at least `β` between `0` and `β n`. -/
theorem exists_perm_eq_mul {α : Fin (n + 1) → ℕ} (hα : ∀ i, α i ≤ β * n)
    (hd : ∀ i j, i ≠ j → α i ≤ α j → α i + β ≤ α j) :
    ∃ σ : Equiv.Perm (Fin (n + 1)), ∀ i, α i = β * σ i := by
  set τ := Tuple.sort α
  have hm : Monotone (α ∘ τ) := Tuple.monotone_sort α
  have h1 : ∀ i : ℕ, ∀ hi : i < n + 1, β * i ≤ α (τ ⟨i, hi⟩) := fun i => by
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      have h := hd (τ ⟨i, by omega⟩) (τ ⟨i + 1, hi⟩) (by simp) (hm (by simp))
      have := ih (by omega)
      rw [mul_add]
      omega
  have h2 : ∀ i : ℕ, ∀ hi : i < n + 1, α (τ ⟨n - i, by omega⟩) + β * i ≤ β * n := fun i => by
    induction i with
    | zero => exact fun _ => by simpa using hα _
    | succ i ih =>
      intro hi
      have h := hd (τ ⟨n - (i + 1), by omega⟩) (τ ⟨n - i, by omega⟩) (by simp; omega)
        (hm (by simp; omega))
      have := ih (by omega)
      rw [mul_add]
      omega
  refine ⟨τ.symm, fun i => ?_⟩
  obtain ⟨l, rfl⟩ := τ.surjective i
  rw [Equiv.symm_apply_apply]
  refine le_antisymm ?_ (h1 l l.2)
  have h := h2 (n - l) (by omega)
  have hl : n - (n - (l : ℕ)) = l := by omega
  simp only [hl, Fin.eta] at h ⊢
  have : β * n = β * l + β * (n - l) := by rw [← mul_add]; congr 1; omega
  omega

/-- The products over the other points of a range, as upper and lower products. -/
theorem prod_erase_one_sub (q : Kˣ) (β : ℕ) {n j : ℕ} (hj : j ≤ n) :
    ∏ a ∈ (range (β * n + 1)).erase (β * j), ((1 : K) - ((q ^ ((a : ℤ) - β * j) : Kˣ) : K)) =
      (∏ i ∈ range j, upperFactors q β ((β : ℤ) * ((i : ℤ) - j))) *
        ∏ i ∈ Ico (j + 1) (n + 1), lowerFactors q β ((β : ℤ) * ((i : ℤ) - j)) := by
  have hle : β * j ≤ β * n := Nat.mul_le_mul_left β hj
  have hset : (range (β * n + 1)).erase (β * j) = range (β * j) ∪ Ico (β * j + 1) (β * n + 1) := by
    ext a
    simp only [mem_erase, mem_range, mem_union, mem_Ico]
    omega
  rw [hset, prod_union (disjoint_left.2 fun a ha hb => by
    simp only [mem_range, mem_Ico] at ha hb
    omega), prod_range_mul_eq, prod_Ico_eq_prod_range, prod_Ico_eq_prod_range,
    show β * n + 1 - (β * j + 1) = β * (n - j) by rw [Nat.mul_sub]; omega, prod_range_mul_eq,
    show n + 1 - (j + 1) = n - j by omega]
  congr 1
  · refine prod_congr rfl fun i _ => prod_congr rfl fun t _ => ?_
    congr 3
    push_cast
    ring
  · refine prod_congr rfl fun i _ => ?_
    rw [lowerFactors, ← prod_range_reflect]
    refine prod_congr rfl fun t ht => ?_
    congr 3
    rw [mem_range] at ht
    push_cast [Nat.cast_sub (show t ≤ β - 1 by omega), Nat.cast_sub (show 1 ≤ β by omega)]
    ring

/-- Lagrange interpolation at `1, q, …, q^d`. -/
theorem sum_zpow_div {d : ℕ} (hq : ∀ j, 0 < j → j ≤ d → q ^ j ≠ 1) {a : ℤ} (h0 : -d ≤ a)
    (h1 : a ≤ 0) :
    ∑ α ∈ range (d + 1), ((q ^ ((α : ℤ) * a) : Kˣ) : K) /
        ∏ b ∈ (range (d + 1)).erase α, (1 - ((q ^ ((b : ℤ) - α) : Kˣ) : K)) =
      if a = 0 then 1 else 0 := by
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ a + d by omega)
  have hinj : Set.InjOn (fun α : ℕ => (q : K) ^ α) (range (d + 1)) := by
    have key : ∀ α β : ℕ, α ≤ β → β ≤ d → (q : K) ^ α = (q : K) ^ β → α = β := by
      intro α β hαβ hβ h
      by_contra hne
      refine hq (β - α) (by omega) (by omega) (Units.ext ?_)
      have h2 : (q : K) ^ α * (q : K) ^ (β - α) = (q : K) ^ α * 1 := by
        rw [← pow_add, Nat.add_sub_cancel' hαβ, mul_one, h]
      simpa using mul_left_cancel₀ (pow_ne_zero α q.ne_zero) h2
    intro α hα β hβ h
    simp only [coe_range, Set.mem_Iio] at hα hβ
    rcases le_total α β with hle | hle
    · exact key α β hle (by omega) h
    · exact (key β α hle (by omega) h.symm).symm
  have hL := Lagrange.coeff_eq_sum hinj (P := (Polynomial.X : Polynomial K) ^ m) (by
    rw [Polynomial.degree_X_pow, card_range]
    exact_mod_cast (by omega : m < d + 1))
  rw [card_range, Nat.add_sub_cancel, Polynomial.coeff_X_pow] at hL
  have hif : (if d = m then (1 : K) else 0) = if a = 0 then 1 else 0 :=
    if_congr (by omega) rfl rfl
  rw [← hif, hL]
  refine sum_congr rfl fun α hα => ?_
  rw [Polynomial.eval_pow, Polynomial.eval_X]
  have hprod : ∏ b ∈ (range (d + 1)).erase α, ((q : K) ^ α - (q : K) ^ b) =
      ((q ^ ((α : ℤ) * d) : Kˣ) : K) *
        ∏ b ∈ (range (d + 1)).erase α, (1 - ((q ^ ((b : ℤ) - α) : Kˣ) : K)) := by
    have hc : ((q ^ ((α : ℤ) * d) : Kˣ) : K) =
        ∏ _b ∈ (range (d + 1)).erase α, ((q ^ (α : ℤ) : Kˣ) : K) := by
      rw [prod_const, card_erase_of_mem hα, card_range, Nat.add_sub_cancel, zpow_mul,
        zpow_natCast (q ^ (α : ℤ)), Units.val_pow_eq_pow_val]
    rw [hc, ← prod_mul_distrib]
    refine prod_congr rfl fun b _ => ?_
    rw [mul_sub, mul_one, ← Units.val_mul, ← zpow_add, add_sub_cancel]
    simp
  rw [hprod, show ((q : K) ^ α) ^ m =
      ((q ^ ((α : ℤ) * d) : Kˣ) : K) * ((q ^ ((α : ℤ) * a) : Kˣ) : K) by
    rw [← Units.val_mul, ← zpow_add, ← mul_add, add_comm (d : ℤ), hm, ← pow_mul]
    norm_cast, mul_div_mul_left _ _ (Units.ne_zero _)]

/-- **The constant term of a homogeneous polynomial of degree zero from finitely many values.** -/
theorem coeff_zero_eq_sum {d : ℕ} (hq : ∀ j, 0 < j → j ≤ d → q ^ j ≠ 1) {F : Laurent K n}
    (h0 : ∀ a, F.coeff a ≠ 0 → ∑ j, a j = 0) (hd : ∀ a, F.coeff a ≠ 0 → ∀ j, -d ≤ a j) :
    F.coeff 0 = ∑ α ∈ Fintype.piFinset fun _ : Fin (n + 1) => range (d + 1),
      evalPoint (fun j => q ^ α j) F /
        ∏ j, ∏ b ∈ (range (d + 1)).erase (α j), (1 - ((q ^ ((b : ℤ) - α j) : Kˣ) : K)) := by
  have hF' : F = ∑ a ∈ F.coeff.support, F.coeff a • (mon a : Laurent K n) := by
    conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single F, Finsupp.sum]
    exact sum_congr rfl fun a _ => by simp [mon]
  have hmon : ∀ a ∈ F.coeff.support, ∑ α ∈ Fintype.piFinset fun _ : Fin (n + 1) => range (d + 1),
      evalPoint (fun j => q ^ α j) (mon a) /
        ∏ j, ∏ b ∈ (range (d + 1)).erase (α j), (1 - ((q ^ ((b : ℤ) - α j) : Kˣ) : K)) =
      if a = 0 then 1 else 0 := fun a ha => by
    have ha' := Finsupp.mem_support_iff.1 ha
    have h1 : ∀ α : Fin (n + 1) → ℕ, evalPoint (fun j => q ^ α j) (mon a) /
        ∏ j, ∏ b ∈ (range (d + 1)).erase (α j), (1 - ((q ^ ((b : ℤ) - α j) : Kˣ) : K)) =
        ∏ j, ((q ^ ((α j : ℤ) * a j) : Kˣ) : K) /
          ∏ b ∈ (range (d + 1)).erase (α j), (1 - ((q ^ ((b : ℤ) - α j) : Kˣ) : K)) := fun α => by
      rw [evalPoint_mon, Units.coe_prod, prod_div_distrib]
      simp only [zpow_mul, zpow_natCast]
    simp only [h1]
    rw [← prod_univ_sum (fun _ => range (d + 1)) fun j α => ((q ^ ((α : ℤ) * a j) : Kˣ) : K) /
      ∏ b ∈ (range (d + 1)).erase α, (1 - ((q ^ ((b : ℤ) - α) : Kˣ) : K))]
    split_ifs with h
    · subst h
      exact prod_eq_one fun j _ => by
        rw [sum_zpow_div hq (a := (0 : Exponent n) j) (by simp) (by simp)]
        simp
    · obtain ⟨j, hj⟩ : ∃ j, a j < 0 := by
        by_contra hall
        push Not at hall
        exact h (funext fun j => (sum_eq_zero_iff_of_nonneg fun j _ => hall j).1 (h0 a ha') j
          (mem_univ j))
      refine prod_eq_zero (mem_univ j) ?_
      rw [sum_zpow_div hq (hd a ha' j) hj.le, if_neg hj.ne]
  conv_rhs => rw [hF']
  simp only [map_sum, map_smul, smul_eq_mul, div_eq_mul_inv, sum_mul, mul_assoc] at hmon ⊢
  rw [sum_comm, sum_congr rfl fun a ha => by rw [← mul_sum, hmon a ha]]
  simp +contextual [eq_comm]

/-! ### The density -/

/-- A linear bound of the exponents of a product. -/
theorem le_add_of_coeff_mul_ne_zero (φ : Exponent n →+ ℤ) {f g : Laurent K n} {x y : ℤ}
    (hf : ∀ a, f.coeff a ≠ 0 → φ a ≤ x) (hg : ∀ a, g.coeff a ≠ 0 → φ a ≤ y) (a : Exponent n)
    (ha : (f * g).coeff a ≠ 0) : φ a ≤ x + y := by
  classical
  obtain ⟨b, hb, c, hc, rfl⟩ := mem_add.1
    (AddMonoidAlgebra.support_coeff_mul_subset f g (Finsupp.mem_support_iff.2 ha))
  rw [map_add]
  exact add_le_add (hf b (Finsupp.mem_support_iff.1 hb)) (hg c (Finsupp.mem_support_iff.1 hc))

/-- A linear bound of the exponents of a finite product. -/
theorem le_sum_of_coeff_prod_ne_zero (φ : Exponent n →+ ℤ) {ι : Type*} (s : Finset ι)
    {f : ι → Laurent K n} {x : ι → ℤ} (hf : ∀ i ∈ s, ∀ a, (f i).coeff a ≠ 0 → φ a ≤ x i)
    (a : Exponent n) (ha : (∏ i ∈ s, f i).coeff a ≠ 0) : φ a ≤ ∑ i ∈ s, x i := by
  classical
  induction s using Finset.induction generalizing a with
  | empty =>
    obtain rfl : a = 0 := by
      by_contra h
      simp [AddMonoidAlgebra.one_def, Ne.symm h] at ha
    simp
  | insert i s hi ih =>
    rw [sum_insert hi]
    rw [prod_insert hi] at ha
    exact le_add_of_coeff_mul_ne_zero φ (hf i (mem_insert_self i s))
      (ih fun j hj => hf j (mem_insert_of_mem hj)) a ha

/-- The density `∏ (1 - q^m X_i / X_j)` over `i ≠ j` and `0 ≤ m < β`. -/
def finiteDensity (n β : ℕ) (q : Kˣ) : Laurent K n :=
  ∏ m ∈ range β, ∏ p ∈ univ.offDiag, (1 - ((q ^ m : Kˣ) : K) • mon (eps p.1 - eps p.2))

/-- The values of the density at the points with coordinates `c q^z`. -/
theorem evalPoint_finiteDensity (c : Kˣ) (z : Fin (n + 1) → ℤ) :
    evalPoint (fun j => c * q ^ z j) (finiteDensity n β q) =
      ∏ x ∈ univ.offDiag, upperFactors q β (z x.1 - z x.2) := by
  have h : ∀ x ∈ (univ : Finset (Fin (n + 1))).offDiag,
      evalPoint (fun j => c * q ^ z j) (mon (eps x.1 - eps x.2)) =
        ((q ^ (z x.1 - z x.2) : Kˣ) : K) := fun x hx => by
    have hne := (mem_offDiag.1 hx).2.2
    rw [evalPoint_mon, Fintype.prod_eq_mul x.1 x.2 hne fun j hj => by simp [eps, hj.1, hj.2]]
    simp only [eps, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne,
      Pi.single_eq_of_ne hne.symm, sub_zero, zero_sub, zpow_one, zpow_neg_one, mul_inv_rev]
    rw [mul_comm (q ^ z x.2)⁻¹, mul_mul_mul_comm, mul_inv_cancel, one_mul, zpow_sub]
  simp only [finiteDensity, upperFactors, map_prod, map_sub, map_one, map_smul, smul_eq_mul]
  rw [prod_comm]
  refine prod_congr rfl fun x hx => prod_congr rfl fun m _ => ?_
  rw [h x hx, ← Units.val_mul, ← zpow_natCast, ← zpow_add, add_comm]

/-- A product over the pairs of different indices. -/
theorem prod_offDiag_eq (f : Fin (n + 1) → Fin (n + 1) → K) :
    ∏ x ∈ univ.offDiag, f x.1 x.2 = ∏ x ∈ indexPairs n, f x.2 x.1 * f x.1 x.2 := by
  rw [prod_mul_distrib, ← prod_filter_mul_prod_filter_not _ fun x => x.2 < x.1]
  congr 1
  · refine prod_equiv (Equiv.prodComm _ _) (fun x => ?_) fun x _ => rfl
    simp only [mem_filter, mem_offDiag, mem_univ, true_and, indexPairs, Equiv.prodComm_apply,
      Prod.fst_swap, Prod.snd_swap, and_iff_right_iff_imp]
    exact fun h => h.ne'
  · refine prod_congr (ext fun x => ?_) fun x _ => rfl
    simp only [mem_filter, mem_offDiag, mem_univ, true_and, indexPairs, not_lt]
    exact ⟨fun h => lt_of_le_of_ne h.2 h.1, fun h => ⟨h.ne, h.le⟩⟩

/-- A linear bound of the exponents of the density. -/
theorem le_of_coeff_finiteDensity_ne_zero {a : Exponent n}
    (ha : (finiteDensity n β q).coeff a ≠ 0) (φ : Exponent n →+ ℤ)
    {u : Fin (n + 1) → Fin (n + 1) → ℤ} (h0 : ∀ i l, 0 ≤ u i l)
    (hu : ∀ i l, i ≠ l → φ (eps i - eps l) ≤ u i l) :
    φ a ≤ β * ∑ x ∈ univ.offDiag, u x.1 x.2 := by
  refine (le_sum_of_coeff_prod_ne_zero φ (range β) (x := fun _ => ∑ x ∈ univ.offDiag, u x.1 x.2)
    (fun m _ => le_sum_of_coeff_prod_ne_zero φ _ fun x hx b hb => ?_) a ha).trans_eq (by simp)
  by_cases hb0 : b = 0
  · rw [hb0, map_zero]
    exact h0 _ _
  · by_cases hb1 : b = eps x.1 - eps x.2
    · rw [hb1]
      exact hu _ _ (mem_offDiag.1 hx).2.2
    · refine absurd ?_ hb
      simp [mon, AddMonoidAlgebra.one_def, Ne.symm hb0, Ne.symm hb1]

/-- The exponents of the density. -/
theorem abs_le_of_coeff_finiteDensity_ne_zero {a : Exponent n}
    (ha : (finiteDensity n β q).coeff a ≠ 0) (j : Fin (n + 1)) : |a j| ≤ β * n := by
  have hj : ∀ i : Fin (n + 1), 0 ≤ eps j i ∧ eps i j = eps j i := fun i => by
    by_cases h : i = j <;> simp [eps, h, Ne.symm]
  rw [abs_le']
  constructor
  · refine (le_of_coeff_finiteDensity_ne_zero ha (Pi.evalAddMonoidHom _ j) (u := fun i _ => eps j i)
      (fun i _ => (hj i).1) fun i l hil => ?_).trans_eq ?_
    · rw [Pi.evalAddMonoidHom_apply, Pi.sub_apply, (hj i).2, (hj l).2]
      linarith [(hj l).1]
    · rw [sum_finset_product univ.offDiag univ (fun i => univ.erase i) fun p => by simp [eq_comm]]
      simp [-sum_erase_eq_sub, ← mul_sum, eps]
  · refine (le_of_coeff_finiteDensity_ne_zero ha (-Pi.evalAddMonoidHom _ j)
      (u := fun _ l => eps j l) (fun _ l => (hj l).1) fun i l hil => ?_).trans_eq ?_
    · rw [AddMonoidHom.neg_apply, Pi.evalAddMonoidHom_apply, Pi.sub_apply, (hj i).2, (hj l).2]
      linarith [(hj i).1]
    · rw [sum_finset_product_right univ.offDiag univ (fun i => univ.erase i) fun p => by simp]
      simp [-sum_erase_eq_sub, ← mul_sum, eps]

/-- The density is homogeneous of degree zero. -/
theorem sum_eq_zero_of_coeff_finiteDensity_ne_zero {a : Exponent n}
    (ha : (finiteDensity n β q).coeff a ≠ 0) : ∑ j, a j = 0 := by
  have h : ∀ c : ℤ, c * ∑ j, a j ≤ 0 := fun c => by
    have := le_of_coeff_finiteDensity_ne_zero ha
      ((AddMonoidHom.mulLeft c).comp (∑ j, Pi.evalAddMonoidHom _ j)) (u := fun _ _ => 0)
      (fun _ _ => le_rfl) fun i l _ => by simp [eps]
    simpa using this
  have h1 := h 1
  have h2 := h (-1)
  omega

/-- **The constant term of the density.** -/
theorem coeff_zero_finiteDensity (hβ : 0 < β) (hq : ∀ j, 0 < j → j ≤ β * n → q ^ j ≠ 1) :
    (finiteDensity n β q).coeff 0 = ((n + 1).factorial : K) * ∏ x ∈ indexPairs n,
      upperFactors q β ((β : ℤ) * ((x.2 : ℕ) - (x.1 : ℕ))) /
        lowerFactors q β ((β : ℤ) * ((x.2 : ℕ) - (x.1 : ℕ))) := by
  set T : (Fin (n + 1) → ℕ) → K := fun α => evalPoint (fun j => q ^ α j) (finiteDensity n β q) /
    ∏ j, ∏ b ∈ (range (β * n + 1)).erase (α j), (1 - ((q ^ ((b : ℤ) - α j) : Kˣ) : K)) with hT
  have hval : ∀ α : Fin (n + 1) → ℕ, evalPoint (fun j => q ^ α j) (finiteDensity n β q) =
      ∏ x ∈ univ.offDiag, upperFactors q β ((α x.1 : ℤ) - α x.2) := fun α => by
    simpa using evalPoint_finiteDensity (q := q) (β := β) 1 fun i => (α i : ℤ)
  have h1 : (finiteDensity n β q).coeff 0 =
      ∑ α ∈ Fintype.piFinset fun _ : Fin (n + 1) => range (β * n + 1), T α :=
    coeff_zero_eq_sum hq (fun a => sum_eq_zero_of_coeff_finiteDensity_ne_zero) fun a ha j => by
      have := (abs_le.1 (abs_le_of_coeff_finiteDensity_ne_zero ha j)).1
      push_cast
      exact this
  have h2 : ∑ α ∈ Fintype.piFinset fun _ : Fin (n + 1) => range (β * n + 1), T α =
      ∑ σ : Equiv.Perm (Fin (n + 1)), T fun i => β * σ i := by
    rw [← sum_image (f := T) (g := fun (σ : Equiv.Perm (Fin (n + 1))) i => β * (σ i : ℕ))
      fun σ _ τ _ h => Equiv.ext fun i => Fin.ext (Nat.eq_of_mul_eq_mul_left hβ (congrFun h i))]
    refine (sum_subset (fun α hα => ?_) fun α hα hne => ?_).symm
    · obtain ⟨σ, -, rfl⟩ := mem_image.1 hα
      exact Fintype.mem_piFinset.2 fun i => mem_range.2
        (Nat.lt_succ_of_le (Nat.mul_le_mul_left β (σ i).is_le))
    · obtain ⟨i, j, hij, hle, hlt⟩ : ∃ i j, i ≠ j ∧ α i ≤ α j ∧ α j < α i + β := by
        by_contra hall
        push Not at hall
        obtain ⟨σ, hσ⟩ := exists_perm_eq_mul
          (fun i => Nat.le_of_lt_succ (mem_range.1 (Fintype.mem_piFinset.1 hα i))) hall
        exact hne (mem_image.2 ⟨σ, mem_univ _, funext fun i => (hσ i).symm⟩)
      rw [hT]
      refine div_eq_zero_iff.2 (Or.inl ?_)
      rw [hval]
      refine prod_eq_zero (i := (i, j)) (by simpa using hij)
        (prod_eq_zero (i := α j - α i) (mem_range.2 (by omega)) ?_)
      rw [show (α i : ℤ) - α j + ((α j - α i : ℕ) : ℤ) = 0 by omega, zpow_zero, Units.val_one,
        sub_self]
  have h3 : ∀ σ : Equiv.Perm (Fin (n + 1)), (T fun i => β * σ i) = T fun i => β * i := fun σ => by
    simp only [hT, hval]
    congr 1
    · exact prod_equiv (Equiv.prodCongr σ σ) (fun x => by simp) fun x _ => rfl
    · exact Equiv.prod_comp σ fun j : Fin (n + 1) => ∏ b ∈ (range (β * n + 1)).erase (β * j),
        ((1 : K) - ((q ^ ((b : ℤ) - (β * j : ℕ)) : Kˣ) : K))
  rw [h1, h2, sum_congr rfl fun σ _ => h3 σ, sum_const, card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul]
  congr 1
  have hden : ∏ j : Fin (n + 1), ∏ b ∈ (range (β * n + 1)).erase (β * j),
      ((1 : K) - ((q ^ ((b : ℤ) - (β * j : ℕ)) : Kˣ) : K)) =
      (∏ x ∈ indexPairs n, upperFactors q β ((β : ℤ) * ((x.1 : ℕ) - (x.2 : ℕ)))) *
        ∏ x ∈ indexPairs n, lowerFactors q β ((β : ℤ) * ((x.2 : ℕ) - (x.1 : ℕ))) := by
    rw [prod_indexPairs_eq n fun i j => upperFactors q β ((β : ℤ) * ((i : ℤ) - j)),
      prod_indexPairs_eq n fun i j => lowerFactors q β ((β : ℤ) * ((j : ℤ) - i)),
      prod_comm' (t' := range (n + 1)) (s' := fun j => range j) fun i j => by
        simp only [mem_range, mem_Ico]
        omega, ← prod_mul_distrib, ← Fin.prod_univ_eq_prod_range fun j =>
          (∏ i ∈ range j, upperFactors q β ((β : ℤ) * ((i : ℤ) - j))) *
            ∏ i ∈ Ico (j + 1) (n + 1), lowerFactors q β ((β : ℤ) * ((i : ℤ) - j))]
    refine prod_congr rfl fun j _ => ?_
    rw [← prod_erase_one_sub q β j.is_le]
    push_cast
    rfl
  have hA : ∏ x ∈ indexPairs n, upperFactors q β ((β : ℤ) * ((x.1 : ℕ) - (x.2 : ℕ))) ≠ 0 := by
    refine prod_ne_zero_iff.2 fun x hx => prod_ne_zero_iff.2 fun m hm h => ?_
    have hx' : (x.1 : ℕ) < x.2 := (mem_filter.1 hx).2
    rw [mem_range] at hm
    have h4 : β * ((x.2 : ℕ) - x.1) ≤ β * n := Nat.mul_le_mul_left β (by omega)
    have h5 : β * 1 ≤ β * ((x.2 : ℕ) - x.1) := Nat.mul_le_mul_left β (by omega)
    refine hq (β * ((x.2 : ℕ) - x.1) - m) (by omega) (by omega) ?_
    rw [sub_eq_zero, eq_comm, Units.val_eq_one, show (β : ℤ) * ((x.1 : ℕ) - (x.2 : ℕ)) + m =
      -((β * ((x.2 : ℕ) - x.1) - m : ℕ) : ℤ) by
        rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_sub hx'.le]; ring, zpow_neg, inv_eq_one,
      zpow_natCast] at h
    exact h
  simp only [hT, hval]
  rw [hden, prod_offDiag_eq fun a b => upperFactors q β (((β * a : ℕ) : ℤ) - (β * b : ℕ)),
    prod_mul_distrib, prod_div_distrib]
  simp only [Nat.cast_mul, ← mul_sub]
  rw [mul_comm, mul_div_mul_left _ _ hA]

end DAHA.TypeA

end

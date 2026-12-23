/-
Forms as elements of an algebra with a Clifford family.
-/
import Canon.Lemmas.Clifford.DimensionFour.Basic
import Mathlib.Algebra.Algebra.Field
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.NoncommRing

/-!
# Forms in a Clifford algebra

A form of degree `k` is given by its values `η v` on the tuples `v` of a frame; it acts as
`(k!)⁻¹ ∑ v, η v • γ (v 0) ⋯ γ (v (k-1))`.  Clifford multiplication by a generator is then wedge
minus contraction, so `∑ a, γ a * Φ (∇_a η)` is the form of `d η + δ η`, and an element whose
commutators with the generators are linear in them acts on forms as a derivation.
-/

open Finset
open scoped Nat

noncomputable section

namespace CliffordFour

variable {A : Type*} [Ring A] {ι : Type*} {γ : ι → A}

/-- The word of a cons is a product. -/
theorem word_ofFn_cons {n : ℕ} (a : ι) (v : Fin n → ι) :
    word γ (List.ofFn (Fin.cons a v : Fin (n + 1) → ι)) = γ a * word γ (List.ofFn v) := by
  simp [word, List.ofFn_succ]

/-- The word of a tuple starts with its first generator. -/
theorem word_ofFn_succ {n : ℕ} (v : Fin (n + 1) → ι) :
    word γ (List.ofFn v) = γ (v 0) * word γ (List.ofFn (Fin.tail v)) := by
  rw [← word_ofFn_cons, Fin.cons_self_tail]

/-- Exchanging two different neighbours changes the sign of a word. -/
theorem word_swap (hγ : IsCliffordFamily γ) : ∀ {n : ℕ} (i : Fin n) (v : Fin (n + 1) → ι),
    v i.castSucc ≠ v i.succ →
      word γ (List.ofFn (v ∘ Equiv.swap i.castSucc i.succ)) = -word γ (List.ofFn v) := by
  intro n
  induction n with
  | zero => exact fun i => i.elim0
  | succ n ih =>
    intro i v hv
    refine Fin.cases (motive := fun i => v i.castSucc ≠ v i.succ →
      word γ (List.ofFn (v ∘ Equiv.swap i.castSucc i.succ)) = -word γ (List.ofFn v)) ?_ ?_ i hv
    · intro hv
      have e : (v ∘ Equiv.swap (0 : Fin (n + 1)).castSucc (0 : Fin (n + 1)).succ)
          = Fin.cons (v 1) (Fin.cons (v 0) (Fin.tail (Fin.tail v))) := by
        funext j
        refine Fin.cases ?_ (fun j => ?_) j
        · simp
        refine Fin.cases ?_ (fun j => ?_) j
        · simp
        simp only [Function.comp_apply, Fin.cons_succ, Fin.tail]
        rw [Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])]
      rw [e, word_ofFn_cons, word_ofFn_cons, word_ofFn_succ v, word_ofFn_succ (Fin.tail v),
        ← mul_assoc,
        hγ.anticomm (show v 1 ≠ v 0 from fun h => hv (by simpa using h.symm)), neg_mul, mul_assoc]
      rfl
    · intro j hv
      have e0 : (v ∘ Equiv.swap j.succ.castSucc j.succ.succ) 0 = v 0 := congrArg v
        (Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]))
      have et : Fin.tail (v ∘ Equiv.swap j.succ.castSucc j.succ.succ)
          = Fin.tail v ∘ Equiv.swap j.castSucc j.succ := by
        funext l
        simp only [Fin.tail, Function.comp_apply, Fin.castSucc_succ]
        rw [(Fin.succ_injective _).swap_apply]
      rw [word_ofFn_succ, word_ofFn_succ v, ← mul_neg, ← ih j (Fin.tail v) hv, e0, et]

/-- A permutation of different letters multiplies a word by its sign. -/
theorem word_comp_perm (hγ : IsCliffordFamily γ) {k : ℕ} (σ : Equiv.Perm (Fin k))
    {v : Fin k → ι} (hv : v.Injective) :
    word γ (List.ofFn (v ∘ σ)) = (Equiv.Perm.sign σ : ℤ) • word γ (List.ofFn v) := by
  rcases k with _ | k
  · simp [Subsingleton.elim σ 1]
  have hσ : σ ∈ Submonoid.closure
      (Set.range fun i : Fin k => Equiv.swap i.castSucc i.succ) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]
    trivial
  revert v
  induction hσ using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    intro v hv
    rw [word_swap hγ i v (fun e => Fin.castSucc_lt_succ.ne (hv e)),
      Equiv.Perm.sign_swap Fin.castSucc_lt_succ.ne]
    simp
  | one => simp
  | mul x y _ _ hx hy =>
    intro v hv
    rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, hy (hv.comp x.injective), hx hv, smul_smul,
      map_mul, Units.val_mul, mul_comm]

/-- An element with linear commutators passes a word by replacing one letter at a time. -/
theorem commutator_word [Fintype ι] {R : Type*} [CommRing R] [Algebra R A] {X : A}
    {Mx : ι → ι → R} (hX : ∀ e, X * γ e - γ e * X = ∑ d, Mx e d • γ d) {k : ℕ} (v : Fin k → ι) :
    X * word γ (List.ofFn v) - word γ (List.ofFn v) * X
      = ∑ i, ∑ d, Mx (v i) d • word γ (List.ofFn (Function.update v i d)) := by
  induction k with
  | zero => simp [word]
  | succ k ih =>
    rw [word_ofFn_succ, show X * (γ (v 0) * word γ (List.ofFn (Fin.tail v)))
        - γ (v 0) * word γ (List.ofFn (Fin.tail v)) * X
      = (X * γ (v 0) - γ (v 0) * X) * word γ (List.ofFn (Fin.tail v))
        + γ (v 0) * (X * word γ (List.ofFn (Fin.tail v)) - word γ (List.ofFn (Fin.tail v)) * X)
      by noncomm_ring, hX, ih (Fin.tail v), Fin.sum_univ_succ, sum_mul]
    congr 1
    · refine sum_congr rfl fun d _ => ?_
      rw [smul_mul_assoc, word_ofFn_succ (Function.update v 0 d), Function.update_self,
        Fin.tail_update_zero]
    · simp only [mul_sum, mul_smul_comm]
      refine sum_congr rfl fun i _ => sum_congr rfl fun d _ => ?_
      rw [word_ofFn_succ (Function.update v i.succ d), Fin.tail_update_succ,
        Function.update_of_ne (Fin.succ_ne_zero i).symm]
      rfl

variable {K : Type*} [Field K] [Algebra K A]

/-- A function on tuples changes by the sign under a permutation. -/
def IsAlternating {k : ℕ} (η : (Fin k → ι) → K) : Prop :=
  ∀ v (σ : Equiv.Perm (Fin k)), η (v ∘ σ) = (Equiv.Perm.sign σ : ℤ) • η v

/-- An alternating function vanishes on a tuple with a repetition. -/
theorem IsAlternating.eq_zero [CharZero K] {k : ℕ} {η : (Fin k → ι) → K} (h : IsAlternating η)
    {v : Fin k → ι} (hv : ¬ v.Injective) : η v = 0 := by
  obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.1 hv
  have e := h v (Equiv.swap i j)
  rw [Equiv.Perm.sign_swap hne, show v ∘ Equiv.swap i j = v from funext fun l => by
    rcases eq_or_ne l i with rfl | hi
    · simp [hij]
    rcases eq_or_ne l j with rfl | hj
    · simp [hij]
    · simp [Equiv.swap_apply_of_ne_of_ne hi hj]] at e
  simpa [eq_neg_iff_add_eq_zero, ← two_mul] using e

variable [Fintype ι]

/-- **The element of a form** given by its values on tuples. -/
def cliffordForm (γ : ι → A) (k : ℕ) : ((Fin k → ι) → K) →ₗ[K] A where
  toFun η := (k ! : K)⁻¹ • ∑ v, η v • word γ (List.ofFn v)
  map_add' η η' := by simp [add_smul, sum_add_distrib, smul_add]
  map_smul' r η := by simp [smul_sum, smul_smul, mul_comm, mul_assoc]

/-- The value of `cliffordForm`. -/
theorem cliffordForm_apply (k : ℕ) (η : (Fin k → ι) → K) :
    cliffordForm γ k η = (k ! : K)⁻¹ • ∑ v, η v • word γ (List.ofFn v) := rfl

/-- A form of degree zero is a scalar. -/
theorem cliffordForm_zero (η : (Fin 0 → ι) → K) :
    cliffordForm γ 0 η = η ![] • (1 : A) := by
  simp [cliffordForm_apply, word, Subsingleton.elim default (![] : Fin 0 → ι)]

/-- A form of degree one is a combination of the generators. -/
theorem cliffordForm_one (η : (Fin 1 → ι) → K) :
    cliffordForm γ 1 η = ∑ a, η ![a] • γ a := by
  rw [cliffordForm_apply, Nat.factorial_one, Nat.cast_one, inv_one, one_smul,
    ← (Equiv.funUnique (Fin 1) ι).symm.sum_comp]
  refine sum_congr rfl fun a _ => ?_
  rw [show (Equiv.funUnique (Fin 1) ι).symm a = ![a] from funext fun i => by fin_cases i; rfl]
  simp [word]

/-- **An element with linear commutators acts as a derivation** on forms. -/
theorem commutator_cliffordForm [DecidableEq ι] {X : A} {Mx : ι → ι → K}
    (hX : ∀ e, X * γ e - γ e * X = ∑ d, Mx e d • γ d) {k : ℕ} (η : (Fin k → ι) → K) :
    X * cliffordForm γ k η - cliffordForm γ k η * X
      = cliffordForm γ k fun u => ∑ i, ∑ e, Mx e (u i) * η (Function.update u i e) := by
  simp only [cliffordForm_apply, mul_smul_comm, smul_mul_assoc, ← smul_sub, mul_sum, sum_mul,
    ← sum_sub_distrib, commutator_word hX, smul_sum, sum_smul, smul_smul]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv
    { toFun := fun p => (Function.update p.1 i p.2, p.1 i)
      invFun := fun p => (Function.update p.1 i p.2, p.1 i)
      left_inv := fun p => by simp
      right_inv := fun p => by simp } _ _ fun p => ?_
  simp [mul_comm, mul_left_comm, mul_assoc]

variable [DecidableEq ι] [CharZero K]

/-- The terms of a generator times a form in which the generator occurs: minus the contraction. -/
theorem sum_repeated_terms (hγ : IsCliffordFamily γ) {k : ℕ} {N : ι → (Fin (k + 1) → ι) → K}
    (hN : ∀ a, IsAlternating (N a)) (a : ι) :
    ∑ v, (if a ∈ Set.range v then N a v • word γ (List.ofFn (Fin.cons a v : Fin (k + 2) → ι))
        else 0)
      = -((k + 1 : K) • ∑ w, N a (Fin.cons a w) • word γ (List.ofFn w)) := by
  classical
  set X : (Fin (k + 1) → ι) → A :=
    fun v => N a v • word γ (List.ofFn (Fin.cons a v : Fin (k + 2) → ι)) with hXdef
  have h0 : ∀ v, ¬ Function.Injective v → X v = 0 := fun v hv => by
    simp [X, (hN a).eq_zero hv]
  have h1 : ∀ v, (if a ∈ Set.range v then X v else 0) = ∑ i, if v i = a then X v else 0 := by
    intro v
    by_cases hv : Function.Injective v
    · by_cases ha : a ∈ Set.range v
      · obtain ⟨i, rfl⟩ := ha
        simp [hv.eq_iff]
      · rw [if_neg ha, sum_eq_zero]
        exact fun i _ => if_neg fun e => ha ⟨i, e⟩
    · simp [h0 v hv]
  have h2 : ∀ i : Fin (k + 1), ∑ v, (if v i = a then X v else 0)
      = -(∑ w, N a (Fin.cons a w) • word γ (List.ofFn w)) := by
    intro i
    rw [← (Fin.insertNthEquiv (fun _ => ι) i).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.insertNthEquiv, Equiv.coe_fn_mk, Fin.insertNth_apply_same, ← sum_neg_distrib]
    rw [sum_eq_single a (fun b _ hb => by simp [hb]) (by simp)]
    refine sum_congr rfl fun w _ => ?_
    rw [if_pos rfl]
    set v : Fin (k + 1) → ι := Fin.cons a w with hv
    have e : i.insertNth a w = v ∘ i.cycleRange := (Fin.cons_comp_cycleRange a w i).symm
    by_cases hinj : v.Injective
    · simp only [X, e, hN a v, word_ofFn_cons, word_comp_perm hγ _ hinj, mul_smul_comm]
      rw [hv, word_ofFn_cons, ← mul_assoc, hγ.sq, neg_one_mul, Fin.sign_cycleRange]
      rcases neg_one_pow_eq_or ℤˣ (i : ℕ) with h | h <;> simp [h]
    · have hinj' : ¬ Function.Injective (i.insertNth a w) := fun h => hinj <| by
        simpa [e, Function.comp_assoc] using h.comp i.cycleRange.symm.injective
      simp [h0 _ hinj', (hN a).eq_zero hinj]
  refine (sum_congr rfl fun v _ => h1 v).trans ?_
  rw [sum_comm, sum_congr rfl fun i _ => h2 i, sum_const, card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul K]
  simp

/-- **Clifford multiplication of forms is wedge minus contraction.**  The form `D` is the
antisymmetrisation of `N`, as the exterior derivative is of the covariant derivative. -/
theorem sum_mul_cliffordForm (hγ : IsCliffordFamily γ) {k : ℕ}
    {N : ι → (Fin (k + 1) → ι) → K} (hN : ∀ a, IsAlternating (N a))
    {D : (Fin (k + 2) → ι) → K} (hD : IsAlternating D)
    (hDv : ∀ u, Function.Injective u → D u =
      ∑ i : Fin (k + 2), (-1 : K) ^ (i : ℕ) * N (u i) (i.removeNth u)) :
    ∑ a, γ a * cliffordForm γ (k + 1) (N a)
      = cliffordForm γ (k + 2) D
        - cliffordForm γ k fun w => ∑ a, N a (Fin.cons a w) := by
  classical
  set c : K := ((k + 1)! : K)⁻¹
  set g : (Fin (k + 2) → ι) → A := fun u => N (u 0) (Fin.tail u) • word γ (List.ofFn u)
  have hlhs : ∑ a, γ a * cliffordForm γ (k + 1) (N a)
      = c • ((∑ u, if Function.Injective u then g u else 0)
        + ∑ a, -((k + 1 : K) • ∑ w, N a (Fin.cons a w) • word γ (List.ofFn w))) := by
    simp only [cliffordForm_apply, mul_smul_comm, mul_sum, ← word_ofFn_cons, ← smul_sum]
    congr 1
    rw [← (Fin.consEquiv fun _ : Fin (k + 2) => ι).sum_comp, Fintype.sum_prod_type,
      ← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [← sum_repeated_terms hγ hN a, ← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    simp only [g, Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_zero, Fin.tail_cons, Fin.cons_injective_iff]
    by_cases hv : Function.Injective v
    · by_cases ha : a ∈ Set.range v <;> simp [ha, hv]
    · simp [(hN a).eq_zero hv]
  have hrhs : ∑ u, D u • word γ (List.ofFn u)
      = (k + 2 : K) • ∑ u, if Function.Injective u then g u else 0 := by
    have h1 : ∀ u, D u • word γ (List.ofFn u) = ∑ i : Fin (k + 2),
        if Function.Injective (u ∘ i.cycleRange.symm) then g (u ∘ i.cycleRange.symm) else 0 := by
      intro u
      by_cases hu : Function.Injective u
      · rw [hDv u hu, sum_smul]
        refine sum_congr rfl fun i _ => ?_
        rw [if_pos (hu.comp i.cycleRange.symm.injective)]
        simp only [g, word_comp_perm hγ _ hu, Equiv.Perm.sign_symm, Fin.sign_cycleRange]
        rw [← Fin.cons_removeNth_eq_comp_cycleRange_symm, Fin.cons_zero, Fin.tail_cons,
          ← Int.cast_smul_eq_zsmul K, smul_smul]
        simp [mul_comm]
      · rw [hD.eq_zero hu, zero_smul, sum_eq_zero]
        intro i _
        rw [if_neg]
        intro h
        exact hu (by simpa [Function.comp_assoc] using h.comp i.cycleRange.injective)
    simp only [h1]
    rw [sum_comm]
    have h2 : ∀ i : Fin (k + 2), ∑ u : Fin (k + 2) → ι,
        (if Function.Injective (u ∘ i.cycleRange.symm) then g (u ∘ i.cycleRange.symm) else 0)
        = ∑ u, if Function.Injective u then g u else 0 := fun i =>
      (Equiv.arrowCongr i.cycleRange (Equiv.refl ι)).sum_comp
        (fun u => if Function.Injective u then g u else 0)
    rw [sum_congr rfl fun i _ => h2 i, sum_const, card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul K]
    simp
  rw [hlhs, cliffordForm_apply (k + 2), hrhs, cliffordForm_apply k, smul_smul, smul_add,
    sub_eq_add_neg]
  congr 1
  · congr 1
    simp only [c, Nat.factorial_succ (k + 1)]
    push_cast
    have h3 : (k + 2 : K) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (k + 1))
    have h4 : (k + 1 + 1 : K) = k + 2 := by ring
    rw [h4, mul_inv, mul_comm (k + 2 : K)⁻¹, mul_assoc, inv_mul_cancel₀ h3, mul_one]
  · have hk : c * (k + 1) = (k ! : K)⁻¹ := by
      simp only [c, Nat.factorial_succ k]
      push_cast
      have h3 : (k + 1 : K) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero k)
      rw [mul_inv, mul_comm (k + 1 : K)⁻¹, mul_assoc, inv_mul_cancel₀ h3, mul_one]
    simp only [sum_smul, sum_neg_distrib, ← smul_sum, smul_neg, smul_smul, hk]
    rw [sum_comm]

omit [DecidableEq ι] [CharZero K] in
/-- Clifford multiplication of functions is their differential. -/
theorem sum_mul_cliffordForm_zero (N : ι → (Fin 0 → ι) → K) :
    ∑ a, γ a * cliffordForm γ 0 (N a) = cliffordForm γ 1 fun u => N (u 0) ![] := by
  simp [cliffordForm_zero, cliffordForm_one]

end CliffordFour

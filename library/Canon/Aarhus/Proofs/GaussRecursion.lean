import Canon.Aarhus.Proofs.Struts
import Canon.Aarhus.Proofs.TruncatedValue
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Integration by parts for the negative-dimensional Gaussian integral

The value of a graph against the Gaussian of a symmetric matrix `Λ` is the sum, over `m`, of the
balanced sums of the graph beside `m` struts weighted by the entries of `Λ`, divided by
`m! 2^m`. As the sums over pairings with `2n + 2` legs of one colour vanish, it satisfies the
formula of integration by parts: this is what Bar-Natan, Garoufalidis, Rozansky and Thurston use
as translation invariance.

## Main definitions

* `Canon.FiniteType.LeggedGraph.gaussTerm`: the balanced sum beside `m` weighted struts.
* `Canon.FiniteType.LeggedGraph.gaussValue`: the value of a graph against the Gaussian.

## Main results

* `Canon.FiniteType.LeggedGraph.gaussValue_by_parts`: integration by parts.
-/

noncomputable section

namespace Canon.FiniteType.LeggedGraph

variable {L ι : Type}

/-- The colours of the ends of struts. -/
def strutColour {m : ℕ} (p : Fin m → ι × ι) (x : Fin m × Fin 2) : ι :=
  if x.2 = 0 then (p x.1).1 else (p x.1).2

/-- One colour carries `2n + 2` legs and every other colour `2n`. -/
def IsExcess [DecidableEq ι] (n : ℕ) (b : ι) (c : L → ι) : Prop :=
  ∀ v, Nat.card {l : L // c l = v} = 2 * n + if v = b then 2 else 0

/-- Taking two legs of one colour away leaves balanced colours exactly if that colour had two
legs too many. -/
theorem isBalanced_rest_iff [Finite L] [DecidableEq L] [DecidableEq ι] {n : ℕ} {b : ι}
    {c : L → ι} {ℓ x : L} (h : ℓ ≠ x) (hℓ : c ℓ = b) (hx : c x = b) :
    IsBalanced n (fun l : {l : L // l ≠ ℓ ∧ l ≠ x} => c l) ↔ IsExcess n b c := by
  have key : ∀ v, Nat.card {l : L // c l = v} =
      Nat.card {l : {l : L // l ≠ ℓ ∧ l ≠ x} // c l = v} + if v = b then 2 else 0 := by
    intro v
    rw [← Nat.card_congr (((pairFirst h).subtypeEquiv (q := fun l => c l = v)
      fun _ => Iff.rfl)), Nat.card_congr Equiv.subtypeSum, Nat.card_sum, add_comm]
    refine congrArg₂ (· + ·) (Nat.card_congr (Equiv.subtypeEquivRight fun l => by simp)) ?_
    have hc : ∀ i : Fin 2, c (pairFirst h (.inl i)) = b := by
      intro i
      fin_cases i
      · exact hℓ
      · exact hx
    by_cases hv : v = b
    · rw [if_pos hv, Nat.card_congr (Equiv.subtypeUnivEquiv fun i => by rw [hc, hv]),
        Nat.card_fin]
    · rw [if_neg hv]
      have : IsEmpty {i : Fin 2 // c (pairFirst h (.inl i)) = v} :=
        ⟨fun i => hv ((hc i.1).symm.trans i.2).symm⟩
      exact Nat.card_of_isEmpty
  exact forall_congr' fun v => by dsimp only; rw [key v]; omega

variable {R : Type} [CommRing R] [Fintype L] {M : Type*} [AddCommGroup M] [Module R M]
  (φ : LeggedSpace R Empty →ₗ[R] M) (δ : R) (n : ℕ)

/-- The balanced sum of a graph beside `m` struts, the struts coloured in all ways and weighted by
the entries of `Λ`. -/
def gaussTerm [Fintype ι] (Λ : Matrix ι ι R) (m : ℕ) (c : L → ι) : LeggedSpace R L →ₗ[R] M :=
  ∑ p : Fin m → ι × ι, (∏ j, Λ (p j).1 (p j).2) •
    balancedSum φ δ n (Sum.elim c (strutColour p)) ∘ₗ (unionCls R).flip (cls R (struts m))

/-- The value of the balanced sum beside weighted struts. -/
theorem gaussTerm_apply [Fintype ι] (Λ : Matrix ι ι R) (m : ℕ) (c : L → ι)
    (u : LeggedSpace R L) :
    gaussTerm φ δ n Λ m c u = ∑ p : Fin m → ι × ι, (∏ j, Λ (p j).1 (p j).2) •
      balancedSum φ δ n (Sum.elim c (strutColour p)) (unionCls R u (cls R (struts m))) := by
  simp [gaussTerm, LinearMap.sum_apply]

/-- The coefficient `1 / (m! 2^m)` of `m` struts in the exponential of half a quadratic form. -/
def gaussCoeff (R : Type) [CommRing R] [Algebra ℚ R] (m : ℕ) : R :=
  algebraMap ℚ R (1 / (m.factorial * 2 ^ m))

/-- The coefficients of consecutive numbers of struts. -/
theorem gaussCoeff_succ [Algebra ℚ R] (m : ℕ) :
    gaussCoeff R (m + 1) * (2 * (m + 1 : ℕ) : R) = gaussCoeff R m := by
  have hc : (2 * (m + 1 : ℕ) : R) = algebraMap ℚ R (2 * (m + 1 : ℕ)) := by simp [map_ofNat]
  rw [gaussCoeff, gaussCoeff, hc, ← map_mul]
  refine congrArg _ ?_
  rw [Nat.factorial_succ]
  push_cast
  field_simp
  ring

/-- The negative-dimensional integral of a graph against the Gaussian of `Λ`: the balanced sums
beside `m` weighted struts, divided by `m! 2^m`, summed over all `m` that can be balanced. -/
def gaussValue [Algebra ℚ R] [Fintype ι] (Λ : Matrix ι ι R) (c : L → ι) :
    LeggedSpace R L →ₗ[R] M :=
  ∑ m ∈ Finset.range (n * Fintype.card ι + 1), gaussCoeff R m • gaussTerm φ δ n Λ m c

/-- Balanced colours have `2n` legs for each colour. -/
theorem card_of_isBalanced [Fintype ι] {n : ℕ} {c : L → ι} (h : IsBalanced n c) :
    Fintype.card L = 2 * n * Fintype.card ι := by
  classical
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv c), Fintype.card_sigma,
    Finset.sum_congr rfl fun b _ => (Nat.card_eq_fintype_card.symm.trans (h b)), Finset.sum_const,
    Finset.card_univ, smul_eq_mul, mul_comm]

/-- Too many struts cannot be balanced. -/
theorem gaussTerm_eq_zero [Fintype ι] (Λ : Matrix ι ι R) {m : ℕ}
    (hm : n * Fintype.card ι < m) (c : L → ι) : gaussTerm φ δ n Λ m c = 0 := by
  refine LinearMap.ext fun u => ?_
  rw [gaussTerm_apply, LinearMap.zero_apply]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [balancedSum_of_not_isBalanced, smul_zero]
  intro h
  have := card_of_isBalanced h
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at this
  rw [mul_assoc] at this
  omega

/-- The value against the Gaussian, from any long enough range. -/
theorem gaussValue_eq_sum_range [Algebra ℚ R] [Fintype ι] (Λ : Matrix ι ι R) (c : L → ι)
    (u : LeggedSpace R L) {N : ℕ} (hN : n * Fintype.card ι + 1 ≤ N) :
    gaussValue φ δ n Λ c u = ∑ m ∈ Finset.range N, gaussCoeff R m • gaussTerm φ δ n Λ m c u := by
  rw [gaussValue, LinearMap.sum_apply]
  refine (Finset.sum_subset (Finset.range_subset_range.2 hN) fun m _ hm => ?_)
  rw [Finset.mem_range, not_lt] at hm
  rw [gaussTerm_eq_zero φ δ n Λ (by omega), smul_zero, LinearMap.zero_apply]

section Parts

variable [DecidableEq L] [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- The names of the legs after joining two legs of the first of two graphs. -/
def restLeft {A : Type} {ℓ y : L} (_h : ℓ ≠ y) :
    {l : L // l ≠ ℓ ∧ l ≠ y} ⊕ A ≃ {l : L ⊕ A // l ≠ .inl ℓ ∧ l ≠ .inl y} where
  toFun := Sum.elim (fun l => ⟨.inl l, by simpa using l.2⟩) fun a => ⟨.inr a, by simp⟩
  invFun x := match x with
    | ⟨.inl l, hl⟩ => .inl ⟨l, by simpa using hl⟩
    | ⟨.inr a, _⟩ => .inr a
  left_inv := by rintro (l | a) <;> rfl
  right_inv := by rintro ⟨l | a, hl⟩ <;> rfl

/-- Joining two legs of the first of two disjoint graphs leaves the second. -/
theorem joinPair_unionCls_left {A : Type} [Fintype A] [DecidableEq A] (u : LeggedSpace R L)
    (v : LeggedSpace R A) {ℓ y : L} (h : ℓ ≠ y) :
    joinPair δ (Sum.inl_injective.ne h : (Sum.inl ℓ : L ⊕ A) ≠ .inl y) (unionCls R u v) =
      mapLegsCls R (restLeft h) (unionCls R (joinPair δ h u) v) := by
  rw [joinPair, joinPair, LinearMap.comp_apply, LinearMap.comp_apply, unionCls_joinLegsCls,
    unionCls_mapLegsCls_left, mapLegsCls_trans,
    ← joinLegsCls_mapLegsCls δ swap_two_involutive swap_two_ne swap_two_involutive swap_two_ne
      (Equiv.refl (Fin 2)) (restLeft h) (fun _ => rfl), mapLegsCls_trans]
  refine congrArg _ (LinearMap.congr_fun (congrArg (mapLegsCls R) (Equiv.ext fun l => ?_)) _)
  rw [Equiv.symm_apply_eq]
  rcases l with l | a
  · obtain ⟨z, rfl⟩ := (pairFirst h).surjective l
    simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Equiv.symm_apply_apply]
    rcases z with i | z
    · fin_cases i <;> rfl
    · rfl
  · rfl

variable {φ δ n}

omit [Fintype ι] in
/-- The terms of integration by parts with a fixed colouring of `m + 1` struts, or of none. -/
theorem sum_partner_eq_zero
    (hφ : ∀ (J : Type) [Fintype J], Fintype.card J = 2 * n + 2 →
      ∀ v : LeggedSpace R (J ⊕ Empty), φ (joinAllPairings R J Empty δ v) = 0)
    (c : L → ι) (ℓ : L) (b : ι) (u : LeggedSpace R L) {m : ℕ} (p : Fin m → ι × ι) :
    (∑ y : {y : L // ℓ ≠ y ∧ c y = b},
        balancedSum φ δ n (Sum.elim (fun l : {l : L // l ≠ ℓ ∧ l ≠ (y : L)} => c l) (strutColour p))
          (unionCls R (joinPair δ y.2.1 u) (cls R (struts m)))) +
      ∑ x : Fin m × Fin 2, (if strutColour p x = b then
        balancedSum φ δ n
          (fun l : {l : L ⊕ Fin m × Fin 2 // l ≠ .inl ℓ ∧ l ≠ .inr x} =>
            Sum.elim c (strutColour p) (l : L ⊕ Fin m × Fin 2))
          (joinPair δ Sum.inl_ne_inr (unionCls R u (cls R (struts m)))) else 0) = 0 := by
  classical
  set C : L ⊕ Fin m × Fin 2 → ι := Sum.elim (Function.update c ℓ b) (strutColour p)
  set U := unionCls R u (cls R (struts m))
  have hC : C (.inl ℓ) = b := Function.update_self _ _ _
  have hrest : ∀ {x : L ⊕ Fin m × Fin 2} (l : {l // l ≠ Sum.inl ℓ ∧ l ≠ x}),
      C l = Sum.elim c (strutColour p) (l : L ⊕ Fin m × Fin 2) := by
    rintro x ⟨l | l, hl, -⟩
    · exact Function.update_of_ne (fun e => hl (congrArg _ e)) _ _
    · rfl
  by_cases hex : IsExcess n b C
  · have hb : Fintype.card {l // C l = b} = 2 * n + 2 := by
      rw [← Nat.card_eq_fintype_card, hex b, if_pos rfl]
    have h0 := colourSum_eq_zero φ δ hφ C hb U
    rw [colourSum_eq_sum_partner φ δ C (.inl ℓ), hC] at h0
    let e : {y : L // ℓ ≠ y ∧ c y = b} ⊕ {x : Fin m × Fin 2 // strutColour p x = b} ≃
        {x : L ⊕ Fin m × Fin 2 // Sum.inl ℓ ≠ x ∧ C x = b} :=
      { toFun := Sum.elim
          (fun y => ⟨.inl y, Sum.inl_injective.ne y.2.1,
            (Function.update_of_ne y.2.1.symm _ _).trans y.2.2⟩)
          fun x => ⟨.inr x, Sum.inl_ne_inr, x.2⟩
        invFun := fun x => match x with
          | ⟨.inl y, hy⟩ => .inl ⟨y, fun e => hy.1 (congrArg _ e), by
              have hne : y ≠ ℓ := fun e => hy.1 (congrArg _ e.symm)
              exact (Function.update_of_ne hne _ _).symm.trans hy.2⟩
          | ⟨.inr x, hx⟩ => .inr ⟨x, hx.2⟩
        left_inv := by rintro (y | x) <;> rfl
        right_inv := by rintro ⟨y | x, hx⟩ <;> rfl }
    rw [← e.sum_comp, Fintype.sum_sum_type] at h0
    refine Eq.trans (congrArg₂ (· + ·) (Finset.sum_congr rfl fun y _ => ?_) ?_) h0
    · have hy : C (.inl y) = b := (Function.update_of_ne y.2.1.symm _ _).trans y.2.2
      have hbal := (isBalanced_rest_iff (Sum.inl_injective.ne y.2.1 :
        (Sum.inl ℓ : L ⊕ Fin m × Fin 2) ≠ .inl (y : L)) hC hy).2 hex
      have hcol : ∀ l, C (restLeft y.2.1 l : L ⊕ Fin m × Fin 2) =
          Sum.elim (fun l : {l : L // l ≠ ℓ ∧ l ≠ (y : L)} => c l) (strutColour p) l := by
        rintro (l | x)
        · exact Function.update_of_ne l.2.1 _ _
        · rfl
      rw [← balancedSum_mapLegsCls φ δ n (restLeft y.2.1)
          (c' := fun l : {l : L ⊕ Fin m × Fin 2 // l ≠ .inl ℓ ∧ l ≠ .inl (y : L)} => C l) hcol,
        ← joinPair_unionCls_left, balancedSum_of_isBalanced φ δ hbal]
      rfl
    · rw [← Finset.sum_filter, Finset.sum_subtype (p := fun x => strutColour p x = b) _ (fun x => by simp)]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hbal := (isBalanced_rest_iff (Sum.inl_ne_inr :
        (Sum.inl ℓ : L ⊕ Fin m × Fin 2) ≠ .inr (x : Fin m × Fin 2)) hC x.2).2 hex
      rw [show (fun l : {l : L ⊕ Fin m × Fin 2 // l ≠ .inl ℓ ∧ l ≠ .inr (x : Fin m × Fin 2)} =>
          Sum.elim c (strutColour p) (l : L ⊕ Fin m × Fin 2)) = fun l => C l.1 from
          funext fun l => (hrest l).symm, balancedSum_of_isBalanced φ δ hbal]
      rfl
  · rw [Finset.sum_eq_zero fun y _ => ?_, Finset.sum_eq_zero fun x _ => ?_, add_zero]
    · split_ifs with hx
      · refine balancedSum_of_not_isBalanced φ δ ?_ _
        rw [show (fun l : {l : L ⊕ Fin m × Fin 2 // l ≠ .inl ℓ ∧ l ≠ .inr x} =>
            Sum.elim c (strutColour p) (l : L ⊕ Fin m × Fin 2)) = fun l => C l.1 from
            funext fun l => (hrest l).symm]
        exact fun h => hex ((isBalanced_rest_iff Sum.inl_ne_inr hC hx).1 h)
      · rfl
    · have hy : C (.inl y) = b := (Function.update_of_ne y.2.1.symm _ _).trans y.2.2
      refine balancedSum_of_not_isBalanced φ δ ?_ _
      rw [← isBalanced_congr (c' := fun l : {l : L ⊕ Fin m × Fin 2 //
          l ≠ .inl ℓ ∧ l ≠ .inl (y : L)} => C l) (restLeft y.2.1) (by
        rintro (l | x)
        · exact Function.update_of_ne l.2.1 _ _
        · rfl)]
      exact fun h => hex ((isBalanced_rest_iff (Sum.inl_injective.ne y.2.1) hC hy).1 h)

/-- The strut terms of integration by parts, collected by the colour of the other end. -/
theorem sum_strut_partner {Λ : Matrix ι ι R} (hΛ : Λ.IsSymm) (c : L → ι) (ℓ : L) (b : ι)
    (u : LeggedSpace R L) (m : ℕ) :
    (∑ p : Fin (m + 1) → ι × ι, (∏ j, Λ (p j).1 (p j).2) •
      ∑ x : Fin (m + 1) × Fin 2, (if strutColour p x = b then
        balancedSum φ δ n
          (fun l : {l : L ⊕ Fin (m + 1) × Fin 2 // l ≠ .inl ℓ ∧ l ≠ .inr x} =>
            Sum.elim c (strutColour p) (l : L ⊕ Fin (m + 1) × Fin 2))
          (joinPair δ Sum.inl_ne_inr (unionCls R u (cls R (struts (m + 1))))) else 0)) =
      (2 * (m + 1 : ℕ) : R) •
        ∑ y, Λ b y • gaussTerm φ δ n Λ m (Function.update c ℓ y) u := by
  set G := fun (y : ι) (p : Fin m → ι × ι) =>
    balancedSum φ δ n (Sum.elim (Function.update c ℓ y) (strutColour p))
      (unionCls R u (cls R (struts m)))
  have hterm : ∀ (p : Fin (m + 1) → ι × ι) (j : Fin (m + 1)) (k : Fin 2),
      balancedSum φ δ n
        (fun l : {l : L ⊕ Fin (m + 1) × Fin 2 // l ≠ .inl ℓ ∧ l ≠ .inr (j, k)} =>
          Sum.elim c (strutColour p) (l : L ⊕ Fin (m + 1) × Fin 2))
        (joinPair δ Sum.inl_ne_inr (unionCls R u (cls R (struts (m + 1))))) =
      G (strutColour p (j, Equiv.swap 0 1 k)) (fun i => p (j.succAbove i)) := by
    intro p j k
    rw [joinPair_unionCls_struts]
    refine balancedSum_mapLegsCls φ δ n (strutsRename ℓ j k) ?_ _
    rintro (l | ⟨i, i'⟩)
    · by_cases hl : l = ℓ
      · subst hl
        rw [strutsRename_self]
        simp
      · rw [strutsRename_of_ne j k hl]
        simp [hl]
    · rw [strutsRename_inr]
      rfl
  have hfix : ∀ (j : Fin (m + 1)) (k : Fin 2),
      (∑ p : Fin (m + 1) → ι × ι, (∏ i, Λ (p i).1 (p i).2) •
        if strutColour p (j, k) = b then
          G (strutColour p (j, Equiv.swap 0 1 k)) (fun i => p (j.succAbove i)) else 0) =
        ∑ y, Λ b y • gaussTerm φ δ n Λ m (Function.update c ℓ y) u := by
    intro j k
    rw [← (Fin.insertNthEquiv (fun _ => ι × ι) j).sum_comp, Fintype.sum_prod_type]
    have hval : ∀ (q : ι × ι) (p' : Fin m → ι × ι),
        (∏ i, Λ (Fin.insertNthEquiv (fun _ => ι × ι) j (q, p') i).1
          (Fin.insertNthEquiv (fun _ => ι × ι) j (q, p') i).2) =
          Λ q.1 q.2 * ∏ i, Λ (p' i).1 (p' i).2 := by
      intro q p'
      rw [Fin.prod_univ_succAbove _ j]
      simp [Fin.insertNthEquiv]
    simp only [hval]
    simp only [strutColour, Fin.insertNthEquiv, Equiv.coe_fn_mk, Fin.insertNth_apply_same,
      Fin.insertNth_apply_succAbove, gaussTerm_apply, Finset.smul_sum, smul_smul]
    rw [Fintype.sum_prod_type]
    fin_cases k
    · rw [Finset.sum_eq_single b]
      · refine Finset.sum_congr rfl fun y _ => ?_
        exact Finset.sum_congr rfl fun p' _ => by
          simp only [Fin.isValue, Fin.zero_eta, Equiv.swap_apply_left, one_ne_zero, ↓reduceIte]
          rfl
      · exact fun a _ ha => Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun p' _ => by
          simp only [Fin.isValue, Fin.zero_eta, ↓reduceIte, if_neg ha, smul_zero]
      · simp
    · rw [Finset.sum_comm, Finset.sum_eq_single b]
      · refine Finset.sum_congr rfl fun y _ => ?_
        exact Finset.sum_congr rfl fun p' _ => by
          simp only [Fin.isValue, Fin.mk_one, Equiv.swap_apply_right, one_ne_zero, ↓reduceIte,
            hΛ.apply b y]
          rfl
      · exact fun a _ ha => Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun p' _ => by
          simp only [Fin.isValue, Fin.mk_one, one_ne_zero, ↓reduceIte, if_neg ha, smul_zero]
      · simp
  simp only [Finset.smul_sum (r := (∏ _j, _ : R))]
  rw [Finset.sum_comm, Fintype.sum_prod_type,
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
      (Finset.sum_congr rfl fun p _ => by rw [hterm]).trans (hfix j k)]
  rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ, Fintype.card_fin,
    Fintype.card_fin, smul_smul, ← Nat.cast_smul_eq_nsmul R, mul_comm]
  push_cast
  rfl

variable [Algebra ℚ R] in
/-- Integration by parts: a leg `ℓ` glued into the quadratic form at the colour `b`, plus all ways
of joining it to another leg coloured `b`, integrates to zero. -/
theorem gaussValue_by_parts
    (hφ : ∀ (J : Type) [Fintype J], Fintype.card J = 2 * n + 2 →
      ∀ v : LeggedSpace R (J ⊕ Empty), φ (joinAllPairings R J Empty δ v) = 0)
    {Λ : Matrix ι ι R} (hΛ : Λ.IsSymm) (c : L → ι) (ℓ : L) (b : ι) (u : LeggedSpace R L) :
    (∑ y, Λ b y • gaussValue φ δ n Λ (Function.update c ℓ y) u) +
      ∑ y : {y : L // ℓ ≠ y ∧ c y = b},
        gaussValue φ δ n Λ (fun l : {l : L // l ≠ ℓ ∧ l ≠ (y : L)} => c l)
          (joinPair δ y.2.1 u) = 0 := by
  set N := n * Fintype.card ι + 1
  set T := fun m => ∑ y : {y : L // ℓ ≠ y ∧ c y = b},
    gaussTerm φ δ n Λ m (fun l : {l : L // l ≠ ℓ ∧ l ≠ (y : L)} => c l) (joinPair δ y.2.1 u)
  set S := fun m => ∑ y, Λ b y • gaussTerm φ δ n Λ m (Function.update c ℓ y) u
  have h0 : T 0 = 0 := by
    simp only [T, gaussTerm_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun p _ => ?_
    have h := sum_partner_eq_zero (n := n) hφ c ℓ b u p
    simp only [Finset.univ_eq_empty (α := Fin 0 × Fin 2), Finset.sum_empty, add_zero] at h
    rw [← Finset.smul_sum, h, smul_zero]
  have hsucc : ∀ m, T (m + 1) + (2 * (m + 1 : ℕ) : R) • S m = 0 := by
    intro m
    simp only [T, S, gaussTerm_apply (m := m + 1)]
    rw [← sum_strut_partner hΛ c ℓ b u m, Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [← Finset.smul_sum, ← smul_add, sum_partner_eq_zero hφ c ℓ b u p, smul_zero]
  have hA : (∑ y, Λ b y • gaussValue φ δ n Λ (Function.update c ℓ y) u) =
      ∑ m ∈ Finset.range N, gaussCoeff R m • S m := by
    simp only [gaussValue, LinearMap.sum_apply, LinearMap.smul_apply, S, Finset.smul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun y _ => smul_comm _ _ _
  have hB : (∑ y : {y : L // ℓ ≠ y ∧ c y = b},
        gaussValue φ δ n Λ (fun l : {l : L // l ≠ ℓ ∧ l ≠ (y : L)} => c l)
          (joinPair δ y.2.1 u)) =
      ∑ m ∈ Finset.range (N + 1), gaussCoeff R m • T m := by
    rw [Finset.sum_congr rfl fun y _ => gaussValue_eq_sum_range φ δ n Λ _ _ (N := N + 1)
      (Nat.le_succ _), Finset.sum_comm]
    simp only [T, Finset.smul_sum]
  rw [hA, hB, Finset.sum_range_succ' (fun m => gaussCoeff R m • T m), h0, smul_zero, add_zero,
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [← gaussCoeff_succ m, ← smul_smul, ← smul_add, add_comm ((2 * (m + 1 : ℕ) : R) • S m),
    hsucc, smul_zero]

end Parts

end Canon.FiniteType.LeggedGraph

end

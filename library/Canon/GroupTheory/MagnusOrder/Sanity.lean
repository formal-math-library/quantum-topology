import Canon.GroupTheory.MagnusOrder
import Canon.Lemmas.RingTheory.FreeSeriesCoeff

/-!
# Tests for the Magnus ordering of a free group

Values on generators, their powers and products of two generators, the comparison of `x ^ 2` with
one of its conjugates and of `1` with a commutator, the precedence of degree over the lexicographic
order, and the laws of a bi-ordering: strict, total and invariant on both sides.
-/

namespace FreeGroup.MagnusLT.Sanity

open GradedCompletion FreeAlgebra

variable {X : Type*}

/-! ### Coefficients -/


theorem coeff_mul (w : List X) (u v : FreeGroup X) :
    wordCoeff ℤ w (magnus ℤ X (u * v)).val =
      ∑ i ∈ Finset.range (w.length + 1),
        wordCoeff ℤ (w.take i) (magnus ℤ X u).val * wordCoeff ℤ (w.drop i) (magnus ℤ X v).val := by
  rw [_root_.map_mul, Units.val_mul]
  exact wordCoeffL_mul (R := ℤ) (FreeMonoid.ofList w) _ _

theorem coeff_nil (u : FreeGroup X) : wordCoeff ℤ [] (magnus ℤ X u).val = 1 := by
  have h := component_zero_magnusAlg ℤ X (MonoidAlgebra.single u 1)
  erw [magnusAlg_single, GroupAlgebra.aug_single, one_smul, _root_.map_one] at h
  rw [wordCoeff, List.length_nil, h, repr_one_nil]

theorem coeff_one_cons (a : X) (w : List X) :
    wordCoeff ℤ (a :: w) (magnus ℤ X 1).val = 0 := by
  rw [_root_.map_one, Units.val_one, wordCoeff, component_one, List.length_cons,
    if_neg (Nat.succ_ne_zero _), map_zero, Finsupp.zero_apply]

theorem coeff_of_mul [DecidableEq X] (x a : X) (w : List X) (u : FreeGroup X) :
    wordCoeff ℤ (a :: w) (magnus ℤ X (of x * u)).val =
      wordCoeff ℤ (a :: w) (magnus ℤ X u).val +
        if a = x then wordCoeff ℤ w (magnus ℤ X u).val else 0 := by
  rw [_root_.map_mul, Units.val_mul]
  split_ifs with h
  · subst h
    exact wordCoeff_magnus_of_mul_cons a w _
  · rw [wordCoeff_magnus_of_mul_of_ne x (a :: w) (fun r hr => h (List.cons.inj hr).1), add_zero]

theorem coeff_of [DecidableEq X] (x a : X) (w : List X) :
    wordCoeff ℤ (a :: w) (magnus ℤ X (of x)).val = if a = x ∧ w = [] then 1 else 0 := by
  rw [← mul_one (of x), coeff_of_mul, coeff_one_cons, zero_add]
  cases w with
  | nil => simp [-_root_.map_mul, -_root_.map_one, -_root_.map_zpow, coeff_nil]
  | cons b r => simp [-_root_.map_mul, -_root_.map_one, -_root_.map_zpow, coeff_one_cons]

theorem coeff_singleton_mul (a : X) (u v : FreeGroup X) :
    wordCoeff ℤ [a] (magnus ℤ X (u * v)).val =
      wordCoeff ℤ [a] (magnus ℤ X u).val + wordCoeff ℤ [a] (magnus ℤ X v).val := by
  rw [coeff_mul]
  simp [Finset.sum_range_succ, coeff_nil, add_comm]

theorem coeff_pair_mul (a b : X) (u v : FreeGroup X) :
    wordCoeff ℤ [a, b] (magnus ℤ X (u * v)).val =
      wordCoeff ℤ [a, b] (magnus ℤ X u).val + wordCoeff ℤ [a, b] (magnus ℤ X v).val +
        wordCoeff ℤ [a] (magnus ℤ X u).val * wordCoeff ℤ [b] (magnus ℤ X v).val := by
  rw [coeff_mul]
  simp [Finset.sum_range_succ, coeff_nil]
  ring

theorem coeff_singleton_zpow [DecidableEq X] (a x : X) (p : ℤ) :
    wordCoeff ℤ [a] (magnus ℤ X (of x ^ p)).val = if a = x then p else 0 := by
  induction p using Int.induction_on with
  | zero => simp only [zpow_zero, coeff_one_cons, ite_self]
  | succ p ih =>
    rw [zpow_add_one, coeff_singleton_mul, ih, coeff_of]
    split_ifs <;> simp_all
  | pred p ih =>
    have h := coeff_singleton_mul a (of x ^ (-(p : ℤ) - 1)) (of x)
    rw [← zpow_add_one, sub_add_cancel, ih, coeff_of] at h
    split_ifs at h ⊢ with h1 h2 <;> first | omega | (simp at *; omega) | tauto

variable [LinearOrder X]

theorem eq_nil_or_singleton {a : X} {w : List X} (h : List.Shortlex (· < ·) w [a]) :
    w = [] ∨ ∃ b, b < a ∧ w = [b] := by
  rcases List.shortlex_def.mp h with h | ⟨hl, h⟩
  · exact Or.inl (List.length_eq_zero_iff.mp (by simpa using h))
  · obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hl
    exact Or.inr ⟨b, by simpa using h, rfl⟩

/-! ### Values -/

/-- Value: of two generators the one with the greater subscript is the smaller, for the first
monomial at which `1 + X_x` and `1 + X_y` differ is `X_x`. -/
theorem of_lt_of {x y : X} (h : x < y) : MagnusLT (of y) (of x) := by
  classical
  refine ⟨[x], fun w hw => ?_, ?_⟩
  · rcases eq_nil_or_singleton hw with rfl | ⟨b, hb, rfl⟩
    · simp [coeff_nil]
    · simp [coeff_of, hb.ne, (hb.trans h).ne]
  · simp [coeff_of, h.ne]

/-- Value: powers of a generator are ordered as their exponents, negative ones included. -/
theorem zpow_lt_zpow {x : X} {p q : ℤ} (h : p < q) : MagnusLT (of x ^ p) (of x ^ q) := by
  classical
  refine ⟨[x], fun w hw => ?_, ?_⟩
  · rcases eq_nil_or_singleton hw with rfl | ⟨b, hb, rfl⟩
    · simp [-_root_.map_mul, -_root_.map_one, -_root_.map_zpow, coeff_nil]
    · simp [-_root_.map_mul, -_root_.map_one, -_root_.map_zpow, coeff_singleton_zpow, hb.ne]
  · simpa [-_root_.map_mul, -_root_.map_zpow, coeff_singleton_zpow] using h

/-- Value: `x_i ^ (-1) < 1 < x_i`. -/
theorem inv_lt_one_lt (x : X) : MagnusLT (of x)⁻¹ 1 ∧ MagnusLT 1 (of x) :=
  ⟨by simpa using zpow_lt_zpow (x := x) (show (-1 : ℤ) < 0 by norm_num),
    by simpa using zpow_lt_zpow (x := x) (show (0 : ℤ) < 1 by norm_num)⟩

theorem pair_cases {w : List (Fin 2)} (h : List.Shortlex (· < ·) w [0, 1]) :
    w = [] ∨ w = [0] ∨ w = [1] ∨ w = [0, 0] := by
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, r⟩⟩⟩
  · simp
  · fin_cases a <;> simp
  · rcases List.shortlex_def.mp h with h | ⟨-, h⟩
    · simp at h
    · fin_cases a <;> fin_cases b <;> first
        | (simp; done)
        | (cases h <;> simp_all)
  · rcases List.shortlex_def.mp h with h | ⟨h, -⟩ <;> simp at h

/-- Value, from the source: `x_2 ^ 2 < x_1 * x_2 ^ 2 * x_1⁻¹`; the first monomial at which the
expansions differ is `X_1 X_2`, with the coefficients `0` and `2`. -/
theorem sq_lt_conj :
    MagnusLT (of (1 : Fin 2) * of 1) (of 0 * (of 1 * of 1) * (of 0)⁻¹) := by
  set c : FreeGroup (Fin 2) := of 0 * (of 1 * of 1) * (of 0)⁻¹ with hc
  have h : c * of 0 = of 0 * (of 1 * of 1) := by rw [hc]; group
  have h1 (a : Fin 2) : wordCoeff ℤ [a] (magnus ℤ (Fin 2) c).val =
      if a = 1 then 2 else 0 := by
    have e := congrArg (fun g => wordCoeff ℤ [a] (magnus ℤ (Fin 2) g).val) h
    simp only [coeff_singleton_mul, coeff_of] at e
    fin_cases a <;> simp_all
  have h00 : wordCoeff ℤ [0, 0] (magnus ℤ (Fin 2) c).val = 0 := by
    have e := congrArg (fun g => wordCoeff ℤ [0, 0] (magnus ℤ (Fin 2) g).val) h
    simpa [-_root_.map_mul, -_root_.map_zpow, coeff_pair_mul, coeff_singleton_mul, coeff_of, h1] using e
  have h01 : wordCoeff ℤ [0, 1] (magnus ℤ (Fin 2) c).val = 2 := by
    have e := congrArg (fun g => wordCoeff ℤ [0, 1] (magnus ℤ (Fin 2) g).val) h
    simpa [-_root_.map_mul, -_root_.map_zpow, coeff_pair_mul, coeff_singleton_mul, coeff_of, h1] using e
  refine ⟨[0, 1], fun w hw => ?_, ?_⟩
  · rcases pair_cases hw with rfl | rfl | rfl | rfl <;>
      simp [-_root_.map_mul, -_root_.map_one, -_root_.map_zpow, coeff_nil, coeff_singleton_mul, coeff_pair_mul, coeff_of, h1, h00]
  · simp [-_root_.map_mul, -_root_.map_one, -_root_.map_zpow, coeff_pair_mul, coeff_of, h01]

/-- Value: `x_2 * x_1 < x_1 * x_2`, for the monomial `X_1 X_2` comes before `X_2 X_1`. -/
theorem mul_swap_lt : MagnusLT (of (1 : Fin 2) * of 0) (of 0 * of 1) := by
  refine ⟨[0, 1], fun w hw => ?_, ?_⟩
  · rcases pair_cases hw with rfl | rfl | rfl | rfl <;>
      simp [-_root_.map_mul, -_root_.map_one, -_root_.map_zpow, coeff_nil, coeff_singleton_mul, coeff_pair_mul, coeff_of]
  · simp [-_root_.map_mul, -_root_.map_one, -_root_.map_zpow, coeff_pair_mul, coeff_of]

/-- Value: degree comes before the subscripts: `x_1 * x_2 < x_2 ^ 2 * x_1`, for they differ at
`X_2`, although the coefficient of `X_1 X_2` is greater in the first. -/
theorem degree_first : MagnusLT (of (0 : Fin 2) * of 1) (of 1 * (of 1 * of 0)) := by
  refine ⟨[1], fun w hw => ?_, ?_⟩
  · rcases eq_nil_or_singleton hw with rfl | ⟨b, hb, rfl⟩
    · simp [-_root_.map_mul, -_root_.map_one, -_root_.map_zpow, coeff_nil]
    · obtain rfl : b = 0 := by fin_cases b <;> simp_all
      simp [-_root_.map_mul, -_root_.map_one, -_root_.map_zpow, coeff_singleton_mul, coeff_of]
  · simp [-_root_.map_mul, -_root_.map_one, -_root_.map_zpow, coeff_singleton_mul, coeff_of]

/-- The four coefficients up to `X_1 X_2` of an element `c` with `c * v = u`, for two elements whose
coefficients are known. -/
theorem coeff_of_mul_eq {u v c : FreeGroup (Fin 2)} (h : c * v = u) (a b : Fin 2) :
    wordCoeff ℤ [a] (magnus ℤ (Fin 2) c).val =
        wordCoeff ℤ [a] (magnus ℤ (Fin 2) u).val - wordCoeff ℤ [a] (magnus ℤ (Fin 2) v).val ∧
      wordCoeff ℤ [a, b] (magnus ℤ (Fin 2) c).val =
        wordCoeff ℤ [a, b] (magnus ℤ (Fin 2) u).val - wordCoeff ℤ [a, b] (magnus ℤ (Fin 2) v).val -
          (wordCoeff ℤ [a] (magnus ℤ (Fin 2) u).val - wordCoeff ℤ [a] (magnus ℤ (Fin 2) v).val) *
            wordCoeff ℤ [b] (magnus ℤ (Fin 2) v).val := by
  subst h
  rw [coeff_singleton_mul, coeff_pair_mul]
  constructor <;> ring

/-- Value, from the source: `1 < [x_1, x_2]`, for the first monomial at which they differ is
`X_1 X_2`, with the coefficient `1` in the commutator. -/
theorem one_lt_commutator :
    MagnusLT 1 (of (0 : Fin 2) * of 1 * (of 0)⁻¹ * (of 1)⁻¹) := by
  set c : FreeGroup (Fin 2) := of 0 * of 1 * (of 0)⁻¹ * (of 1)⁻¹ with hc
  have h : c * (of 1 * of 0) = of 0 * of 1 := by rw [hc]; group
  refine ⟨[0, 1], fun w hw => ?_, ?_⟩
  · rcases pair_cases hw with rfl | rfl | rfl | rfl
    · rw [coeff_nil, coeff_nil]
    · rw [coeff_one_cons, (coeff_of_mul_eq h 0 0).1]
      simp [-_root_.map_mul, coeff_singleton_mul, coeff_of]
    · rw [coeff_one_cons, (coeff_of_mul_eq h 1 0).1]
      simp [-_root_.map_mul, coeff_singleton_mul, coeff_of]
    · rw [coeff_one_cons, (coeff_of_mul_eq h 0 0).2]
      simp [-_root_.map_mul, coeff_singleton_mul, coeff_pair_mul, coeff_of]
  · rw [coeff_one_cons, (coeff_of_mul_eq h 0 1).2]
    simp [-_root_.map_mul, coeff_singleton_mul, coeff_pair_mul, coeff_of]

/-- Value, from the source's exercise: `x_2 * x_1 * x_2⁻¹ < x_1 < x_2⁻¹ * x_1 * x_2`. -/
theorem conj_lt_lt_conj :
    MagnusLT (of (1 : Fin 2) * of 0 * (of 1)⁻¹) (of 0) ∧
      MagnusLT (of 0) ((of (1 : Fin 2))⁻¹ * of 0 * of 1) := by
  constructor
  · set c : FreeGroup (Fin 2) := of 1 * of 0 * (of 1)⁻¹ with hc
    have h : c * of 1 = of 1 * of 0 := by rw [hc]; group
    refine ⟨[0, 1], fun w hw => ?_, ?_⟩
    · rcases pair_cases hw with rfl | rfl | rfl | rfl
      · rw [coeff_nil, coeff_nil]
      · rw [(coeff_of_mul_eq h 0 0).1]
        simp [-_root_.map_mul, coeff_singleton_mul, coeff_of]
      · rw [(coeff_of_mul_eq h 1 0).1]
        simp [-_root_.map_mul, coeff_singleton_mul, coeff_of]
      · rw [(coeff_of_mul_eq h 0 0).2]
        simp [-_root_.map_mul, coeff_singleton_mul, coeff_pair_mul, coeff_of]
    · rw [(coeff_of_mul_eq h 0 1).2]
      simp [-_root_.map_mul, coeff_singleton_mul, coeff_pair_mul, coeff_of]
  · set c : FreeGroup (Fin 2) := (of 1)⁻¹ * of 0 * of 1 with hc
    have h : of 1 * c = of 0 * of 1 := by rw [hc]; group
    have h1 (a : Fin 2) := congrArg (fun g => wordCoeff ℤ [a] (magnus ℤ (Fin 2) g).val) h
    have h2 (a b : Fin 2) := congrArg (fun g => wordCoeff ℤ [a, b] (magnus ℤ (Fin 2) g).val) h
    simp only [coeff_singleton_mul, coeff_pair_mul, coeff_of] at h1 h2
    refine ⟨[0, 1], fun w hw => ?_, ?_⟩
    · rcases pair_cases hw with rfl | rfl | rfl | rfl
      · rw [coeff_nil, coeff_nil]
      · have e := h1 0
        simp [coeff_of] at e ⊢
        omega
      · have e := h1 1
        simp [coeff_of] at e ⊢
        omega
      · have e := h1 0
        have e' := h2 0 0
        simp [coeff_of] at e e' ⊢
        omega
    · have e := h1 1
      have e' := h2 0 1
      simp [coeff_of] at e e' ⊢
      omega

/-! ### The laws of a bi-ordering -/

/-- Property: no element precedes itself. -/
theorem irrefl (u : FreeGroup X) : ¬ MagnusLT u u := fun ⟨_, _, h⟩ => lt_irrefl _ h

/-- Property: the ordering is transitive. -/
theorem trans {u v t : FreeGroup X} (h : MagnusLT u v) (h' : MagnusLT v t) : MagnusLT u t := by
  obtain ⟨a, ha, ha'⟩ := h
  obtain ⟨b, hb, hb'⟩ := h'
  have tr : ∀ {p q r : List X}, List.Shortlex (· < ·) p q → List.Shortlex (· < ·) q r →
      List.Shortlex (· < ·) p r := by
    intro p q r hpq hqr
    rw [List.shortlex_def] at *
    rcases hpq with hpq | ⟨e, hpq⟩ <;> rcases hqr with hqr | ⟨e', hqr⟩
    · exact Or.inl (hpq.trans hqr)
    · exact Or.inl (e' ▸ hpq)
    · exact Or.inl (e ▸ hqr)
    · exact Or.inr ⟨e.trans e', lt_trans (α := List X) hpq hqr⟩
  rcases trichotomous_of (List.Shortlex (α := X) (· < ·)) a b with hab | rfl | hba
  · exact ⟨a, fun w hw => (ha w hw).trans (hb w (tr hw hab)), (hb a hab) ▸ ha'⟩
  · exact ⟨a, fun w hw => (ha w hw).trans (hb w hw), ha'.trans hb'⟩
  · exact ⟨b, fun w hw => (ha w (tr hw hba)).trans (hb w hw), (ha b hba).symm ▸ hb'⟩

/-- Property: of two distinct elements one precedes the other. -/
theorem total {u v : FreeGroup X} (h : u ≠ v) : MagnusLT u v ∨ MagnusLT v u := by
  classical
  have hex : ∃ d, component (gradedPart ℤ X) d (magnus ℤ X u).val ≠
      component (gradedPart ℤ X) d (magnus ℤ X v).val := by
    by_contra hc
    push Not at hc
    exact h (magnus_injective ℤ X (Units.ext (GradedCompletion.ext hc)))
  let d := Nat.find hex
  let f := (basisFreeMonoid ℤ X).repr (component (gradedPart ℤ X) d (magnus ℤ X u).val -
    component (gradedPart ℤ X) d (magnus ℤ X v).val)
  have hf : f.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff, ne_eq, LinearEquiv.map_eq_zero_iff, sub_eq_zero]
    exact Nat.find_spec hex
  let S : Finset (List X) := f.support.map ⟨FreeMonoid.toList, fun _ _ e => e⟩
  have hS : S.Nonempty := hf.map
  let w := S.min' hS
  have hwS : f (FreeMonoid.ofList w) ≠ 0 := by
    obtain ⟨z, hz, hzw⟩ := Finset.mem_map.mp (S.min'_mem hS)
    rw [show FreeMonoid.ofList w = z from hzw.symm]
    exact Finsupp.mem_support_iff.mp hz
  have hlen : w.length = d := by
    by_contra hne
    apply hwS
    simp only [f, map_sub, Finsupp.sub_apply]
    rw [repr_component_eq_zero (w := FreeMonoid.ofList w) hne,
      repr_component_eq_zero (w := FreeMonoid.ofList w) hne, sub_zero]
  have hlow : ∀ w' : List X, List.Shortlex (· < ·) w' w →
      wordCoeff ℤ w' (magnus ℤ X u).val = wordCoeff ℤ w' (magnus ℤ X v).val := by
    intro w' hw'
    rcases List.shortlex_def.mp hw' with hl | ⟨hl, hlx⟩
    · have hd : w'.length < d := by omega
      rw [wordCoeff, wordCoeff, not_not.mp (Nat.find_min hex hd)]
    · by_contra hne
      have hm : w' ∈ S := Finset.mem_map.mpr ⟨FreeMonoid.ofList w', Finsupp.mem_support_iff.mpr (by
        simpa [f, sub_eq_zero, wordCoeff, hl.trans hlen] using hne), rfl⟩
      exact absurd (S.min'_le w' hm) (not_le.mpr hlx)
  have hne : wordCoeff ℤ w (magnus ℤ X u).val ≠ wordCoeff ℤ w (magnus ℤ X v).val := fun e => by
    apply hwS
    simpa [f, sub_eq_zero, wordCoeff, hlen] using e
  rcases hne.lt_or_gt with hlt | hlt
  · exact Or.inl ⟨w, hlow, hlt⟩
  · exact Or.inr ⟨w, fun w' hw' => (hlow w' hw').symm, hlt⟩

/-- Property: the ordering is invariant under multiplication on the left. -/
theorem mul_left {u v : FreeGroup X} (g : FreeGroup X) (h : MagnusLT u v) :
    MagnusLT (g * u) (g * v) := by
  obtain ⟨w, hlow, hlt⟩ := h
  have key : ∀ w' : List X, w'.length ≤ w.length →
      wordCoeff ℤ w' (magnus ℤ X (g * v)).val - wordCoeff ℤ w' (magnus ℤ X (g * u)).val =
        wordCoeff ℤ w' (magnus ℤ X v).val - wordCoeff ℤ w' (magnus ℤ X u).val := by
    intro w' hle
    rw [coeff_mul, coeff_mul, ← Finset.sum_sub_distrib, Finset.sum_eq_single 0]
    · simp [coeff_nil]
    · intro i hi h0
      rw [Finset.mem_range] at hi
      rw [hlow (w'.drop i) (List.Shortlex.of_length_lt (by simp; omega)), sub_self]
    · simp
  refine ⟨w, fun w' hw' => ?_, ?_⟩
  · have hle : w'.length ≤ w.length := by
      rcases List.shortlex_def.mp hw' with h | ⟨h, -⟩ <;> omega
    linarith [key w' hle, hlow w' hw']
  · linarith [key w le_rfl]

/-- Property: the ordering is invariant under multiplication on the right. -/
theorem mul_right {u v : FreeGroup X} (g : FreeGroup X) (h : MagnusLT u v) :
    MagnusLT (u * g) (v * g) := by
  obtain ⟨w, hlow, hlt⟩ := h
  have key : ∀ w' : List X, w'.length ≤ w.length →
      wordCoeff ℤ w' (magnus ℤ X (v * g)).val - wordCoeff ℤ w' (magnus ℤ X (u * g)).val =
        wordCoeff ℤ w' (magnus ℤ X v).val - wordCoeff ℤ w' (magnus ℤ X u).val := by
    intro w' hle
    rw [coeff_mul, coeff_mul, ← Finset.sum_sub_distrib, Finset.sum_eq_single w'.length]
    · simp [coeff_nil]
    · intro i hi h0
      rw [Finset.mem_range] at hi
      rw [hlow (w'.take i) (List.Shortlex.of_length_lt (by simp; omega)), sub_self]
    · simp
  refine ⟨w, fun w' hw' => ?_, ?_⟩
  · have hle : w'.length ≤ w.length := by
      rcases List.shortlex_def.mp hw' with h | ⟨h, -⟩ <;> omega
    linarith [key w' hle, hlow w' hw']
  · linarith [key w le_rfl]

/-- Non-example: a generator does not precede a generator of greater subscript. -/
theorem not_of_lt_of {x y : X} (h : x < y) : ¬ MagnusLT (of x) (of y) := fun h' =>
  irrefl _ (trans (of_lt_of h) h')

end FreeGroup.MagnusLT.Sanity

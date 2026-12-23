import Canon.Lemmas.Coxeter.ArtinTits
import Canon.RepresentationTheory.Hecke.Basic
import Canon.RepresentationTheory.Hecke.IwahoriStandardBasis

/-!
# Braid relations in the Hecke algebra of a Coxeter system

The standard generators `h_s` of the Hecke algebra `H(W, S)` of a Coxeter system, realised by
the operators of the left regular module over `ℤ[v, v⁻¹]`, satisfy the braid relations of
`(W, S)` (`CoxeterSystem.braidRelationsHold_heckeUnit`), so that `σ_s ↦ h_s` extends to
the braid group of the Coxeter matrix. The file also records the first values of the `h_s`:
their action on the basis, the quadratic relation, the inverse, and the fact that the product
of the `h_s` along a reduced word of `w` sends the basis vector of `1` to that of `w`.
-/

open LaurentPolynomial

namespace CoxeterMatrix

variable {B : Type*} (M : CoxeterMatrix B)

/-- A family of elements of a group that satisfies the braid relations sends every relator of
the braid group to `1`. -/
theorem BraidRelationsHold.freeGroupLift_eq_one {G : Type*} [Group G] {f : B → G}
    (h : M.BraidRelationsHold f) {r : FreeGroup B} (hr : r ∈ M.braidRelationsSet) :
    FreeGroup.lift f r = 1 := by
  obtain ⟨⟨i, i'⟩, rfl⟩ := hr
  simp only [Function.uncurry_apply_pair, braidRelation, map_mul, map_list_prod, List.map_map,
    Function.comp_def, FreeGroup.lift_apply_of, h i i', map_inv, mul_inv_cancel]

/-- The constant family `1` satisfies the braid relations. -/
theorem braidRelationsHold_one {G : Type*} [Monoid G] :
    M.BraidRelationsHold fun _ : B => (1 : G) := by
  intro i i'
  rw [List.prod_eq_one, List.prod_eq_one]
  · intro x hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx
    rfl
  · intro x hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx
    rfl

/-- An alternating word read backwards is an alternating word: the same one when its length is
odd, the one of the exchanged letters when its length is even. -/
theorem reverse_alternatingWord (i i' : B) (m : ℕ) :
    (CoxeterSystem.alternatingWord i i' m).reverse =
      if Even m then CoxeterSystem.alternatingWord i' i m
      else CoxeterSystem.alternatingWord i i' m := by
  induction m generalizing i i' with
  | zero => simp [CoxeterSystem.alternatingWord]
  | succ m ih =>
    have e : (CoxeterSystem.alternatingWord i i' (m + 1)).reverse =
        i' :: (CoxeterSystem.alternatingWord i' i m).reverse := by
      rw [CoxeterSystem.alternatingWord_succ, List.concat_eq_append, List.reverse_append,
        List.reverse_singleton, List.singleton_append]
    rw [e, ih i' i]
    by_cases h : Even m
    · have h' : ¬Even (m + 1) := by
        rw [Nat.even_add_one]
        exact not_not.2 h
      rw [if_pos h, if_neg h', CoxeterSystem.alternatingWord_succ' i i' m, if_pos h]
    · have h' : Even (m + 1) := by
        rw [Nat.even_add_one]
        exact h
      rw [if_neg h, if_pos h', CoxeterSystem.alternatingWord_succ' i' i m, if_neg h]

/-- The inverses of a family of elements of a group that satisfies the braid relations satisfy
the braid relations. -/
theorem BraidRelationsHold.inv {G : Type*} [Group G] {f : B → G}
    (h : M.BraidRelationsHold f) : M.BraidRelationsHold fun i => (f i)⁻¹ := by
  have key : ∀ l : List B, (l.map fun i => (f i)⁻¹).prod = ((l.reverse.map f).prod)⁻¹ := by
    intro l
    rw [List.prod_inv_reverse, List.map_reverse, List.map_reverse, List.reverse_reverse,
      List.map_map]
    rfl
  intro i i'
  have h1 := h i i'
  have h2 := h i' i
  rw [CoxeterSystem.braidWord, CoxeterSystem.braidWord, M.symmetric i' i] at h1 h2 ⊢
  rw [key, key, reverse_alternatingWord, reverse_alternatingWord]
  by_cases hm : Even (M i i')
  · rw [if_pos hm, if_pos hm, h1]
  · rw [if_neg hm, if_neg hm, h1]

end CoxeterMatrix

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

namespace HeckeBraid

/-- `s_i s_{i'}` and `s_{i'} s_i` have the same order (they are mutually inverse). -/
theorem orderOf_simple_mul_simple_comm (i i' : B) :
    orderOf (cs.simple i' * cs.simple i) = orderOf (cs.simple i * cs.simple i') := by
  rw [← orderOf_inv, mul_inv_rev, inv_simple, inv_simple]

/-- `s_{i'} s_i = (s_i s_{i'})⁻¹`. -/
theorem simple_mul_simple_eq_inv (i i' : B) :
    cs.simple i' * cs.simple i = (cs.simple i * cs.simple i')⁻¹ := by
  rw [mul_inv_rev, inv_simple, inv_simple]

/-- One step of the induction: if the alternating words of lengths `n` and `n + 1` are reduced
and `n + 1` is less than the order of `s_a s_b`, the alternating word `a b ⋯` of length `n + 2`
is reduced (Humphreys §7.2 would otherwise give `(s_a s_b)^{n+1} = 1`). -/
theorem isReduced_alternatingWord_add_two {a b : B} {n : ℕ}
    (hn : n + 1 < orderOf (cs.simple a * cs.simple b))
    (h₁ : cs.IsReduced (alternatingWord b a (n + 1)))
    (h₂ : cs.IsReduced (alternatingWord a b (n + 1)))
    (h₃ : cs.IsReduced (alternatingWord b a n)) :
    cs.IsReduced (alternatingWord a b (n + 2)) := by
  have e₁ := h₁.eq
  have e₂ := h₂.eq
  have e₃ := h₃.eq
  rw [length_alternatingWord] at e₁ e₂ e₃
  rw [alternatingWord_succ', wordProd_cons] at e₁
  rw [alternatingWord_succ, wordProd_concat] at e₂
  unfold IsReduced
  rw [length_alternatingWord, alternatingWord_succ, wordProd_concat, alternatingWord_succ',
    wordProd_cons]
  set x := if Even n then a else b
  set u := cs.wordProd (alternatingWord b a n) with hu
  rcases cs.length_mul_simple (cs.simple x * u) b with h | h
  · rw [h, e₁]
  · exfalso
    have hxu : cs.simple x * u = u * cs.simple b :=
      cs.simple_mul_eq_mul_simple (by rw [e₃]; omega) (by rw [e₁, e₂])
    have heq : cs.wordProd (alternatingWord a b (n + 2)) = u := by
      rw [alternatingWord_succ, wordProd_concat, alternatingWord_succ', wordProd_cons, hxu,
        mul_assoc, simple_mul_simple_self, mul_one]
    rw [prod_alternatingWord_eq_mul_pow, hu, prod_alternatingWord_eq_mul_pow,
      simple_mul_simple_eq_inv cs a b, inv_pow] at heq
    rcases Nat.even_or_odd n with ⟨e, rfl⟩ | ⟨e, rfl⟩
    · have he₁ : Even (e + e + 2) := ⟨e + 1, by ring⟩
      have he₂ : Even (e + e) := ⟨e, rfl⟩
      rw [if_pos he₁, if_pos he₂, one_mul, one_mul, show (e + e + 2) / 2 = e + 1 by omega,
        show (e + e) / 2 = e by omega] at heq
      have hp : (cs.simple a * cs.simple b) ^ (e + e + 1) = 1 := by
        rw [show e + e + 1 = (e + 1) + e by ring, pow_add, heq, inv_mul_cancel]
      have := orderOf_le_of_pow_eq_one (by omega) hp
      omega
    · have he₁ : ¬Even (2 * e + 1 + 2) := by
        rw [Nat.not_even_iff_odd]; exact ⟨e + 1, by ring⟩
      have he₂ : ¬Even (2 * e + 1) := by
        rw [Nat.not_even_iff_odd]; exact ⟨e, rfl⟩
      rw [if_neg he₁, if_neg he₂, show (2 * e + 1 + 2) / 2 = e + 1 by omega,
        show (2 * e + 1) / 2 = e by omega] at heq
      have hp : (cs.simple a * cs.simple b) ^ (1 + (e + 1) + e) = 1 := by
        rw [pow_add, pow_add, pow_one, mul_assoc (cs.simple a), heq, ← mul_assoc,
          simple_mul_simple_self, one_mul, inv_mul_cancel]
      have := orderOf_le_of_pow_eq_one (by omega) hp
      omega

/-- The alternating words `a b a ⋯` and `b a b ⋯` of length `k` are reduced when `k` is at most
the order of `s_a s_b`. -/
theorem isReduced_alternatingWord (a b : B) (k : ℕ)
    (hk : k ≤ orderOf (cs.simple a * cs.simple b)) :
    cs.IsReduced (alternatingWord a b k) ∧ cs.IsReduced (alternatingWord b a k) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih, hk with
    | 0, _, _ => exact ⟨by simp [IsReduced, alternatingWord], by simp [IsReduced, alternatingWord]⟩
    | 1, _, _ =>
      constructor <;>
      · show cs.length (cs.wordProd [_]) = 1
        rw [wordProd_singleton, length_simple]
    | n + 2, ih, hk =>
      have hn : n + 1 < orderOf (cs.simple a * cs.simple b) := by omega
      have hn' : n + 1 < orderOf (cs.simple b * cs.simple a) := by
        rw [orderOf_simple_mul_simple_comm]; exact hn
      obtain ⟨r₁, r₁'⟩ := ih (n + 1) (by omega) (by omega)
      obtain ⟨r₀, r₀'⟩ := ih n (by omega) (by omega)
      exact ⟨isReduced_alternatingWord_add_two cs hn r₁' r₁ r₀',
        isReduced_alternatingWord_add_two cs hn' r₁ r₁' r₀⟩

/-- The two alternating words of length `d`, the order of `s_a s_b`, have the same product. -/
theorem wordProd_alternatingWord_orderOf (a b : B) :
    cs.wordProd (alternatingWord a b (orderOf (cs.simple a * cs.simple b))) =
      cs.wordProd (alternatingWord b a (orderOf (cs.simple a * cs.simple b))) := by
  have hd := pow_orderOf_eq_one (cs.simple a * cs.simple b)
  generalize orderOf (cs.simple a * cs.simple b) = d at hd ⊢
  rw [prod_alternatingWord_eq_mul_pow, prod_alternatingWord_eq_mul_pow,
    simple_mul_simple_eq_inv cs a b, inv_pow]
  rcases Nat.even_or_odd d with ⟨e, rfl⟩ | ⟨e, rfl⟩
  · have he : Even (e + e) := ⟨e, rfl⟩
    rw [if_pos he, if_pos he, one_mul, one_mul, show (e + e) / 2 = e by omega,
      eq_inv_iff_mul_eq_one,
      ← pow_add]
    exact hd
  · have he : ¬Even (2 * e + 1) := by
      rw [Nat.not_even_iff_odd]; exact ⟨e, rfl⟩
    rw [if_neg he, if_neg he, show (2 * e + 1) / 2 = e by omega, eq_mul_inv_iff_mul_eq]
    apply mul_left_cancel (a := cs.simple a)
    rw [simple_mul_simple_self, ← mul_assoc, ← mul_assoc, ← pow_succ', ← pow_add,
      show e + 1 + e = 2 * e + 1 by ring]
    exact hd

/-- An alternating word of length `n + k` is an alternating word of length `n` followed by the
alternating word `i i' ⋯` of length `k`. -/
theorem alternatingWord_add (i i' : B) (n k : ℕ) :
    alternatingWord i i' (n + k) =
      alternatingWord (if Even k then i else i') (if Even k then i' else i) n ++
        alternatingWord i i' k := by
  induction k generalizing i i' with
  | zero => simp [alternatingWord]
  | succ k ih =>
    rw [← add_assoc, alternatingWord_succ, ih, alternatingWord_succ, List.concat_eq_append,
      List.concat_eq_append, List.append_assoc]
    by_cases hk : Even k
    · simp [hk, Nat.even_add_one]
    · simp [hk, Nat.even_add_one]

variable {R : Type*} [CommRing R] (p : M.HeckeParameters R)

/-- The Hecke words of the two alternating words of length `m` agree whenever `m` is a multiple
of the order of `s_i s_{i'}`, at any parameters. -/
theorem iwahoriHeckeWord_alternatingWord_dvd (i i' : B) {m : ℕ}
    (hm : orderOf (cs.simple i * cs.simple i') ∣ m) :
    cs.iwahoriHeckeWord p (alternatingWord i i' m) =
      cs.iwahoriHeckeWord p (alternatingWord i' i m) := by
  set d := orderOf (cs.simple i * cs.simple i') with hd
  have hd' : orderOf (cs.simple i' * cs.simple i) = d := orderOf_simple_mul_simple_comm cs i i'
  have base : cs.iwahoriHeckeWord p (alternatingWord i i' d) =
      cs.iwahoriHeckeWord p (alternatingWord i' i d) := by
    obtain ⟨r, r'⟩ := isReduced_alternatingWord cs i i' d le_rfl
    rw [cs.iwahoriHeckeWord_eq_standard p _ r, cs.iwahoriHeckeWord_eq_standard p _ r',
      wordProd_alternatingWord_orderOf]
  have word_append : ∀ ω ω' : List B, cs.iwahoriHeckeWord p (ω ++ ω') =
      cs.iwahoriHeckeWord p ω * cs.iwahoriHeckeWord p ω' := fun ω ω' ↦ by
    simp only [iwahoriHeckeWord, List.map_append, List.prod_append]
  obtain ⟨q, rfl⟩ := hm
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [mul_add, mul_one, alternatingWord_add, alternatingWord_add, word_append, word_append,
      base]
    by_cases he : Even d
    · simp only [he, ↓reduceIte, ih]
    · simp only [he, ↓reduceIte, ih]

/-- The Iwahori–Hecke generators satisfy the braid relations, at any parameters. -/
theorem iwahoriHeckeWord_braidWord (i i' : B) :
    cs.iwahoriHeckeWord p (braidWord M i i') = cs.iwahoriHeckeWord p (braidWord M i' i) := by
  rw [braidWord, braidWord, M.symmetric i' i]
  exact iwahoriHeckeWord_alternatingWord_dvd cs p i i'
    (orderOf_dvd_of_pow_eq_one (cs.simple_mul_simple_pow i i'))

/-- The operator `h_s` is the Iwahori–Hecke operator at the parameters `a_s = v⁻¹ − v`,
`b_s = 1`. -/
theorem heckeOperator_eq_iwahoriHeckeOperator (i : B) :
    cs.heckeOperator i = cs.iwahoriHeckeOperator
      ⟨fun _ ↦ T (-1) - T 1, fun _ ↦ 1, fun _ _ _ ↦ ⟨rfl, rfl⟩⟩ i := by
  unfold heckeOperator iwahoriHeckeOperator
  congr 1
  funext w
  split_ifs
  · simp [add_comm]
  · rfl

end HeckeBraid

/-- The standard generators `h_s` of the Hecke algebra `H(W, S)` satisfy the braid relations of
`(W, S)`: for all `s, t`, `h_s h_t h_s ⋯ = h_t h_s h_t ⋯` with `m_st` factors on each side, in
the units of `H(W, S)`. So `σ_s ↦ h_s` defines a homomorphism from the braid group. -/
theorem braidRelationsHold_heckeUnit : M.BraidRelationsHold cs.heckeUnit := by
  intro i i'
  let f : cs.heckeAlgebraˣ →* Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹]) :=
    cs.heckeAlgebra.val.toMonoidHom.comp (Units.coeHom _)
  have hf : Function.Injective f := fun u v h ↦ Units.ext (Subtype.ext h)
  let p : M.HeckeParameters ℤ[T;T⁻¹] := ⟨fun _ ↦ T (-1) - T 1, fun _ ↦ 1, fun _ _ _ ↦ ⟨rfl, rfl⟩⟩
  have hfu : f ∘ cs.heckeUnit = cs.iwahoriHeckeOperator p :=
    funext fun j ↦ HeckeBraid.heckeOperator_eq_iwahoriHeckeOperator cs j
  have hword : ∀ ω : List B, ((cs.iwahoriHeckeWord p ω : cs.iwahoriHeckeAlgebra p) :
      Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹])) = (ω.map (cs.iwahoriHeckeOperator p)).prod :=
    fun ω ↦ by
      rw [iwahoriHeckeWord, ← Subalgebra.coe_val, map_list_prod, List.map_map]
      rfl
  apply hf
  rw [map_list_prod, map_list_prod, List.map_map, List.map_map, hfu, ← hword, ← hword,
    HeckeBraid.iwahoriHeckeWord_braidWord]

/-- The relators of the braid group of `(W, S)` go to `1` under `σ_s ↦ h_s`. -/
theorem freeGroupLift_heckeUnit_eq_one {r : FreeGroup B} (hr : r ∈ M.braidRelationsSet) :
    FreeGroup.lift cs.heckeUnit r = 1 :=
  cs.braidRelationsHold_heckeUnit.freeGroupLift_eq_one M hr

/-- The relators of the braid group of `(W, S)` go to `1` under `σ_s ↦ h_s⁻¹`. -/
theorem freeGroupLift_heckeUnit_inv_eq_one {r : FreeGroup B} (hr : r ∈ M.braidRelationsSet) :
    FreeGroup.lift (fun i => (cs.heckeUnit i)⁻¹) r = 1 :=
  (cs.braidRelationsHold_heckeUnit.inv M).freeGroupLift_eq_one M hr

/-! ### Values of the standard generators -/

open Classical in
/-- The action of `h_s` on the basis of the regular module: `h_s δ_w = δ_{sw}` when
`ℓ(sw) > ℓ(w)` and `h_s δ_w = δ_{sw} + (v⁻¹ - v) δ_w` when `ℓ(sw) < ℓ(w)`. -/
theorem heckeUnit_apply_single (i : B) (w : W) :
    ((cs.heckeUnit i : cs.heckeAlgebra) : Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹]))
        (Finsupp.single w 1) =
      if cs.IsLeftDescent w i then
        Finsupp.single (cs.simple i * w) (1 : ℤ[T;T⁻¹]) +
          (T (-1) - T 1 : ℤ[T;T⁻¹]) • Finsupp.single w (1 : ℤ[T;T⁻¹])
      else Finsupp.single (cs.simple i * w) (1 : ℤ[T;T⁻¹]) := by
  show cs.heckeOperator i (Finsupp.single w 1) = _
  rw [heckeOperator, Finsupp.linearCombination_single, one_smul]

/-- `h_s δ_1 = δ_s`. -/
theorem heckeUnit_apply_single_one (i : B) :
    ((cs.heckeUnit i : cs.heckeAlgebra) : Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹]))
        (Finsupp.single 1 1) = Finsupp.single (cs.simple i) 1 := by
  have h : ¬cs.IsLeftDescent 1 i := by
    rw [IsLeftDescent, mul_one, length_simple, length_one]
    exact Nat.not_lt_zero 1
  rw [heckeUnit_apply_single, if_neg h, mul_one]

/-- The inverse of `h_s` is `h_s + (v - v⁻¹)`. -/
theorem heckeUnit_inv_val (i : B) :
    (((cs.heckeUnit i)⁻¹ : cs.heckeAlgebraˣ) : cs.heckeAlgebra) =
      cs.heckeUnit i + algebraMap ℤ[T;T⁻¹] cs.heckeAlgebra (T 1 - T (-1)) :=
  rfl

/-- The quadratic relation `h_s² = 1 + (v⁻¹ - v) h_s`, that is `(h_s + v)(h_s - v⁻¹) = 0`. -/
theorem heckeUnit_mul_self (i : B) :
    (cs.heckeUnit i : cs.heckeAlgebra) * cs.heckeUnit i =
      1 + algebraMap ℤ[T;T⁻¹] cs.heckeAlgebra (T (-1) - T 1) * cs.heckeUnit i := by
  have h : (cs.heckeUnit i : cs.heckeAlgebra) *
      (cs.heckeUnit i + algebraMap ℤ[T;T⁻¹] cs.heckeAlgebra (T 1 - T (-1))) = 1 :=
    (cs.heckeUnit i).val_inv
  have e : algebraMap ℤ[T;T⁻¹] cs.heckeAlgebra (T 1 - T (-1)) +
      algebraMap ℤ[T;T⁻¹] cs.heckeAlgebra (T (-1) - T 1) = 0 := by
    rw [← map_add, sub_add_sub_cancel, sub_self, map_zero]
  rw [mul_add] at h
  rw [Algebra.commutes, ← h, add_assoc, ← mul_add, e, mul_zero, add_zero]

/-- The Laurent polynomial `v⁻¹ - v` is not zero. -/
theorem T_neg_one_sub_T_one_ne_zero : (T (-1) - T 1 : ℤ[T;T⁻¹]) ≠ 0 := by
  intro h
  have h1 : (T (-1) : ℤ[T;T⁻¹]) = T 1 := sub_eq_zero.1 h
  have h2 := congrArg LaurentPolynomial.degree h1
  rw [degree_T, degree_T] at h2
  exact absurd (WithBot.coe_injective h2) (by decide)

/-- The inverse of `h_s` sends `δ_1` to `δ_s + (v - v⁻¹) δ_1`. -/
theorem heckeUnit_inv_apply_single_one (i : B) :
    ((((cs.heckeUnit i)⁻¹ : cs.heckeAlgebraˣ) : cs.heckeAlgebra) :
        Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹])) (Finsupp.single 1 1) =
      Finsupp.single (cs.simple i) 1 + (T 1 - T (-1) : ℤ[T;T⁻¹]) • Finsupp.single 1 1 := by
  rw [heckeUnit_inv_val, Subalgebra.coe_add, LinearMap.add_apply, heckeUnit_apply_single_one,
    Subalgebra.coe_algebraMap, Module.algebraMap_end_apply]

/-- A simple reflection is not the identity. -/
theorem simple_ne_one' (i : B) : cs.simple i ≠ 1 := by
  intro h
  have h1 := cs.length_simple i
  rw [h, length_one] at h1
  exact absurd h1 (by decide)

/-- `h_s` is not the identity. -/
theorem heckeUnit_ne_one (i : B) : cs.heckeUnit i ≠ 1 := by
  intro h
  have h1 := cs.heckeUnit_apply_single_one i
  rw [h, Units.val_one, OneMemClass.coe_one, Module.End.one_apply] at h1
  exact cs.simple_ne_one' i (Finsupp.single_left_injective one_ne_zero h1).symm

/-- `h_s` is not its own inverse: the Coxeter relation `s² = 1` fails for `h_s`. -/
theorem heckeUnit_inv_ne (i : B) : (cs.heckeUnit i)⁻¹ ≠ cs.heckeUnit i := by
  intro h
  have h1 := cs.heckeUnit_inv_apply_single_one i
  rw [h, heckeUnit_apply_single_one] at h1
  have h2 : (T 1 - T (-1) : ℤ[T;T⁻¹]) • Finsupp.single (1 : W) (1 : ℤ[T;T⁻¹]) = 0 :=
    left_eq_add.1 h1
  rw [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_eq_zero] at h2
  exact T_neg_one_sub_T_one_ne_zero (by rw [← neg_sub, h2, neg_zero])

/-- The square of `h_s` is not the identity. -/
theorem heckeUnit_sq_ne_one (i : B) : cs.heckeUnit i ^ 2 ≠ 1 := by
  intro h
  apply cs.heckeUnit_inv_ne i
  rw [inv_eq_iff_eq_inv, eq_inv_iff_mul_eq_one, ← sq]
  exact h

/-- The product of the `h_s` along a reduced word of `w` sends `δ_1` to `δ_w`: it is the
standard basis element `h_w`. -/
theorem prod_map_heckeUnit_apply_single_one (ω : List B) (hω : cs.IsReduced ω) :
    ((((ω.map cs.heckeUnit).prod : cs.heckeAlgebraˣ) : cs.heckeAlgebra) :
        Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹])) (Finsupp.single 1 1) =
      Finsupp.single (cs.wordProd ω) 1 := by
  induction ω with
  | nil =>
    rw [List.map_nil, List.prod_nil, Units.val_one, OneMemClass.coe_one, Module.End.one_apply,
      wordProd_nil]
  | cons i ω ih =>
    have hω' : cs.IsReduced ω := hω.drop 1
    have hlen : ¬cs.IsLeftDescent (cs.wordProd ω) i := by
      have h := hω.eq
      rw [wordProd_cons, List.length_cons] at h
      rw [IsLeftDescent, h, hω'.eq]
      exact Nat.not_lt.mpr (Nat.le_succ _)
    rw [List.map_cons, List.prod_cons, Units.val_mul, Subalgebra.coe_mul, Module.End.mul_apply,
      ih hω', heckeUnit_apply_single, if_neg hlen, wordProd_cons]

end CoxeterSystem

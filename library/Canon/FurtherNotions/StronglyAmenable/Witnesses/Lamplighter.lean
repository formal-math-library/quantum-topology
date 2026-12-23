import Canon.FurtherNotions.StronglyAmenable.Witnesses.Word
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Data.Nat.Choose.Central
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.RingTheory.Finiteness.Cardinality

/-!
# The lamplighter group over the lattice of rank four

Every point of the lattice `ℤ⁴` carries a lamp, and a lamplighter walks on the lattice. An element
of the lamplighter group says which lamps he switches, finitely many, and how far he walks. There
are 32 generators: switch the lamp at the place where you stand, or leave it, and then raise each of
the four coordinates by one, or leave it.

An alternating word in the generators is a random walk. It comes back to the starting point so often
that the number of pairs of words with equal value grows as fast as it can: the group is amenable.
But it comes back only finitely many times, so that the lamp at the starting point is at last either
on or off, each in half of the cases: the walk has a bounded harmonic function that is not constant.

## Main result

* `ComparisonTheorems.StronglyAmenable.Lamplighter.exists_word`: a countable infinite group with finitely
  many elements and a set of elements with these properties.
-/

namespace ComparisonTheorems.StronglyAmenable

open Finset DiagonalTower

namespace Lamplighter

/-! ### Words with finitely many indices -/

section Words

variable {n : ℕ} [NeZero n] {G : Type*} [Group G]

/-- A word of length `k + 1` is its first part of length `k` times the last letter or its
inverse. -/
theorem word_extend_succ (g : Fin n → G) {k : ℕ} (p : Fin (k + 1) → Fin n) :
    word g (k + 1) (Function.extend Fin.val p 0) =
      word g k (Function.extend Fin.val (Fin.init p) 0) *
        if Even k then g (p (Fin.last k)) else (g (p (Fin.last k)))⁻¹ := by
  have h (a : Fin (k + 1)) : Function.extend Fin.val p 0 (a : ℕ) = p a :=
    Fin.val_injective.extend_apply p 0 a
  have h' : Function.extend Fin.val p 0 k = p (Fin.last k) := h (Fin.last k)
  rw [word, h', word_congr g fun a ha ↦ ?_]
  exact (h (Fin.castSucc ⟨a, ha⟩)).trans
    (Fin.val_injective.extend_apply (Fin.init p) 0 ⟨a, ha⟩).symm

/-- A word is the product of its letters, every second of them inverted. -/
theorem word_extend_eq_prod (g : Fin n → G) {k : ℕ} (p : Fin k → Fin n) :
    word g k (Function.extend Fin.val p 0) =
      (List.ofFn fun i : Fin k ↦ if Even (i : ℕ) then g (p i) else (g (p i))⁻¹).prod := by
  induction k with
  | zero => simp [word]
  | succ k ih =>
    rw [word_extend_succ, ih, List.ofFn_succ', List.concat_eq_append, List.prod_append]
    simp [Fin.init]

/-- A word that consists of `q` words of the same even length is their product. -/
theorem word_extend_mul (g : Fin n → G) (q m : ℕ) (p : Fin (q * (2 * m)) → Fin n) :
    word g (q * (2 * m)) (Function.extend Fin.val p 0) =
      (List.ofFn fun a : Fin q ↦
        word g (2 * m) (Function.extend Fin.val (fun b ↦ p (finProdFinEquiv (a, b))) 0)).prod := by
  rw [word_extend_eq_prod, List.ofFn_mul, List.prod_flatten, List.map_ofFn]
  congr 2
  funext a
  rw [Function.comp_apply, word_extend_eq_prod]
  congr 2
  funext b
  have h : (⟨a * (2 * m) + b, by
      calc (a : ℕ) * (2 * m) + b < (a + 1) * (2 * m) := by rw [add_mul, one_mul]; gcongr; exact b.2
        _ ≤ q * (2 * m) := by gcongr; exact a.2⟩ : Fin (q * (2 * m))) = finProdFinEquiv (a, b) := by
    ext
    simp [finProdFinEquiv, add_comm, mul_comm]
  have h' : Even (a * (2 * m) + (b : ℕ)) ↔ Even (b : ℕ) := by
    rw [Nat.even_add]
    simp
  simp only [h, h']

/-- The words in a finite subgroup have few values, so many pairs of them have equal values. -/
theorem sq_card_le [DecidableEq G] (g : Fin n → G) (K : Subgroup G) [Finite K]
    [DecidablePred (· ∈ K)] (k : ℕ) :
    #{p : Fin k → Fin n | word g k (Function.extend Fin.val p 0) ∈ K} ^ 2 ≤
      Nat.card K * #{q : (Fin k → Fin n) × (Fin k → Fin n) |
        word g k (Function.extend Fin.val q.1 0) = word g k (Function.extend Fin.val q.2 0)} := by
  let f (p : Fin k → Fin n) : G := word g k (Function.extend Fin.val p 0)
  let A : Finset (Fin k → Fin n) := {p | f p ∈ K}
  have h₀ : #(A.image f) ≤ Nat.card K := by
    have h : ((A.image f : Finset G) : Set G) ⊆ K := fun x hx ↦ by
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hx
      exact (mem_filter.1 hp).2
    have := Set.ncard_le_ncard h (Set.toFinite _)
    rwa [Set.ncard_coe_finset] at this
  have h₁ : A.card = ∑ x ∈ A.image f, #{p ∈ A | f p = x} :=
    card_eq_sum_card_fiberwise fun p hp ↦ mem_image_of_mem _ hp
  have h₂ : ∑ x ∈ A.image f, #{p ∈ A | f p = x} ^ 2 ≤
      #{q : (Fin k → Fin n) × (Fin k → Fin n) | f q.1 = f q.2} := by
    calc
      _ = ∑ x ∈ A.image f, #{q ∈ {q ∈ A ×ˢ A | f q.1 = f q.2} | f q.1 = x} := by
        refine sum_congr rfl fun x _ ↦ ?_
        rw [sq, ← card_product]
        congr 1
        ext q
        simp only [mem_product, mem_filter]
        grind
      _ = #{q ∈ A ×ˢ A | f q.1 = f q.2} :=
        (card_eq_sum_card_fiberwise fun q hq ↦ mem_image_of_mem _
          (mem_product.1 (mem_filter.1 hq).1).1).symm
      _ ≤ _ := card_le_card fun q hq ↦ mem_filter.2 ⟨mem_univ _, (mem_filter.1 hq).2⟩
  change A.card ^ 2 ≤ _
  rw [h₁]
  exact sq_sum_le_card_mul_sum_sq.trans (Nat.mul_le_mul h₀ h₂)

/-- If `a` words of length `2m` have their values in a subgroup, then at least `a ^ q` words of
length `2mq` have. -/
theorem card_pow_le (g : Fin n → G) (K : Subgroup G) [DecidablePred (· ∈ K)] (q m : ℕ) :
    #{p : Fin (2 * m) → Fin n | word g (2 * m) (Function.extend Fin.val p 0) ∈ K} ^ q ≤
      #{p : Fin (q * (2 * m)) → Fin n |
        word g (q * (2 * m)) (Function.extend Fin.val p 0) ∈ K} := by
  let A : Finset (Fin (2 * m) → Fin n) :=
    {p | word g (2 * m) (Function.extend Fin.val p 0) ∈ K}
  have h : #(Fintype.piFinset fun _ : Fin q ↦ A) = A.card ^ q := by simp
  rw [← h]
  refine card_le_card_of_injOn (fun t c ↦ t (finProdFinEquiv.symm c).1 (finProdFinEquiv.symm c).2)
    (fun t ht ↦ ?_) (fun t _ t' _ h ↦ ?_)
  · rw [mem_coe, mem_filter]
    refine ⟨mem_univ _, ?_⟩
    simp only [word_extend_mul, Equiv.symm_apply_apply]
    refine Subgroup.list_prod_mem _ fun x hx ↦ ?_
    obtain ⟨a, rfl⟩ := (List.mem_ofFn' _ _).1 hx
    exact (mem_filter.1 (Fintype.mem_piFinset.1 ht a)).2
  · funext a b
    simpa using congrFun h (finProdFinEquiv (a, b))

/-- The number of pairs of words with equal values grows at least as fast as the square of the
number of words in a finite subgroup. -/
theorem exists_pow_lt_card_of_finite [DecidableEq G] (g : Fin n → G) (K : Subgroup G) [Finite K]
    [DecidablePred (· ∈ K)] {r : ℝ} (hr : 0 < r) {m : ℕ} (hm : 0 < m)
    (h : r ^ m < #{p : Fin (2 * m) → Fin n | word g (2 * m) (Function.extend Fin.val p 0) ∈ K}) :
    ∃ k, 0 < k ∧ r ^ k < #{q : (Fin k → Fin n) × (Fin k → Fin n) |
      word g k (Function.extend Fin.val q.1 0) = word g k (Function.extend Fin.val q.2 0)} := by
  set c : ℕ := #{p : Fin (2 * m) → Fin n | word g (2 * m) (Function.extend Fin.val p 0) ∈ K}
  have h₁ : 1 < (c : ℝ) ^ 2 / r ^ (2 * m) := by
    rw [one_lt_div (by positivity), mul_comm 2 m, pow_mul]
    gcongr
  obtain ⟨q, hq⟩ := ((tendsto_pow_atTop_atTop_of_one_lt h₁).eventually_gt_atTop
    (Nat.card K : ℝ)).exists_forall_of_atTop
  refine ⟨(q + 1) * (2 * m), by positivity, ?_⟩
  have h₂ := hq (q + 1) (Nat.le_succ q)
  rw [div_pow, lt_div_iff₀ (by positivity), ← pow_mul, mul_comm (2 * m)] at h₂
  have h₃ : (c ^ 2) ^ (q + 1) ≤ Nat.card K * _ :=
    (pow_right_comm c 2 (q + 1)).trans_le
      ((Nat.pow_le_pow_left (card_pow_le g K (q + 1) m) 2).trans (sq_card_le g K _))
  have h₄ : (0 : ℝ) < Nat.card K := by exact_mod_cast Nat.card_pos
  refine lt_of_mul_lt_mul_left (h₂.trans_le ?_) h₄.le
  exact_mod_cast h₃

omit [NeZero n] in
/-- A condition on the first `k` entries is satisfied by `n` times as many sequences of length
`k + 1` as of length `k`. -/
theorem card_init (k : ℕ) (P : (Fin k → Fin n) → Prop) [DecidablePred P] :
    #{p : Fin (k + 1) → Fin n | P (Fin.init p)} = n * #{p | P p} := by
  have h : #((univ : Finset (Fin n)) ×ˢ ({p | P p} : Finset (Fin k → Fin n))) = n * #{p | P p} := by
    simp [card_product]
  rw [← h]
  exact card_equiv (Fin.snocEquiv fun _ ↦ Fin n).symm fun p ↦ by simp [Fin.snocEquiv]

end Words

/-! ### Closed walks on the line -/

/-- There are `m` odd numbers below `2m`. -/
theorem sum_odd (m : ℕ) : ∑ i : Fin (2 * m), (if Even (i : ℕ) then 0 else 1 : ℤ) = m := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ (if Even i then 0 else 1 : ℤ))]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [mul_add, mul_one, sum_range_succ, sum_range_succ, ih]
    have h : ¬ Even (2 * m + 1) := by simp
    simp [h]

/-- The walks on the line with `2m` steps that end where they begin, the steps being alternately
`0` or `1` and `0` or `-1`. -/
theorem card_closed (m : ℕ) :
    #{u : Fin (2 * m) → Bool |
      ∑ i : Fin (2 * m), (if Even (i : ℕ) then ((u i).toNat : ℤ) else -(u i).toNat) = 0} =
      m.centralBinom := by
  let S (u : Fin (2 * m) → Bool) : Finset (Fin (2 * m)) := {i | u i = decide (Even (i : ℕ))}
  have h (u : Fin (2 * m) → Bool) :
      ∑ i : Fin (2 * m), (if Even (i : ℕ) then ((u i).toNat : ℤ) else -(u i).toNat) =
        #(S u) - (m : ℤ) := by
    rw [← sum_odd m, card_filter, Nat.cast_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    cases u i <;> by_cases hi : Even (i : ℕ) <;> simp [hi]
  have h' : m.centralBinom = #(powersetCard m (univ : Finset (Fin (2 * m)))) := by
    simp [Nat.centralBinom_eq_two_mul_choose]
  have hS (T : Finset (Fin (2 * m))) : S (fun i ↦ decide (i ∈ T ↔ Even (i : ℕ))) = T := by
    ext i
    by_cases hi : Even (i : ℕ) <;> simp [S, hi]
  rw [h']
  refine card_nbij' S (fun T i ↦ decide (i ∈ T ↔ Even (i : ℕ))) ?_ ?_ ?_ fun T _ ↦ hS T
  · intro u hu
    simpa [h, sub_eq_zero] using hu
  · intro T hT
    rw [mem_coe, mem_filter]
    exact ⟨mem_univ _, by rw [h, hS, mem_powersetCard_univ.1 hT, sub_self]⟩
  · intro u hu
    funext i
    cases h : u i <;> by_cases hi : Even (i : ℕ) <;> simp [hi, h, S]

/-- The central binomial coefficient is at most `4 ^ m / √(2m + 1)`. -/
theorem mul_centralBinom_sq_le (m : ℕ) : (2 * m + 1) * m.centralBinom ^ 2 ≤ 16 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := m.succ_mul_centralBinom_succ
    have h' : (m + 1) ^ 2 * ((2 * (m + 1) + 1) * (m + 1).centralBinom ^ 2) ≤
        (m + 1) ^ 2 * 16 ^ (m + 1) := by
      calc
        _ = (2 * m + 3) * ((m + 1) * (m + 1).centralBinom) ^ 2 := by ring
        _ = 4 * ((2 * m + 3) * (2 * m + 1)) * ((2 * m + 1) * m.centralBinom ^ 2) := by rw [h]; ring
        _ ≤ 4 * (4 * (m + 1) ^ 2) * 16 ^ m :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 4 (by nlinarith)) ih
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_left h' (by positivity)

/-! ### The group -/

/-- The points of the lattice. -/
abbrev Site : Type := Fin 4 → ℤ

/-- The lattice moves the lamps. -/
noncomputable def shift : Multiplicative Site →* MulAut (Multiplicative (Site →₀ ZMod 2)) where
  toFun v := (Finsupp.domCongr (Equiv.addRight v.toAdd)).toMultiplicative
  map_one' := by
    ext f : 1
    refine Multiplicative.toAdd.injective (Finsupp.ext fun x ↦ ?_)
    simp [Equiv.Perm.one_def]
  map_mul' v w := by
    ext f : 1
    refine Multiplicative.toAdd.injective (Finsupp.ext fun x ↦ ?_)
    simp [add_assoc, add_comm, add_left_comm, Equiv.Perm.mul_def]

/-- After the shift by `v` the lamp at `x` is the former one at `x - v`. -/
theorem toAdd_shift (v : Multiplicative Site) (f : Multiplicative (Site →₀ ZMod 2)) (x : Site) :
    (shift v f).toAdd x = f.toAdd (x - v.toAdd) := by
  simp [shift, sub_eq_add_neg]

/-- The lamp at the origin. -/
def lamp (w : Multiplicative (Site →₀ ZMod 2) ⋊[shift] Multiplicative Site) : ZMod 2 :=
  w.left.toAdd 0

/-- If the lamps of `f` are switched before the walk, the lamp at the origin changes by the value of
`f` there. -/
theorem lamp_inl_mul (f : Multiplicative (Site →₀ ZMod 2))
    (w : Multiplicative (Site →₀ ZMod 2) ⋊[shift] Multiplicative Site) :
    lamp (SemidirectProduct.inl f * w) = f.toAdd 0 + lamp w := by
  simp [lamp]

/-- A generator is given by a lamp and four steps. -/
noncomputable def index : Fin 32 ≃ ZMod 2 × (Fin 4 → Bool) :=
  (Fintype.equivFinOfCardEq (by simp)).symm

/-- The generators: switch the lamp at the origin or not, then make a step. -/
noncomputable def generator (i : Fin 32) :
    Multiplicative (Site →₀ ZMod 2) ⋊[shift] Multiplicative Site :=
  ⟨.ofAdd (Finsupp.single 0 (index i).1), .ofAdd fun j ↦ ((index i).2 j).toNat⟩

/-- A generator changes the lamp at the origin only if the walk is there before this step. -/
theorem lamp_mul_generator (w : Multiplicative (Site →₀ ZMod 2) ⋊[shift] Multiplicative Site)
    (i : Fin 32) :
    lamp (w * generator i) = lamp w + if w.right = 1 then (index i).1 else 0 := by
  have h : 0 = 0 - w.right.toAdd ↔ w.right = 1 := by
    rw [eq_comm, zero_sub, neg_eq_zero]
    exact toAdd_eq_zero
  simp only [lamp, generator, SemidirectProduct.mul_left, toAdd_mul, Finsupp.add_apply,
    toAdd_shift, toAdd_ofAdd, Finsupp.single_apply, h]

/-- The inverse of a generator changes the lamp at the origin only if the walk is there after this
step. -/
theorem lamp_mul_inv_generator (w : Multiplicative (Site →₀ ZMod 2) ⋊[shift] Multiplicative Site)
    (i : Fin 32) :
    lamp (w * (generator i)⁻¹) =
      lamp w + if (w * (generator i)⁻¹).right = 1 then (index i).1 else 0 := by
  have h := lamp_mul_generator (w * (generator i)⁻¹) i
  rw [inv_mul_cancel_right] at h
  rw [h, add_assoc, CharTwo.add_self_eq_zero, add_zero]

/-! ### The return to the origin -/

/-- Each coordinate of the place that the walk reaches is the alternating sum of its steps. -/
theorem toAdd_right_word {k : ℕ} (p : Fin k → Fin 32) (j : Fin 4) :
    (word generator k (Function.extend Fin.val p 0)).right.toAdd j = ∑ i : Fin k,
      (if Even (i : ℕ) then (((index (p i)).2 j).toNat : ℤ) else -((index (p i)).2 j).toNat) := by
  induction k with
  | zero => simp [word]
  | succ k ih =>
    rw [word_extend_succ, Fin.sum_univ_castSucc, SemidirectProduct.mul_right, toAdd_mul,
      Pi.add_apply, ih]
    congr 1
    by_cases hk : Even k <;> simp [hk, generator]

/-- The walk returns to the origin after `2m` steps for `4 ^ m * b ^ 4` choices of the generators,
where `b` is the central binomial coefficient. -/
theorem card_right_eq_one (m : ℕ) :
    #{p : Fin (2 * m) → Fin 32 | (word generator (2 * m) (Function.extend Fin.val p 0)).right = 1} =
      4 ^ m * m.centralBinom ^ 4 := by
  let A : Finset (Fin (2 * m) → Bool) := {u |
      ∑ i : Fin (2 * m), (if Even (i : ℕ) then ((u i).toNat : ℤ) else -(u i).toNat) = 0}
  have h : #((univ : Finset (Fin (2 * m) → ZMod 2)) ×ˢ Fintype.piFinset fun _ : Fin 4 ↦ A) =
      4 ^ m * m.centralBinom ^ 4 := by
    rw [card_product, Fintype.card_piFinset_const, card_closed]
    simp [pow_mul]
  rw [← h]
  refine card_equiv (((Equiv.refl _).arrowCongr index).trans
    ((Equiv.arrowProdEquivProdArrow _ _ _).trans
      ((Equiv.refl _).prodCongr (Equiv.piComm _)))) fun p ↦ ?_
  have h' : (word generator (2 * m) (Function.extend Fin.val p 0)).right = 1 ↔
      ∀ j, ∑ i : Fin (2 * m), (if Even (i : ℕ) then (((index (p i)).2 j).toNat : ℤ)
        else -((index (p i)).2 j).toNat) = 0 := by
    simp only [← toAdd_right_word]
    exact toAdd_eq_zero.symm.trans funext_iff
  simp [A, h']

/-- The walk is at the origin after `2m` steps with probability at most `1 / (2m + 1) ^ 2`. -/
theorem sq_mul_card_le (m : ℕ) :
    (2 * m + 1) ^ 2 * #{p : Fin (2 * m) → Fin 32 |
      (word generator (2 * m) (Function.extend Fin.val p 0)).right = 1} ≤ 32 ^ (2 * m) := by
  rw [card_right_eq_one]
  calc
    _ = 4 ^ m * ((2 * m + 1) * m.centralBinom ^ 2) ^ 2 := by ring
    _ ≤ 4 ^ m * (16 ^ m) ^ 2 := by gcongr; exact mul_centralBinom_sq_le m
    _ = 32 ^ (2 * m) := by rw [← pow_mul, mul_comm m 2, pow_mul 16, pow_mul 32, ← mul_pow]; norm_num

/-- The values of the walks that return to the origin after `2m` steps lie in a finite group. -/
theorem exists_finite_subgroup (m : ℕ) :
    ∃ K : Subgroup (Multiplicative (Site →₀ ZMod 2) ⋊[shift] Multiplicative Site), Finite K ∧
      ∀ p : Fin (2 * m) → Fin 32,
        (word generator (2 * m) (Function.extend Fin.val p 0)).right = 1 →
          word generator (2 * m) (Function.extend Fin.val p 0) ∈ K := by
  let f (p : Fin (2 * m) → Fin 32) : Site →₀ ZMod 2 :=
    (word generator (2 * m) (Function.extend Fin.val p 0)).left.toAdd
  let V : Submodule (ZMod 2) (Site →₀ ZMod 2) := Submodule.span (ZMod 2) (Set.range f)
  have : Module.Finite (ZMod 2) V := Module.Finite.span_of_finite _ (Set.finite_range f)
  have : Finite V := Module.finite_of_finite (ZMod 2)
  let W : Subgroup (Multiplicative (Site →₀ ZMod 2)) := V.toAddSubgroup.toSubgroup
  have : Finite W := inferInstanceAs (Finite V)
  refine ⟨W.map SemidirectProduct.inl,
    .of_surjective _ (SemidirectProduct.inl.subgroupMap_surjective W), fun p hp ↦ ?_⟩
  refine ⟨(word generator (2 * m) (Function.extend Fin.val p 0)).left,
    show f p ∈ V from Submodule.subset_span (Set.mem_range_self p), ?_⟩
  ext : 1
  · rfl
  · exact hp.symm

/-- The number of pairs of words of length `k` with equal values exceeds `r ^ k` for some `k`, for
every `r < 32 ^ 2`. -/
theorem exists_pow_lt_card
    [DecidableEq (Multiplicative (Site →₀ ZMod 2) ⋊[shift] Multiplicative Site)] {r : ℝ}
    (hr : r < 32 ^ 2) : ∃ k, 0 < k ∧ r ^ k < #{q : (Fin k → Fin 32) × (Fin k → Fin 32) |
      word generator k (Function.extend Fin.val q.1 0) =
        word generator k (Function.extend Fin.val q.2 0)} := by
  classical
  obtain hr₀ | hr₀ := le_or_gt r 0
  · refine ⟨1, one_pos, ?_⟩
    rw [pow_one]
    exact hr₀.trans_lt (Nat.cast_pos.2 (card_pos.2 ⟨0, by simp⟩))
  have h := tendsto_pow_const_mul_const_pow_of_abs_lt_one 4 (r := r / 32 ^ 2) (by
    rw [abs_of_pos (by positivity), div_lt_one (by positivity)]
    exact hr)
  obtain ⟨m, hm, hm'⟩ := ((h.eventually_lt_const (u := 1 / 2 ^ 4) (by positivity)).and
    (Filter.eventually_gt_atTop 0)).exists
  obtain ⟨K, _, hK⟩ := exists_finite_subgroup m
  refine exists_pow_lt_card_of_finite generator K hr₀ hm' ?_
  have h₁ : 4 ^ m * m.centralBinom ^ 4 ≤ #{p : Fin (2 * m) → Fin 32 |
      word generator (2 * m) (Function.extend Fin.val p 0) ∈ K} := by
    rw [← card_right_eq_one]
    exact card_le_card fun p hp ↦ mem_filter.2 ⟨mem_univ _, hK p (mem_filter.1 hp).2⟩
  have h₂ : (4 : ℝ) ^ m ≤ 2 * m * m.centralBinom := by
    exact_mod_cast Nat.four_pow_le_two_mul_self_mul_centralBinom m hm'
  refine lt_of_lt_of_le ?_ (Nat.cast_le.2 h₁)
  push_cast
  rw [div_pow, mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity), one_mul] at hm
  have h₃ : (4 : ℝ) ^ m * (4 ^ m) ^ 4 ≤ 4 ^ m * (2 * m * m.centralBinom) ^ 4 := by gcongr
  have h₄ : (4 : ℝ) ^ m * (4 ^ m) ^ 4 = (32 ^ 2) ^ m := by
    rw [← pow_mul, mul_comm m 4, pow_mul, ← mul_pow]
    norm_num
  rw [h₄] at h₃
  have h₅ : (0 : ℝ) < m := by exact_mod_cast hm'
  refine lt_of_mul_lt_mul_left (a := (m : ℝ) ^ 4 * 2 ^ 4) ?_ (by positivity)
  calc
    _ = (m : ℝ) ^ 4 * r ^ m * 2 ^ 4 := by ring
    _ < (32 ^ 2) ^ m := hm
    _ ≤ _ := h₃
    _ = _ := by ring

/-! ### The lamp at the origin -/

/-- The lamp at the origin changes only when the walk is at the origin, so it changes seldom. -/
theorem sq_mul_card_lamp_ne_le (k : ℕ) :
    (k + 1) ^ 2 * #{p : Fin (k + 1) → Fin 32 |
      lamp (word generator (k + 1) (Function.extend Fin.val p 0)) ≠
        lamp (word generator k (Function.extend Fin.val (Fin.init p) 0))} ≤ 32 ^ (k + 1) := by
  obtain ⟨m, rfl | rfl⟩ := k.even_or_odd'
  · calc
      _ ≤ (2 * m + 1) ^ 2 * #{p : Fin (2 * m + 1) → Fin 32 |
          (word generator (2 * m) (Function.extend Fin.val (Fin.init p) 0)).right = 1} := by
        gcongr with p
        intro h
        rw [word_extend_succ, if_pos (even_two_mul m), lamp_mul_generator] at h
        by_contra h'
        simp [h'] at h
      _ = 32 * ((2 * m + 1) ^ 2 * #{p : Fin (2 * m) → Fin 32 |
          (word generator (2 * m) (Function.extend Fin.val p 0)).right = 1}) := by
        rw [card_init (2 * m) fun p ↦
          (word generator (2 * m) (Function.extend Fin.val p 0)).right = 1]
        ring
      _ ≤ 32 * 32 ^ (2 * m) := by gcongr; exact sq_mul_card_le m
      _ = _ := by ring
  · calc
      _ ≤ (2 * (m + 1) + 1) ^ 2 * #{p : Fin (2 * (m + 1)) → Fin 32 |
          (word generator (2 * (m + 1)) (Function.extend Fin.val p 0)).right = 1} := by
        refine Nat.mul_le_mul (by gcongr; omega) (card_le_card fun p hp ↦ ?_)
        rw [mem_filter] at hp ⊢
        have h : word generator (2 * (m + 1)) (Function.extend Fin.val p 0) =
            word generator (2 * m + 1) (Function.extend Fin.val (Fin.init p) 0) *
              (generator (p (Fin.last (2 * m + 1))))⁻¹ :=
          (word_extend_succ generator p).trans (by rw [if_neg (by simp)])
        refine ⟨mem_univ _, by_contra fun h' ↦ hp.2 ((congrArg lamp h).trans ?_)⟩
        rw [lamp_mul_inv_generator, add_eq_left]
        exact if_neg fun h'' ↦ h' ((congrArg SemidirectProduct.right h).trans h'')
      _ ≤ _ := sq_mul_card_le (m + 1)

/-- After `j` steps the lamp at the origin seldom changes again. -/
theorem card_lamp_ne_le {j : ℕ} (hj : 0 < j) (d : ℕ) :
    (#{p : Fin (j + d) → Fin 32 | lamp (word generator (j + d) (Function.extend Fin.val p 0)) ≠
      lamp (word generator j (Function.extend Fin.val p 0))} : ℚ) ≤
      (1 / j - 1 / (j + d)) * 32 ^ (j + d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h : #{p : Fin (j + (d + 1)) → Fin 32 |
          lamp (word generator (j + (d + 1)) (Function.extend Fin.val p 0)) ≠
            lamp (word generator j (Function.extend Fin.val p 0))} ≤
        32 * #{p : Fin (j + d) → Fin 32 |
            lamp (word generator (j + d) (Function.extend Fin.val p 0)) ≠
              lamp (word generator j (Function.extend Fin.val p 0))} +
          #{p : Fin (j + d + 1) → Fin 32 |
            lamp (word generator (j + d + 1) (Function.extend Fin.val p 0)) ≠
              lamp (word generator (j + d) (Function.extend Fin.val (Fin.init p) 0))} := by
      rw [← card_init (j + d) fun p : Fin (j + d) → Fin 32 ↦
        lamp (word generator (j + d) (Function.extend Fin.val p 0)) ≠
          lamp (word generator j (Function.extend Fin.val p 0))]
      refine (card_le_card fun p hp ↦ ?_).trans (card_union_le _ _)
      have h : word generator j (Function.extend Fin.val (Fin.init p : Fin (j + d) → Fin 32) 0) =
          word generator j (Function.extend Fin.val p 0) :=
        word_congr _ fun a ha ↦
          (Fin.val_injective.extend_apply (Fin.init p) 0 (⟨a, by omega⟩ : Fin (j + d))).trans
            (Fin.val_injective.extend_apply p 0 (⟨a, by omega⟩ : Fin (j + d + 1))).symm
      simp only [mem_union, mem_filter, mem_univ, true_and] at hp ⊢
      by_contra! h'
      exact hp (h'.2.trans (h'.1.trans (congrArg lamp h)))
    have h₁ := sq_mul_card_lamp_ne_le (j + d)
    generalize #{p : Fin (j + d + 1) → Fin 32 |
      lamp (word generator (j + d + 1) (Function.extend Fin.val p 0)) ≠
        lamp (word generator (j + d) (Function.extend Fin.val (Fin.init p) 0))} = T at h h₁
    have h₂ : (T : ℚ) ≤ 32 ^ (j + d + 1) / (j + d + 1) ^ 2 := by
      rw [le_div_iff₀ (by positivity), mul_comm]
      exact_mod_cast h₁
    have hj' : (0 : ℚ) < j := by exact_mod_cast hj
    have h₃ : (1 : ℚ) / (j + d + 1) ^ 2 ≤ 1 / (j + d) - 1 / (j + d + 1) := by
      rw [div_sub_div _ _ (by positivity) (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    calc
      _ ≤ (32 * ((1 / j - 1 / (j + d)) * 32 ^ (j + d)) +
          32 ^ (j + d + 1) / (j + d + 1) ^ 2 : ℚ) :=
        le_trans (by exact_mod_cast h) (add_le_add (mul_le_mul_of_nonneg_left ih (by norm_num)) h₂)
      _ = (1 / j - 1 / (j + d) + 1 / (j + d + 1) ^ 2) * 32 ^ (j + d + 1) := by ring
      _ ≤ (1 / j - 1 / (j + d + 1)) * 32 ^ (j + d + 1) := by gcongr; linarith
      _ = _ := by push_cast; ring

/-- The same choices but for the first switch. -/
noncomputable def toggle {k : ℕ} (p : Fin (k + 1) → Fin 32) : Fin (k + 1) → Fin 32 :=
  Function.update p 0 (index.symm ((index (p 0)).1 + 1, (index (p 0)).2))

/-- Changing the first switch twice gives the same choices. -/
theorem toggle_toggle {k : ℕ} (p : Fin (k + 1) → Fin 32) : toggle (toggle p) = p := by
  simp [toggle, add_assoc, CharTwo.add_self_eq_zero]

/-- Changing the first switch multiplies the word from the left by the switch at the origin. -/
theorem word_toggle {k : ℕ} (p : Fin (k + 1) → Fin 32) :
    word generator (k + 1) (Function.extend Fin.val (toggle p) 0) =
      SemidirectProduct.inl (.ofAdd (Finsupp.single 0 1)) *
        word generator (k + 1) (Function.extend Fin.val p 0) := by
  induction k with
  | zero =>
    rw [word_extend_succ, word_extend_succ]
    ext : 1 <;> simp [word, toggle, generator, add_comm]
  | succ k ih =>
    have h : Fin.init (toggle p) = toggle (Fin.init p) := Fin.init_update_castSucc p 0 _
    have h' : toggle p (Fin.last (k + 1)) = p (Fin.last (k + 1)) :=
      Function.update_of_ne (Fin.last_pos.ne') _ _
    rw [word_extend_succ, word_extend_succ generator p, h, h', ih, mul_assoc]

/-- In half of the cases the lamp at the origin is on. -/
theorem two_mul_card_lamp (k : ℕ) :
    2 * #{p : Fin (k + 1) → Fin 32 |
      lamp (word generator (k + 1) (Function.extend Fin.val p 0)) = 1} = 32 ^ (k + 1) := by
  have h (p : Fin (k + 1) → Fin 32) :
      lamp (word generator (k + 1) (Function.extend Fin.val (toggle p) 0)) = 1 ↔
        ¬ lamp (word generator (k + 1) (Function.extend Fin.val p 0)) = 1 := by
    rw [word_toggle, lamp_inl_mul, toAdd_ofAdd, Finsupp.single_eq_same]
    generalize lamp (word generator (k + 1) (Function.extend Fin.val p 0)) = x
    revert x
    decide
  have h' : #{p : Fin (k + 1) → Fin 32 |
        lamp (word generator (k + 1) (Function.extend Fin.val p 0)) = 1} =
      #{p : Fin (k + 1) → Fin 32 |
        ¬ lamp (word generator (k + 1) (Function.extend Fin.val p 0)) = 1} :=
    card_nbij' toggle toggle (fun p hp ↦ by simpa [h] using hp) (fun p hp ↦ by simpa [h] using hp)
      (fun p _ ↦ toggle_toggle p) (fun p _ ↦ toggle_toggle p)
  rw [two_mul]
  nth_rw 2 [h']
  rw [card_filter_add_card_filter_not]
  simp

/-- A countable infinite group, elements `g 0, …, g (n - 1)` of it and a set `Z` such that the
number of pairs of alternating words with equal values grows faster than every power of a number
below `n²`, half of the words lie in `Z`, and from some length on at most every eighth word leaves
`Z` again. -/
theorem exists_word : ∃ (n : ℕ) (_ : NeZero n) (G : Type) (_ : Group G) (g : Fin n → G) (Z : Set G),
    Countable G ∧ Infinite G ∧
    (∀ r : ℝ, r < n ^ 2 → ∃ k, 0 < k ∧ r ^ k < Nat.card {q : (Fin k → Fin n) × (Fin k → Fin n) //
      word g k (Function.extend Fin.val q.1 0) = word g k (Function.extend Fin.val q.2 0)}) ∧
    (∀ k, 0 < k →
      2 * Nat.card {p : Fin k → Fin n // word g k (Function.extend Fin.val p 0) ∈ Z} = n ^ k) ∧
    ∃ j, 0 < j ∧ ∀ k, j ≤ k → 8 * Nat.card {p : Fin k → Fin n //
      word g j (Function.extend Fin.val p 0) ∈ Z ∧ word g k (Function.extend Fin.val p 0) ∉ Z} ≤
        n ^ k := by
  classical
  refine ⟨32, inferInstance, Multiplicative (Site →₀ ZMod 2) ⋊[shift] Multiplicative Site,
    inferInstance, generator, {w | lamp w = 1}, ?_, ?_, fun r hr ↦ ?_, fun k hk ↦ ?_,
    8, by norm_num, fun k hk ↦ ?_⟩
  · have : Countable (Multiplicative (Site →₀ ZMod 2)) :=
      inferInstanceAs (Countable (Site →₀ ZMod 2))
    have : Countable (Multiplicative Site) := inferInstanceAs (Countable Site)
    exact SemidirectProduct.equivProd.injective.countable
  · exact .of_injective _ (SemidirectProduct.inr_injective (φ := shift))
  · obtain ⟨k, hk, h⟩ := exists_pow_lt_card (r := r) (by exact_mod_cast hr)
    exact ⟨k, hk, by rwa [Nat.card_eq_fintype_card, Fintype.card_subtype]⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact two_mul_card_lamp k
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    have h := card_lamp_ne_le (j := 8) (by norm_num) d
    have h' : (1 / (8 : ℕ) - 1 / ((8 : ℕ) + d) : ℚ) * 32 ^ (8 + d) ≤ 1 / 8 * 32 ^ (8 + d) := by
      gcongr
      have : (0 : ℚ) ≤ 1 / ((8 : ℕ) + d) := by positivity
      push_cast at this ⊢
      linarith
    have h₁ : #{p : Fin (8 + d) → Fin 32 |
          lamp (word generator 8 (Function.extend Fin.val p 0)) = 1 ∧
            ¬ lamp (word generator (8 + d) (Function.extend Fin.val p 0)) = 1} ≤
        #{p : Fin (8 + d) → Fin 32 |
          lamp (word generator (8 + d) (Function.extend Fin.val p 0)) ≠
            lamp (word generator 8 (Function.extend Fin.val p 0))} := by
      gcongr with p
      exact fun h h' ↦ h.2 (h'.trans h.1)
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have h₂ := (Nat.cast_le (α := ℚ).2 h₁).trans (h.trans h')
    have h₃ : (8 * #{p : Fin (8 + d) → Fin 32 |
          lamp (word generator 8 (Function.extend Fin.val p 0)) = 1 ∧
            ¬ lamp (word generator (8 + d) (Function.extend Fin.val p 0)) = 1} : ℚ) ≤
        32 ^ (8 + d) := by linarith
    exact_mod_cast h₃

end Lamplighter

end ComparisonTheorems.StronglyAmenable

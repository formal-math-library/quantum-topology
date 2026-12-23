/-
Bar-invariant triangular corrections: the linear algebra behind Kashiwara's global bases.
-/
import Canon.Lemmas.Crystal.GlobalBasis
import Canon.Lemmas.Crystal.Global.RegularAtInfinity
import Canon.Lemmas.Crystal.Loop.Lattice
import Canon.Lemmas.Crystal.Loop.Uniqueness

/-!
# Triangular corrections and balanced triples

The linear algebra of Kashiwara's construction of global bases, with no quantum group in it.
The setting is a vector space `V` over `ℚ(q)`, an additive map `bar : V → V` that is semilinear
for the bar involution `q ↦ q⁻¹` of `ℚ(q)`, and a module `L` over the ring `A₀` of rational
functions regular at `q = 0`; `A = ℚ[q, q⁻¹]` is the ring of Laurent polynomials.

## Scalars

* `Crystal.exists_laurent_bar_invariant`: every rational function is congruent modulo `q A₀` to a
  Laurent polynomial fixed by the bar involution (`ℚ(q) = q⁻¹ ℚ[q⁻¹] ⊕ A₀`, and a polar part `p`
  is completed to `p + bar p`).
* `Crystal.eq_zero_of_mem_laurentSubalgebra_of_bar_mem`: `A ∩ q A₀ ∩ bar A₀ = 0`.

## Triangular correction

* `Crystal.exists_triangular_correction`: let `T j` be bar-invariant vectors and `t j` vectors of
  `L`, indexed by a set with a bounded depth function `d`, such that `T j - t j` is a combination
  over `ℚ(q)` of the `T j'` with `d j < d j'`.  Then there are bar-invariant vectors `G j` of `L`
  with `G j ≡ t j` modulo `q L`, such that `G j - T j` is a combination over `A` of the deeper
  `T j'` and `T j - G j` is a combination over `A` of the deeper `G j'`.
* `Crystal.span_image_eq_of_sub_mem`, `Crystal.span_range_eq_of_sub_mem`: two families that are
  triangular with respect to each other have the same span, in every depth.
* `Crystal.exists_triangular`: the triangular correction together with the equality of spans.

## The basis lemma

* `Crystal.exists_eq_X_mul_of_sum_smul_mem_X_smul`, `Crystal.mem_regularAtZero_of_sum_smul_mem`:
  if the classes modulo `q L` of vectors `G j` of `L` are linearly independent over `ℚ`, a
  combination of the `G j` lies in `q L` (in `L`) only if its coefficients lie in `q A₀`
  (in `A₀`).
* `Crystal.eq_zero_of_mem_span`: if moreover the `G j` are bar-invariant, a
  combination `x` of the `G j` over `A` with `x ∈ q L` and `bar x ∈ L` is zero.

## Balanced triples

* `Crystal.setOf_eq_range_of_family`, `Crystal.isBalanced_of_family`,
  `Crystal.global_basis_of_family`: let `VA` be an `A`-submodule of `V` spanned by bar-invariant
  vectors `G j` of `L` whose classes modulo `q L` are linearly independent over `ℚ` and make up a
  set `B` spanning `L / q L`.  Then the triple `(VA, L, bar L)` is balanced, the `G j` are exactly
  the bar-invariant vectors of `VA ∩ L` with class in `B`, and they form a basis of `VA` over `A`
  and, when `VA` spans `V`, of `V` over `ℚ(q)`.
-/

namespace Crystal

open QuantumGroup Polynomial

open scoped Pointwise

/-!
## Scalars
-/

/-- The bar involution of `ℚ(q)` fixes the rational numbers. -/
theorem ratFuncBar_algebraMap_rat (c : ℚ) :
    ratFuncBar (algebraMap ℚ (RatFunc ℚ) c) = algebraMap ℚ (RatFunc ℚ) c := by
  rw [eq_ratCast, map_ratCast]

/-- The rational numbers are Laurent polynomials in `q`. -/
theorem algebraMap_rat_mem_laurentSubalgebra (c : ℚ) :
    algebraMap ℚ (RatFunc ℚ) c ∈ laurentSubalgebra ℚ ℚ := by
  have h := @Subalgebra.algebraMap_mem ℚ (RatFunc ℚ) _ _ (RatFunc.instAlgebraOfPolynomial ℚ ℚ)
    (laurentSubalgebra ℚ ℚ) c
  rw [eq_ratCast] at h ⊢
  exact h

/-- A rational function with a pole of order at most `n` at `q = 0` is congruent modulo
`q A₀` to a Laurent polynomial fixed by the bar involution. -/
theorem exists_laurent_of_X_pow_mul_mem (n : ℕ) : ∀ γ : RatFunc ℚ,
    RatFunc.X ^ n * γ ∈ regularAtZero →
    ∃ a ∈ laurentSubalgebra ℚ ℚ, ratFuncBar a = a ∧
      ∃ y ∈ regularAtZero, γ - a = RatFunc.X * y := by
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  induction n with
  | zero =>
    intro γ hγ
    rw [pow_zero, one_mul] at hγ
    obtain ⟨c, y, hy, h⟩ := exists_rat_add_X_mul hγ
    exact ⟨algebraMap ℚ (RatFunc ℚ) c, algebraMap_rat_mem_laurentSubalgebra c,
      ratFuncBar_algebraMap_rat c, y, hy, by rw [h, add_sub_cancel_left]⟩
  | succ n ih =>
    intro γ hγ
    obtain ⟨c, y, hy, h⟩ := exists_rat_add_X_mul hγ
    have h3 : (RatFunc.X : RatFunc ℚ) ^ (n + 1) * (RatFunc.X⁻¹) ^ (n + 1) = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hX, one_pow]
    have h1 : RatFunc.X ^ n * (γ - algebraMap ℚ (RatFunc ℚ) c *
        ((RatFunc.X⁻¹) ^ (n + 1) + RatFunc.X ^ (n + 1))) =
        y - algebraMap ℚ (RatFunc ℚ) c * RatFunc.X ^ (2 * n + 1) := by
      apply mul_left_cancel₀ hX
      linear_combination h - algebraMap ℚ (RatFunc ℚ) c * h3
    obtain ⟨a', ha', hbar', y', hy', h'⟩ := ih _ (by
      rw [h1]
      exact sub_mem hy (mul_mem (Subalgebra.algebraMap_mem _ c)
        (pow_mem X_mem_regularAtZero _)))
    refine ⟨a' + algebraMap ℚ (RatFunc ℚ) c * ((RatFunc.X⁻¹) ^ (n + 1) + RatFunc.X ^ (n + 1)),
      add_mem ha' (mul_mem (algebraMap_rat_mem_laurentSubalgebra c)
        (add_mem (pow_mem (inv_X_mem_laurentSubalgebra ℚ) _)
          (pow_mem (X_mem_laurentSubalgebra ℚ) _))), ?_, y', hy', ?_⟩
    · rw [map_add, hbar', map_mul, map_add, map_pow, map_pow, map_inv₀, ratFuncBar_X, inv_inv,
        ratFuncBar_algebraMap_rat, add_comm (RatFunc.X ^ (n + 1))]
    · rw [← h']
      ring

/-- Every rational function is congruent modulo `q A₀` to a Laurent polynomial in `q` fixed by
the bar involution: `ℚ(q) = q⁻¹ ℚ[q⁻¹] ⊕ A₀`, and the polar part `p` is corrected by `bar p`. -/
theorem exists_laurent_bar_invariant (γ : RatFunc ℚ) :
    ∃ a ∈ laurentSubalgebra ℚ ℚ, ratFuncBar a = a ∧
      ∃ y ∈ regularAtZero, γ - a = RatFunc.X * y := by
  obtain ⟨n, hn⟩ := exists_X_pow_mul_mem_regularAtZero γ
  exact exists_laurent_of_X_pow_mul_mem n γ hn

/-- A Laurent polynomial in `q` that is regular at `q = 0` and whose image under the bar
involution is regular at `q = 0` is a rational number. -/
theorem exists_rat_eq_of_mem_laurentSubalgebra_of_bar_mem {a : RatFunc ℚ}
    (ha : a ∈ laurentSubalgebra ℚ ℚ) (h0 : a ∈ regularAtZero)
    (h1 : ratFuncBar a ∈ regularAtZero) : ∃ c : ℚ, a = algebraMap ℚ (RatFunc ℚ) c := by
  obtain ⟨p, rfl⟩ := exists_algebraMap_eq_of_mem_laurentSubalgebra ha h0
  obtain ⟨r, hr⟩ := exists_algebraMap_eq_of_mem_laurentSubalgebra
    (ratFuncBar_mem_laurentSubalgebra_rat ha) h1
  refine ⟨p.coeff 0, ?_⟩
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  suffices hp : p = C (p.coeff 0) by
    conv_lhs => rw [hp]
    rw [RatFunc.algebraMap_C, eq_ratCast RatFunc.C, eq_ratCast (algebraMap ℚ (RatFunc ℚ))]
  by_cases hp : p = 0
  · rw [hp, coeff_zero, map_zero]
  let _ : Invertible ((RatFunc.X : RatFunc ℚ)⁻¹) := invertibleOfNonzero (inv_ne_zero hX)
  have h2 := eval₂_reverse_mul_pow (RatFunc.C : ℚ →+* RatFunc ℚ) ((RatFunc.X : RatFunc ℚ)⁻¹) p
  rw [invOf_eq_inv, inv_inv, ← ratFuncBar_algebraMap, ← hr, eval₂_ratFunc_X] at h2
  have h3 : p.reverse = r * X ^ p.natDegree := by
    apply RatFunc.algebraMap_injective ℚ
    rw [map_mul, map_pow, RatFunc.algebraMap_X, ← h2, mul_assoc, ← mul_pow,
      inv_mul_cancel₀ hX, one_pow, mul_one]
  have h4 : p.natDegree = 0 := by
    by_contra hne
    have h5 : p.reverse.coeff 0 = 0 := by
      rw [h3, coeff_mul_X_pow', if_neg (by omega)]
    rw [coeff_zero_reverse] at h5
    exact hp (leadingCoeff_eq_zero.mp h5)
  exact eq_C_of_natDegree_eq_zero h4

/-- A Laurent polynomial in `q` that lies in `q A₀` and whose image under the bar involution is
regular at `q = 0` is zero: `ℚ[q, q⁻¹] ∩ q A₀ ∩ bar A₀ = 0`. -/
theorem eq_zero_of_mem_laurentSubalgebra_of_bar_mem {a : RatFunc ℚ}
    (ha : a ∈ laurentSubalgebra ℚ ℚ) {y : RatFunc ℚ} (hy : y ∈ regularAtZero)
    (h0 : a = RatFunc.X * y) (h1 : ratFuncBar a ∈ regularAtZero) : a = 0 := by
  obtain ⟨c, hc⟩ := exists_rat_eq_of_mem_laurentSubalgebra_of_bar_mem ha
    (h0 ▸ mul_mem X_mem_regularAtZero hy) h1
  have h2 : c = 0 := rat_eq_zero_of_eq_X_mul hy (hc ▸ h0)
  rw [hc, h2, map_zero]

/-!
## Triangular families
-/

section Span

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- Triangular families have nested spans: if every `G j - T j` is a combination of the `T j'`
that are strictly deeper than `j`, then the `G j` of depth at least `n` lie in the span of the
`T j` of depth at least `n`. -/
theorem span_image_le_of_sub_mem {J : Type*} (d : J → ℕ) (T G : J → M)
    (h : ∀ j, G j - T j ∈ Submodule.span R (T '' {j' | d j < d j'})) (n : ℕ) :
    Submodule.span R (G '' {j | n ≤ d j}) ≤ Submodule.span R (T '' {j | n ≤ d j}) := by
  rw [Submodule.span_le]
  rintro _ ⟨j, hj, rfl⟩
  have h2 : G j = T j + (G j - T j) := by abel
  rw [h2]
  exact add_mem (Submodule.subset_span ⟨j, hj, rfl⟩) (Submodule.span_mono
    (Set.image_mono fun j' (hj' : d j < d j') => le_trans hj hj'.le) (h j))

/-- Two families that are triangular with respect to each other have the same span in every
depth. -/
theorem span_image_eq_of_sub_mem {J : Type*} (d : J → ℕ) (T G : J → M)
    (h : ∀ j, G j - T j ∈ Submodule.span R (T '' {j' | d j < d j'}))
    (h' : ∀ j, T j - G j ∈ Submodule.span R (G '' {j' | d j < d j'})) (n : ℕ) :
    Submodule.span R (G '' {j | n ≤ d j}) = Submodule.span R (T '' {j | n ≤ d j}) :=
  le_antisymm (span_image_le_of_sub_mem d T G h n) (span_image_le_of_sub_mem d G T h' n)

/-- Two families that are triangular with respect to each other have the same span. -/
theorem span_range_eq_of_sub_mem {J : Type*} (d : J → ℕ) (T G : J → M)
    (h : ∀ j, G j - T j ∈ Submodule.span R (T '' {j' | d j < d j'}))
    (h' : ∀ j, T j - G j ∈ Submodule.span R (G '' {j' | d j < d j'})) :
    Submodule.span R (Set.range G) = Submodule.span R (Set.range T) := by
  have h0 := span_image_eq_of_sub_mem d T G h h' 0
  have h1 : {j : J | 0 ≤ d j} = Set.univ := Set.eq_univ_of_forall fun j => Nat.zero_le _
  rwa [h1, Set.image_univ, Set.image_univ] at h0

end Span

section Triangular

variable {V : Type*} [AddCommGroup V] [Module (RatFunc ℚ) V]

/-- A combination over `ℚ[q, q⁻¹]` is a combination over `ℚ(q)`. -/
theorem mem_span_of_mem_span_laurent {S : Set V} {x : V}
    (hx : x ∈ Submodule.span (laurentSubalgebra ℚ ℚ) S) : x ∈ Submodule.span (RatFunc ℚ) S := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul a x _ hx => exact Submodule.smul_mem _ (a : RatFunc ℚ) hx

/-- A combination over `ℚ(q)` of bar-invariant vectors of an `A₀`-module `L` is congruent modulo
`q L` to a bar-invariant combination of the same vectors over `ℚ[q, q⁻¹]`. -/
theorem exists_mem_span_laurent_bar_invariant (bar : V →+ V)
    (hbar : ∀ (a : RatFunc ℚ) (v : V), bar (a • v) = ratFuncBar a • bar v)
    (L : Submodule regularAtZero V) {S : Set V} (hS : ∀ s ∈ S, bar s = s) (hSL : ∀ s ∈ S, s ∈ L)
    {v : V} (hv : v ∈ Submodule.span (RatFunc ℚ) S) :
    ∃ w ∈ Submodule.span (laurentSubalgebra ℚ ℚ) S, bar w = w ∧
      v - w ∈ (RatFunc.X : RatFunc ℚ) • L := by
  induction hv using Submodule.closure_induction with
  | zero => exact ⟨0, zero_mem _, map_zero bar, by rw [sub_zero]; exact zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨w₁, hw₁, hb₁, h₁⟩ := hx
    obtain ⟨w₂, hw₂, hb₂, h₂⟩ := hy
    refine ⟨w₁ + w₂, add_mem hw₁ hw₂, by rw [map_add, hb₁, hb₂], ?_⟩
    rw [add_sub_add_comm]
    exact add_mem h₁ h₂
  | smul_mem γ s hs =>
    obtain ⟨a, ha, hab, y, hy, hγ⟩ := exists_laurent_bar_invariant γ
    refine ⟨a • s, ?_, ?_, ?_⟩
    · exact Submodule.smul_mem _ (⟨a, ha⟩ : laurentSubalgebra ℚ ℚ) (Submodule.subset_span hs)
    · rw [hbar, hab, hS s hs]
    · rw [← sub_smul, hγ, mul_smul]
      exact Submodule.smul_mem_pointwise_smul _ _ _ (L.smul_mem ⟨y, hy⟩ (hSL s hs))

/-- **Triangular correction.**  Let `bar` be an additive map of `V` that is semilinear for the bar
involution of `ℚ(q)`, let `L` be an `A₀`-submodule of `V` and let `d` be a bounded depth function
on an index set.  Let `T j` be bar-invariant vectors and `t j` vectors of `L` such that every
`T j - t j` is a combination over `ℚ(q)` of the `T j'` with `d j < d j'`.  Then there are
bar-invariant vectors `G j` of `L`, congruent to `t j` modulo `q L`, such that `G j - T j` is a
combination over `ℚ[q, q⁻¹]` of the `T j'` with `d j < d j'`, and `T j - G j` is a combination
over `ℚ[q, q⁻¹]` of the `G j'` with `d j < d j'`. -/
theorem exists_triangular_correction {J : Type*} (bar : V →+ V)
    (hbar : ∀ (a : RatFunc ℚ) (v : V), bar (a • v) = ratFuncBar a • bar v)
    (L : Submodule regularAtZero V) (d : J → ℕ) {N : ℕ} (hd : ∀ j, d j ≤ N)
    (T t : J → V) (hT : ∀ j, bar (T j) = T j) (ht : ∀ j, t j ∈ L)
    (hTt : ∀ j, T j - t j ∈ Submodule.span (RatFunc ℚ) (T '' {j' | d j < d j'})) :
    ∃ G : J → V,
      (∀ j, G j - T j ∈ Submodule.span (laurentSubalgebra ℚ ℚ) (T '' {j' | d j < d j'})) ∧
      (∀ j, T j - G j ∈ Submodule.span (laurentSubalgebra ℚ ℚ) (G '' {j' | d j < d j'})) ∧
      (∀ j, bar (G j) = G j) ∧ (∀ j, G j ∈ L) ∧
      ∀ j, G j - t j ∈ (RatFunc.X : RatFunc ℚ) • L := by
  have key : ∀ m : ℕ, ∃ G : J → V, ∀ j, N + 1 ≤ d j + m →
      G j - T j ∈ Submodule.span (laurentSubalgebra ℚ ℚ) (T '' {j' | d j < d j'}) ∧
      T j - G j ∈ Submodule.span (laurentSubalgebra ℚ ℚ) (G '' {j' | d j < d j'}) ∧
      bar (G j) = G j ∧ G j ∈ L ∧ G j - t j ∈ (RatFunc.X : RatFunc ℚ) • L := by
    intro m
    induction m with
    | zero => exact ⟨T, fun j hj => absurd (hd j) (by omega)⟩
    | succ m ih =>
      obtain ⟨G, hG⟩ := ih
      -- the deeper `G` are combinations of the deeper `T` and conversely
      have hGT : ∀ j, N ≤ d j + m → ∀ j', d j < d j' →
          G j' ∈ Submodule.span (laurentSubalgebra ℚ ℚ) (T '' {j' | d j < d j'}) := by
        intro j hj j' hj'
        have h1 := (hG j' (by omega)).1
        have h2 : G j' = T j' + (G j' - T j') := by abel
        rw [h2]
        exact add_mem (Submodule.subset_span ⟨j', hj', rfl⟩) (Submodule.span_mono
          (Set.image_mono fun j'' (hj'' : d j' < d j'') => lt_trans hj' hj'') h1)
      have hTG : ∀ j, N ≤ d j + m → ∀ j', d j < d j' →
          T j' ∈ Submodule.span (laurentSubalgebra ℚ ℚ) (G '' {j' | d j < d j'}) := by
        intro j hj j' hj'
        have h1 := (hG j' (by omega)).2.1
        have h2 : T j' = G j' + (T j' - G j') := by abel
        rw [h2]
        exact add_mem (Submodule.subset_span ⟨j', hj', rfl⟩) (Submodule.span_mono
          (Set.image_mono fun j'' (hj'' : d j' < d j'') => lt_trans hj' hj'') h1)
      have hw : ∀ j, ∃ w : V, d j + m = N →
          w ∈ Submodule.span (laurentSubalgebra ℚ ℚ) (G '' {j' | d j < d j'}) ∧ bar w = w ∧
            T j - t j - w ∈ (RatFunc.X : RatFunc ℚ) • L := by
        intro j
        by_cases hj : d j + m = N
        · have h1 : T j - t j ∈ Submodule.span (RatFunc ℚ) (G '' {j' | d j < d j'}) := by
            refine Submodule.span_le.mpr ?_ (hTt j)
            rintro _ ⟨j', hj', rfl⟩
            exact mem_span_of_mem_span_laurent (hTG j (by omega) j' hj')
          obtain ⟨w, hw, hb, h⟩ := exists_mem_span_laurent_bar_invariant bar hbar L
            (S := G '' {j' | d j < d j'}) (by
              rintro _ ⟨j', hj', rfl⟩
              exact (hG j' (by have : d j < d j' := hj'; omega)).2.2.1) (by
              rintro _ ⟨j', hj', rfl⟩
              exact (hG j' (by have : d j < d j' := hj'; omega)).2.2.2.1) h1
          exact ⟨w, fun _ => ⟨hw, hb, h⟩⟩
        · exact ⟨0, fun h => absurd h hj⟩
      choose w hw using hw
      classical
      let G' : J → V := fun j => if N + 1 ≤ d j + m then G j else T j - w j
      have hold : ∀ j, N + 1 ≤ d j + m → G' j = G j := fun j hj => if_pos hj
      have hnew : ∀ j, ¬ N + 1 ≤ d j + m → G' j = T j - w j := fun j hj => if_neg hj
      have himg : ∀ j, N ≤ d j + m → G' '' {j' | d j < d j'} = G '' {j' | d j < d j'} :=
        fun j hj => Set.image_congr fun j' (hj' : d j < d j') => hold j' (by omega)
      refine ⟨G', fun j hj => ?_⟩
      by_cases hj' : N + 1 ≤ d j + m
      · rw [hold j hj', himg j (by omega)]
        exact hG j hj'
      · obtain ⟨hw1, hw2, hw3⟩ := hw j (by omega)
        rw [hnew j hj', himg j (by omega)]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [sub_sub_cancel_left]
          refine neg_mem (Submodule.span_le.mpr ?_ hw1)
          rintro _ ⟨j', hj', rfl⟩
          exact hGT j (by omega) j' hj'
        · rwa [sub_sub_cancel]
        · rw [map_sub, hT, hw2]
        · have h1 : T j - w j = t j + (T j - t j - w j) := by abel
          rw [h1]
          exact add_mem (ht j) (X_smul_le L hw3)
        · have h1 : T j - w j - t j = T j - t j - w j := by abel
          rw [h1]
          exact hw3
  obtain ⟨G, hG⟩ := key (N + 1)
  exact ⟨G, fun j => (hG j (by omega)).1, fun j => (hG j (by omega)).2.1,
    fun j => (hG j (by omega)).2.2.1, fun j => (hG j (by omega)).2.2.2.1,
    fun j => (hG j (by omega)).2.2.2.2⟩

/-- **Triangular correction**, in the form used for global bases: the corrected family `G` is
bar-invariant, lies in `L`, is congruent to `t` modulo `q L`, differs from `T` by combinations
over `ℚ[q, q⁻¹]` of deeper members of `T`, and spans the same module over `ℚ[q, q⁻¹]` as `T`. -/
theorem exists_triangular (L : Submodule regularAtZero V) (bar : V →+ V)
    (hbar : ∀ (a : RatFunc ℚ) (v : V), bar (a • v) = ratFuncBar a • bar v)
    {J : Type*} (d : J → ℕ) (N : ℕ) (hd : ∀ j, d j ≤ N) (T t : J → V)
    (hT : ∀ j, bar (T j) = T j) (ht : ∀ j, t j ∈ L)
    (hTt : ∀ j, T j - t j ∈ Submodule.span (RatFunc ℚ) (T '' {j' | d j < d j'})) :
    ∃ G : J → V,
      (∀ j, G j - T j ∈ Submodule.span (laurentSubalgebra ℚ ℚ) (T '' {j' | d j < d j'})) ∧
      (∀ j, bar (G j) = G j) ∧ (∀ j, G j ∈ L) ∧
      (∀ j, G j - t j ∈ (RatFunc.X : RatFunc ℚ) • L) ∧
      Submodule.span (laurentSubalgebra ℚ ℚ) (Set.range G) =
        Submodule.span (laurentSubalgebra ℚ ℚ) (Set.range T) := by
  obtain ⟨G, h1, h2, h3, h4, h5⟩ := exists_triangular_correction bar hbar L d hd T t hT ht hTt
  exact ⟨G, h1, h3, h4, h5, span_range_eq_of_sub_mem d T G h1 h2⟩

/-!
## The basis lemma
-/

/-- Multiplication by a nonnegative power of `q` preserves `q L`. -/
theorem X_zpow_smul_mem_X_smul (L : Submodule regularAtZero V) {k : ℤ} (hk : 0 ≤ k) {x : V}
    (hx : x ∈ (RatFunc.X : RatFunc ℚ) • L) :
    (RatFunc.X : RatFunc ℚ) ^ k • x ∈ (RatFunc.X : RatFunc ℚ) • L := by
  rw [mem_X_smul_iff] at hx ⊢
  rw [smul_comm]
  exact L.smul_mem ⟨_, X_zpow_mem_regularAtZero hk⟩ hx

/-- If the classes modulo `q L` of vectors `G j` of `L` are linearly independent over `ℚ`, then
a combination of the `G j` that lies in `q L` has all its coefficients in `q A₀`. -/
theorem exists_eq_X_mul_of_sum_smul_mem_X_smul [Module ℚ V] {J : Type*}
    (L : Submodule regularAtZero V) (G : J → V) (hG : ∀ j, G j ∈ L)
    (hind : LinearIndependent ℚ
      (fun j => (Submodule.Quotient.mk (G j) : V ⧸ (RatFunc.X : RatFunc ℚ) • L)))
    (s : Finset J) (c : J → RatFunc ℚ)
    (h : ∑ j ∈ s, c j • G j ∈ (RatFunc.X : RatFunc ℚ) • L) :
    ∀ j ∈ s, ∃ y ∈ regularAtZero, c j = RatFunc.X * y := by
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  intro j hj
  by_cases hall : ∃ j ∈ s, c j ≠ 0
  · obtain ⟨k, hk, j₀, hj₀, hne⟩ := exists_X_zpow_mul_mem_regularAtZero s c hall
    have hk' : k ≤ -1 := by
      by_contra hk0
      have h1 : ∑ j ∈ s, (RatFunc.X ^ k * c j) • G j ∈ (RatFunc.X : RatFunc ℚ) • L := by
        simp_rw [mul_smul]
        rw [← Finset.smul_sum]
        exact X_zpow_smul_mem_X_smul L (by omega) h
      have h2 : ((RatFunc.X : RatFunc ℚ) • L).mkQ (∑ j ∈ s, (RatFunc.X ^ k * c j) • G j) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr h1
      rw [map_sum] at h2
      simp only [Submodule.mkQ_apply] at h2
      rw [Finset.sum_congr rfl fun j hj => mk_smul_eq_evalZero_smul L (hk j hj) (hG j)] at h2
      exact hne (linearIndependent_iff'.mp hind s _ h2 j₀ hj₀)
    refine ⟨RatFunc.X ^ (-k - 1) * (RatFunc.X ^ k * c j),
      mul_mem (X_zpow_mem_regularAtZero (by omega)) (hk j hj), ?_⟩
    rw [← mul_assoc, ← mul_assoc, ← zpow_one_add₀ hX, ← zpow_add₀ hX]
    have h3 : 1 + (-k - 1) + k = 0 := by ring
    rw [h3, zpow_zero, one_mul]
  · push Not at hall
    exact ⟨0, zero_mem _, by rw [hall j hj, mul_zero]⟩

/-- If the classes modulo `q L` of vectors `G j` of `L` are linearly independent over `ℚ`, then
a combination of the `G j` that lies in `L` has all its coefficients in `A₀`. -/
theorem mem_regularAtZero_of_sum_smul_mem [Module ℚ V] {J : Type*}
    (L : Submodule regularAtZero V) (G : J → V) (hG : ∀ j, G j ∈ L)
    (hind : LinearIndependent ℚ
      (fun j => (Submodule.Quotient.mk (G j) : V ⧸ (RatFunc.X : RatFunc ℚ) • L)))
    (s : Finset J) (c : J → RatFunc ℚ) (h : ∑ j ∈ s, c j • G j ∈ L) :
    ∀ j ∈ s, c j ∈ regularAtZero := by
  intro j hj
  have h1 : ∑ j ∈ s, (RatFunc.X * c j) • G j ∈ (RatFunc.X : RatFunc ℚ) • L := by
    simp_rw [mul_smul]
    rw [← Finset.smul_sum]
    exact Submodule.smul_mem_pointwise_smul _ _ _ h
  obtain ⟨y, hy, h2⟩ := exists_eq_X_mul_of_sum_smul_mem_X_smul L G hG hind s _ h1 j hj
  rwa [mul_left_cancel₀ RatFunc.X_ne_zero h2]

/-- **Basis lemma.**  Let the `G j` be bar-invariant vectors of `L` whose classes modulo `q L`
are linearly independent over `ℚ`.  A combination `x` of the `G j` over `ℚ[q, q⁻¹]` with
`x ∈ q L` and `bar x ∈ L` is zero. -/
theorem eq_zero_of_mem_span [Module ℚ V] (L : Submodule regularAtZero V) (bar : V →+ V)
    (hbar : ∀ (a : RatFunc ℚ) (v : V), bar (a • v) = ratFuncBar a • bar v)
    {J : Type*} (G : J → V) (hG : ∀ j, G j ∈ L) (hGbar : ∀ j, bar (G j) = G j)
    (hind : LinearIndependent ℚ
      (fun j => (Submodule.Quotient.mk (G j) : V ⧸ (RatFunc.X : RatFunc ℚ) • L)))
    {x : V} (hx : x ∈ Submodule.span (laurentSubalgebra ℚ ℚ) (Set.range G))
    (hxL : x ∈ (RatFunc.X : RatFunc ℚ) • L) (hbx : bar x ∈ L) : x = 0 := by
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx
  have h1 : (c.sum fun j a => a • G j) = ∑ j ∈ c.support, ((c j : RatFunc ℚ)) • G j := rfl
  rw [h1] at hxL hbx ⊢
  have h2 := exists_eq_X_mul_of_sum_smul_mem_X_smul L G hG hind c.support
    (fun j => (c j : RatFunc ℚ)) hxL
  rw [map_sum] at hbx
  simp only [hbar, hGbar] at hbx
  have h3 := mem_regularAtZero_of_sum_smul_mem L G hG hind c.support
    (fun j => ratFuncBar (c j : RatFunc ℚ)) hbx
  refine Finset.sum_eq_zero fun j hj => ?_
  obtain ⟨y, hy, h4⟩ := h2 j hj
  rw [eq_zero_of_mem_laurentSubalgebra_of_bar_mem (c j).2 hy h4 (h3 j hj), zero_smul]

end Triangular

/-!
## Balanced triples
-/

section Balanced

variable {V : Type*} [AddCommGroup V] [Module (RatFunc ℚ) V]

/-- A family that is linearly independent over `ℚ(q)` is linearly independent over
`ℚ[q, q⁻¹]`. -/
theorem linearIndependent_laurent_of_linearIndependent {ι : Type*} {v : ι → V}
    (h : LinearIndependent (RatFunc ℚ) v) : LinearIndependent (laurentSubalgebra ℚ ℚ) v :=
  h.restrict_scalars (by
    intro a b hab
    simpa [Subalgebra.smul_def] using hab)


/-- The Laurent polynomials are the `ℚ`-subalgebra of `ℚ(q)` generated by `q` and `q⁻¹`. -/
theorem mem_laurentSubalgebra_iff {a : RatFunc ℚ} :
    a ∈ laurentSubalgebra ℚ ℚ ↔
      a ∈ Algebra.adjoin ℚ {(RatFunc.X : RatFunc ℚ), RatFunc.X⁻¹} := by
  constructor
  · intro ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · exact Algebra.subset_adjoin (Or.inl rfl)
      · exact Algebra.subset_adjoin (Or.inr (by simp [genericParameter]))
    | algebraMap r =>
      have h := Subalgebra.algebraMap_mem
        (Algebra.adjoin ℚ {(RatFunc.X : RatFunc ℚ), RatFunc.X⁻¹}) r
      rw [eq_ratCast] at h ⊢
      exact h
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  · intro ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · exact X_mem_laurentSubalgebra ℚ
      · exact inv_X_mem_laurentSubalgebra ℚ
    | algebraMap r =>
      have h := algebraMap_rat_mem_laurentSubalgebra r
      rw [eq_ratCast] at h ⊢
      exact h
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy

/-- The span of a set over `laurentSubalgebra ℚ ℚ` is its span over the subalgebra generated by
`q` and `q⁻¹`. -/
theorem mem_span_laurentSubalgebra_iff {S : Set V} {x : V} :
    x ∈ Submodule.span (laurentSubalgebra ℚ ℚ) S ↔
      x ∈ Submodule.span (Algebra.adjoin ℚ {(RatFunc.X : RatFunc ℚ), RatFunc.X⁻¹}) S := by
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span hy
    | zero => exact zero_mem _
    | add y z _ _ hy hz => exact add_mem hy hz
    | smul a y _ hy => exact Submodule.smul_mem _ ⟨a, mem_laurentSubalgebra_iff.mp a.2⟩ hy
  · intro hx
    induction hx using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span hy
    | zero => exact zero_mem _
    | add y z _ _ hy hz => exact add_mem hy hz
    | smul a y _ hy => exact Submodule.smul_mem _ ⟨a, mem_laurentSubalgebra_iff.mpr a.2⟩ hy

/-- The image of the `A₀`-span of a family of bar-invariant vectors under a semilinear involution
is the span of the family over the functions regular at infinity. -/
theorem mem_image_span_iff {J : Type*} (bar : V →+ V) (G : J → V)
    (hbar : ∀ (a : RatFunc ℚ) (v : V), bar (a • v) = ratFuncBar a • bar v)
    (hbb : ∀ v, bar (bar v) = v) (hGbar : ∀ j, bar (G j) = G j) (x : V) :
    x ∈ bar '' (Submodule.span regularAtZero (Set.range G) : Set V) ↔
      x ∈ (Submodule.span regularAtInfinity (Set.range G) : Set V) := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨j, rfl⟩
      rw [hGbar]
      exact Submodule.subset_span ⟨j, rfl⟩
    · rw [map_zero]
      exact zero_mem _
    · intro u v _ _ hu hv
      rw [map_add]
      exact add_mem hu hv
    · intro a u _ hu
      rw [Subalgebra.smul_def, hbar]
      refine Submodule.smul_mem _ (⟨ratFuncBar a, ?_⟩ : regularAtInfinity) hu
      rw [mem_regularAtInfinity_iff_ratFuncBar_mem, ratFuncBar_ratFuncBar]
      exact a.2
  · intro hx
    refine ⟨bar x, ?_, hbb x⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨j, rfl⟩
      rw [hGbar]
      exact Submodule.subset_span ⟨j, rfl⟩
    · rw [map_zero]
      exact zero_mem _
    · intro u v _ _ hu hv
      rw [map_add]
      exact add_mem hu hv
    · intro a u _ hu
      rw [Subalgebra.smul_def, hbar]
      exact Submodule.smul_mem _
        (⟨ratFuncBar a, mem_regularAtInfinity_iff_ratFuncBar_mem.mp a.2⟩ : regularAtZero) hu

/-- If the classes modulo `q L` of vectors `G j` of `L` are linearly independent over `ℚ` and the
`G j` span `V` over `ℚ(q)`, then `L` is their span over `A₀`. -/
theorem eq_span_range_of_linearIndependent_mk [Module ℚ V] {J : Type*}
    (L : Submodule regularAtZero V) (G : J → V) (hGL : ∀ j, G j ∈ L)
    (hind : LinearIndependent ℚ
      (fun j => (Submodule.Quotient.mk (G j) : V ⧸ (RatFunc.X : RatFunc ℚ) • L)))
    (htop : Submodule.span (RatFunc ℚ) (Set.range G) = ⊤) :
    L = Submodule.span regularAtZero (Set.range G) := by
  refine le_antisymm (fun x hx => ?_) (Submodule.span_le.mpr (Set.range_subset_iff.mpr hGL))
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
    (htop ▸ Submodule.mem_top : x ∈ Submodule.span (RatFunc ℚ) (Set.range G))
  rw [Finsupp.sum] at hc
  rw [← hc] at hx ⊢
  exact sum_mem fun j hj => Submodule.smul_mem _
    (⟨c j, mem_regularAtZero_of_sum_smul_mem L G hGL hind c.support c hx j hj⟩ : regularAtZero)
    (Submodule.subset_span ⟨j, rfl⟩)

variable [Module ℚ V] {J : Type*}
  (bar : V →+ V) (VA : Submodule (laurentSubalgebra ℚ ℚ) V) (L : Submodule regularAtZero V)
  (B : Set (V ⧸ (RatFunc.X : RatFunc ℚ) • L)) (G : J → V)

/-- Let `VA` be spanned over `ℚ[q, q⁻¹]` by bar-invariant vectors `G j` of `L` whose classes
modulo `q L` are linearly independent over `ℚ` and make up the set `B`.  Then the bar-invariant
vectors of `VA ∩ L` with class in `B` are exactly the `G j`. -/
theorem setOf_eq_range_of_family
    (hbar : ∀ (a : RatFunc ℚ) (v : V), bar (a • v) = ratFuncBar a • bar v)
    (hind : LinearIndependent ℚ
      (fun j => (Submodule.Quotient.mk (G j) : V ⧸ (RatFunc.X : RatFunc ℚ) • L)))
    (hGA : ∀ j, G j ∈ VA) (hGL : ∀ j, G j ∈ L) (hGbar : ∀ j, bar (G j) = G j)
    (hGB : ∀ j, Submodule.Quotient.mk (G j) ∈ B)
    (hsurj : ∀ b ∈ B, ∃ j, Submodule.Quotient.mk (G j) = b)
    (hspan : VA ≤ Submodule.span (laurentSubalgebra ℚ ℚ) (Set.range G)) :
    {x | x ∈ VA ∧ x ∈ L ∧ bar x = x ∧ Submodule.Quotient.mk x ∈ B} = Set.range G := by
  ext x
  constructor
  · rintro ⟨hxA, hxL, hxb, hxB⟩
    obtain ⟨j, hj⟩ := hsurj _ hxB
    refine ⟨j, ?_⟩
    have hz : x - G j = 0 := by
      refine eq_zero_of_mem_span L bar hbar G hGL hGbar hind
        (hspan (sub_mem hxA (hGA j))) ?_ ?_
      · exact (Submodule.Quotient.eq _).mp hj.symm
      · rw [map_sub, hxb, hGbar]
        exact sub_mem hxL (hGL j)
    exact (sub_eq_zero.mp hz).symm
  · rintro ⟨j, rfl⟩
    exact ⟨hGA j, hGL j, hGbar j, hGB j⟩

/-- **Balanced triples: the bijection.**  Let `VA` be spanned over `ℚ[q, q⁻¹]` by bar-invariant
vectors `G j` of `L` whose classes modulo `q L` are linearly independent over `ℚ` and exhaust a
set `B` that spans `L / q L` over `ℚ`, and let `bar` be an involution.  Then every class of `L`
modulo `q L` has exactly one representative in `VA ∩ L ∩ bar L`. -/
theorem existsUnique_of_family
    (hbar : ∀ (a : RatFunc ℚ) (v : V), bar (a • v) = ratFuncBar a • bar v)
    (hbb : ∀ v, bar (bar v) = v)
    (hBspan : ∀ x ∈ L, Submodule.Quotient.mk x ∈ Submodule.span ℚ B)
    (hind : LinearIndependent ℚ
      (fun j => (Submodule.Quotient.mk (G j) : V ⧸ (RatFunc.X : RatFunc ℚ) • L)))
    (hGA : ∀ j, G j ∈ VA) (hGL : ∀ j, G j ∈ L) (hGbar : ∀ j, bar (G j) = G j)
    (hsurj : ∀ b ∈ B, ∃ j, Submodule.Quotient.mk (G j) = b)
    (hspan : VA ≤ Submodule.span (laurentSubalgebra ℚ ℚ) (Set.range G)) :
    ∀ y ∈ L, ∃! x, x ∈ VA.toAddSubgroup ∧ x ∈ L ∧ x ∈ AddSubgroup.map bar L.toAddSubgroup ∧
      x - y ∈ (RatFunc.X : RatFunc ℚ) • L := by
  intro y hy
  have hex : ∀ β ∈ Submodule.span ℚ B, ∃ x, x ∈ VA ∧ x ∈ L ∧ bar x = x ∧
      Submodule.Quotient.mk x = β := by
    intro β hβ
    induction hβ using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨j, hj⟩ := hsurj b hb
      exact ⟨G j, hGA j, hGL j, hGbar j, hj⟩
    | zero => exact ⟨0, zero_mem _, zero_mem _, map_zero _, Submodule.Quotient.mk_zero _⟩
    | add β₁ β₂ _ _ h₁ h₂ =>
      obtain ⟨x₁, ha₁, hl₁, hb₁, rfl⟩ := h₁
      obtain ⟨x₂, ha₂, hl₂, hb₂, rfl⟩ := h₂
      exact ⟨x₁ + x₂, add_mem ha₁ ha₂, add_mem hl₁ hl₂, by rw [map_add, hb₁, hb₂],
        Submodule.Quotient.mk_add _⟩
    | smul c β _ h =>
      obtain ⟨x, ha, hl, hb, rfl⟩ := h
      have hc : c • x = algebraMap ℚ (RatFunc ℚ) c • x := (algebraMap_smul (RatFunc ℚ) c x).symm
      refine ⟨c • x, ?_, ?_, ?_, Submodule.Quotient.mk_smul _ _ _⟩
      · rw [hc]
        exact VA.smul_mem ⟨_, algebraMap_rat_mem_laurentSubalgebra c⟩ ha
      · rw [hc]
        exact L.smul_mem ⟨_, Subalgebra.algebraMap_mem _ c⟩ hl
      · rw [hc, hbar, ratFuncBar_algebraMap_rat, hb]
  obtain ⟨x, hxA, hxL, hxb, hxy⟩ := hex _ (hBspan y hy)
  refine ⟨x, ⟨hxA, hxL, ⟨x, hxL, hxb⟩, (Submodule.Quotient.eq _).mp hxy⟩, ?_⟩
  rintro x' ⟨hA', hL', ⟨l', hl', rfl⟩, hy'⟩
  have hz : bar l' - x = 0 := by
    refine eq_zero_of_mem_span L bar hbar G hGL hGbar hind
      (hspan (sub_mem hA' hxA)) ?_ ?_
    · have h1 : bar l' - x = (bar l' - y) - (x - y) := by abel
      rw [h1]
      exact sub_mem hy' ((Submodule.Quotient.eq _).mp hxy)
    · rw [map_sub, hbb, hxb]
      exact sub_mem hl' hxL
  exact sub_eq_zero.mp hz

/-- **Balanced triples.**  Let `VA` be an `A`-submodule of `V`, with `A = ℚ[q, q⁻¹]`, that spans
`V` over `ℚ(q)` and is spanned over `A` by bar-invariant vectors `G j` of `L` whose classes
modulo `q L` are linearly independent over `ℚ` and exhaust a set `B` that spans `L / q L` over
`ℚ`, and let `bar` be an involution.  Then the triple `(VA, L, bar L)` is balanced: the three
members are modules over `A`, over `A₀` and over the functions regular at infinity, each of them
spans `V`, and every class of `L` modulo `q L` has exactly one representative in their
intersection. -/
theorem isBalanced_of_family
    (hbar : ∀ (a : RatFunc ℚ) (v : V), bar (a • v) = ratFuncBar a • bar v)
    (hbb : ∀ v, bar (bar v) = v)
    (hBspan : ∀ x ∈ L, Submodule.Quotient.mk x ∈ Submodule.span ℚ B)
    (hind : LinearIndependent ℚ
      (fun j => (Submodule.Quotient.mk (G j) : V ⧸ (RatFunc.X : RatFunc ℚ) • L)))
    (hGA : ∀ j, G j ∈ VA) (hGL : ∀ j, G j ∈ L) (hGbar : ∀ j, bar (G j) = G j)
    (hsurj : ∀ b ∈ B, ∃ j, Submodule.Quotient.mk (G j) = b)
    (hspan : VA ≤ Submodule.span (laurentSubalgebra ℚ ℚ) (Set.range G))
    (htop : Submodule.span (RatFunc ℚ) (VA : Set V) = ⊤) :
    IsBalanced VA.toAddSubgroup L (AddSubgroup.map bar L.toAddSubgroup) := by
  have hGtop : Submodule.span (RatFunc ℚ) (Set.range G) = ⊤ := by
    rw [eq_top_iff, ← htop, Submodule.span_le]
    intro x hx
    exact mem_span_of_mem_span_laurent (hspan hx)
  have hK : LinearIndependent (RatFunc ℚ) (fun x : Set.range G => (x : V)) :=
    (linearIndependent_of_linearIndependent_mk L G hGL hind).linearIndepOn_id
  have hVA : VA = Submodule.span (laurentSubalgebra ℚ ℚ) (Set.range G) :=
    le_antisymm hspan (Submodule.span_le.mpr (Set.range_subset_iff.mpr hGA))
  have hzero : L = Submodule.span regularAtZero (Set.range G) :=
    eq_span_range_of_linearIndependent_mk L G hGL hind hGtop
  refine ⟨⟨Set.range G, hK, hGtop, ?_⟩, ⟨Set.range G, hK, hGtop, congrArg SetLike.coe hzero⟩,
    ⟨Set.range G, hK, hGtop, ?_⟩,
    existsUnique_of_family bar VA L B G hbar hbb hBspan hind hGA hGL hGbar hsurj hspan⟩
  · ext x
    rw [Submodule.coe_toAddSubgroup, hVA, SetLike.mem_coe, SetLike.mem_coe]
    exact mem_span_laurentSubalgebra_iff
  · ext x
    rw [AddSubgroup.coe_map, hzero]
    exact mem_image_span_iff bar G hbar hbb hGbar x

/-- **Global bases from a family.**  Let `VA` be an `A`-submodule of `V`, with `A = ℚ[q, q⁻¹]`,
that spans `V` over `ℚ(q)` and is spanned over `A` by bar-invariant vectors `G j` of `L` whose
classes modulo `q L` are linearly independent over `ℚ` and make up a set `B` that spans `L / q L`
over `ℚ`; let `bar` be an involution.  Then: the triple `(VA, L, bar L)` is balanced; every
member of `B` is the class of exactly one bar-invariant vector of `VA ∩ L` with class in `B`;
and these vectors form a basis of `VA` over `A` and a basis of `V` over `ℚ(q)`. -/
theorem global_basis_of_family
    (hbar : ∀ (a : RatFunc ℚ) (v : V), bar (a • v) = ratFuncBar a • bar v)
    (hbb : ∀ v, bar (bar v) = v)
    (hBspan : ∀ x ∈ L, Submodule.Quotient.mk x ∈ Submodule.span ℚ B)
    (hind : LinearIndependent ℚ
      (fun j => (Submodule.Quotient.mk (G j) : V ⧸ (RatFunc.X : RatFunc ℚ) • L)))
    (hGA : ∀ j, G j ∈ VA) (hGL : ∀ j, G j ∈ L) (hGbar : ∀ j, bar (G j) = G j)
    (hGB : ∀ j, Submodule.Quotient.mk (G j) ∈ B)
    (hsurj : ∀ b ∈ B, ∃ j, Submodule.Quotient.mk (G j) = b)
    (hspan : VA ≤ Submodule.span (laurentSubalgebra ℚ ℚ) (Set.range G))
    (htop : Submodule.span (RatFunc ℚ) (VA : Set V) = ⊤) :
    IsBalanced VA.toAddSubgroup L (AddSubgroup.map bar L.toAddSubgroup) ∧
      (∀ b ∈ B, ∃! x, x ∈ {x | x ∈ VA ∧ x ∈ L ∧ bar x = x ∧ Submodule.Quotient.mk x ∈ B} ∧
        Submodule.Quotient.mk x = b) ∧
      LinearIndependent (laurentSubalgebra ℚ ℚ)
        (fun x : {x | x ∈ VA ∧ x ∈ L ∧ bar x = x ∧ Submodule.Quotient.mk x ∈ B} => (x : V)) ∧
      Submodule.span (laurentSubalgebra ℚ ℚ)
        {x | x ∈ VA ∧ x ∈ L ∧ bar x = x ∧ Submodule.Quotient.mk x ∈ B} = VA ∧
      LinearIndependent (RatFunc ℚ)
        (fun x : {x | x ∈ VA ∧ x ∈ L ∧ bar x = x ∧ Submodule.Quotient.mk x ∈ B} => (x : V)) ∧
      Submodule.span (RatFunc ℚ)
        {x | x ∈ VA ∧ x ∈ L ∧ bar x = x ∧ Submodule.Quotient.mk x ∈ B} = ⊤ := by
  have hset := setOf_eq_range_of_family bar VA L B G hbar hind hGA hGL hGbar hGB hsurj hspan
  have hK : LinearIndependent (RatFunc ℚ) G :=
    linearIndependent_of_linearIndependent_mk L G hGL hind
  rw [hset]
  refine ⟨isBalanced_of_family bar VA L B G hbar hbb hBspan hind hGA hGL hGbar hsurj hspan htop,
    ?_, linearIndependent_laurent_of_linearIndependent hK.linearIndepOn_id, ?_,
    hK.linearIndepOn_id, ?_⟩
  · intro b hb
    obtain ⟨j, hj⟩ := hsurj b hb
    refine ⟨G j, ⟨⟨j, rfl⟩, hj⟩, ?_⟩
    rintro _ ⟨⟨j', rfl⟩, hj'⟩
    exact congrArg G (hind.injective (hj'.trans hj.symm))
  · refine le_antisymm (Submodule.span_le.mpr ?_) hspan
    rintro _ ⟨j, rfl⟩
    exact hGA j
  · rw [eq_top_iff, ← htop, Submodule.span_le]
    intro x hx
    exact mem_span_of_mem_span_laurent (hspan hx)

end Balanced

end Crystal

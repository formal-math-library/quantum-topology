import Canon.Cluster.FeedK2Class
import Canon.Cluster.FeedTransformation
import Canon.Lemmas.KTheory.LexDegree
import Canon.Lemmas.KTheory.MatsumotoMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Tests for the K₂-class of a cluster A-variety

* The symbol `{f, g}` of `K₂` obeys the Steinberg relation `{1 - x, x} = 0` and is antisymmetric.
* **Mutations.** For the mutation `i'` of a feed `i` in a direction `k` and a family `x'` got from
  a family `x` of nonzero elements of a field by the mutation rule of the cluster coordinates,
  the formula gives the same element of `K₂`: `∑ ε̃'_ab {x'_a, x'_b} = ∑ ε̃_ab {x_a, x_b}`
  (`k2ClassAt_mutation`). So the class of a feed is also given by the formula of each of its
  mutations, in the cluster coordinates of that mutation (`exists_k2ClassAt_mutation_eq_k2Class`).
* **Values.** The leading exponents of rational functions for the lexicographic order give
  homomorphisms `K₂(ℚ(A)) → ℤ`, one for each pair of indices; the one of `a ≠ b` takes the value
  `2 ε̃_ab` on the class (`symbolForm_k2Class`). So the class vanishes only if `ε` does. For two
  indices the class is `2 ε̃_01 {A_0, A_1}`: this is `2 {A_0, A_1}`, of infinite order, for the
  feed of type `A₂`, and `4 {A_0, A_1}` for the feed of type `B₂`.
-/

namespace Cluster.FeedK2ClassSanity

open TensorProduct AddCommGroup.ExteriorSquare Additive Cluster.RationalFeed.ClusterTransformation

section Symbol

variable {F : Type*} [Field F]

/-- The Steinberg relation: `{1 - x, x} = 0` in `K₂(F)` for `x ≠ 0, 1`. -/
theorem symbol_one_sub_self (x : Fˣ) (h : (1 : F) - x ≠ 0) :
    MatsumotoK2.symbol (ofMul (Units.mk0 (1 - (x : F)) h)) (ofMul x) = 0 :=
  (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure ⟨x, h, rfl⟩)

/-- The symbol is antisymmetric: `{f, g} + {g, f} = 0`. -/
theorem symbol_add_symbol_swap (f g : Additive Fˣ) :
    MatsumotoK2.symbol f g + MatsumotoK2.symbol g f = 0 := by
  have h : (QuotientAddGroup.mk (f ⊗ₜ[ℤ] g + g ⊗ₜ[ℤ] f) : (Additive Fˣ ⊗[ℤ] Additive Fˣ) ⧸
      AddSubgroup.closure {t : Additive Fˣ ⊗[ℤ] Additive Fˣ | ∃ a b, t = a ⊗ₜ b + b ⊗ₜ a}) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure ⟨f, g, rfl⟩)
  have h' := congrArg (QuotientAddGroup.mk (s := steinbergRelations F)) h
  rwa [QuotientAddGroup.mk_add, QuotientAddGroup.mk_add, QuotientAddGroup.mk_zero] at h'

/-- The symbol `{f, g}` is the class of `f ⊗ g`. -/
theorem symbol_apply (f g : Additive Fˣ) :
    MatsumotoK2.symbol f g = QuotientAddGroup.mk (QuotientAddGroup.mk (f ⊗ₜ[ℤ] g)) :=
  rfl

/-- `{f, g} = -{g, f}`. -/
theorem symbol_swap (f g : Additive Fˣ) :
    MatsumotoK2.symbol f g = -MatsumotoK2.symbol g f :=
  eq_neg_of_add_eq_zero_left (symbol_add_symbol_swap f g)

/-- `2 {f, -1} = 0`. -/
theorem two_zsmul_symbol_neg_one (f : Additive Fˣ) :
    (2 : ℤ) • MatsumotoK2.symbol f (ofMul (-1 : Fˣ)) = 0 := by
  rw [← map_zsmul, ← ofMul_zpow]
  simp

/-- `2 {f, f} = 0`. -/
theorem two_zsmul_symbol_self (f : Additive Fˣ) :
    (2 : ℤ) • MatsumotoK2.symbol f f = 0 := by
  rw [two_zsmul]
  exact symbol_add_symbol_swap f f

/-- A consequence of the Steinberg relation: if `s = p + n` in the field, for nonzero `s`, `p`,
`n`, then `2 {s, p / n} = 2 {n, p}`. -/
theorem two_zsmul_symbol_of_add (S P N : Additive Fˣ)
    (h : ((toMul S : Fˣ) : F) = ((toMul P : Fˣ) : F) + ((toMul N : Fˣ) : F)) :
    (2 : ℤ) • MatsumotoK2.symbol S (P - N) = (2 : ℤ) • MatsumotoK2.symbol N P := by
  have hN : ((toMul N : Fˣ) : F) ≠ 0 := Units.ne_zero _
  have hval : (1 : F) - ((-toMul (P - N) : Fˣ) : F) = ((toMul (S - N) : Fˣ) : F) := by
    rw [toMul_sub, toMul_sub, Units.val_neg, Units.val_div_eq_div_val, Units.val_div_eq_div_val, h]
    field_simp
    ring
  have hne : (1 : F) - ((-toMul (P - N) : Fˣ) : F) ≠ 0 := hval ▸ Units.ne_zero _
  have hst := symbol_one_sub_self (-toMul (P - N) : Fˣ) hne
  have hu : Units.mk0 ((1 : F) - ((-toMul (P - N) : Fˣ) : F)) hne = toMul (S - N) :=
    Units.ext hval
  have hneg : ofMul (-toMul (P - N) : Fˣ) = ofMul (-1 : Fˣ) + (P - N) := by
    rw [← neg_one_mul, ofMul_mul, ofMul_toMul]
  rw [hu, ofMul_toMul, hneg, map_add] at hst
  have h2 : (2 : ℤ) • (MatsumotoK2.symbol (S - N) (ofMul (-1 : Fˣ)) +
      MatsumotoK2.symbol (S - N) (P - N)) = 0 := by
    rw [hst, smul_zero]
  rw [zsmul_add, two_zsmul_symbol_neg_one, zero_add, map_sub MatsumotoK2.symbol S N,
    AddMonoidHom.sub_apply, map_sub (MatsumotoK2.symbol N) P N, zsmul_sub, zsmul_sub,
    two_zsmul_symbol_self, sub_zero, sub_eq_zero] at h2
  exact h2

end Symbol

section Mutation

variable {I : Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
/-- With the denominators cleared: `ε̃_ab = d_a ε_ab` is skew-symmetric. -/
theorem d_mul_ε (i : Feed I) (a b : I) :
    (i.d a : ℤ) * i.ε a b = -((i.d b : ℤ) * i.ε b a) := by
  have h := i.skew a b
  have ha : (i.d a : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (i.d_pos a).ne'
  have hb : (i.d b : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (i.d_pos b).ne'
  field_simp at h
  have h' : (((i.d a : ℤ) * i.ε a b : ℤ) : ℚ) = ((-((i.d b : ℤ) * i.ε b a) : ℤ) : ℚ) := by
    push_cast
    linarith
  exact_mod_cast h'

omit [DecidableEq I] in
/-- The diagonal of the matrix of a feed vanishes. -/
theorem ε_self (i : Feed I) (a : I) : i.ε a a = 0 := by
  have h := d_mul_ε i a a
  have ha : (i.d a : ℤ) ≠ 0 := Nat.cast_ne_zero.2 (i.d_pos a).ne'
  exact (mul_eq_zero.1 (by linarith : (i.d a : ℤ) * i.ε a a = 0)).resolve_left ha

/-- The half sum in the mutation rule, in positive and negative parts. -/
theorem abs_mul_add_mul_abs_ediv_two (u v : ℤ) :
    (|u| * v + u * |v|) / 2 = max u 0 * max v 0 - max (-u) 0 * max (-v) 0 := by
  have key : |u| * v + u * |v| = 2 * (max u 0 * max v 0 - max (-u) 0 * max (-v) 0) := by
    rcases le_total 0 u with hu | hu <;> rcases le_total 0 v with hv | hv
    · rw [abs_of_nonneg hu, abs_of_nonneg hv, max_eq_left hu, max_eq_left hv,
        max_eq_right (neg_nonpos.2 hu), max_eq_right (neg_nonpos.2 hv)]
      ring
    · rw [abs_of_nonneg hu, abs_of_nonpos hv, max_eq_left hu, max_eq_right hv,
        max_eq_right (neg_nonpos.2 hu), max_eq_left (neg_nonneg.2 hv)]
      ring
    · rw [abs_of_nonpos hu, abs_of_nonneg hv, max_eq_right hu, max_eq_left hv,
        max_eq_left (neg_nonneg.2 hu), max_eq_right (neg_nonpos.2 hv)]
      ring
    · rw [abs_of_nonpos hu, abs_of_nonpos hv, max_eq_right hu, max_eq_right hv,
        max_eq_left (neg_nonneg.2 hu), max_eq_left (neg_nonneg.2 hv)]
      ring
  rw [key, Int.mul_ediv_cancel_left _ two_ne_zero]

/-- The matrix `ε̃' = d ε'` of the mutation of a feed in the direction `k`, in terms of `ε̃` and
of the positive and negative parts of the row `k` of `ε`. -/
theorem d_mul_mutationMatrix (i : Feed I) (k a b : I) :
    (i.d a : ℤ) * mutationMatrix i.ε k a b =
      (if a = k then -1 else 1) * (if b = k then -1 else 1) * ((i.d a : ℤ) * i.ε a b) +
        (i.d k : ℤ) * (max (-i.ε k a) 0 * max (i.ε k b) 0 -
          max (i.ε k a) 0 * max (-i.ε k b) 0) := by
  have hda : (0 : ℤ) ≤ i.d a := Nat.cast_nonneg _
  have hdk : (0 : ℤ) ≤ i.d k := Nat.cast_nonneg _
  simp only [mutationMatrix, Matrix.of_apply]
  by_cases ha : a = k
  · subst ha
    by_cases hb : b = a
    · subst hb
      simp [ε_self]
    · simp [hb, ε_self]
  · by_cases hb : b = k
    · subst hb
      simp [ha, ε_self]
    · have h1 : (i.d a : ℤ) * max (i.ε a k) 0 = (i.d k : ℤ) * max (-i.ε k a) 0 := by
        rw [mul_max_of_nonneg _ _ hda, mul_max_of_nonneg _ _ hdk, mul_zero, mul_zero,
          d_mul_ε i a k, mul_neg]
      have h2 : (i.d a : ℤ) * max (-i.ε a k) 0 = (i.d k : ℤ) * max (i.ε k a) 0 := by
        rw [mul_max_of_nonneg _ _ hda, mul_max_of_nonneg _ _ hdk, mul_zero, mul_zero, mul_neg,
          d_mul_ε i a k, neg_neg]
      rw [if_neg (by tauto), if_neg ha, if_neg hb, abs_mul_add_mul_abs_ediv_two, mul_add,
        mul_sub, ← mul_assoc, ← mul_assoc, h1, h2]
      ring

variable {F : Type*} [Field F]

omit [DecidableEq I] in
/-- The symbol of two integer combinations of a family, as a double sum. -/
theorem sum_sum_mul_zsmul_symbol (u v : I → ℤ) (z : I → Additive Fˣ) :
    ∑ a, ∑ b, (u a * v b) • MatsumotoK2.symbol (z a) (z b) =
      MatsumotoK2.symbol (∑ a, u a • z a) (∑ b, v b • z b) := by
  rw [map_sum (MatsumotoK2.symbol (F := F)), AddMonoidHom.finsetSum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_zsmul (MatsumotoK2.symbol (F := F))]
  change _ = u a • MatsumotoK2.symbol (z a) (v b • z b)
  rw [map_zsmul, smul_smul]

/-- The double sum of a matrix `c` against the symbols of a family after the member `x k` is
changed by an element `E`. -/
theorem sum_sum_zsmul_symbol_sub_ite (c : I → I → ℤ) (x : I → Additive Fˣ) (k : I)
    (E : Additive Fˣ) :
    ∑ a, ∑ b, c a b • MatsumotoK2.symbol (x a - if a = k then E else 0)
        (x b - if b = k then E else 0) =
      ∑ a, ∑ b, c a b • MatsumotoK2.symbol (x a) (x b) -
        MatsumotoK2.symbol E (∑ b, c k b • x b) - MatsumotoK2.symbol (∑ a, c a k • x a) E +
          c k k • MatsumotoK2.symbol E E := by
  have h1 : ∀ a b, c a b • MatsumotoK2.symbol (x a - if a = k then E else 0)
      (x b - if b = k then E else 0) = c a b • MatsumotoK2.symbol (x a) (x b) -
        (if a = k then c k b • MatsumotoK2.symbol E (x b) else 0) -
          (if b = k then c a k • MatsumotoK2.symbol (x a) E else 0) +
            (if a = k then if b = k then c k k • MatsumotoK2.symbol E E else 0 else 0) := by
    intro a b
    by_cases ha : a = k <;> by_cases hb : b = k
    · subst ha
      subst hb
      simp only [if_true, map_sub, AddMonoidHom.sub_apply, zsmul_sub]
      abel
    · subst ha
      simp only [if_true, if_neg hb, map_sub, AddMonoidHom.sub_apply, zsmul_sub, sub_zero,
        add_zero]
    · subst hb
      simp only [if_true, if_neg ha, map_sub, zsmul_sub, sub_zero, add_zero]
    · simp only [if_neg ha, if_neg hb, sub_zero, add_zero]
  have h2 : ∑ a, ∑ b, (if a = k then c k b • MatsumotoK2.symbol E (x b) else 0) =
      MatsumotoK2.symbol E (∑ b, c k b • x b) := by
    rw [Finset.sum_eq_single k
      (fun a _ ha => by simp only [if_neg ha, Finset.sum_const_zero])
      (fun h => absurd (Finset.mem_univ k) h), map_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [if_pos rfl, map_zsmul]
  have h3 : ∑ a, ∑ b, (if b = k then c a k • MatsumotoK2.symbol (x a) E else 0) =
      MatsumotoK2.symbol (∑ a, c a k • x a) E := by
    rw [map_sum (MatsumotoK2.symbol (F := F)), AddMonoidHom.finsetSum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single k (fun b _ hb => by rw [if_neg hb])
      (fun h => absurd (Finset.mem_univ k) h), if_pos rfl, map_zsmul]
    rfl
  have h4 : ∑ a, ∑ b, (if a = k then if b = k then c k k • MatsumotoK2.symbol E E else 0
      else 0) = c k k • MatsumotoK2.symbol E E := by
    rw [Finset.sum_eq_single k
      (fun a _ ha => by simp only [if_neg ha, Finset.sum_const_zero])
      (fun h => absurd (Finset.mem_univ k) h),
      Finset.sum_eq_single k (fun b _ hb => by rw [if_pos rfl, if_neg hb])
      (fun h => absurd (Finset.mem_univ k) h), if_pos rfl, if_pos rfl]
  simp only [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [h2, h3, h4]

omit [Fintype I] [DecidableEq I] in
/-- The symbol is additive in its first argument: integer multiples. -/
theorem symbol_zsmul_left (n : ℤ) (f g : Additive Fˣ) :
    MatsumotoK2.symbol (n • f) g = n • MatsumotoK2.symbol f g := by
  rw [map_zsmul (MatsumotoK2.symbol (F := F))]
  rfl

omit [Fintype I] [DecidableEq I] in
/-- The symbol is additive in its first argument: negatives. -/
theorem symbol_neg_left (f g : Additive Fˣ) :
    MatsumotoK2.symbol (-f) g = -MatsumotoK2.symbol f g := by
  rw [map_neg (MatsumotoK2.symbol (F := F))]
  rfl

/-- The term of a pair `(a, b)` in the formula for the mutated feed and the mutated family `x'`,
in terms of the feed `i` and of the family `x` with `x k` changed by `S = x' k + x k`. -/
theorem mutation_term (i i' : Feed I) (k : I) (hε : i'.ε = mutationMatrix i.ε k)
    (hd : i'.d = i.d) (x x' : I → Additive Fˣ) (hx : ∀ a, a ≠ k → x' a = x a) (a b : I) :
    ((i'.d a : ℤ) * i'.ε a b) • MatsumotoK2.symbol (x' a) (x' b) =
      ((i.d a : ℤ) * i.ε a b) • MatsumotoK2.symbol (x a - if a = k then x' k + x k else 0)
          (x b - if b = k then x' k + x k else 0) +
        ((i.d k : ℤ) • ((max (-i.ε k a) 0 * max (i.ε k b) 0) • MatsumotoK2.symbol (x' a) (x' b)) -
          (i.d k : ℤ) • ((max (i.ε k a) 0 * max (-i.ε k b) 0) •
            MatsumotoK2.symbol (x' a) (x' b))) := by
  have hy : ∀ a, x a - (if a = k then x' k + x k else 0) =
      (if a = k then (-1 : ℤ) else 1) • x' a := by
    intro a
    by_cases ha : a = k
    · subst ha
      rw [if_pos rfl, if_pos rfl, neg_one_zsmul]
      abel
    · rw [if_neg ha, if_neg ha, sub_zero, one_zsmul, hx a ha]
  have e1 : ((if a = k then (-1 : ℤ) else 1) * (if b = k then (-1 : ℤ) else 1) *
      ((i.d a : ℤ) * i.ε a b)) • MatsumotoK2.symbol (x' a) (x' b) =
      ((i.d a : ℤ) * i.ε a b) • MatsumotoK2.symbol (x a - if a = k then x' k + x k else 0)
          (x b - if b = k then x' k + x k else 0) := by
    rw [hy a, hy b, symbol_zsmul_left, map_zsmul, ← mul_zsmul, ← mul_zsmul]
    congr 1
    ring
  rw [hε, hd, d_mul_mutationMatrix, add_zsmul, e1]
  congr 1
  rw [mul_sub, sub_zsmul, mul_zsmul _ (i.d k : ℤ) (max (-i.ε k a) 0 * max (i.ε k b) 0),
    mul_zsmul _ (i.d k : ℤ) (max (i.ε k a) 0 * max (-i.ε k b) 0), ← sub_eq_add_neg]

omit [DecidableEq I] in
/-- The combination of a family with the row `k` of `ε̃`, in positive and negative parts. -/
theorem sum_d_mul_ε_zsmul (i : Feed I) (k : I) (x : I → Additive Fˣ) :
    ∑ b, ((i.d k : ℤ) * i.ε k b) • x b = (i.d k : ℤ) •
      (∑ b, max (i.ε k b) 0 • x b - ∑ b, max (-i.ε k b) 0 • x b) := by
  have h1 : (i.d k : ℤ) • (∑ b, max (i.ε k b) 0 • x b - ∑ b, max (-i.ε k b) 0 • x b) =
      ∑ b, (i.d k : ℤ) • (max (i.ε k b) 0 • x b - max (-i.ε k b) 0 • x b) := by
    rw [← Finset.sum_sub_distrib]
    exact map_sum (zsmulAddGroupHom (i.d k : ℤ)) _ _
  rw [h1]
  exact Finset.sum_congr rfl fun b _ => by
    rw [mul_zsmul, sub_eq_add_neg, ← sub_zsmul,
      show max (i.ε k b) 0 - max (-i.ε k b) 0 = i.ε k b by omega]

omit [Fintype I] [DecidableEq I] in
/-- The last step of the invariance under mutation: the terms that the mutation adds cancel by
the Steinberg relation of `-p / n`, where `s = p + n`. -/
theorem mutation_cancel (m : ℤ) (W : MatsumotoK2 F) (S P N : Additive Fˣ)
    (h : ((toMul S : Fˣ) : F) = ((toMul P : Fˣ) : F) + ((toMul N : Fˣ) : F)) :
    W - MatsumotoK2.symbol S (m • (P - N)) - MatsumotoK2.symbol (-(m • (P - N))) S +
        (m • MatsumotoK2.symbol N P - m • MatsumotoK2.symbol P N) = W := by
  have hst := two_zsmul_symbol_of_add S P N h
  have h3 : m • MatsumotoK2.symbol S (P - N) + m • MatsumotoK2.symbol S (P - N) =
      m • MatsumotoK2.symbol N P + m • MatsumotoK2.symbol N P := by
    rw [← two_zsmul, ← two_zsmul, smul_comm, hst, smul_comm]
  rw [map_zsmul, symbol_neg_left, symbol_zsmul_left, symbol_swap (P - N) S,
    symbol_swap P N, zsmul_neg, zsmul_neg, neg_neg, sub_neg_eq_add, sub_sub, h3]
  abel

/-- **The formula for the class is the same in the cluster coordinates of a mutated feed.** Let
the feed `i'` be the mutation of the feed `i` in the direction `k`, and let the family `x'` of
nonzero elements of a field be obtained from the family `x` by the mutation rule of the cluster
coordinates: `x'_a = x_a` for `a ≠ k`, and `x_k x'_k` is the sum of the product of the
`x_b ^ ε_kb` with `ε_kb > 0` and the product of the `x_b ^ (-ε_kb)` with `ε_kb < 0`. Then
`∑ ε̃'_ab {x'_a, x'_b} = ∑ ε̃_ab {x_a, x_b}` in `K₂`. -/
theorem k2ClassAt_mutation (i i' : Feed I) (k : I) (hε : i'.ε = mutationMatrix i.ε k)
    (hd : i'.d = i.d) (x x' : I → Additive Fˣ) (hx : ∀ a, a ≠ k → x' a = x a)
    (hk : ((toMul (x' k + x k) : Fˣ) : F) =
      ((toMul (∑ b, max (i.ε k b) 0 • x b) : Fˣ) : F) +
        ((toMul (∑ b, max (-i.ε k b) 0 • x b) : Fˣ) : F)) :
    i'.k2ClassAt x' = i.k2ClassAt x := by
  have hP : ∑ b, max (i.ε k b) 0 • x' b = ∑ b, max (i.ε k b) 0 • x b :=
    Finset.sum_congr rfl fun b _ => by
      by_cases hb : b = k
      · subst hb
        rw [ε_self, max_self, zero_zsmul, zero_zsmul]
      · rw [hx b hb]
  have hN : ∑ b, max (-i.ε k b) 0 • x' b = ∑ b, max (-i.ε k b) 0 • x b :=
    Finset.sum_congr rfl fun b _ => by
      by_cases hb : b = k
      · subst hb
        rw [ε_self, neg_zero, max_self, zero_zsmul, zero_zsmul]
      · rw [hx b hb]
  have hcol : ∑ a, ((i.d a : ℤ) * i.ε a k) • x a = -((i.d k : ℤ) •
      (∑ b, max (i.ε k b) 0 • x b - ∑ b, max (-i.ε k b) 0 • x b)) := by
    rw [← sum_d_mul_ε_zsmul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ => by rw [d_mul_ε i a k, neg_zsmul]
  unfold Feed.k2ClassAt
  simp only [mutation_term i i' k hε hd x x' hx, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.smul_sum]
  rw [sum_sum_zsmul_symbol_sub_ite, sum_sum_mul_zsmul_symbol, sum_sum_mul_zsmul_symbol, hP, hN,
    sum_d_mul_ε_zsmul, hcol, ε_self, mul_zero, zero_zsmul, add_zero]
  exact mutation_cancel _ _ _ _ _ hk

end Mutation

section Values

open MvPolynomial ClusterAlgebra

variable {I : Type*} [Fintype I] [LinearOrder I]

/-- The leading exponent of the cluster coordinate `A_a`, for the lexicographic order, is the
basis vector of `a`. -/
theorem fractionDegree_torusCoordinate (a : I) :
    MonomialOrder.lex.fractionDegree (torusCoordinate a) = Finsupp.single a 1 :=
  MonomialOrder.fractionDegree_X _ a rfl

/-- The value of the form of `(a, b)` on the symbol `{A_c, A_e}` of two cluster coordinates. -/
theorem symbolForm_symbol_torusCoordinate (a b c e : I) :
    MonomialOrder.lex.symbolForm a b
        (MatsumotoK2.symbol (torusCoordinate c) (torusCoordinate e)) =
      (if c = a then 1 else 0) * (if e = b then 1 else 0) -
        (if c = b then 1 else 0) * (if e = a then 1 else 0) := by
  rw [symbol_apply, MonomialOrder.symbolForm_mk, fractionDegree_torusCoordinate,
    fractionDegree_torusCoordinate, Finsupp.single_apply, Finsupp.single_apply,
    Finsupp.single_apply, Finsupp.single_apply]

/-- **The class recovers the matrix `ε̃`.** The form of two indices `a ≠ b` takes the value
`2 ε̃_ab = 2 d_a ε_ab` on the class: the pairs `(a, b)` and `(b, a)` both contribute `ε̃_ab`. -/
theorem symbolForm_k2Class (i : Feed I) {a b : I} (hab : a ≠ b) :
    MonomialOrder.lex.symbolForm a b i.k2Class = 2 * ((i.d a : ℤ) * i.ε a b) := by
  have h : ∀ c e, MonomialOrder.lex.symbolForm a b (((i.d c : ℤ) * i.ε c e) •
      MatsumotoK2.symbol (torusCoordinate c) (torusCoordinate e)) =
      (if c = a then if e = b then (i.d a : ℤ) * i.ε a b else 0 else 0) -
        (if c = b then if e = a then (i.d b : ℤ) * i.ε b a else 0 else 0) := by
    intro c e
    rw [map_zsmul, symbolForm_symbol_torusCoordinate, smul_eq_mul]
    rcases eq_or_ne c a with rfl | hca
    · rcases eq_or_ne e b with rfl | heb
      · simp [hab, hab.symm]
      · simp [hab, heb]
    · rcases eq_or_ne c b with rfl | hcb
      · rcases eq_or_ne e a with rfl | hea
        · simp [hab, hab.symm]
        · simp [hca, hea]
      · simp [hca, hcb]
  have hs : ∀ (a b : I) (m : ℤ), ∑ c, ∑ e, (if c = a then if e = b then m else 0 else 0) = m := by
    intro a b m
    rw [Finset.sum_eq_single a
      (fun c _ hc => by simp only [if_neg hc, Finset.sum_const_zero])
      (fun h => absurd (Finset.mem_univ a) h),
      Finset.sum_eq_single b (fun e _ he => by rw [if_pos rfl, if_neg he])
      (fun h => absurd (Finset.mem_univ b) h), if_pos rfl, if_pos rfl]
  rw [Feed.k2Class, Feed.k2ClassAt, map_sum]
  simp only [map_sum, h, Finset.sum_sub_distrib, hs]
  rw [d_mul_ε i b a]
  ring

omit [LinearOrder I] in
/-- **The class vanishes exactly when the matrix of the feed does.** -/
theorem k2Class_eq_zero_iff (i : Feed I) : i.k2Class = 0 ↔ i.ε = 0 := by
  classical
  constructor
  · intro h
    let _ : LinearOrder I := LinearOrder.lift' (Fintype.equivFin I) (Fintype.equivFin I).injective
    ext a b
    rcases eq_or_ne a b with rfl | hab
    · exact ε_self i a
    · have h1 := symbolForm_k2Class i hab
      rw [h, map_zero] at h1
      have ha : (i.d a : ℤ) ≠ 0 := Nat.cast_ne_zero.2 (i.d_pos a).ne'
      rcases mul_eq_zero.1 h1.symm with h2 | h2
      · exact absurd h2 two_ne_zero
      · exact (mul_eq_zero.1 h2).resolve_left ha
  · intro h
    rw [Feed.k2Class, Feed.k2ClassAt]
    simp [h]

end Values

section TwoIndices

open MvPolynomial ClusterAlgebra

/-- For two indices the formula gives `2 ε̃_01 {x_0, x_1}`. -/
theorem k2ClassAt_fin_two {F : Type*} [Field F] (i : Feed (Fin 2)) (x : Fin 2 → Additive Fˣ) :
    i.k2ClassAt x = (2 * ((i.d 0 : ℤ) * i.ε 0 1)) • MatsumotoK2.symbol (x 0) (x 1) := by
  have e00 : ((i.d 0 : ℤ) * i.ε 0 0) • MatsumotoK2.symbol (x 0) (x 0) = 0 := by
    rw [ε_self, mul_zero, zero_zsmul]
  have e11 : ((i.d 1 : ℤ) * i.ε 1 1) • MatsumotoK2.symbol (x 1) (x 1) = 0 := by
    rw [ε_self, mul_zero, zero_zsmul]
  have e10 : ((i.d 1 : ℤ) * i.ε 1 0) • MatsumotoK2.symbol (x 1) (x 0) =
      ((i.d 0 : ℤ) * i.ε 0 1) • MatsumotoK2.symbol (x 0) (x 1) := by
    rw [d_mul_ε i 1 0, symbol_swap (x 1) (x 0), neg_zsmul, zsmul_neg, neg_neg]
  rw [Feed.k2ClassAt, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, e00, e11, e10,
    zero_add, add_zero, ← add_zsmul, ← two_mul]

/-- For two indices the class is `2 ε̃_01 {A_0, A_1}`. -/
theorem k2Class_fin_two (i : Feed (Fin 2)) :
    i.k2Class = (2 * ((i.d 0 : ℤ) * i.ε 0 1)) •
      MatsumotoK2.symbol (torusCoordinate (0 : Fin 2)) (torusCoordinate 1) :=
  k2ClassAt_fin_two i _

/-- The feed of type `A₂`: the matrix with rows `0, 1` and `-1, 0`, with `d = (1, 1)`. -/
def feedA2 : Feed (Fin 2) where
  ε := !![0, 1; -1, 0]
  d := ![1, 1]
  d_pos k := by fin_cases k <;> simp
  skew k l := by fin_cases k <;> fin_cases l <;> simp

/-- The feed of type `B₂`: the matrix with rows `0, 2` and `-1, 0`, with `d = (1, 2)`. -/
def feedB2 : Feed (Fin 2) where
  ε := !![0, 2; -1, 0]
  d := ![1, 2]
  d_pos k := by fin_cases k <;> simp
  skew k l := by fin_cases k <;> fin_cases l <;> simp

/-- The class of the feed of type `A₂` is `2 {A_0, A_1}`. -/
theorem k2Class_feedA2 : feedA2.k2Class =
    (2 : ℤ) • MatsumotoK2.symbol (torusCoordinate (0 : Fin 2)) (torusCoordinate 1) := by
  rw [k2Class_fin_two]
  simp [feedA2]

/-- The class of the feed of type `B₂` is `4 {A_0, A_1}`: here `ε̃_01 = d_0 ε_01 = 2` and
`ε̃_10 = d_1 ε_10 = -2`, although `ε_10 = -1`. -/
theorem k2Class_feedB2 : feedB2.k2Class =
    (4 : ℤ) • MatsumotoK2.symbol (torusCoordinate (0 : Fin 2)) (torusCoordinate 1) := by
  rw [k2Class_fin_two]
  simp [feedB2]

/-- The symbol `{A_0, A_1}` of the two coordinates has infinite order in `K₂`. -/
theorem zsmul_symbol_torusCoordinate_ne_zero {n : ℤ} (hn : n ≠ 0) :
    n • MatsumotoK2.symbol (torusCoordinate (0 : Fin 2)) (torusCoordinate 1) ≠ 0 := by
  intro h
  have h1 := congrArg (MonomialOrder.lex.symbolForm (R := ℚ) (0 : Fin 2) 1) h
  rw [map_zsmul, symbolForm_symbol_torusCoordinate, map_zero] at h1
  simp at h1
  exact hn h1

/-- The class of the feed of type `A₂` has infinite order. -/
theorem zsmul_k2Class_feedA2_ne_zero {n : ℤ} (hn : n ≠ 0) : n • feedA2.k2Class ≠ 0 := by
  rw [k2Class_feedA2, ← mul_zsmul]
  exact zsmul_symbol_torusCoordinate_ne_zero (mul_ne_zero hn two_ne_zero)

end TwoIndices

section MutatedCoordinates

open MvPolynomial ClusterAlgebra

variable {I : Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
/-- A product of nonnegative powers of the cluster coordinates, as a rational function, is the
monomial with these exponents. -/
theorem val_toMul_sum_zsmul_torusCoordinate (m : I → ℤ) (hm : ∀ b, 0 ≤ m b) :
    ((toMul (∑ b, m b • torusCoordinate b) : (FractionRing (MvPolynomial I ℚ))ˣ) :
      FractionRing (MvPolynomial I ℚ)) =
      algebraMap (MvPolynomial I ℚ) _ (∏ b, X b ^ (m b).toNat) := by
  rw [toMul_sum, Units.coe_prod, map_prod]
  refine Finset.prod_congr rfl fun b _ => ?_
  rw [toMul_zsmul, Units.val_zpow_eq_zpow_val, map_pow]
  conv_lhs => rw [← Int.toNat_of_nonneg (hm b)]
  rw [zpow_natCast]
  rfl

/-- **The class in the cluster coordinates of a mutated feed.** Let the feed `i'` be the mutation
of the feed `i` in the direction `k`, and let `u` be a rational function with
`u A_k = ∏ A_b ^ ε_kb + ∏ A_b ^ (-ε_kb)`, the first product over the `b` with `ε_kb > 0` and the
second over the `b` with `ε_kb < 0`: the cluster coordinate `A'_k` of the mutated feed. Then the
formula for the class of `i'`, in the coordinates `A_a` for `a ≠ k` and `u` for `k`, gives the
class of `i`. -/
theorem k2ClassAt_update_torusCoordinate (i i' : Feed I) (k : I)
    (hε : i'.ε = mutationMatrix i.ε k) (hd : i'.d = i.d)
    (u : (FractionRing (MvPolynomial I ℚ))ˣ)
    (hu : (u : FractionRing (MvPolynomial I ℚ)) * algebraMap (MvPolynomial I ℚ) _ (X k) =
      algebraMap (MvPolynomial I ℚ) _ (∏ b, X b ^ (max (i.ε k b) 0).toNat +
        ∏ b, X b ^ (max (-i.ε k b) 0).toNat)) :
    i'.k2ClassAt (Function.update torusCoordinate k (ofMul u)) = i.k2Class := by
  refine k2ClassAt_mutation i i' k hε hd _ _ (fun a ha => Function.update_of_ne ha _ _) ?_
  rw [Function.update_self, val_toMul_sum_zsmul_torusCoordinate _ fun b => le_max_right _ _,
    val_toMul_sum_zsmul_torusCoordinate _ fun b => le_max_right _ _, ← map_add, ← hu]
  rfl

omit [DecidableEq I] in
/-- The cluster coordinate `A'_k` of a mutated feed exists: the sum of the two monomials of the
exchange relation is not zero. -/
theorem exists_mul_X_eq (i : Feed I) (k : I) :
    ∃ u : (FractionRing (MvPolynomial I ℚ))ˣ,
      (u : FractionRing (MvPolynomial I ℚ)) * algebraMap (MvPolynomial I ℚ) _ (X k) =
        algebraMap (MvPolynomial I ℚ) _ (∏ b, X b ^ (max (i.ε k b) 0).toNat +
          ∏ b, X b ^ (max (-i.ε k b) 0).toNat) := by
  have hq : (∏ b, X b ^ (max (i.ε k b) 0).toNat + ∏ b, X b ^ (max (-i.ε k b) 0).toNat :
      MvPolynomial I ℚ) ≠ 0 := by
    intro h
    have h1 := congrArg (MvPolynomial.eval fun _ => (1 : ℚ)) h
    simp only [map_add, map_prod, map_pow, eval_X, one_pow, Finset.prod_const_one, map_zero] at h1
    norm_num at h1
  have hX : algebraMap (MvPolynomial I ℚ) (FractionRing (MvPolynomial I ℚ)) (X k) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (X_ne_zero k)
  exact ⟨Units.mk0 (algebraMap (MvPolynomial I ℚ) (FractionRing (MvPolynomial I ℚ))
      (∏ b, X b ^ (max (i.ε k b) 0).toNat + ∏ b, X b ^ (max (-i.ε k b) 0).toNat) /
        algebraMap (MvPolynomial I ℚ) (FractionRing (MvPolynomial I ℚ)) (X k))
    (div_ne_zero ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hq) hX),
    by rw [Units.val_mk0, div_mul_cancel₀ _ hX]⟩

omit [DecidableEq I] [Fintype I] in
/-- The mutation of a feed in a direction `k` is a feed. -/
theorem exists_feed_mutation [Finite I] (i : Feed I) (k : I) :
    ∃ i' : Feed I, i'.ε = mutationMatrix i.ε k ∧ i'.d = i.d :=
  ⟨{ ε := mutationMatrix i.ε k
     d := i.d
     d_pos := i.d_pos
     skew := mutationMatrix_skew
      { ε := i.ε, d := fun a => (i.d a : ℚ), d_pos := fun a => Nat.cast_pos.2 (i.d_pos a),
        skew := i.skew } k }, rfl, rfl⟩

/-- **The class is given by the same formula in the cluster coordinates of every mutation of the
feed.** -/
theorem exists_k2ClassAt_mutation_eq_k2Class (i : Feed I) (k : I) :
    ∃ (i' : Feed I) (x' : I → Additive (FractionRing (MvPolynomial I ℚ))ˣ),
      i'.ε = mutationMatrix i.ε k ∧ i'.d = i.d ∧ (∀ a, a ≠ k → x' a = torusCoordinate a) ∧
        ((toMul (x' k) : (FractionRing (MvPolynomial I ℚ))ˣ) : FractionRing (MvPolynomial I ℚ)) *
            algebraMap (MvPolynomial I ℚ) _ (X k) =
          algebraMap (MvPolynomial I ℚ) _ (∏ b, X b ^ (max (i.ε k b) 0).toNat +
            ∏ b, X b ^ (max (-i.ε k b) 0).toNat) ∧
        i'.k2ClassAt x' = i.k2Class := by
  obtain ⟨i', hε, hd⟩ := exists_feed_mutation i k
  obtain ⟨u, hu⟩ := exists_mul_X_eq i k
  exact ⟨i', Function.update torusCoordinate k (ofMul u), hε, hd,
    fun a ha => Function.update_of_ne ha _ _, by rw [Function.update_self]; exact hu,
    k2ClassAt_update_torusCoordinate i i' k hε hd u hu⟩

end MutatedCoordinates

end Cluster.FeedK2ClassSanity
